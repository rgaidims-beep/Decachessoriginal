/* ============================================================
   DECACHESS — Game Logic (JS)
   10×10 chess variant with Wizard, Dragon, Champion, Archer, Portal
   ============================================================ */

'use strict';

// ── Piece type constants ──────────────────────────────────────
const EMPTY = 0;
const KING = 1, QUEEN = 2, ROOK = 3, KNIGHT = 4, PAWN = 5;
const WIZARD = 6, DRAGON = 7, CHAMPION = 8, ARCHER = 9, PORTAL = 10;

const WHITE = 'w', BLACK = 'b';

// Unicode glyphs — white pieces look fine on both squares
const GLYPHS = {
  w: { [KING]:'♔', [QUEEN]:'♕', [ROOK]:'♖', [KNIGHT]:'♘', [PAWN]:'♙',
       [WIZARD]:'🧙', [DRAGON]:'🐉', [CHAMPION]:'🛡', [ARCHER]:'🏹', [PORTAL]:'🌀' },
  b: { [KING]:'♚', [QUEEN]:'♛', [ROOK]:'♜', [KNIGHT]:'♞', [PAWN]:'♟',
       [WIZARD]:'🧙', [DRAGON]:'🐉', [CHAMPION]:'🛡', [ARCHER]:'🏹', [PORTAL]:'🌀' }
};
// For rendering we use emoji for custom pieces and unicode for standard
const GLYPH_B_TINT = new Set([WIZARD, DRAGON, CHAMPION, ARCHER, PORTAL]);

const PIECE_NAMES = {
  [KING]:'King',[QUEEN]:'Queen',[ROOK]:'Rook',[KNIGHT]:'Knight',[PAWN]:'Pawn',
  [WIZARD]:'Wizard',[DRAGON]:'Dragon',[CHAMPION]:'Champion',[ARCHER]:'Archer',[PORTAL]:'Portal'
};
const PIECE_LETTERS = {
  [KING]:'K',[QUEEN]:'Q',[ROOK]:'R',[KNIGHT]:'N',[PAWN]:'',
  [WIZARD]:'W',[DRAGON]:'D',[CHAMPION]:'C',[ARCHER]:'A',[PORTAL]:'O'
};

// ── Board helpers ─────────────────────────────────────────────
const SIZE = 10;
const inBounds = (r, c) => r >= 0 && r < SIZE && c >= 0 && c < SIZE;

function emptyBoard() {
  return Array.from({length: SIZE}, () => new Array(SIZE).fill(null));
}

// piece object: { type, color, hasMoved, tripleUsed }
function makePiece(type, color) {
  return { type, color, hasMoved: false, tripleUsed: false };
}

// ── Initial Setup (per rulebook) ──────────────────────────────
// Back rank:  R N W Q K C W N R D
// Second rank: P×10
// Third rank (optional): . . A . P O . A . .
// (White rows 1,2,3  → indices 9,8,7; Black rows 10,9,8 → 0,1,2)

function buildStartingBoard() {
  const board = emptyBoard();

  const backRank  = [ROOK, KNIGHT, WIZARD, QUEEN, KING, CHAMPION, WIZARD, KNIGHT, ROOK, DRAGON];

  // Black back rank (row 0 = rank 10)
  backRank.forEach((t, c) => { board[0][c] = makePiece(t, BLACK); });
  // Black pawns (row 1 = rank 9)
  for (let c = 0; c < SIZE; c++) board[1][c] = makePiece(PAWN, BLACK);
  // Black optional row (row 2 = rank 8): . . A . P O . A . .
  board[2][2] = makePiece(ARCHER, BLACK);
  board[2][4] = makePiece(PAWN, BLACK);
  board[2][5] = makePiece(PORTAL, BLACK);
  board[2][7] = makePiece(ARCHER, BLACK);

  // White optional row (row 7 = rank 3)
  board[7][2] = makePiece(ARCHER, WHITE);
  board[7][4] = makePiece(PAWN, WHITE);
  board[7][5] = makePiece(PORTAL, WHITE);
  board[7][7] = makePiece(ARCHER, WHITE);
  // White pawns (row 8 = rank 2)
  for (let c = 0; c < SIZE; c++) board[8][c] = makePiece(PAWN, WHITE);
  // White back rank (row 9 = rank 1)
  backRank.forEach((t, c) => { board[9][c] = makePiece(t, WHITE); });

  return board;
}

// ── Game State ────────────────────────────────────────────────
let state = {};

function initState() {
  state = {
    board: buildStartingBoard(),
    turn: WHITE,
    selected: null,       // [row, col] or null
    legalMoves: [],       // [{row,col,special}]
    moveLog: [],          // [{white, black}] pairs
    capturedByWhite: [],
    capturedByBlack: [],
    flipped: false,
    enPassantTarget: null, // [row, col] square that can be captured en passant
    inCheck: false,
    gameOver: false,
    pendingPromotion: null, // {row, col, color}
    halfMoves: 0,
    lastMove: null,        // {fromR,fromC,toR,toC}
  };
}

// ── Move Generation ───────────────────────────────────────────

// Returns array of {row, col, special}
// special: 'castleK','castleQ','ep','promotion','portal_swap:<r>,<c>','archer_capture'
function getRawMoves(board, r, c, enPassantTarget) {
  const piece = board[r][c];
  if (!piece) return [];
  const { type, color } = piece;
  const moves = [];
  const enemy = color === WHITE ? BLACK : WHITE;
  const add = (tr, tc, special) => { if (inBounds(tr, tc)) moves.push({row:tr, col:tc, special:special||null}); };
  const addIfEmpty = (tr, tc) => { if (inBounds(tr,tc) && !board[tr][tc]) moves.push({row:tr,col:tc,special:null}); };
  const addIfCapture = (tr, tc) => { if (inBounds(tr,tc) && board[tr][tc]?.color === enemy) moves.push({row:tr,col:tc,special:null}); };
  const addSlide = (dr, dc, maxDist=10) => {
    for (let i = 1; i <= maxDist; i++) {
      const nr = r + dr*i, nc = c + dc*i;
      if (!inBounds(nr, nc)) break;
      if (board[nr][nc]) {
        if (board[nr][nc].color === enemy) moves.push({row:nr, col:nc, special:null});
        break;
      }
      moves.push({row:nr, col:nc, special:null});
    }
  };

  switch (type) {
    case KING: {
      [[-1,-1],[-1,0],[-1,1],[0,-1],[0,1],[1,-1],[1,0],[1,1]].forEach(([dr,dc]) => {
        const nr=r+dr, nc=c+dc;
        if (!inBounds(nr,nc)) return;
        if (!board[nr][nc] || board[nr][nc].color === enemy) moves.push({row:nr,col:nc,special:null});
      });
      // Castling
      if (!piece.hasMoved) {
        // Kingside
        const ksc = color === WHITE ? 9 : 0;
        if (r === ksc) {
          // Find rook/dragon on kingside (to the right of king col=4)
          for (let dc = c+1; dc < SIZE; dc++) {
            const p = board[r][dc];
            if (p && p.color === color && (p.type===ROOK||p.type===DRAGON) && !p.hasMoved) {
              // check squares between are empty
              let clear = true;
              for (let cc = c+1; cc < dc; cc++) if (board[r][cc]) { clear=false; break; }
              if (clear) moves.push({row:r, col:c+2, special:'castleK', rookFromCol:dc});
              break;
            }
            if (p) break;
          }
          // Queenside
          for (let dc = c-1; dc >= 0; dc--) {
            const p = board[r][dc];
            if (p && p.color === color && (p.type===ROOK||p.type===DRAGON) && !p.hasMoved) {
              let clear = true;
              for (let cc = dc+1; cc < c; cc++) if (board[r][cc]) { clear=false; break; }
              if (clear) moves.push({row:r, col:c-2, special:'castleQ', rookFromCol:dc});
              break;
            }
            if (p) break;
          }
        }
      }
      break;
    }

    case QUEEN: {
      [[-1,0],[1,0],[0,-1],[0,1],[-1,-1],[-1,1],[1,-1],[1,1]].forEach(([dr,dc]) => addSlide(dr,dc));
      break;
    }

    case ROOK: {
      [[-1,0],[1,0],[0,-1],[0,1]].forEach(([dr,dc]) => addSlide(dr,dc));
      break;
    }

    case KNIGHT: {
      [[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]].forEach(([dr,dc]) => {
        const nr=r+dr, nc=c+dc;
        if (!inBounds(nr,nc)) return;
        if (!board[nr][nc] || board[nr][nc].color===enemy) moves.push({row:nr,col:nc,special:null});
      });
      break;
    }

    case PAWN: {
      const dir = color === WHITE ? -1 : 1;
      const startRow = color === WHITE ? 8 : 1;
      const promoRow = color === WHITE ? 0 : 9;
      const nr = r + dir;
      if (inBounds(nr, c) && !board[nr][c]) {
        const special = nr === promoRow ? 'promotion' : null;
        moves.push({row:nr, col:c, special});
        // Double move
        if (!piece.hasMoved || r === startRow) {
          const nr2 = r + 2*dir;
          if (inBounds(nr2,c) && !board[nr2][c]) {
            moves.push({row:nr2, col:c, special:'double_push'});
            // Triple move (only once per pawn)
            if (!piece.tripleUsed) {
              const nr3 = r + 3*dir;
              if (inBounds(nr3,c) && !board[nr3][c]) moves.push({row:nr3, col:c, special:'triple_push'});
            }
          }
        }
      }
      // Captures
      [-1, 1].forEach(dc => {
        const nc = c + dc;
        if (!inBounds(nr, nc)) return;
        const target = board[nr][nc];
        if (target && target.color === enemy) {
          moves.push({row:nr, col:nc, special: nr===promoRow ? 'promotion' : null});
        }
        // En passant
        if (enPassantTarget && enPassantTarget[0] === nr && enPassantTarget[1] === nc) {
          moves.push({row:nr, col:nc, special:'ep'});
        }
      });
      break;
    }

    case WIZARD: {
      // Bishop moves
      [[-1,-1],[-1,1],[1,-1],[1,1]].forEach(([dr,dc]) => addSlide(dr,dc));
      // Knight moves
      [[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]].forEach(([dr,dc]) => {
        const nr=r+dr, nc=c+dc;
        if (!inBounds(nr,nc)) return;
        if (!board[nr][nc] || board[nr][nc].color===enemy) moves.push({row:nr,col:nc,special:null});
      });
      break;
    }

    case DRAGON: {
      // Rook up to 3 squares, can jump ONE piece
      [[-1,0],[1,0],[0,-1],[0,1]].forEach(([dr,dc]) => {
        let jumped = false;
        for (let i = 1; i <= 3; i++) {
          const nr=r+dr*i, nc=c+dc*i;
          if (!inBounds(nr,nc)) break;
          const target = board[nr][nc];
          if (target) {
            if (!jumped) {
              jumped = true;
              // can land on next square after jump if it's empty or enemy
              continue;
            } else {
              // second piece: can capture if enemy
              if (target.color === enemy) moves.push({row:nr,col:nc,special:null});
              break;
            }
          } else {
            moves.push({row:nr,col:nc,special:null});
          }
        }
      });
      break;
    }

    case CHAMPION: {
      // 1–2 squares any direction (no jumping)
      [[-1,-1],[-1,0],[-1,1],[0,-1],[0,1],[1,-1],[1,0],[1,1]].forEach(([dr,dc]) => {
        const nr1=r+dr, nc1=c+dc;
        if (!inBounds(nr1,nc1)) return;
        if (!board[nr1][nc1]) {
          moves.push({row:nr1,col:nc1,special:null});
          const nr2=r+dr*2, nc2=c+dc*2;
          if (inBounds(nr2,nc2) && (!board[nr2][nc2] || board[nr2][nc2].color===enemy))
            moves.push({row:nr2,col:nc2,special:null});
        } else if (board[nr1][nc1].color === enemy) {
          moves.push({row:nr1,col:nc1,special:null});
        }
      });
      break;
    }

    case ARCHER: {
      // Normal move: 1 square any direction
      [[-1,-1],[-1,0],[-1,1],[0,-1],[0,1],[1,-1],[1,0],[1,1]].forEach(([dr,dc]) => {
        const nr=r+dr, nc=c+dc;
        if (!inBounds(nr,nc)) return;
        if (!board[nr][nc] || board[nr][nc].color===enemy) moves.push({row:nr,col:nc,special:null});
      });
      // Ranged capture: straight lines, exactly 2 squares, no movement
      [[-1,0],[1,0],[0,-1],[0,1]].forEach(([dr,dc]) => {
        const nr=r+dr*2, nc=c+dc*2;
        if (!inBounds(nr,nc)) return;
        if (board[nr][nc]?.color === enemy) moves.push({row:nr,col:nc,special:'archer_ranged'});
      });
      break;
    }

    case PORTAL: {
      // Normal move: 1 square any direction
      [[-1,-1],[-1,0],[-1,1],[0,-1],[0,1],[1,-1],[1,0],[1,1]].forEach(([dr,dc]) => {
        const nr=r+dr, nc=c+dc;
        if (!inBounds(nr,nc)) return;
        if (!board[nr][nc] || board[nr][nc].color===enemy) moves.push({row:nr,col:nc,special:null});
      });
      // Portal swap: swap with any friendly piece within 3 squares (no diagonals, no King)
      for (let tr = 0; tr < SIZE; tr++) {
        for (let tc = 0; tc < SIZE; tc++) {
          if (tr===r && tc===c) continue;
          const dist = Math.max(Math.abs(tr-r), Math.abs(tc-c));
          if (dist > 3) continue;
          const target = board[tr][tc];
          if (target && target.color === color && target.type !== KING) {
            moves.push({row:tr, col:tc, special:`portal_swap`});
          }
        }
      }
      break;
    }
  }

  return moves;
}

// ── Check Detection ───────────────────────────────────────────
function findKing(board, color) {
  for (let r = 0; r < SIZE; r++)
    for (let c = 0; c < SIZE; c++)
      if (board[r][c]?.type===KING && board[r][c]?.color===color) return [r,c];
  return null;
}

function isSquareAttackedBy(board, r, c, byColor, enPassantTarget) {
  for (let sr = 0; sr < SIZE; sr++)
    for (let sc = 0; sc < SIZE; sc++) {
      const p = board[sr][sc];
      if (!p || p.color !== byColor) continue;
      const moves = getRawMoves(board, sr, sc, enPassantTarget);
      if (moves.some(m => m.row===r && m.col===c)) return true;
    }
  return false;
}

function isInCheck(board, color, enPassantTarget) {
  const king = findKing(board, color);
  if (!king) return false;
  const enemy = color===WHITE ? BLACK : WHITE;
  return isSquareAttackedBy(board, king[0], king[1], enemy, enPassantTarget);
}

// Apply a move and return new board (deep copy)
function applyMove(board, fromR, fromC, toR, toC, special, enPassantTarget) {
  const nb = board.map(row => row.map(p => p ? {...p} : null));
  const piece = nb[fromR][fromC];

  if (special === 'portal_swap') {
    // swap the two pieces
    const tmp = nb[toR][toC];
    nb[toR][toC] = piece;
    nb[fromR][fromC] = tmp;
    return nb;
  }

  if (special === 'ep') {
    const captDir = piece.color === WHITE ? 1 : -1;
    nb[toR + captDir][toC] = null;
  }

  if (special === 'castleK' || special === 'castleQ') {
    // King move handled below; also move rook/dragon
    // rookFromCol stored differently — we'll find it
    const rookCol = special === 'castleK'
      ? (() => { for(let dc=fromC+1;dc<SIZE;dc++){if(nb[fromR][dc]&&(nb[fromR][dc].type===ROOK||nb[fromR][dc].type===DRAGON))return dc;} })()
      : (() => { for(let dc=fromC-1;dc>=0;dc--){if(nb[fromR][dc]&&(nb[fromR][dc].type===ROOK||nb[fromR][dc].type===DRAGON))return dc;} })();
    const rookDestCol = special === 'castleK' ? toC - 1 : toC + 1;
    nb[fromR][rookDestCol] = nb[fromR][rookCol];
    nb[fromR][rookDestCol].hasMoved = true;
    nb[fromR][rookCol] = null;
  }

  if (special === 'triple_push') piece.tripleUsed = true;

  nb[toR][toC] = piece;
  nb[fromR][fromC] = null;
  piece.hasMoved = true;

  return nb;
}

// Legal moves = raw moves that don't leave own king in check
function getLegalMoves(board, r, c, enPassantTarget) {
  const piece = board[r][c];
  if (!piece) return [];
  const raw = getRawMoves(board, r, c, enPassantTarget);
  return raw.filter(m => {
    const nb = applyMove(board, r, c, m.row, m.col, m.special, enPassantTarget);
    return !isInCheck(nb, piece.color, null);
  });
}

function hasAnyLegalMove(board, color, enPassantTarget) {
  for (let r = 0; r < SIZE; r++)
    for (let c = 0; c < SIZE; c++)
      if (board[r][c]?.color === color)
        if (getLegalMoves(board, r, c, enPassantTarget).length > 0) return true;
  return false;
}

// ── UI Rendering ──────────────────────────────────────────────
const boardEl = document.getElementById('board');

function rankToDisplay(row) {
  return SIZE - row; // row 0 = rank 10, row 9 = rank 1
}
function fileToDisplay(col) {
  return String.fromCharCode(97 + col); // a–j
}

function renderBoard() {
  boardEl.innerHTML = '';
  const { board, selected, legalMoves, flipped, lastMove, inCheck, turn } = state;
  const kingPos = findKing(board, turn);

  for (let displayRow = 0; displayRow < SIZE; displayRow++) {
    for (let displayCol = 0; displayCol < SIZE; displayCol++) {
      const r = flipped ? (SIZE-1-displayRow) : displayRow;
      const c = flipped ? (SIZE-1-displayCol) : displayCol;

      const sq = document.createElement('div');
      sq.classList.add('sq');
      sq.classList.add((r + c) % 2 === 0 ? 'light' : 'dark');
      sq.dataset.r = r;
      sq.dataset.c = c;

      // Coordinates
      if (displayCol === 0) {
        const rank = document.createElement('span');
        rank.classList.add('coord-rank');
        rank.textContent = rankToDisplay(r);
        sq.appendChild(rank);
      }
      if (displayRow === SIZE-1) {
        const file = document.createElement('span');
        file.classList.add('coord-file');
        file.textContent = fileToDisplay(c);
        sq.appendChild(file);
      }

      // Highlights
      if (lastMove && ((lastMove.fromR===r&&lastMove.fromC===c)||(lastMove.toR===r&&lastMove.toC===c)))
        sq.classList.add('last-move');
      if (selected && selected[0]===r && selected[1]===c) sq.classList.add('selected');
      if (inCheck && kingPos && kingPos[0]===r && kingPos[1]===c) sq.classList.add('in-check');

      // Legal move dots
      const lm = legalMoves.find(m => m.row===r && m.col===c);
      if (lm) {
        if (board[r][c] && board[r][c].color !== board[selected[0]][selected[1]]?.color)
          sq.classList.add('legal-capture');
        else
          sq.classList.add('legal-move');
        sq.classList.add('hover-hint');
      } else if (!selected || !(selected[0]===r&&selected[1]===c)) {
        if (board[r][c]?.color === turn) sq.classList.add('hover-hint');
      }

      // Piece
      const piece = board[r][c];
      if (piece) {
        const pd = document.createElement('span');
        pd.classList.add('piece', piece.color);
        pd.textContent = GLYPHS[piece.color][piece.type];
        // Tint emoji for black custom pieces using CSS filter
        if (piece.color === BLACK && GLYPH_B_TINT.has(piece.type)) {
          pd.style.filter = 'brightness(0.4) sepia(1) hue-rotate(0deg)';
        }
        sq.appendChild(pd);
      }

      sq.addEventListener('click', onSquareClick);
      boardEl.appendChild(sq);
    }
  }
}

function renderStatus() {
  const bar = document.getElementById('status-bar');
  if (state.gameOver) return;
  const who = state.turn === WHITE ? 'White' : 'Black';
  if (state.inCheck) {
    bar.textContent = `${who} is in CHECK!`;
    bar.classList.add('check');
  } else {
    bar.textContent = `${who}'s Turn`;
    bar.classList.remove('check');
  }
}

function renderMoveLog() {
  const log = document.getElementById('move-log');
  log.innerHTML = '';
  state.moveLog.forEach((entry, i) => {
    const row = document.createElement('div');
    row.classList.add('log-entry');
    row.innerHTML = `<span class="log-num">${i+1}.</span><span class="log-w">${entry.white||''}</span><span class="log-b">${entry.black||''}</span>`;
    log.appendChild(row);
  });
  log.scrollTop = log.scrollHeight;
}

function renderCaptured() {
  const cw = document.getElementById('captured-white');
  const cb = document.getElementById('captured-black');
  cw.innerHTML = state.capturedByWhite.map(p => `<span title="${PIECE_NAMES[p.type]}">${GLYPHS.b[p.type]}</span>`).join('');
  cb.innerHTML = state.capturedByBlack.map(p => `<span title="${PIECE_NAMES[p.type]}">${GLYPHS.w[p.type]}</span>`).join('');
}

function renderAll() {
  renderBoard();
  renderStatus();
  renderMoveLog();
  renderCaptured();
}

// ── Legend ────────────────────────────────────────────────────
function buildLegend() {
  const el = document.getElementById('legend');
  const pieces = [
    [KING,'King','1 sq any dir'],
    [QUEEN,'Queen','Any dir, any dist'],
    [ROOK,'Rook','H & V, any dist'],
    [KNIGHT,'Knight','L-shape jump'],
    [PAWN,'Pawn','Fwd 1–3 (once)'],
    [WIZARD,'Wizard','Bishop + Knight'],
    [DRAGON,'Dragon','Rook ≤3, jump 1'],
    [CHAMPION,'Champion','1–2 sq any dir'],
    [ARCHER,'Archer','Move 1; capture 2 (straight)'],
    [PORTAL,'Portal','Move 1; swap friend ≤3'],
  ];
  pieces.forEach(([type, name, desc]) => {
    const div = document.createElement('div');
    div.classList.add('legend-item');
    div.title = desc;
    div.innerHTML = `<span class="legend-glyph">${GLYPHS.w[type]}</span><span class="legend-name">${name}</span>`;
    el.appendChild(div);
  });
}

// ── Move Notation ─────────────────────────────────────────────
function moveNotation(piece, fromR, fromC, toR, toC, special, captured) {
  const file = fileToDisplay;
  const rank = rankToDisplay;
  if (special === 'castleK') return 'O-O';
  if (special === 'castleQ') return 'O-O-O';
  let s = PIECE_LETTERS[piece.type];
  s += file(fromC) + rank(fromR);
  s += captured ? 'x' : '-';
  s += file(toC) + rank(toR);
  if (special === 'promotion') s += '=?';
  if (special === 'ep') s += ' e.p.';
  if (special === 'portal_swap') s = `O${file(fromC)}${rank(fromR)}⇌${file(toC)}${rank(toR)}`;
  if (special === 'archer_ranged') s += '⟶';
  return s;
}

// ── Click Handler ─────────────────────────────────────────────
function onSquareClick(e) {
  if (state.gameOver || state.pendingPromotion) return;
  const sq = e.currentTarget;
  const r = parseInt(sq.dataset.r);
  const c = parseInt(sq.dataset.c);
  const { board, turn, selected, legalMoves } = state;
  const piece = board[r][c];

  if (selected) {
    const move = legalMoves.find(m => m.row===r && m.col===c);
    if (move) {
      executeMove(selected[0], selected[1], r, c, move.special);
      return;
    }
    // Re-select own piece
    if (piece && piece.color === turn) {
      selectPiece(r, c);
      return;
    }
    // Deselect
    state.selected = null;
    state.legalMoves = [];
    renderAll();
    return;
  }

  if (piece && piece.color === turn) {
    selectPiece(r, c);
  }
}

function selectPiece(r, c) {
  state.selected = [r, c];
  state.legalMoves = getLegalMoves(state.board, r, c, state.enPassantTarget);
  renderAll();
}

function executeMove(fromR, fromC, toR, toC, special) {
  const { board } = state;
  const piece = board[fromR][fromC];
  const captured = special === 'ep'
    ? board[toR + (piece.color===WHITE ? 1 : -1)][toC]
    : (special === 'portal_swap' ? null : board[toR][toC]);

  // Log notation
  const notation = moveNotation(piece, fromR, fromC, toR, toC, special, captured);

  // En passant target for next move
  let newEPTarget = null;
  if (special === 'double_push') {
    const epRow = fromR + (piece.color===WHITE ? -1 : 1);
    newEPTarget = [epRow, toC];
  }

  // Apply
  const newBoard = applyMove(board, fromR, fromC, toR, toC, special, state.enPassantTarget);

  // Capture tracking
  if (captured) {
    if (piece.color === WHITE) state.capturedByWhite.push(captured);
    else state.capturedByBlack.push(captured);
  }

  state.board = newBoard;
  state.enPassantTarget = newEPTarget;
  state.lastMove = { fromR, fromC, toR, toC };
  state.selected = null;
  state.legalMoves = [];

  // Check promotion
  const movedPiece = state.board[toR][toC];
  const promoRow = movedPiece?.color === WHITE ? 0 : 9;
  if (movedPiece?.type === PAWN && toR === promoRow && special !== 'portal_swap') {
    state.pendingPromotion = { row: toR, col: toC, color: movedPiece.color, notation };
    renderAll();
    showPromotionModal(movedPiece.color);
    return;
  }

  // Log move
  logMove(notation, piece.color);

  // Switch turn
  switchTurn();
}

function logMove(notation, color) {
  if (color === WHITE) {
    state.moveLog.push({ white: notation, black: '' });
  } else {
    if (state.moveLog.length > 0) {
      state.moveLog[state.moveLog.length - 1].black = notation;
    } else {
      state.moveLog.push({ white: '…', black: notation });
    }
  }
}

function switchTurn() {
  state.turn = state.turn === WHITE ? BLACK : WHITE;
  const enemy = state.turn === WHITE ? BLACK : WHITE;
  state.inCheck = isInCheck(state.board, state.turn, state.enPassantTarget);

  if (!hasAnyLegalMove(state.board, state.turn, state.enPassantTarget)) {
    if (state.inCheck) {
      endGame('checkmate', enemy);
    } else {
      endGame('stalemate', null);
    }
    return;
  }

  renderAll();
}

// ── Promotion Modal ───────────────────────────────────────────
function showPromotionModal(color) {
  const modal = document.getElementById('promotion-modal');
  const choices = document.getElementById('promotion-choices');
  choices.innerHTML = '';
  const options = [QUEEN, WIZARD, DRAGON, CHAMPION, ARCHER];
  options.forEach(type => {
    const btn = document.createElement('button');
    btn.classList.add('promo-btn');
    btn.innerHTML = `<span class="promo-glyph">${GLYPHS[color][type]}</span><span>${PIECE_NAMES[type]}</span>`;
    btn.addEventListener('click', () => {
      const { row, col, notation } = state.pendingPromotion;
      state.board[row][col] = makePiece(type, color);
      state.board[row][col].hasMoved = true;
      const fullNote = notation.replace('=?', `=${PIECE_LETTERS[type]}`);
      logMove(fullNote, color);
      state.pendingPromotion = null;
      modal.classList.add('hidden');
      switchTurn();
    });
    choices.appendChild(btn);
  });
  modal.classList.remove('hidden');
}

// ── Game Over ─────────────────────────────────────────────────
function endGame(reason, winner) {
  state.gameOver = true;
  const modal = document.getElementById('game-over-modal');
  const title = document.getElementById('game-over-title');
  const msg = document.getElementById('game-over-msg');
  if (reason === 'checkmate') {
    title.textContent = 'Checkmate!';
    msg.textContent = `${winner === WHITE ? 'White' : 'Black'} wins!`;
  } else {
    title.textContent = 'Stalemate!';
    msg.textContent = 'The game is a draw.';
  }
  document.getElementById('status-bar').textContent = title.textContent;
  document.getElementById('status-bar').classList.remove('check');
  modal.classList.remove('hidden');
  renderBoard();
}

// ── Buttons ───────────────────────────────────────────────────
document.getElementById('btn-new-game').addEventListener('click', () => {
  document.getElementById('game-over-modal').classList.add('hidden');
  document.getElementById('promotion-modal').classList.add('hidden');
  initState();
  renderAll();
});

document.getElementById('btn-flip').addEventListener('click', () => {
  state.flipped = !state.flipped;
  renderBoard();
});

document.getElementById('btn-rules').addEventListener('click', () => {
  document.getElementById('rules-modal').classList.remove('hidden');
});

document.getElementById('close-rules').addEventListener('click', () => {
  document.getElementById('rules-modal').classList.add('hidden');
});

document.getElementById('btn-play-again').addEventListener('click', () => {
  document.getElementById('game-over-modal').classList.add('hidden');
  initState();
  renderAll();
});

// Close rules by clicking backdrop
document.getElementById('rules-modal').addEventListener('click', (e) => {
  if (e.target === document.getElementById('rules-modal'))
    document.getElementById('rules-modal').classList.add('hidden');
});

// ── Init ──────────────────────────────────────────────────────
buildLegend();
initState();
renderAll();
