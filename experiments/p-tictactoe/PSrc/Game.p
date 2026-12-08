// 三目並べを P の状態機械として書いたもの（P 3.1.0）。
// ../hypothesis-tictactoe/tictactoe.py と同じ振る舞い・同じ書き方（状態は変わるときだけ書き換える）。
// 盤のマスは 0..8。打てない手（終局後、範囲外、埋まったマス）は拒む。手が通るたびに eState で状態を知らせ、
// PSpec/ の監視役（spec）が性質を確かめる。run.py はモデルの勝ち筋 Lines を 1 本ずつ消すなどの変異を入れる。

enum tPlayer { PX, PO }
enum tCell { Empty, CX, CO }
enum tStatus { Playing, WonX, WonO, Draw }
type tState = (board: seq[tCell], turn: tPlayer, status: tStatus);

event ePlay: int;
event eState: tState;

fun Other(p: tPlayer): tPlayer { if (p == PX) { return PO; } return PX; }
fun MarkOf(p: tPlayer): tCell { if (p == PX) { return CX; } return CO; }
fun WonOf(p: tPlayer): tStatus { if (p == PX) { return WonX; } return WonO; }

// モデルが勝ちの判定に使う勝ち筋
fun Lines(): seq[(int, int, int)] {
  var ls: seq[(int, int, int)];
  ls += (sizeof(ls), (0, 1, 2));
  ls += (sizeof(ls), (3, 4, 5));
  ls += (sizeof(ls), (6, 7, 8));
  ls += (sizeof(ls), (0, 3, 6));
  ls += (sizeof(ls), (1, 4, 7));
  ls += (sizeof(ls), (2, 5, 8));
  ls += (sizeof(ls), (0, 4, 8));
  ls += (sizeof(ls), (2, 4, 6));
  return ls;
}

fun FullOf(b: seq[tCell], l: (int, int, int), c: tCell): bool {
  return b[l.0] == c && b[l.1] == c && b[l.2] == c;
}

fun Wins(b: seq[tCell], p: tPlayer): bool {
  var ls: seq[(int, int, int)];
  var k: int;
  ls = Lines();
  while (k < sizeof(ls)) {
    if (FullOf(b, ls[k], MarkOf(p))) { return true; }
    k = k + 1;
  }
  return false;
}

fun Full(b: seq[tCell]): bool {
  var k: int;
  while (k < sizeof(b)) {
    if (b[k] == Empty) { return false; }
    k = k + 1;
  }
  return true;
}

machine Game {
  var board: seq[tCell];
  var turn: tPlayer;
  var status: tStatus;

  start state Init {
    entry {
      var k: int;
      while (k < 9) { board += (k, Empty); k = k + 1; }
      turn = PX;
      status = Playing;
      announce eState, (board = board, turn = turn, status = status);
      goto Running;
    }
  }

  state Running {
    on ePlay do (i: int) {
      if (status != Playing) { return; }
      if (i < 0 || i >= 9) { return; }
      if (board[i] != Empty) { return; }
      board[i] = MarkOf(turn);
      if (Wins(board, turn)) {
        status = WonOf(turn);
      } else if (Full(board)) {
        status = Draw;
      }
      turn = Other(turn);
      announce eState, (board = board, turn = turn, status = status);
    }
  }
}
