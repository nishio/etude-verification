// 性質（../quint-tictactoe/tictactoe.qnt と同じ 6 つ）を、eState を見張る監視役（spec）として書いたもの。

fun Count(b: seq[tCell], c: tCell): int {
  var k: int;
  var n: int;
  while (k < sizeof(b)) {
    if (b[k] == c) { n = n + 1; }
    k = k + 1;
  }
  return n;
}

fun CountsOkF(s: tState): bool {
  var d: int;
  d = Count(s.board, CX) - Count(s.board, CO);
  return d == 0 || d == 1;
}

fun WonImpliesWinsF(s: tState): bool {
  if (s.status == WonX) { return Wins(s.board, PX); }
  if (s.status == WonO) { return Wins(s.board, PO); }
  return true;
}

fun PlayingImpliesNoWinF(s: tState): bool {
  return s.status != Playing || !(Wins(s.board, PX) || Wins(s.board, PO));
}

fun DrawImpliesFullF(s: tState): bool {
  return s.status != Draw || (Full(s.board) && !(Wins(s.board, PX) || Wins(s.board, PO)));
}

fun FullImpliesOverF(s: tState): bool {
  return !Full(s.board) || s.status != Playing;
}

// Lines を使わず、行・列・斜めを式で作った勝ち筋
fun SpecWins(b: seq[tCell], c: tCell): bool {
  var r: int;
  while (r < 3) {
    if (FullOf(b, (3 * r, 3 * r + 1, 3 * r + 2), c)) { return true; }
    if (FullOf(b, (r, r + 3, r + 6), c)) { return true; }
    r = r + 1;
  }
  return FullOf(b, (0, 4, 8), c) || FullOf(b, (2, 4, 6), c);
}

fun NoMissedWinF(s: tState): bool {
  return s.status != Playing || !(SpecWins(s.board, CX) || SpecWins(s.board, CO));
}

spec CountsOk observes eState {
  start state S { on eState do (s: tState) { assert CountsOkF(s), "countsOk"; } }
}
spec WonImpliesWins observes eState {
  start state S { on eState do (s: tState) { assert WonImpliesWinsF(s), "wonImpliesWins"; } }
}
spec PlayingImpliesNoWin observes eState {
  start state S { on eState do (s: tState) { assert PlayingImpliesNoWinF(s), "playingImpliesNoWin"; } }
}
spec DrawImpliesFull observes eState {
  start state S { on eState do (s: tState) { assert DrawImpliesFullF(s), "drawImpliesFull"; } }
}
spec FullImpliesOver observes eState {
  start state S { on eState do (s: tState) { assert FullImpliesOverF(s), "fullImpliesOver"; } }
}
spec NoMissedWin observes eState {
  start state S { on eState do (s: tState) { assert NoMissedWinF(s), "noMissedWin"; } }
}
