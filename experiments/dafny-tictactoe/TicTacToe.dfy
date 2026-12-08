// 三目並べを手番の交代の状態機械として書き、6 つの性質を帰納法で証明する（Dafny 4.11.0）。
// ../quint-tictactoe/tictactoe.qnt と同じモデル・同じ性質。Quint は着ける状態を全部たどるが、
// ここでは「初期状態で成り立つ」と「成り立つ状態から 1 手打っても成り立つ」を補題にして、手数を区切らずに示す。
// 終わった後の足踏み（Quint の finished）は状態を変えないので、補題は要らない。
// run.py はモデルの勝ち筋 LINES を 1 本ずつ消すなどの変異を入れ、どの補題が通らなくなるかを見る。

datatype Player = X | O
datatype Cell = Empty | Mark(p: Player)
datatype Status = Playing | Won(w: Player) | Draw
datatype State = State(board: seq<Cell>, turn: Player, status: Status)

// モデルが勝ちの判定に使う勝ち筋
const LINES: seq<(int, int, int)> := [
  (0, 1, 2), (3, 4, 5), (6, 7, 8),
  (0, 3, 6), (1, 4, 7), (2, 5, 8),
  (0, 4, 8), (2, 4, 6)
]

function Other(p: Player): Player { if p == X then O else X }

predicate WF(s: State) { |s.board| == 9 }

predicate FullOf(b: seq<Cell>, l: (int, int, int), p: Player) {
  0 <= l.0 < |b| && 0 <= l.1 < |b| && 0 <= l.2 < |b| &&
  b[l.0] == Mark(p) && b[l.1] == Mark(p) && b[l.2] == Mark(p)
}

predicate Wins(b: seq<Cell>, p: Player) {
  exists k :: 0 <= k < |LINES| && FullOf(b, LINES[k], p)
}

predicate Full(b: seq<Cell>) { forall k :: 0 <= k < |b| ==> b[k] != Empty }

function Count(b: seq<Cell>, c: Cell): nat {
  if |b| == 0 then 0 else (if b[0] == c then 1 else 0) + Count(b[1..], c)
}

function Init(): State { State(seq(9, _ => Empty), X, Playing) }

predicate CanPlay(s: State, i: int)
  requires WF(s)
{
  0 <= i < 9 && s.status == Playing && s.board[i] == Empty
}

function Play(s: State, i: int): State
  requires WF(s) && CanPlay(s, i)
{
  var b2 := s.board[i := Mark(s.turn)];
  State(b2, Other(s.turn),
    if Wins(b2, s.turn) then Won(s.turn)
    else if Full(b2) then Draw
    else Playing)
}

// ---- 性質（tictactoe.qnt と同じ 6 つ） ----

predicate CountsOk(s: State) {
  var d := Count(s.board, Mark(X)) - Count(s.board, Mark(O));
  d == 0 || d == 1
}

predicate WonImpliesWins(s: State) { s.status.Won? ==> Wins(s.board, s.status.w) }

predicate PlayingImpliesNoWin(s: State) { s.status == Playing ==> !(Wins(s.board, X) || Wins(s.board, O)) }

predicate DrawImpliesFull(s: State) {
  s.status == Draw ==> (Full(s.board) && !(Wins(s.board, X) || Wins(s.board, O)))
}

predicate FullImpliesOver(s: State) { Full(s.board) ==> s.status != Playing }

// LINES を使わず、行・列・斜めを式で作った勝ち筋
predicate SpecWins(b: seq<Cell>, p: Player) {
  (exists r :: 0 <= r < 3 && FullOf(b, (3 * r, 3 * r + 1, 3 * r + 2), p)) ||
  (exists c :: 0 <= c < 3 && FullOf(b, (c, c + 3, c + 6), p)) ||
  FullOf(b, (0, 4, 8), p) || FullOf(b, (2, 4, 6), p)
}

predicate NoMissedWin(s: State) { s.status == Playing ==> !(SpecWins(s.board, X) || SpecWins(s.board, O)) }

// ---- 帰納法で回すための強め（性質だけでは 1 手で外に出るもの） ----

// 手数の性質を、手番と数の関係まで強めたもの。
// 初めは「対局中なら」に限って書き、「終わった後も打てる」の変異で、着ける状態では破れない手数の補題が
// 通らなくなった（終局後の状態について手番と数の関係を何も言っていなかったので、1 手で外に出られた）。いつでもに強めて直した
predicate CountsRel(s: State) {
  var nx := Count(s.board, Mark(X));
  var no := Count(s.board, Mark(O));
  (s.turn == X ==> nx == no) && (s.turn == O ==> nx == no + 1)
}

// 盤の 1 マスを書き換えたときの数の変わり方（SMT は帰納法をしないので、人が補題を書く）
lemma CountUpdate(b: seq<Cell>, i: int, v: Cell, c: Cell)
  requires 0 <= i < |b|
  ensures Count(b[i := v], c) == Count(b, c) - (if b[i] == c then 1 else 0) + (if v == c then 1 else 0)
{
  if i == 0 {
    assert b[i := v][1..] == b[1..];
  } else {
    assert b[i := v][1..] == b[1..][i - 1 := v];
    CountUpdate(b[1..], i - 1, v, c);
  }
}

lemma CountAllEmpty(b: seq<Cell>, c: Cell)
  requires c != Empty && forall k :: 0 <= k < |b| ==> b[k] == Empty
  ensures Count(b, c) == 0
{
  if |b| > 0 { CountAllEmpty(b[1..], c); }
}

// 相手の印を足しても、自分の勝ち筋は増えない
lemma OtherMarkKeepsNoWin(b: seq<Cell>, i: int, p: Player)
  requires 0 <= i < |b| && !Wins(b, Other(p))
  ensures !Wins(b[i := Mark(p)], Other(p))
{
  if Wins(b[i := Mark(p)], Other(p)) {
    var k :| 0 <= k < |LINES| && FullOf(b[i := Mark(p)], LINES[k], Other(p));
    assert FullOf(b, LINES[k], Other(p));
  }
}

lemma OtherMarkKeepsNoSpecWin(b: seq<Cell>, i: int, p: Player)
  requires 0 <= i < |b| && !SpecWins(b, Other(p))
  ensures !SpecWins(b[i := Mark(p)], Other(p))
{
  var b2 := b[i := Mark(p)];
  forall l: (int, int, int) | FullOf(b2, l, Other(p)) ensures FullOf(b, l, Other(p)) {}
}

// 別に書いた勝ち筋で勝っていれば、モデルの勝ち筋でも勝っている（変異で LINES を消すと通らなくなるはずの所）
lemma SpecWinsImpliesWins(b: seq<Cell>, p: Player)
  requires SpecWins(b, p)
  ensures Wins(b, p)
{
  if exists r :: 0 <= r < 3 && FullOf(b, (3 * r, 3 * r + 1, 3 * r + 2), p) {
    var r :| 0 <= r < 3 && FullOf(b, (3 * r, 3 * r + 1, 3 * r + 2), p);
    if r == 0 { assert FullOf(b, LINES[0], p); }
    else if r == 1 { assert FullOf(b, LINES[1], p); }
    else { assert FullOf(b, LINES[2], p); }
  } else if exists c :: 0 <= c < 3 && FullOf(b, (c, c + 3, c + 6), p) {
    var c :| 0 <= c < 3 && FullOf(b, (c, c + 3, c + 6), p);
    if c == 0 { assert FullOf(b, LINES[3], p); }
    else if c == 1 { assert FullOf(b, LINES[4], p); }
    else { assert FullOf(b, LINES[5], p); }
  } else if FullOf(b, (0, 4, 8), p) {
    assert FullOf(b, LINES[6], p);
  } else {
    assert FullOf(b, LINES[7], p);
  }
}

// ---- 各性質について、初期状態と 1 手 ----

lemma CountsOk_Init() ensures CountsRel(Init()) && CountsOk(Init()) {
  CountAllEmpty(Init().board, Mark(X)); CountAllEmpty(Init().board, Mark(O));
}
lemma CountsOk_Step(s: State, i: int)
  requires WF(s) && CountsRel(s) && CanPlay(s, i)
  ensures CountsRel(Play(s, i)) && CountsOk(Play(s, i))
{
  CountUpdate(s.board, i, Mark(s.turn), Mark(X));
  CountUpdate(s.board, i, Mark(s.turn), Mark(O));
}

lemma WonImpliesWins_Init() ensures WonImpliesWins(Init()) {}
lemma WonImpliesWins_Step(s: State, i: int)
  requires WF(s) && WonImpliesWins(s) && CanPlay(s, i)
  ensures WonImpliesWins(Play(s, i))
{}

lemma PlayingImpliesNoWin_Init() ensures PlayingImpliesNoWin(Init()) {}
lemma PlayingImpliesNoWin_Step(s: State, i: int)
  requires WF(s) && PlayingImpliesNoWin(s) && CanPlay(s, i)
  ensures PlayingImpliesNoWin(Play(s, i))
{
  if s.status == Playing { OtherMarkKeepsNoWin(s.board, i, s.turn); }
}

// 引き分けの性質は、対局中の性質も一緒に持たないと 1 手で外に出る
lemma DrawImpliesFull_Init() ensures DrawImpliesFull(Init()) && PlayingImpliesNoWin(Init()) {}
lemma DrawImpliesFull_Step(s: State, i: int)
  requires WF(s) && DrawImpliesFull(s) && PlayingImpliesNoWin(s) && CanPlay(s, i)
  ensures DrawImpliesFull(Play(s, i)) && PlayingImpliesNoWin(Play(s, i))
{
  if s.status == Playing { OtherMarkKeepsNoWin(s.board, i, s.turn); }
}

lemma FullImpliesOver_Init() ensures FullImpliesOver(Init()) {
  assert Init().board[0] == Empty;
}
lemma FullImpliesOver_Step(s: State, i: int)
  requires WF(s) && FullImpliesOver(s) && CanPlay(s, i)
  ensures FullImpliesOver(Play(s, i))
{}

lemma NoMissedWin_Init() ensures NoMissedWin(Init()) {}
lemma NoMissedWin_Step(s: State, i: int)
  requires WF(s) && NoMissedWin(s) && CanPlay(s, i)
  ensures NoMissedWin(Play(s, i))
{
  var b2 := s.board[i := Mark(s.turn)];
  if Play(s, i).status == Playing {
    if SpecWins(b2, s.turn) { SpecWinsImpliesWins(b2, s.turn); }
    OtherMarkKeepsNoSpecWin(s.board, i, s.turn);
  }
}
