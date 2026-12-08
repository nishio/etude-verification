// 三目並べを手番の交代の状態機械として書いたもの。
// kazunori279/lean4-tictactoe-test の Spec.lean と同じ題材で、問いの違いを比べるために書いた。
// 盤のマスは 0..8（左上から行ごと）。
module tictactoe {
  type Player = X | O
  type Cell = Empty | Mark(Player)
  type Status = Playing | Won(Player) | Draw

  // モデルが勝ちの判定に使う勝ち筋。run.py はここを 1 本ずつ消して変異させる。
  pure val LINES: Set[(int, int, int)] = Set(
    (0, 1, 2), (3, 4, 5), (6, 7, 8),
    (0, 3, 6), (1, 4, 7), (2, 5, 8),
    (0, 4, 8), (2, 4, 6)
  )

  pure val CELLS: Set[int] = 0.to(8)

  pure def other(p: Player): Player = match p { | X => O | O => X }

  pure def fullOf(b: int -> Cell, l: (int, int, int), p: Player): bool =
    b.get(l._1) == Mark(p) and b.get(l._2) == Mark(p) and b.get(l._3) == Mark(p)

  pure def wins(b: int -> Cell, p: Player): bool = LINES.exists(l => fullOf(b, l, p))

  pure def countOf(b: int -> Cell, c: Cell): int = CELLS.filter(i => b.get(i) == c).size()

  var board: int -> Cell
  var turn: Player
  var status: Status

  action init = all {
    board' = CELLS.mapBy(_ => Empty),
    turn' = X,
    status' = Playing,
  }

  action play(i: int): bool = {
    val b2 = board.set(i, Mark(turn))
    all {
      status == Playing,
      board.get(i) == Empty,
      board' = b2,
      turn' = other(turn),
      status' =
        if (wins(b2, turn)) Won(turn)
        else if (CELLS.forall(k => b2.get(k) != Empty)) Draw
        else Playing,
    }
  }

  // 終わった後は何も変わらない（デッドロックにしないため）。
  action finished = all {
    status != Playing,
    board' = board,
    turn' = turn,
    status' = status,
  }

  action step = any {
    nondet i = CELLS.oneOf()
    play(i),
    finished,
  }

  // ---- 不変条件 ----

  // 手数: X の数 - O の数 は 0 か 1
  val countsOk = {
    val d = countOf(board, Mark(X)) - countOf(board, Mark(O))
    d == 0 or d == 1
  }

  // 勝者として記録された側は、モデルの勝ち筋のどれかを埋めている
  val wonImpliesWins = match status {
    | Won(p) => wins(board, p)
    | _ => true
  }

  // 対局中なら、モデルの勝ち筋で埋まったものは無い（モデルと同じ LINES を使う）
  val playingImpliesNoWin = status == Playing implies not(wins(board, X) or wins(board, O))

  // 引き分けなら盤は埋まっていて、どちらも勝っていない（モデルと同じ LINES を使う）
  val drawImpliesFull = status == Draw implies
    (CELLS.forall(k => board.get(k) != Empty) and not(wins(board, X) or wins(board, O)))

  // モデルの LINES を使わず、行・列・斜めを別の書き方で作った勝ち筋
  pure val SPEC_LINES: Set[(int, int, int)] =
    0.to(2).map(r => (3 * r, 3 * r + 1, 3 * r + 2))
      .union(0.to(2).map(c => (c, c + 3, c + 6)))
      .union(Set((0, 4, 8), (2, 4, 6)))

  // 対局中なら、別に書いた勝ち筋で埋まったものも無い
  val noMissedWin = status == Playing implies
    not(SPEC_LINES.exists(l => fullOf(board, l, X) or fullOf(board, l, O)))

  // 盤が埋まったら対局は終わっている（Quint の TLC backend はデッドロックを検査しないので、これを書かないと
  // 「埋まっても Playing のまま止まる」は見つからない）
  val fullImpliesOver = CELLS.forall(k => board.get(k) != Empty) implies status != Playing

  // モデルと同じ定義だけで書いた不変条件の束
  val sameDefs = countsOk and wonImpliesWins and playingImpliesNoWin and drawImpliesFull
}
