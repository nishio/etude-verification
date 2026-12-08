-- 三目並べを手番の交代の状態機械として書いたもの（Alloy 6 の時相の書き方）。
-- ../quint-tictactoe/tictactoe.qnt と同じモデル・同じ不変条件を Alloy に写した。
-- 盤と勝ち筋の定義は board.als。
module tictactoe
open board

one sig G {
  var board: Cell -> lone Player,
  var turn: one Player,
  var status: one Status,
  var winner: lone Player
}

pred init {
  no G.board
  G.turn = X
  G.status = Playing
  no G.winner
}

pred play[i: Cell] {
  G.status = Playing
  no i.(G.board)
  let b2 = G.board ++ i -> G.turn {
    G.board' = b2
    G.turn' = G.turn.other
    wins[b2, G.turn] implies (G.status' = Won and G.winner' = G.turn)
    else (full[b2] implies (G.status' = Draw and no G.winner')
          else (G.status' = Playing and no G.winner'))
  }
}

-- 終わった後は何も変わらない（Alloy の実行は無限の列なので、終わった状態で足踏みさせる）
pred finished {
  G.status != Playing
  G.board' = G.board
  G.turn' = G.turn
  G.status' = G.status
  G.winner' = G.winner
}

fact traces { init and always ((some i: Cell | play[i]) or finished) }

-- ---- 不変条件（tictactoe.qnt と同じ 6 つ） ----

assert countsOk { always (let d = minus[#(G.board.X), #(G.board.O)] | d = 0 or d = 1) }
assert wonImpliesWins { always (G.status = Won implies wins[G.board, G.winner]) }
assert playingImpliesNoWin { always (G.status = Playing implies not (wins[G.board, X] or wins[G.board, O])) }
assert drawImpliesFull { always (G.status = Draw implies (full[G.board] and not (wins[G.board, X] or wins[G.board, O]))) }
assert fullImpliesOver { always (full[G.board] implies G.status != Playing) }
assert noMissedWin { always (G.status = Playing implies not (specWin[G.board, X] or specWin[G.board, O])) }

-- 9 手で必ず終わるので、10 状態までの列で全部の対局を覆う
check countsOk for 5 Int, 10 steps
check wonImpliesWins for 5 Int, 10 steps
check playingImpliesNoWin for 5 Int, 10 steps
check drawImpliesFull for 5 Int, 10 steps
check fullImpliesOver for 5 Int, 10 steps
check noMissedWin for 5 Int, 10 steps

-- そもそも終局まで行く列があるか（事実が強すぎて実行が 1 本も無い、を防ぐ確かめ）
run someDraw { eventually G.status = Draw } for 5 Int, 10 steps
run someWin { eventually G.status = Won } for 5 Int, 10 steps
