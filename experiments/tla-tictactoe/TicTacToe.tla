---------------------------- MODULE TicTacToe ----------------------------
(* 三目並べを手番の交代の状態機械として書いたもの（TLA+ を手で書いた。PlusCal は使っていない）。
   ../quint-tictactoe/tictactoe.qnt と ../alloy-tictactoe/ と同じモデル・同じ不変条件。
   盤のマスは 0..8（左上から行ごと）。run.py はモデルの勝ち筋 LINES を 1 本ずつ消して変異させる。 *)
EXTENDS Integers, FiniteSets

VARIABLES board, turn, status, winner
vars == <<board, turn, status, winner>>

Cells == 0..8

\* モデルが勝ちの判定に使う勝ち筋
LINES == { <<0, 1, 2>>, <<3, 4, 5>>, <<6, 7, 8>>,
           <<0, 3, 6>>, <<1, 4, 7>>, <<2, 5, 8>>,
           <<0, 4, 8>>, <<2, 4, 6>> }

Other(p) == IF p = "X" THEN "O" ELSE "X"

FullOf(b, l, p) == b[l[1]] = p /\ b[l[2]] = p /\ b[l[3]] = p

Wins(b, p) == \E l \in LINES : FullOf(b, l, p)

CountOf(b, c) == Cardinality({i \in Cells : b[i] = c})

Full(b) == \A k \in Cells : b[k] # "E"

Init == /\ board = [i \in Cells |-> "E"]
        /\ turn = "X"
        /\ status = "Playing"
        /\ winner = "None"

Play(i) ==
  LET b2 == [board EXCEPT ![i] = turn] IN
  /\ status = "Playing"
  /\ board[i] = "E"
  /\ board' = b2
  /\ turn' = Other(turn)
  /\ IF Wins(b2, turn) THEN status' = "Won" /\ winner' = turn
     ELSE IF Full(b2) THEN status' = "Draw" /\ winner' = "None"
     ELSE status' = "Playing" /\ winner' = "None"

\* 終わった後は何も変わらない（Quint の finished と同じ。デッドロックにしないため）
Finished == status # "Playing" /\ UNCHANGED vars

Next == (\E i \in Cells : Play(i)) \/ Finished

Spec == Init /\ [][Next]_vars

\* ---- 不変条件（tictactoe.qnt と同じ 6 つ） ----

CountsOk == LET d == CountOf(board, "X") - CountOf(board, "O") IN d = 0 \/ d = 1

WonImpliesWins == status = "Won" => Wins(board, winner)

PlayingImpliesNoWin == status = "Playing" => ~(Wins(board, "X") \/ Wins(board, "O"))

DrawImpliesFull == status = "Draw" => (Full(board) /\ ~(Wins(board, "X") \/ Wins(board, "O")))

FullImpliesOver == Full(board) => status # "Playing"

\* LINES を使わず、行・列・斜めを式で作った勝ち筋
SPEC_LINES == {<<3 * r, 3 * r + 1, 3 * r + 2>> : r \in 0..2}
              \cup {<<c, c + 3, c + 6>> : c \in 0..2}
              \cup {<<0, 4, 8>>, <<2, 4, 6>>}

NoMissedWin == status = "Playing" =>
  ~(\E l \in SPEC_LINES : FullOf(board, l, "X") \/ FullOf(board, l, "O"))
=============================================================================
