# Dafny 4.11.0（Z3 4.12.2）での変異の結果（run.py の出力）

| 変異 | CountsOk | WonImpliesWins | PlayingImpliesNoWin | DrawImpliesFull | FullImpliesOver | NoMissedWin | Dafny の要約 |
|---|---|---|---|---|---|---|---|
| 変異なし | 通る | 通る | 通る | 通る | 通る | 通る | finished with 35 verified, 0 error |
| 勝ち筋 (0, 1, 2) を消す | 通る | 通る | 通る | 通る | 通る | 通らない（SpecWinsImpliesWins） | finished with 34 verified, 5 error |
| 勝ち筋 (3, 4, 5) を消す | 通る | 通る | 通る | 通る | 通る | 通らない（SpecWinsImpliesWins） | finished with 34 verified, 5 error |
| 勝ち筋 (6, 7, 8) を消す | 通る | 通る | 通る | 通る | 通る | 通らない（SpecWinsImpliesWins） | finished with 34 verified, 5 error |
| 勝ち筋 (0, 3, 6) を消す | 通る | 通る | 通る | 通る | 通る | 通らない（SpecWinsImpliesWins） | finished with 34 verified, 5 error |
| 勝ち筋 (1, 4, 7) を消す | 通る | 通る | 通る | 通る | 通る | 通らない（SpecWinsImpliesWins） | finished with 34 verified, 5 error |
| 勝ち筋 (2, 5, 8) を消す | 通る | 通る | 通る | 通る | 通る | 通らない（SpecWinsImpliesWins） | finished with 34 verified, 5 error |
| 勝ち筋 (0, 4, 8) を消す | 通る | 通る | 通る | 通る | 通る | 通らない（SpecWinsImpliesWins） | finished with 34 verified, 5 error |
| 勝ち筋 (2, 4, 6) を消す | 通る | 通る | 通る | 通る | 通る | 通らない（SpecWinsImpliesWins） | finished with 34 verified, 5 error |
| 引き分けにしない | 通る | 通る | 通る | 通る | 通らない（Step） | 通る | finished with 34 verified, 1 error |
| 手番を交代しない | 通らない（Step） | 通る | 通る | 通る | 通る | 通る | finished with 34 verified, 2 error |
| 埋まったマスにも打てる | 通らない（Step） | 通る | 通る | 通る | 通る | 通る | finished with 33 verified, 2 error |
| 終わった後も打てる | 通る | 通る | 通らない（Step） | 通らない（Step） | 通る | 通らない（Step） | finished with 32 verified, 7 error |
| 勝者を逆に記録する | 通る | 通らない（Step） | 通る | 通る | 通る | 通る | finished with 34 verified, 1 error |
| 勝ちを判定しない | 通る | 通る | 通らない（Step） | 通らない（Step） | 通る | 通らない（Step） | finished with 32 verified, 8 error |
| 範囲外のマス 9 にも打てる | 通らない（Step） | 定義のエラー | 通らない（Step） | 通らない（Step） | 定義のエラー | 通らない（Step） | finished with 29 verified, 6 error |
| （強めを外す）手数を手番との関係まで強めない | 通らない（Step） | 通る | 通る | 通る | 通る | 通る | finished with 34 verified, 1 error |
| （強めを外す）引き分けの性質に対局中の性質を添えない | 通る | 通る | 通る | 通らない（Step） | 通る | 通る | finished with 34 verified, 1 error |

「通らない（Step）」は「成り立つ状態から 1 手打っても成り立つ」の補題が通らないこと。帰納法の 1 手が通らないのは、着ける状態で本当に破れるとは限らない（性質が弱いだけのこともある）
変異なしの所要: 4.6 秒（.NET の起動を含む）。全体: 18 通り、4 並列で 23 秒

定義のエラーの中身:
- 範囲外のマス 9 にも打てる: CanPlay で「index out of range」
- 範囲外のマス 9 にも打てる: Play で「index out of range」
