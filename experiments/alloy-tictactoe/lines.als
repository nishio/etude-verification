-- 時間の無い、Alloy らしい使い方: 盤 1 枚の構造として、モデルの勝ち筋と座標から作った勝ち筋を突き合わせる。
-- tictactoe.als の時相の fact を持ち込まない（持ち込むと、短い steps では実行が 1 本も無く、何でも「反例なし」になる）。
module lines
open board

sig Board { m: Cell -> lone Player }

assert linesAgree { all b: Board, p: Player | wins[b.m, p] iff specWin[b.m, p] }
check linesAgree for 1 Board, 5 Int

-- 前提が空でないことの確かめ（盤が 1 枚作れる）
run someBoard { some b: Board | wins[b.m, X] } for 1 Board, 5 Int
