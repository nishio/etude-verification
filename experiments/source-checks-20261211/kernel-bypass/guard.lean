-- #guard は信頼しない評価器で動く。implemented_by で実行時だけ true にした flag で食い違いを見せる
def flagImpl : Bool := true
@[implemented_by flagImpl] def flag : Bool := false
#guard flag                                    -- 通る（実行するコード flagImpl を見る）
example : flag = true := by decide             -- 落ちる（カーネルは論理の中の定義 false を見る）
