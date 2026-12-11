/-
ゼロ知識の回路の小さな例: circomlib の IsZero。

    template IsZero() {
        signal input in;
        signal output out;
        signal inv;
        inv <-- in!=0 ? 1/in : 0;   // 証明する人が勝手に選ぶ値（制約ではない）
        out <== -in*inv +1;          // 制約 1
        in*out === 0;                // 制約 2
    }

検証する人が見るのは制約だけ。`<--` で入れた inv は、悪意のある証明者が好きに選べる。
健全性（soundness）: 制約を満たす値の組なら、どれも out = (in == 0 ? 1 : 0)。
本物の回路は 254 ビットの素数の体の上。ここでは小さな素数 17 の上で全部を数え上げる。
-/

abbrev F := Fin 17

def spec (x : F) : F := if x = 0 then 1 else 0

def constraints (x inv out : F) : Prop := out = 1 - x * inv ∧ x * out = 0
instance (x inv out : F) : Decidable (constraints x inv out) := by unfold constraints; infer_instance

/-! ## 1. 健全: どんな inv を選んでも、制約を通るなら out は仕様どおり -/
theorem sound : ∀ x inv out : F, constraints x inv out → out = spec x := by decide

/-! ## 2. 完全: 正直な証明者は、どの入力でも制約を通る inv を見つけられる -/
theorem complete : ∀ x : F, ∃ inv : F, constraints x inv (spec x) := by decide

/-! ## 3. 制約 2 を書き忘れた回路（制約の不足、underconstrained）
「out <== -in*inv + 1」だけだと、in ≠ 0 なのに out = 1 と言い張れる。 -/
def buggy (x inv out : F) : Prop := out = 1 - x * inv
instance (x inv out : F) : Decidable (buggy x inv out) := by unfold buggy; infer_instance

theorem buggy_not_sound : ¬ ∀ x inv out : F, buggy x inv out → out = spec x := by decide
-- 偽の証人を名指しする: in = 3 なのに、inv = 0 を選べば out = 1 が通る
example : buggy 3 0 1 ∧ spec 3 = 0 := by decide

/-! ## 4. 法が素数でないと、正しい回路でも健全でなくなるか（Fin 15） -/
def constraints15 (x inv out : Fin 15) : Prop := out = 1 - x * inv ∧ x * out = 0
instance (x inv out : Fin 15) : Decidable (constraints15 x inv out) := by
  unfold constraints15; infer_instance
def spec15 (x : Fin 15) : Fin 15 := if x = 0 then 1 else 0
theorem composite_not_sound :
    ¬ ∀ x inv out : Fin 15, constraints15 x inv out → out = spec15 x := by decide
-- 反例: in = 3, inv = 2 なら out = 1 - 6 = 10、そして 3 * 10 = 30 ≡ 0（mod 15）。
-- 素数の体なら「x * out = 0 なら x = 0 か out = 0」が言えるが、15 = 3 × 5 では言えない
example : constraints15 3 2 10 ∧ spec15 3 = 0 := by decide

/-! ## 5. 空虚に真な定理（SP1 の SLTI の定理で起きた形）
仮定を別の命令から写し間違えると、仮定どうしが矛盾し、何でも「証明」できる。
ここでは、制約を書き忘れた buggy な回路についてさえ、健全性が「証明」できてしまう。 -/
inductive Op | slti | sltiu deriving DecidableEq

theorem vacuous (op : Op) (h₁ : op = .slti) (h₂ : op = .sltiu)
    (x inv out : F) (_ : buggy x inv out) : out = spec x := by
  subst h₁; cases h₂

-- 防ぎ方: 仮定がそろって成り立つ例があることも示す（LNSym の preS_satisfiable と同じ考え）
-- 次は通らない（仮定を満たす op は無い）:
-- example : ∃ op : Op, op = .slti ∧ op = .sltiu := by decide
