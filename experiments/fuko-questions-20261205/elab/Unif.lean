-- 高階の単一化: ?f 3 =?= 3 + 3 を満たす ?f は 1 つに決まらない（fun x => x + x、fun x => 3 + x、fun _ => 6 …）
-- Lean の elaborator はどれか 1 つを発見的に選ぶ
def w : { f : Nat → Nat // f 3 = 3 + 3 } := ⟨_, rfl⟩
set_option pp.funBinderTypes true in
#print w
#eval (w.val 10)
