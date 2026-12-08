def zeroAdd : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (zeroAdd k)

set_option pp.proofs true in
#reduce (proofs := true) zeroAdd 3
