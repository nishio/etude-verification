import Lean
open Lean Elab Command

/-- 項の中の、形の違う部分項の数（同じ形の部分項は 1 回と数える）。 -/
partial def uniq (e : Expr) : StateM (Std.HashSet Expr) Unit := do
  if (← get).contains e then return
  modify (·.insert e)
  match e with
  | .app f a => uniq f; uniq a
  | .lam _ t b _ | .forallE _ t b _ => uniq t; uniq b
  | .letE _ t v b _ => uniq t; uniq v; uniq b
  | .mdata _ b | .proj _ _ b => uniq b
  | _ => pure ()

/-- 定理 n の証明の項と、証明の中で作られた補助の定理（名前が n. で始まるもの）の大きさを出す。 -/
elab "#size " id:ident : command => do
  let env ← getEnv
  let n := id.getId
  let mut todo := [n]
  let mut seen : NameSet := {}
  let mut s : Std.HashSet Expr := {}
  let mut aux : Nat := 0
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    let some v := ci.value? (allowOpaque := true) | continue
    if c != n then aux := aux + 1
    s := ((uniq v).run s).2
    for d in v.getUsedConstants do
      if n.isPrefixOf d && d != n then todo := d :: todo
  logInfo m!"SIZE {n} nodes={toString s.size} aux={toString aux}"

def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

theorem len_append__grind : ∀ (l m : List Nat), (l ++ m).length = l.length + m.length :=
  by
  intros
  grind

#size len_append__grind
