| 主張 | `rfl` | `decide` | `simp` | `omega` | `grind` | `exact?` |
|---|---|---|---|---|---|---|
| s | × | × | × | × | ○ | ○ |
| mp | × | × | × | × | ○ | ○ |
| add_zero | ○ | × | ○ | ○ | ○ | ○ |
| zero_add | × | × | ○ | ○ | ○ | ○ |
| one_add_one | ○ | ○ | ○ | ○ | ○ | ○ |
| add_comm | × | × | × | ○ | ○ | ○ |
| add_assoc | × | × | × | ○ | ○ | ○ |
| mul_add | × | × | × | × | ○ | ○ |
| le_lt | × | × | × | ○ | ○ | ○ |
| rev_rev | × | × | ○ | × | ○ | ○ |
| len_append | × | × | ○ | × | ○ | ○ |
| sum_formula | × | × | × | × | × | × |

どれか 1 語で閉じた主張: 11 / 12

exact? の提案:
- s: `[apply] (expose_names; exact (h h_2 ∘ h_1) h_2)`
- mp: `[apply] (expose_names; exact (h_1 ∘ fun a => h) A)`
- add_zero: `[apply] exact Nat.add_eq_left.mpr rfl`
- zero_add: `[apply] (expose_names; exact Nat.zero_add x)`
- one_add_one: `[apply] exact Nat.one_add 1`
- add_comm: `[apply] (expose_names; exact Nat.add_comm a b)`
- add_assoc: `[apply] (expose_names; exact Nat.add_assoc a b c)`
- mul_add: `[apply] (expose_names; exact Nat.mul_add a b c)`
- le_lt: `[apply] (expose_names; exact Nat.lt_succ_of_le h)`
- rev_rev: `[apply] (expose_names; exact List.reverse_reverse l)`
- len_append: `[apply] exact List.length_append`
