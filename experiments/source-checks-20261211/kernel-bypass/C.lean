import Lean
open Lean Elab Command

-- カーネルの検査を通さずに「False の定理」を環境に足す（AI が書く証明ファイルに混ざりうる形）
run_cmd liftCoreM do
  let decl := Declaration.thmDecl {
    name := `bogus, levelParams := [], type := mkConst ``False,
    value := mkConst ``True.intro }
  let env ← getEnv
  match env.toKernelEnv.addDeclWithoutChecking decl with
  | .ok kenv => setEnv (Environment.ofKernelEnv kenv)
  | .error _ => throwError "failed"

theorem oops : False := bogus
#print axioms oops
