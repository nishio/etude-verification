-- Minimal reproduction of FormalAgentLib (RickySkywalker/Lean4Agent e6a78cb) axioms.
-- Definitions copied (trimmed) from:
--  StaticSemanticBasics.lean:91,96  SemanticPredicates.lean:52-56
--  PredicateType.lean:379-  (only constructors needed)
--  DynamicVariablePredicate.lean:271-282  DynamicVerificationGraph.lean:136-150
--  SemanticGraph.lean:123-151, 368-372
namespace AgenticKernel

inductive Value where
  | vStr : String → Value
  | vInt : Int → Value
  deriving Inhabited

def SemanticEnv := String → Option Value
def SemanticEnv.get (env : SemanticEnv) (name : String) : Option Value := env name

def nameExistsBool (env : SemanticEnv) (name : String) : Bool :=
  env.get name |>.isSome
def nameExists (env : SemanticEnv) (name : String) : Prop :=
  nameExistsBool env name = true

inductive PredicateType where
  | nameExists
  | custom (name : String)
  | predicateAnd (p₁ p₂ : PredicateType)
  deriving Inhabited

def PredicateType.toProp (predType : PredicateType) (semanticEnv : SemanticEnv) (varName : String) : Prop :=
  match predType with
  | .nameExists => _root_.AgenticKernel.nameExists semanticEnv varName
  | .custom _ => _root_.AgenticKernel.nameExists semanticEnv varName
  | .predicateAnd p₁ p₂ => p₁.toProp semanticEnv varName ∧ p₂.toProp semanticEnv varName

structure ExternalToolJudgementResult where
  toolName : String
  passed : Bool
  additionalInfo : String := ""
  deriving Inhabited

structure LLMJudgementResult where
  holds : Bool
  confidence : Float := 1.0
  llmExplanation : String := ""
  nodeInstruction : String := ""
  deriving Inhabited

axiom trustExternalVerification
  (predType : PredicateType) (semanticEnv : SemanticEnv) (varName : String)
  (externalToolJudgementResult : ExternalToolJudgementResult) :
  predType.toProp semanticEnv varName

axiom trustLLMVerification
  (predType : PredicateType) (semanticEnv : SemanticEnv) (varName : String)
  (llmJudgementResult : LLMJudgementResult) :
  predType.toProp semanticEnv varName

-- SemanticWorkflowNode, trimmed: the real one also has baseNode and other list fields,
-- and precond / postcond are fields with defaults, so a user may set them.
structure VariablePredicateRequirement where
  varName : String
  requiredPredicate : PredicateType

def VariablePredicateRequirement.toProp (req : VariablePredicateRequirement) : SemanticEnv → Prop :=
  fun env => req.requiredPredicate.toProp env req.varName

structure SemanticWorkflowNode where
  precondVariables : List VariablePredicateRequirement := []
  postcondVariables : List VariablePredicateRequirement := []
  precond : SemanticEnv → Prop :=
    fun env => ∀ predVar ∈ precondVariables, predVar.toProp env
  postcond : SemanticEnv → SemanticEnv → Prop :=
    fun _ env' => ∀ predVar ∈ postcondVariables, predVar.toProp env'

axiom llmExecAxiom
  (semanticNode : SemanticWorkflowNode) (env : SemanticEnv)
  (precond : semanticNode.precond env) :
  ∃ env', semanticNode.postcond env env'

def emptyEnv : SemanticEnv := fun _ => none

-- 1. A failing external-tool verdict (passed := false) still yields the Prop.
theorem false_from_external : False := by
  have h := trustExternalVerification .nameExists emptyEnv "x"
    { toolName := "pytest", passed := false }
  simp [PredicateType.toProp, nameExists, nameExistsBool, SemanticEnv.get, emptyEnv] at h

-- 2. Same with the LLM verdict (holds := false).
theorem false_from_llm : False := by
  have h := trustLLMVerification .nameExists emptyEnv "x" { holds := false }
  simp [PredicateType.toProp, nameExists, nameExistsBool, SemanticEnv.get, emptyEnv] at h

-- 3. llmExecAxiom with a node whose postcond is unsatisfiable.
theorem false_from_llmExec : False := by
  obtain ⟨_, h⟩ := llmExecAxiom { precond := fun _ => True, postcond := fun _ _ => False } emptyEnv trivial
  exact h

#print axioms false_from_external
#print axioms false_from_llm
#print axioms false_from_llmExec
end AgenticKernel
