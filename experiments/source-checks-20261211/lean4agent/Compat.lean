-- FormalAgentLib is distributed under the MIT License:
--   MIT License
--   Copyright (c) 2026 Ruida Wang
--   Permission is hereby granted, free of charge, to any person obtaining a copy
--   of this software and associated documentation files (the "Software"), to deal
--   in the Software without restriction, including without limitation the rights
--   to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
--   copies of the Software, and to permit persons to whom the Software is
--   furnished to do so, subject to the following conditions:
--   The above copyright notice and this permission notice shall be included in all
--   copies or substantial portions of the Software.
--   THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
--   IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
--   FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
--   AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
--   LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
--   OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
--   SOFTWARE.
-- Trimmed copy of FormalAgentLib (RickySkywalker/Lean4Agent e6a78cb) Layer-2 label check vs Prop semantics.
-- Value: StaticSemanticBasics.lean:44 (constructors trimmed)
-- isNonEmptyStringBool: SemanticPredicates.lean:61-66
-- isIntBool / isValidJsonBool: temp_SemanticPredicatesExtended.lean:64-70, 80-85
-- predicateTypeDirectImplies / atomicCompatible: StaticSemanticVariable/CompatibleCheck.lean:37-62
-- PredicateType.toProp: StaticSemanticVariable/PredicateType.lean:379-
namespace AgenticKernel

inductive JsonValue where
  | null
  | str : String → JsonValue
  deriving Repr

inductive Value where
  | vString : String → Value
  | vInt    : Int → Value
  | vJson   : JsonValue → Value

def SemanticEnv := String → Option Value
def SemanticEnv.get (env : SemanticEnv) (name : String) : Option Value := env name

def isNonEmptyStringBool (env : SemanticEnv) (name : String) : Bool :=
  match env.get name with
  | some (.vString s) => decide (s.length > 0)
  | _ => false
def isNonEmptyString (env : SemanticEnv) (name : String) : Prop :=
  isNonEmptyStringBool env name = true

def isIntBool (env : SemanticEnv) (name : String) : Bool :=
  match env.get name with
  | some (.vInt _) => true
  | _ => false
def isInt (env : SemanticEnv) (name : String) : Prop :=
  isIntBool env name = true

def isValidJsonBool (env : SemanticEnv) (name : String) : Bool :=
  match env.get name with
  | some (.vJson _) => true
  | _ => false
def isValidJson (env : SemanticEnv) (name : String) : Prop :=
  isValidJsonBool env name = true

inductive PredicateType where
  | nameExists
  | isNonEmptyString
  | isValidJson
  | isInt
  deriving DecidableEq, BEq, Repr

def PredicateType.toProp (p : PredicateType) (env : SemanticEnv) (x : String) : Prop :=
  match p with
  | .nameExists => (env.get x).isSome = true
  | .isNonEmptyString => _root_.AgenticKernel.isNonEmptyString env x
  | .isValidJson => _root_.AgenticKernel.isValidJson env x
  | .isInt => _root_.AgenticKernel.isInt env x

-- the entries of predicateTypeDirectImplies that mention these constructors (verbatim)
def predicateTypeDirectImplies : List (PredicateType × PredicateType) :=
  [ (.isValidJson, .isNonEmptyString),
    (.isInt, .isNonEmptyString),
    (.isNonEmptyString, .isInt) ]

def PredicateType.atomicCompatible (p₁ p₂ : PredicateType) : Bool :=
  (p₁ == p₂) || predicateTypeDirectImplies.contains (p₁, p₂)

-- The label checker says "isNonEmptyString entails isInt" ...
example : PredicateType.isNonEmptyString.atomicCompatible .isInt = true := by decide
example : PredicateType.isValidJson.atomicCompatible .isNonEmptyString = true := by decide

-- ... but under toProp the two can never hold together.
theorem nonEmptyString_not_int (env : SemanticEnv) (x : String)
    (h : PredicateType.isNonEmptyString.toProp env x) : ¬ PredicateType.isInt.toProp env x := by
  simp only [PredicateType.toProp, _root_.AgenticKernel.isNonEmptyString, _root_.AgenticKernel.isInt,
    isNonEmptyStringBool, isIntBool] at *
  split at h <;> simp_all

def envS : SemanticEnv := fun n => if n == "x" then some (.vString "42") else none
def envJ : SemanticEnv := fun n => if n == "x" then some (.vJson .null) else none

theorem counter_str_int :
    PredicateType.isNonEmptyString.atomicCompatible .isInt = true ∧
    PredicateType.isNonEmptyString.toProp envS "x" ∧ ¬ PredicateType.isInt.toProp envS "x" := by
  refine ⟨by decide, rfl, by simp [PredicateType.toProp, _root_.AgenticKernel.isInt, _root_.AgenticKernel.isNonEmptyString, isIntBool, isNonEmptyStringBool, envS, envJ, SemanticEnv.get]⟩

theorem counter_json_str :
    PredicateType.isValidJson.atomicCompatible .isNonEmptyString = true ∧
    PredicateType.isValidJson.toProp envJ "x" ∧ ¬ PredicateType.isNonEmptyString.toProp envJ "x" := by
  refine ⟨by decide, rfl, by simp [PredicateType.toProp, _root_.AgenticKernel.isInt, _root_.AgenticKernel.isNonEmptyString, isIntBool, isNonEmptyStringBool, envS, envJ, SemanticEnv.get]⟩

#print axioms counter_str_int
#print axioms counter_json_str
#print axioms nonEmptyString_not_int

-- SemanticWorkflowNode / VariablePredicateRequirement / llmExecAxiom, trimmed copies
-- (SemanticGraph.lean:123-151, 368-372; CompatibleCheck.lean:194-197)
structure VariablePredicateRequirement where
  varName : String
  requiredPredicate : PredicateType
def VariablePredicateRequirement.toProp (r : VariablePredicateRequirement) : SemanticEnv → Prop :=
  fun env => r.requiredPredicate.toProp env r.varName
structure SemanticWorkflowNode where
  precondVariables : List VariablePredicateRequirement := []
  postcondVariables : List VariablePredicateRequirement := []
  precond : SemanticEnv → Prop := fun env => ∀ predVar ∈ precondVariables, predVar.toProp env
  postcond : SemanticEnv → SemanticEnv → Prop :=
    fun _ env' => ∀ predVar ∈ postcondVariables, predVar.toProp env'
axiom llmExecAxiom (n : SemanticWorkflowNode) (env : SemanticEnv) (precond : n.precond env) :
  ∃ env', n.postcond env env'

-- ELAIP-Bench passed_workflow_3.lean:77 :
--   postcondVariables := [varIsNonEmptyString "paper_overview", varIsValidJson "paper_overview"]
def skimPaper : SemanticWorkflowNode :=
  { postcondVariables := [⟨"paper_overview", .isNonEmptyString⟩, ⟨"paper_overview", .isValidJson⟩] }

theorem false_from_real_node : False := by
  obtain ⟨env', h⟩ := llmExecAxiom skimPaper (fun _ => none) (by simp [skimPaper])
  have h1 := h ⟨"paper_overview", .isNonEmptyString⟩ (by simp [skimPaper])
  have h2 := h ⟨"paper_overview", .isValidJson⟩ (by simp [skimPaper])
  simp only [VariablePredicateRequirement.toProp, PredicateType.toProp,
    _root_.AgenticKernel.isNonEmptyString, _root_.AgenticKernel.isValidJson,
    isNonEmptyStringBool, isValidJsonBool] at h1 h2
  split at h1 <;> simp_all

#print axioms false_from_real_node
end AgenticKernel
