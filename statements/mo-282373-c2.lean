-- corrects: mo-282373
import Mathlib

/-!
# A specific model of Z
https://mathoverflow.net/questions/282373

We answer the structural question by exhibiting a failure of collection
of finite singleton iterates. In particular the set of all hereditarily
finite sets cannot belong to G. Pairing denotes the Zermelo pairing
operation (unordered pairs). As in Def for L, parameters come from the
structure over which the formula is evaluated.
-/
namespace OMA.S_mo_282373_c2
noncomputable section

abbrev V := ZFSet.{0}

/-- First-order formulas with numbered variables. Negation, conjunction
and existential quantification suffice for all Boolean connectives and quantifiers. -/
inductive Formula where
  | eqv (i j : ℕ)
  | mem (i j : ℕ)
  | neg (p : Formula)
  | conj (p q : Formula)
  | ex (i : ℕ) (p : Formula)

def holds (A : Set V) : Formula → (ℕ → V) → Prop
  | .eqv i j, v => v i = v j
  | .mem i j, v => v i ∈ v j
  | .neg p, v => ¬ holds A p v
  | .conj p q, v => holds A p v ∧ holds A q v
  | .ex i p, v => ∃ x ∈ A, holds A p (Function.update v i x)

def tall (a : Ordinal.{0}) (A : Set V) : Set V := insert a.toZFSet A

def pairs (A : Set V) : Set V :=
  A ∪ {z | ∃ x ∈ A, ∃ y ∈ A, z = ({x, y} : V)}

def unions (A : Set V) : Set V :=
  A ∪ {z | ∃ x ∈ A, z = x.sUnion}

/-- Variable zero names the candidate element. Only finitely many
entries of the parameter assignment occur in any formula. -/
def separate (A : Set V) : Set V :=
  A ∪ {z | ∃ x ∈ A, ∃ p : Formula, ∃ v : ℕ → V, (∀ i, v i ∈ A) ∧
    z = ZFSet.sep (fun y => holds A p (Function.update v 0 y)) x}

def relativePower (A : Set V) : Set V :=
  A ∪ {z | ∃ x ∈ A, z = ZFSet.sep (fun y => y ∈ A) x.powerset}

def step (a : Ordinal.{0}) (A : Set V) : Set V :=
  relativePower (separate (unions (pairs (tall a A))))

/-- Union of all earlier step outputs. Each step retains its input,
so at a successor this gives precisely the last step output. -/
def stage (a : Ordinal.{0}) : Set V :=
  {x | ∃ b : Ordinal.{0}, ∃ _h : b < a, x ∈ step b (stage b)}
termination_by a

def G (x : V) : Prop := ∃ a, x ∈ stage a

theorem main :
    G ∅ ∧ (∀ x : V, G x → G ({x} : V)) ∧
    ¬ ∃ s : V, G s ∧ (∃ x : V, x ∈ s) ∧ (∀ x ∈ s, ({x} : V) ∈ s) := by sorry

end
end OMA.S_mo_282373_c2
