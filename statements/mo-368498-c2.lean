-- corrects: mo-368498
import Mathlib

/-!
# What characterizes the incidence matrix of a tripartite hypergraph?

https://mathoverflow.net/questions/368498

We use the three-uniform convention of the example. The comparison with
total unimodularity is within the class of incidence matrices of triples.
The test uses only the vertex co-occurrence matrix, including its diagonal.
Thus even different decompositions into triples with the same pair counts
give the same answer.
-/

namespace OMA.S_mo_368498_c2

open Matrix

variable {n m : ℕ}

/-- Every column is the indicator of a three-element edge. -/
def TripleMatrix (A : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  ∀ e, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∀ i, A i e = if i = a ∨ i = b ∨ i = c then 1 else 0

/-- A partition into three classes with no two vertices of an edge in one class. -/
def Tripartite (A : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  ∃ f : Fin n → Fin 3, ∀ e i j, A i e = 1 → A j e = 1 → i ≠ j → f i ≠ f j

/-- The Gram quadratic form has a zero on a specified finite integer grid. -/
def GramTest (A : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  ∃ x : Fin n → ℤ, (∀ i, x i = -3 ∨ x i = 1 ∨ x i = 2) ∧
    x ⬝ᵥ ((A * Aᵀ) *ᵥ x) = 0

theorem main :
    (∀ (n m : ℕ) (A : Matrix (Fin n) (Fin m) ℤ), TripleMatrix A →
      (Tripartite A ↔ GramTest A) ∧ (A.IsTotallyUnimodular → GramTest A)) ∧
    (∃ (n m : ℕ) (A : Matrix (Fin n) (Fin m) ℤ),
      TripleMatrix A ∧ GramTest A ∧ ¬ A.IsTotallyUnimodular) := by sorry

end OMA.S_mo_368498_c2
