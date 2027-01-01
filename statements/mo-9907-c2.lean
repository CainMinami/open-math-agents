-- corrects: mo-9907
import Mathlib

/-!
MathOverflow 9907 asks for an intrinsic description of an extension permitting
unitary diagonalization. We ask whether there is a least such extension inside
the fixed ambient field ℂ. Least means contained in every
successful extension, allowing a different unitary diagonalizer in each.
-/

namespace OMA.S_mo_9907_c2

open Matrix

def HasEntriesIn {n : ℕ} (K : IntermediateField ℚ ℂ) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j, A i j ∈ K

def UnitaryDiagonalizable {n : ℕ} (K : IntermediateField ℚ ℂ)
    (U : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ W : Matrix (Fin n) (Fin n) ℂ, HasEntriesIn K W ∧ W * Wᴴ = 1 ∧
    ∃ d : Fin n → ℂ, (∀ i, d i ∈ K) ∧ W * U * Wᴴ = diagonal d

theorem main :
    ∀ (F E : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ F),
      F ≤ E → (∀ z : ℂ, z ∈ F → star z ∈ F) →
      ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ),
        HasEntriesIn F U → Uᴴ * U = 1 →
        (∃ M : Matrix (Fin n) (Fin n) ℂ, HasEntriesIn E M ∧ IsUnit M ∧
          ∃ d : Fin n → ℂ, (∀ i, d i ∈ E) ∧ M * U = diagonal d * M) →
        ∃ L : IntermediateField ℚ ℂ, E ≤ L ∧ UnitaryDiagonalizable L U ∧
          ∀ K : IntermediateField ℚ ℂ, E ≤ K → UnitaryDiagonalizable K U → L ≤ K := by
  sorry

end OMA.S_mo_9907_c2
