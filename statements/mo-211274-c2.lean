-- corrects: mo-211274
import Mathlib

/-!
The second question of https://mathoverflow.net/questions/211274 (harryxo).
We require a map fixing zero that fails additivity even on positive inputs.
This excludes affine maps. A positive input must also give a nonscalar output.
-/

open scoped ComplexOrder

namespace OMA.S_mo_211274_c2

/-- Apply the same function to each block, without assuming linearity. -/
def amplify {n m k : ℕ} (f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin m) (Fin m) ℂ)
    (A : Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ) :
    Matrix (Fin k × Fin m) (Fin k × Fin m) ℂ :=
  fun p q => f (fun i j => A (p.1, i) (q.1, j)) p.2 q.2

theorem main :
    ∃ (n m : ℕ) (f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin m) (Fin m) ℂ),
      (∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef → (f A).PosSemidef) ∧
      (∀ A : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian → (f A).IsHermitian) ∧
      ¬ (∀ (k : ℕ) (A : Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ),
        A.PosSemidef → (amplify f A).PosSemidef) ∧
      f 0 = 0 ∧
      (∃ A B : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef ∧ B.PosSemidef ∧ f (A + B) ≠ f A + f B) ∧
      (∃ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef ∧ ∀ c : ℂ, f A ≠ c • 1) := by sorry

end OMA.S_mo_211274_c2
