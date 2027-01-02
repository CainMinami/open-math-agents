-- corrects: mo-240464
import Mathlib

/-!
https://mathoverflow.net/questions/240464
We ask for a worst-case guarantee, with the acceptable spectral condition
number allowed to depend on the dimensions. We quantify over all selection
rules since impossibility even without a runtime limit rules out efficient
algorithms with this guarantee. This does not ask for relative approximation
to the best choice on an instance.
-/
namespace OMA.S_mo_240464_c2

/-- Strict positivity and linear independence of the rows. -/
def Admissible {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  (∀ i j, 0 < A i j) ∧
  ∀ x : Fin n → ℝ, (∀ j, ∑ i, x i * A i j = 0) → ∀ i, x i = 0

/-- Squared Euclidean stretch bounds for the transpose, which has the
same singular values. The least possible positive K is κ₂. -/
def WellConditioned {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (K : ℝ) : Prop :=
  0 < K ∧ ∃ s : ℝ, 0 < s ∧ ∀ x : Fin n → ℝ,
    s * (∑ i, x i ^ 2) ≤ (∑ j, (∑ i, x i * E i j) ^ 2) ∧
    (∑ j, (∑ i, x i * E i j) ^ 2) ≤ K ^ 2 * s * (∑ i, x i ^ 2)

theorem main : ∀ n m : ℕ, 2 ≤ n → n ≤ m →
    ∃ (K : ℝ) (choose : (Fin n → Matrix (Fin n) (Fin m) ℝ) → Fin n → Fin m),
      ∀ A : Fin n → Matrix (Fin n) (Fin m) ℝ, (∀ j, Admissible (A j)) →
        WellConditioned (Matrix.of fun i j => A j i (choose A j)) K := by sorry

end OMA.S_mo_240464_c2
