-- corrects: mo-288972
import Mathlib

/-!
Reconstruct orthogonal from an orthostochastic matrix, https://mathoverflow.net/questions/288972
Credit: @pankajarm
Background result (David E Speyer's comment): the uniform matrix with every entry `1/n` is orthostochastic
(equal to `(O i j)^2` for a real orthogonal `O`) if and only if a Hadamard matrix of order `n` exists, so
reconstructing `O` from this `A` is the same as finding a Hadamard matrix; and for odd `n ≥ 3` it is not
orthostochastic. No algorithm or complexity bound for general `A` is given; that part is not covered.
-/

namespace OMA.S_mo_288972_c2
open Matrix

/-- `A` is orthostochastic: `A i j = (O i j)^2` for some real orthogonal `O`. -/
def Orthostochastic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ O : Matrix (Fin n) (Fin n) ℝ, O * Oᵀ = 1 ∧ ∀ i j, O i j ^ 2 = A i j

/-- `H` is a Hadamard matrix: entries `±1` and `H Hᵀ = n I`. -/
def SignHadamard {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Hᵀ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem main : ∀ n : ℕ,
    (Orthostochastic (fun _ _ : Fin n => (1 / n : ℝ)) ↔ ∃ H : Matrix (Fin n) (Fin n) ℝ, SignHadamard H) ∧
    (Odd n → 3 ≤ n → ¬ Orthostochastic (fun _ _ : Fin n => (1 / n : ℝ))) := by sorry

end OMA.S_mo_288972_c2
