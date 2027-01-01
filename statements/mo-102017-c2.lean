-- corrects: mo-102017
import Mathlib

/-!
https://mathoverflow.net/questions/102017
The author specifies a stream of inputs x on a sparse web graph. Use one
off-diagonal matrix-vector product per step, starting at any previous solve.
Return the diagonal scaling of the iterate when the residual passes the test.
Basis inputs recover individual columns. The guarantee is in exact arithmetic
and does not assert a hardware-dependent running time.
-/
namespace OMA.S_mo_102017_c2
open Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ

noncomputable def D {n : ℕ} (M : Mat n) : Mat n := diagonal (fun i => M i i)
noncomputable def R {n : ℕ} (M : Mat n) : Mat n := M - D M

noncomputable def mass {n : ℕ} (v : Vec n) : ℝ := ∑ i, |v i|

noncomputable def iterate {n : ℕ} (M : Mat n) (x start : Vec n) : ℕ → Vec n
  | 0 => start
  | k + 1 => x + (R M) *ᵥ iterate M x start k

noncomputable def residual {n : ℕ} (M : Mat n) (x start : Vec n) (k : ℕ) : Vec n :=
  iterate M x start (k + 1) - iterate M x start k

theorem main : ∀ (n : ℕ) (M : Mat n), (∀ i j, 0 ≤ M i j) →
    (∀ j, ∑ i, M i j = 1) → IsUnit (1 - R M).det →
    ∀ x start : Vec n,
    (∀ k : ℕ, mass ((D M * (1 - R M)⁻¹) *ᵥ x - D M *ᵥ iterate M x start k)
      ≤ mass (residual M x start k)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, mass (residual M x start k) ≤ ε) := by sorry

end OMA.S_mo_102017_c2
