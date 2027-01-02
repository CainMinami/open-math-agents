-- corrects: mo-221751
import Mathlib

/-!
MathOverflow 221751. The infimum need not be attained. We give a convergent
finite search for arbitrary input S and an exact criterion for a feasible
diagonal to attain the minimum. The norm is the maximum absolute entry.
-/
namespace OMA.S_mo_221751_c2
open Matrix Filter
open scoped Matrix.Norms.Elementwise

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

def feasible (S : Mat n) (d : Fin n → ℝ) : Prop :=
  (∀ i, d i ≠ 0) ∧ (S + diagonal d).PosDef

noncomputable def cost (S : Mat n) (d : Fin n → ℝ) : ℝ :=
  ‖(1 : Mat n) - S * (S + diagonal d)⁻¹‖

def point (q : Fin n → ℚ) : Fin n → ℝ := fun i => q i

/-- For any enumeration of rational diagonals, the best feasible values
in successive finite prefixes converge to the unrestricted infimum.
A feasible real diagonal is optimal iff no rational trial improves it. -/
theorem main :
    (∀ (n : ℕ) (S : Mat n), S.IsSymm → S.det = 0 →
    ∃ L : ℝ, IsGLB (cost S '' {d | feasible S d}) L ∧
      1 ≤ (n : ℝ) * L ∧
      (∀ d, feasible S d →
        (IsLeast (cost S '' {x | feasible S x}) (cost S d) ↔
          ∀ q, feasible S (point q) → cost S d ≤ cost S (point q))) ∧
      (∀ e : ℕ → Fin n → ℚ, Function.Surjective e →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
          ∃ k ≤ N, feasible S (point (e k)) ∧
            (∀ j ≤ N, feasible S (point (e j)) →
              cost S (point (e k)) ≤ cost S (point (e j))) ∧
            L ≤ cost S (point (e k)) ∧ cost S (point (e k)) < L + ε)) ∧
    (let A : Mat 2 := diagonal ![-1, 0]
     A.IsSymm ∧ A.det = 0 ∧
       ∀ d, feasible A d → ∃ d', feasible A d' ∧ cost A d' < cost A d) := by sorry

end OMA.S_mo_221751_c2
