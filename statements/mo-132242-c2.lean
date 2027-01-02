-- corrects: mo-132242
import Mathlib

/-!
MathOverflow 132242 (trion). Group the surviving points into ordered blocks
of size m. Each block contributes an ordinary Vandermonde difference
product times a power of its y-coordinate product. Repeated orderings
give a common positive factor which needs no normalization.
-/
namespace OMA.S_mo_132242_c2
open Matrix
open scoped BigOperators

abbrev PointIdx (m : ℕ) := Fin (m*m+1)
variable {m : ℕ}

noncomputable def vand (x y : PointIdx m → ℝ) :
    Matrix (Fin m × Fin m) (PointIdx m) ℝ :=
  of fun ab j => y j ^ ab.2.val * x j ^ ab.1.val

noncomputable def weight (x y : PointIdx m → ℝ) (j : PointIdx m) : ℝ :=
  (-1 : ℝ) ^ j.val * ∑ σ : Equiv.Perm (Fin m × Fin m),
    Equiv.Perm.sign σ • ∏ b : Fin m,
      let p := fun a : Fin m => j.succAbove (finProdFinEquiv (σ (a,b)))
      (∏ a, y (p a) ^ b.val) *
        ∏ a, ∏ c ∈ Finset.Ioi a, (x (p c) - x (p a))

theorem main :
    (∀ (m : ℕ) (x y : PointIdx m → ℝ),
      Function.Injective (fun j => (x j, y j)) →
      let V := vand x y
      let w := weight x y
      V *ᵥ w = 0 ∧
      (w ≠ 0 ↔ ∃ u : PointIdx m → ℝ, u ≠ 0 ∧
        ∀ v, V *ᵥ v = 0 ↔ ∃ t : ℝ, v = t • u) ∧
      (w ≠ 0 → ∀ v, V *ᵥ v = 0 ↔ ∃ t : ℝ, v = t • w)) ∧
    (∃ x y : PointIdx 2 → ℝ, Function.Injective x ∧ Function.Injective y ∧
      weight x y = 0) := by sorry

end OMA.S_mo_132242_c2
