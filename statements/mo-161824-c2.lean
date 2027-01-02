-- corrects: mo-161824
import Mathlib

/-!
MathOverflow 161824, https://mathoverflow.net/questions/161824

We determine the optimal base in the author's proposed class of exponential
upper bounds, even allowing a threshold on the order N.
Split the n = k + m binary coordinates into two blocks. Every split gives
the same Walsh matrix up to indexing. The lower cutoff uses log base two
and the upper cutoff is written without rounding.
-/

namespace OMA.S_mo_161824_c2

open Finset

abbrev Bits (k : ℕ) := Fin k → ZMod 2

/-- The unnormalised Walsh transform on k + m bits. -/
def walsh {k m : ℕ} (x y : Bits k × Bits m) : ℝ :=
  (-1 : ℝ) ^ (x.1 ⬝ᵥ y.1 + x.2 ⬝ᵥ y.2).val

/-- Singularity expressed by a nonzero real linear dependence of the selected rows
on the selected columns. The coefficients outside R play no role. -/
def singular {k m : ℕ} (R C : Finset (Bits k × Bits m)) : Prop :=
  ∃ w : Bits k × Bits m → ℝ, (∃ i ∈ R, w i ≠ 0) ∧
    ∀ j ∈ C, ∑ i ∈ R, w i * walsh i j = 0

/-- Choose the row and column d-subsets independently and uniformly. -/
noncomputable def singularProb (k m d : ℕ) : ℝ := by
  classical
  let S := (univ : Finset (Bits k × Bits m)).powersetCard d
  exact (((S ×ˢ S).filter (fun p => singular p.1 p.2)).card : ℝ) / (S ×ˢ S).card

/-- The least positive base for a uniform upper bound of the form c^d is 1.
Thus even for sufficiently large orders no c < 1 gives the proposed bound.
This leaves the question of convergence to zero at slower rates separate. -/
theorem main : IsLeast {c : ℝ | 0 < c ∧ ∃ N₀ : ℕ, ∀ k m d : ℕ,
    N₀ ≤ 2 ^ (k + m) → k + m ≤ d → d ^ 1000 ≤ 2 ^ (k + m) →
    singularProb k m d ≤ c ^ d} 1 := by sorry

end OMA.S_mo_161824_c2
