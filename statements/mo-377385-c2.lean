-- corrects: mo-377385
import Mathlib

/-!
For the finite maxima singled out at the end of MathOverflow 377385,
strong slopes agree everywhere exactly for simultaneous approximate norm attainment
at the largest operator norm. For instance the two coordinate projections
on the sup-norm plane attain 1 at (1,1), and their maximum is nonsmooth.
The quotient at the center is zero, harmless for a nonnegative limsup.
-/
namespace OMA.S_mo_377385_c2
open Filter Topology ENNReal

noncomputable def strongSlope {E : Type} [NormedAddCommGroup E]
    (f : E → ℝ) (x : E) : ℝ≥0∞ :=
  limsup (fun y => ENNReal.ofReal (max (f x - f y) 0 / dist x y)) (𝓝 x)

noncomputable def envelope {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] [Nonempty ι] (a : ι → E →L[ℝ] ℝ) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => a i x)

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ι : Type) [Fintype ι] [Nonempty ι]
    (a : ι → E →L[ℝ] ℝ),
    let M := Finset.univ.sup' Finset.univ_nonempty (fun i => ‖a i‖)
    (∀ x : E, strongSlope (envelope a) x = strongSlope (fun y => -envelope a y) x) ↔
    (∀ r : ℝ, 0 < r → r < M → ∃ v : E, ‖v‖ = 1 ∧ ∀ i, r ≤ a i v) := by sorry

end OMA.S_mo_377385_c2
