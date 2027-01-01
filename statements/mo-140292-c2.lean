-- corrects: mo-140292
import Mathlib

/-!
MathOverflow 140292. We use the principal arctangent. At integer arguments
the cotangent convention changes the fractional part on a null set only.
The integral converges throughout the positive half-plane. The equality
is meromorphic, with the pole at one expressed by its residue.
-/
namespace OMA.S_mo_140292_c2

open Real MeasureTheory Filter Topology

noncomputable def F (x : ℝ) : ℝ := -Real.arctan (Real.cot (π * x)) / π + 1 / 2

noncomputable def integrand (s : ℂ) (x : ℝ) : ℂ :=
  ((1 / 2 - F x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)

noncomputable def Z (s : ℂ) : ℂ :=
  s / (s - 1) - 1 / 2 + s * ∫ x in Set.Ioi (1 : ℝ), integrand s x

theorem main :
    (∀ s : ℂ, 0 < s.re → IntegrableOn (integrand s) (Set.Ioi 1) ∧
      (s ≠ 1 → Z s = riemannZeta s)) ∧
    Tendsto (fun s : ℂ => (s - 1) * Z s) (𝓝[≠] 1) (𝓝 1) := by
  sorry

end OMA.S_mo_140292_c2
