-- corrects: mo-273697
import Mathlib

/-!
MathOverflow 273697, Gottfried Helms. Work in the displacement x from 1.
B is the formal Böttcher coordinate z = B(x), with inverse x = H(z).
In this coordinate the time-t iterate is the Hahn series D t (lift H),
i.e. the parametric graph (H(z), H(z^(2^t))). The coefficient law describes
every real exponent, including the irrational exponents at half time.
The last identity identifies time one on every ordinary formal observable p.
-/

namespace OMA.S_mo_273697_c2

noncomputable def shiftedSine : PowerSeries ℝ :=
  PowerSeries.rescale (Real.pi / 2) (PowerSeries.cos ℝ) - 1

noncomputable def lift (p : PowerSeries ℝ) : HahnSeries ℝ ℝ :=
  HahnSeries.ofPowerSeries ℝ ℝ p

open PowerSeries

theorem main :
    ∃ (B H : PowerSeries ℝ) (D : ℝ → HahnSeries ℝ ℝ →+* HahnSeries ℝ ℝ),
      constantCoeff B = 0 ∧ constantCoeff H = 0 ∧
      B.subst H = X ∧ H.subst B = X ∧
      B.subst shiftedSine = B ^ 2 ∧
      (∀ t (u : HahnSeries ℝ ℝ) (r : ℝ), (D t u).coeff ((2 : ℝ) ^ t * r) = u.coeff r) ∧
      (∀ u, D 0 u = u) ∧
      (∀ s t u, D (s + t) u = D s (D t u)) ∧
      (∀ p : PowerSeries ℝ, D 1 (lift (p.subst H)) = lift (PowerSeries.subst H (p.subst shiftedSine))) := by
  sorry

end OMA.S_mo_273697_c2
