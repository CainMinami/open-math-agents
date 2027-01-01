-- corrects: mo-382398
import Mathlib

/-!
For every continuous positive nonincreasing convolution kernel decaying to
zero with divergent mass, the autonomous polynomial field F(u,v)=(-1,u³)
gives a counterexample to positivity and convergence even from (1,1).
The second forcing changes sign along the orbit. The second coordinate
attains an interior global maximum and eventually becomes negative.
Source https://mathoverflow.net/questions/382398
-/
namespace OMA.S_mo_382398_c2
open Filter Topology Set

theorem main : ∀ K : ℝ → ℝ, Continuous K →
    (∀ t ≥ 0, 0 < K t) → AntitoneOn K (Ici 0) →
    Tendsto K atTop (𝓝 0) →
    Tendsto (fun t => ∫ s in (0 : ℝ)..t, K s) atTop atTop →
    ∃ x y : ℝ → ℝ, Continuous x ∧ Continuous y ∧
      (∀ t ≥ 0, x t = 1 + ∫ s in (0 : ℝ)..t, K (t-s) * (-1) ∧
        y t = 1 + ∫ s in (0 : ℝ)..t, K (t-s) * (x s)^3) ∧
      x 0 = 1 ∧ y 0 = 1 ∧ StrictAntiOn x (Ici 0) ∧
      (∃ a > 0, (x a)^3 < 0) ∧
      (∃ b > 0, 1 < y b ∧ IsMaxOn y (Ici 0) b) ∧
      Tendsto x atTop atBot ∧ Tendsto y atTop atBot := by sorry

end OMA.S_mo_382398_c2
