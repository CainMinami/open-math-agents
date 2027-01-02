-- corrects: arxiv-2605.31397
import Mathlib

/-!
Constant mean curvature surfaces in the sub-Lorentzian Heisenberg group, https://arxiv.org/abs/2605.31397
(Samuël Borza, Andrea Pinamonti, Omar Zoghlami)
Conjecture of the paper: isoperimetric maximisers (largest horizontal area at fixed volume) "should belong to
the timelike-parameter family", up to a boost the two-sheeted bubbles S(C,0), C > 0, which are the graphs
z = ± bubble C (√(x² - y²)) over x > 0, x² - y² ≥ (C+1)².

Partial answer: each compact piece of a bubble is the unique maximiser among boost-symmetric graphs with the
same boundary and the same volume under the graph. Precisely, for C+1 < a < b let g be a C¹ function near
[a,b] with g = bubble C at a and b, with g'(r) ≥ r/2 (the graph is an increasing sheet with spacelike or null
horizontal tangent), and with ∫ g r dr = ∫ bubble C r dr. Then area g ≤ area (bubble C), with equality only if
g = bubble C on [a,b]. Here area g = ∫ √(g'² - r²/4) r dr is the horizontal area of z = g(√(x² - y²)) per unit
of boost parameter. Two further parts tie this to the group: |XF|² - |YF|² = g'² - r²/4 for F = z - g, with X, Y
the left-invariant fields, and the paper's parametrisation of the upper half of S(C,0) lies on the graph.
Open here: competitors without boost symmetry or with moving boundary, the edge r = C+1, and the comparison
of ∫ g r dr with the paper's volume of the cone from the origin (not formalised). We did not check whether
this case is in the literature; on the isoperimetric problem itself the paper proves only first-variation
(stationarity) statements.
The parent statement was a symmetry of the parametrisation, with no area and no volume in it.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2605_31397_c2

open Real

/-- The Heisenberg group law used in the paper. -/
noncomputable def mul (p q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2 + (p.1 * q.2.1 - q.1 * p.2.1) / 2)

/-- Left-invariant horizontal derivatives `X F` (timelike) and `Y F` (spacelike). -/
noncomputable def X (F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ := deriv (fun t => F (mul p (t, 0, 0))) 0
noncomputable def Y (F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ := deriv (fun t => F (mul p (0, t, 0))) 0

/-- Profile of the upper sheet of the bubble `S(C,0)`. -/
noncomputable def bubble (C r : ℝ) : ℝ :=
  (arcosh ((r ^ 2 - C ^ 2 - 1) / (2 * C)) + √(((r ^ 2 - C ^ 2 - 1) / 2) ^ 2 - C ^ 2)) / 2

/-- Horizontal area, per unit boost parameter, of `z = g(√(x² - y²))`, `a ≤ √(x² - y²) ≤ b`. -/
noncomputable def area (a b : ℝ) (g : ℝ → ℝ) : ℝ := ∫ r in a..b, √((deriv g r) ^ 2 - r ^ 2 / 4) * r

/-- Admissible profiles: `C¹`, same boundary and volume as the bubble, increasing and not timelike. -/
def Competitor (C a b : ℝ) (g : ℝ → ℝ) : Prop :=
  (∃ U : Set ℝ, IsOpen U ∧ Set.Icc a b ⊆ U ∧ ContDiffOn ℝ 1 g U) ∧
  g a = bubble C a ∧ g b = bubble C b ∧ (∀ r ∈ Set.Icc a b, r / 2 ≤ deriv g r) ∧
  ∫ r in a..b, g r * r = ∫ r in a..b, bubble C r * r

theorem main :
    (∀ C a b : ℝ, 0 < C → C + 1 < a → a < b → Competitor C a b (bubble C) ∧
      ∀ g, Competitor C a b g → area a b g ≤ area a b (bubble C) ∧
        (area a b g = area a b (bubble C) ↔ ∀ r ∈ Set.Icc a b, g r = bubble C r)) ∧
    (∀ (g : ℝ → ℝ) (x y z : ℝ), |y| < x → DifferentiableAt ℝ g √(x ^ 2 - y ^ 2) →
      let F : ℝ × ℝ × ℝ → ℝ := fun p => p.2.2 - g √(p.1 ^ 2 - p.2.1 ^ 2)
      (X F (x, y, z)) ^ 2 - (Y F (x, y, z)) ^ 2 =
        (deriv g √(x ^ 2 - y ^ 2)) ^ 2 - (√(x ^ 2 - y ^ 2)) ^ 2 / 4) ∧
    (∀ C s v : ℝ, 0 < C → 0 ≤ s →
      bubble C √((cosh (s + v) + C * cosh v) ^ 2 - (sinh (s + v) + C * sinh v) ^ 2) =
        (s + C * sinh s) / 2) := by sorry

end OMA.S_arxiv_2605_31397_c2
