-- corrects: arxiv-2610.14893
import Mathlib

/-!
# Linear interpolation of Lipschitz functions: the sharp error bound behind the spline upper bound

Source: https://arxiv.org/abs/2610.14893 (upper bounds on the description complexity of
approximating Lipschitz functions by expressions, via linear splines).
Credit: @pankajarm

This is a background result; whether the extra logarithmic factor is needed for plain expression
trees (the site question) is not covered. `main` proves the approximation step of the linear
spline construction: if F is L-Lipschitz on [a, b] then its linear interpolant between the end
points is within L (b - a) / 2 of F on [a, b], so a spline with mesh at most 2Δ/L is a
Δ-approximant; and the constant 1/2 is sharp (F(x) = L min(x - a, b - x) attains it at the
midpoint).
-/

namespace OMA.S_arxiv_2610_14893_c2

/-- The linear interpolant of F between a and b. -/
noncomputable def interp (F : ℝ → ℝ) (a b x : ℝ) : ℝ := ((b - x) * F a + (x - a) * F b) / (b - a)

/-- F is L-Lipschitz on [a, b]. -/
def LipOn (F : ℝ → ℝ) (L a b : ℝ) : Prop :=
  ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, |F u - F v| ≤ L * |u - v|

theorem main :
    (∀ (F : ℝ → ℝ) (L a b x : ℝ), a < b → LipOn F L a b → x ∈ Set.Icc a b →
      |F x - interp F a b x| ≤ L * (b - a) / 2) ∧
    (∀ (L a b : ℝ), 0 ≤ L → a < b →
      LipOn (fun x => L * min (x - a) (b - x)) L a b ∧
      |(fun x => L * min (x - a) (b - x)) ((a + b) / 2) -
          interp (fun x => L * min (x - a) (b - x)) a b ((a + b) / 2)| = L * (b - a) / 2) := by
  sorry

end OMA.S_arxiv_2610_14893_c2
