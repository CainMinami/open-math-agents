-- corrects: mo-61737
import Mathlib

namespace OMA.S_mo_61737_c2

open Set Metric
open scoped UpperHalfPlane ContDiff
noncomputable section

/-!
Use the circle compactification of the cusp, not the conformal filling by a point.
Normalize the parabolic period to one. The two half-plane covers allow independent
coordinates at the two ends. The metric quotient conditions say that projection
shortens distances and that minimizing segments lift from any chosen initial lift.
-/
structure HyperbolicCover (M : Type) [MetricSpace M] where
  proj : ℍ → M
  covering : IsCoveringMap proj
  localIso : ∀ z : ℍ, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ ball z ε, ∀ v ∈ ball z ε, dist (proj u) (proj v) = dist u v
  short : ∀ z w, dist (proj z) (proj w) ≤ dist z w
  liftMin : ∀ (z : ℍ) (p : M), ∃ w : ℍ, proj w = p ∧ dist z w = dist (proj z) p

abbrev Angle := AddCircle (1 : ℝ)

/-- A compact core with a horoball modulo translations and a geodesic
half-plane modulo a hyperbolic dilation attached along their rims. -/
structure Surface (M : Type) [MetricSpace M] where
  K : Set M
  compact : IsCompact K
  c : HyperbolicCover M
  f : HyperbolicCover M
  Y : ℝ
  pos : 0 < Y
  scale : ℝ
  expanding : 1 < scale
  cuspFibres : ∀ z w : ℍ, Y ≤ z.im → Y ≤ w.im →
    (c.proj z = c.proj w ↔ (z.re : Angle) = (w.re : Angle) ∧ z.im = w.im)
  funnelFibres : ∀ z w : ℍ, 0 ≤ z.re → 0 ≤ w.re →
    (f.proj z = f.proj w ↔ ∃ n : ℤ, w.re = scale ^ n * z.re ∧ w.im = scale ^ n * z.im)
  cuspRim : ∀ z : ℍ, Y ≤ z.im → (c.proj z ∈ K ↔ z.im = Y)
  funnelRim : ∀ z : ℍ, 0 ≤ z.re → (f.proj z ∈ K ↔ z.re = 0)
  separate : Disjoint (c.proj '' {z : ℍ | Y ≤ z.im}) (f.proj '' {z : ℍ | 0 ≤ z.re})
  decomp : K ∪ c.proj '' {z : ℍ | Y ≤ z.im} ∪ f.proj '' {z : ℍ | 0 ≤ z.re} = univ

variable {M : Type} [MetricSpace M]

def rho (S : Surface M) (p : M) : ℝ := Real.exp (-infDist p S.K)

def point (x y : ℝ) (hy : 0 < y) : ℍ := ⟨⟨x, y⟩, hy⟩

/-- Zero extension on the compactified collar. Only t ≥ 0 is geometric. -/
def collar (S : Surface M) (θ : Angle) (t : ℝ) : ℝ :=
  if h : 0 < t then
    rho S (S.c.proj (point (AddCircle.equivIco 1 0 θ).val (1/t) (one_div_pos.mpr h)))
  else 0

def chartRho (S : Surface M) (q : ℝ × ℝ) : ℝ := collar S q.1 q.2

def half : Set (ℝ × ℝ) := {q | 0 ≤ q.2}

def normalForm (Y : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ := Y • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The full differential in every lifted angular chart of the boundary circle.
Smoothness up to the boundary is expressed by a smooth extension on the strip. -/
theorem main : ∀ (M : Type) [MetricSpace M] (S : Surface M),
    (∀ z : ℍ, S.Y ≤ z.im →
      infDist (S.c.proj z) S.K = Real.log z.im - Real.log S.Y ∧
      collar S z.re (1/z.im) = rho S (S.c.proj z)) ∧
    (∀ θ : Angle, ∀ t : ℝ, 0 ≤ t → t ≤ 1/S.Y → collar S θ t = S.Y * t) ∧
    (∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      ∀ q ∈ half, q.2 ≤ 1/S.Y → chartRho S q = g q) ∧
    (∀ x : ℝ, chartRho S (x, 0) = 0 ∧
      HasFDerivWithinAt (chartRho S) (normalForm S.Y) half (x, 0) ∧
      fderivWithin ℝ (chartRho S) half (x, 0) ≠ 0) := by
  sorry

end
end OMA.S_mo_61737_c2
