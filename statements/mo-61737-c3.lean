-- corrects: mo-61737-c2
import Mathlib

/-!
# Boundary defining functions for hyperbolic surfaces

Source: https://mathoverflow.net/questions/61737

The cusp distance and collar calculation come from mo-61737-c2. The added model calculation
uses the compactified cylinder with boundary circles in the coordinates x at the funnel and
t = 1/x at the cusp. Angular charts lift to real coordinates modulo integer translations.
Inversion fixes the angle and identifies the two smooth collars. Its pullback of the funnel
defining function extends as t, with differential dt at t = 0. The metric pulls back to
dt²/t² + t² dθ². The rescaled cusp metric degenerates in the angular direction at t = 0.
The slice length and tail area both shrink to zero. The surface calculation also distinguishes
this collar from the one-point conformal filling, where ρ is continuous and fails to be
differentiable at the added point.
-/

namespace OMA.S_mo_61737_c3

open Set Metric Filter Topology
open scoped UpperHalfPlane ContDiff
noncomputable section

structure HyperbolicCover (M : Type) [MetricSpace M] where
  proj : ℍ → M
  covering : IsCoveringMap proj
  localIso : ∀ z : ℍ, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ ball z ε, ∀ v ∈ ball z ε, dist (proj u) (proj v) = dist u v
  short : ∀ z w, dist (proj z) (proj w) ≤ dist z w
  liftMin : ∀ (z : ℍ) (p : M), ∃ w : ℍ, proj w = p ∧ dist z w = dist (proj z) p

/-- The angular circle, with parabolic period normalized to one. -/
abbrev Angle := AddCircle (1 : ℝ)

/-- Cusp and funnel quotients attached to a compact core along their rims. -/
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

def cuspPoint (S : Surface M) (θ : Angle) (t : ℝ) (ht : 0 < t) : M :=
  S.c.proj (point (AddCircle.equivIco 1 0 θ).val (1 / t) (one_div_pos.mpr ht))

def collar (S : Surface M) (θ : Angle) (t : ℝ) : ℝ :=
  if h : 0 < t then rho S (cuspPoint S θ t h) else 0

def chartRho (S : Surface M) (q : ℝ × ℝ) : ℝ := collar S q.1 q.2

def half : Set (ℝ × ℝ) := {q | 0 ≤ q.2}

def normalForm (c : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ := c • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Inverse lift of the punctured-disk coordinate exp(2π i z). -/
def diskLift (w : ℂ) (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) : ℍ :=
  point (Complex.arg w / (2 * Real.pi)) (-Real.log ‖w‖ / (2 * Real.pi))
    (div_pos (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hw0) hw1)) Real.two_pi_pos)

def diskRho (S : Surface M) (w : ℂ) : ℝ :=
  if h : w ≠ 0 ∧ ‖w‖ < 1 then
    rho S (S.c.proj (diskLift w h.1 h.2))
  else 0

/-- Funnel coordinates use s = tan(α/2), with the core rim at s = 1. -/
def funnelPoint (S : Surface M) (φ : Angle) (s : ℝ) (hs : 0 < s) : M :=
  let R : ℝ := S.scale ^ (AddCircle.equivIco 1 0 φ).val
  let u : ℝ := R * ((1 - s ^ 2) / (1 + s ^ 2))
  let y : ℝ := R * (2 * s / (1 + s ^ 2))
  S.f.proj (point u y (mul_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one S.expanding) _)
    (div_pos (mul_pos two_pos hs) (by positivity))))

def funnelCollar (S : Surface M) (φ : Angle) (s : ℝ) : ℝ :=
  if h : 0 < s then rho S (funnelPoint S φ s h) else 0

def funnelChartRho (S : Surface M) (q : ℝ × ℝ) : ℝ := funnelCollar S q.1 q.2

/-! ### Model `(0, ∞) × S¹` with metric `g = (dx² + dθ²)/x²` -/

def modelHalf : Set (ℝ × ℝ) := {p | 0 ≤ p.1}

def modelOpen : Set (ℝ × ℝ) := {p | 0 < p.1}

def radialForm : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ

def modelMetric (x : ℝ) (v w : ℝ × ℝ) : ℝ :=
  (v.1 * w.1 + v.2 * w.2) / x ^ 2

def modelInv (p : ℝ × ℝ) : ℝ × ℝ := (1 / p.1, p.2)

def modelInvDeriv (t : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((-(1 / t ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

def modelFunnelBdf (p : ℝ × ℝ) : ℝ := p.1

def modelInvBdf (p : ℝ × ℝ) : ℝ := 1 / p.1

/-- Express 1/x in the cusp collar using x = 1/t, and extend it by zero at t = 0. -/
def modelCuspBdfChart (q : ℝ × ℝ) : ℝ :=
  if 0 < q.1 then modelInvBdf (modelInv q) else 0

def cuspChartMetric (q : ℝ × ℝ) (v w : ℝ × ℝ) : ℝ :=
  modelMetric (modelInv q).1 (fderiv ℝ modelInv q v) (fderiv ℝ modelInv q w)

def rescaledFunnelMetric (v w : ℝ × ℝ) : ℝ := v.1 * w.1 + v.2 * w.2

def rescaledCuspMetric (q : ℝ × ℝ) (v w : ℝ × ℝ) : ℝ := v.1 * w.1 + q.1 ^ 4 * (v.2 * w.2)

def sliceLength (x : ℝ) : ℝ :=
  ∫ _θ in (0 : ℝ)..1, Real.sqrt (modelMetric x (0, 1) (0, 1))

def stripArea (a b : ℝ) : ℝ :=
  ∫ x in a..b, Real.sqrt
    (modelMetric x (1, 0) (1, 0) * modelMetric x (0, 1) (0, 1) - modelMetric x (1, 0) (0, 1) ^ 2)

theorem main :
    (∀ (M : Type) [MetricSpace M] (S : Surface M),
      -- (1a) Exact cusp distance, `ρ = Y / y`, and vanishing of the naive `y`-derivative
      (∀ z : ℍ, S.Y ≤ z.im →
        infDist (S.c.proj z) S.K = Real.log z.im - Real.log S.Y ∧
        rho S (S.c.proj z) = S.Y / z.im ∧
        collar S z.re (1 / z.im) = rho S (S.c.proj z)) ∧
      ((∀ y : ℝ, S.Y ≤ y → HasDerivAt (fun u : ℝ => S.Y / u) (-S.Y / y ^ 2) y) ∧
        Tendsto (fun y : ℝ => -S.Y / y ^ 2) atTop (𝓝 0)) ∧
      -- (1b) Smooth circle compactification `t = 1/y` of the cusp and exact boundary differential
      (∀ θ : Angle, ∀ t : ℝ, 0 ≤ t → t ≤ 1 / S.Y → collar S θ t = S.Y * t) ∧
      (∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
        ∀ q ∈ half, q.2 ≤ 1 / S.Y → chartRho S q = g q) ∧
      (∀ x : ℝ, chartRho S (x, 0) = 0 ∧
        HasFDerivWithinAt (chartRho S) (normalForm S.Y) half (x, 0) ∧
        fderivWithin ℝ (chartRho S) half (x, 0) ≠ 0) ∧
      -- (1c) Failure of the one-point conformal compactification `w = exp(2π i z)` at `w = 0`
      ((∀ w : ℂ, ∀ hw0 : w ≠ 0, ∀ hw1 : ‖w‖ < 1,
          Complex.exp (2 * Real.pi * Complex.I * (diskLift w hw0 hw1 : ℂ)) = w) ∧
        (∀ w : ℂ, 0 < ‖w‖ → ‖w‖ ≤ Real.exp (-(2 * Real.pi * S.Y)) →
          diskRho S w = 2 * Real.pi * S.Y / (-Real.log ‖w‖)) ∧
        ContinuousAt (diskRho S) 0 ∧
        ¬ DifferentiableAt ℝ (diskRho S) 0) ∧
      -- (1d) Funnel boundary defining function on `F`
      ((∀ z : ℍ, 0 ≤ z.re →
          infDist (S.f.proj z) S.K = Real.arsinh (z.re / z.im) ∧
          rho S (S.f.proj z) = z.im / (Real.sqrt (z.re ^ 2 + z.im ^ 2) + z.re) ∧
          funnelCollar S (Real.log (Real.sqrt (z.re ^ 2 + z.im ^ 2)) / Real.log S.scale)
            (z.im / (Real.sqrt (z.re ^ 2 + z.im ^ 2) + z.re)) = rho S (S.f.proj z)) ∧
        (∀ φ : Angle, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → funnelCollar S φ s = s) ∧
        (∀ x : ℝ, funnelChartRho S (x, 0) = 0 ∧
          HasFDerivWithinAt (funnelChartRho S) (normalForm 1) half (x, 0) ∧
          fderivWithin ℝ (funnelChartRho S) half (x, 0) ≠ 0)) ∧
      -- (1e) Geometric contrast on `M` — collapsing cusp circle vs diverging funnel circle
      ((∀ θ₁ θ₂ : Angle,
          (∀ t : ℝ, ∀ ht : 0 < t, t ≤ 1 / S.Y →
            dist (cuspPoint S θ₁ t ht) (cuspPoint S θ₂ t ht) ≤ t / 2) ∧
          Tendsto (fun t : ℝ => if h : 0 < t then dist (cuspPoint S θ₁ t h) (cuspPoint S θ₂ t h) else 0)
            (𝓝[>] 0) (𝓝 0)) ∧
        (∀ φ₁ φ₂ : Angle, φ₁ ≠ φ₂ →
          Tendsto (fun s : ℝ => if h : 0 < s then dist (funnelPoint S φ₁ s h) (funnelPoint S φ₂ s h) else 0)
            (𝓝[>] 0) atTop))) ∧
    -- (2a) Model `(0, ∞) × S¹` — smooth inversion `Φ(x, θ) = (1/x, θ)` and `1/x` as a cusp BDF
    (ContDiffOn ℝ ∞ modelInv modelOpen ∧
      (∀ p ∈ modelOpen, modelInv p ∈ modelOpen ∧ modelInv (modelInv p) = p) ∧
      (∀ p ∈ modelOpen, modelInvBdf p = modelFunnelBdf (modelInv p)) ∧
      (∀ θ : ℝ, modelFunnelBdf (0, θ) = 0 ∧
        HasFDerivWithinAt modelFunnelBdf radialForm modelHalf (0, θ) ∧
        fderivWithin ℝ modelFunnelBdf modelHalf (0, θ) ≠ 0) ∧
      (∀ q ∈ modelHalf, modelCuspBdfChart q = q.1) ∧
      (∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ q ∈ modelHalf, modelCuspBdfChart q = g q) ∧
      (∀ θ : ℝ, modelCuspBdfChart (0, θ) = 0 ∧
        HasFDerivWithinAt modelCuspBdfChart radialForm modelHalf (0, θ) ∧
        fderivWithin ℝ modelCuspBdfChart modelHalf (0, θ) ≠ 0)) ∧
    -- (2b) Metric pullback `Φ* g = dt²/t² + t² dθ²` and conformal rescaling comparison
    ((∀ q ∈ modelOpen,
        HasFDerivAt modelInv (modelInvDeriv q.1) q ∧
        ∀ v w : ℝ × ℝ, cuspChartMetric q v w = v.1 * w.1 / q.1 ^ 2 + q.1 ^ 2 * (v.2 * w.2)) ∧
      (∀ q ∈ modelOpen, q.1 ≠ 1 → cuspChartMetric q (0, 1) (0, 1) ≠ modelMetric q.1 (0, 1) (0, 1)) ∧
      ((∀ x : ℝ, 0 < x → ∀ v w : ℝ × ℝ, x ^ 2 * modelMetric x v w = rescaledFunnelMetric v w) ∧
        (∀ v : ℝ × ℝ, v ≠ 0 → 0 < rescaledFunnelMetric v v)) ∧
      ((∀ q ∈ modelOpen, ∀ v w : ℝ × ℝ,
          q.1 ^ 2 * cuspChartMetric q v w = rescaledCuspMetric q v w) ∧
        (∀ v w : ℝ × ℝ, ContDiff ℝ ∞ (fun q : ℝ × ℝ => rescaledCuspMetric q v w)) ∧
        (∀ θ : ℝ, ∀ w : ℝ × ℝ, rescaledCuspMetric (0, θ) (0, 1) w = 0) ∧
        (∀ θ : ℝ, rescaledCuspMetric (0, θ) (1, 0) (1, 0) = 1) ∧
        (∀ θ : ℝ,
          Tendsto (fun t : ℝ => t ^ 2 * cuspChartMetric (t, θ) (0, 1) (0, 1)) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun t : ℝ => t ^ 2 * cuspChartMetric (t, θ) (1, 0) (1, 0)) (𝓝[>] 0) (𝓝 1)))) ∧
    -- (2c) Infinitely small circle — horocycle circumference and hyperbolic area
    ((∀ x : ℝ, 0 < x → sliceLength x = 1 / x) ∧
      Tendsto sliceLength atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => sliceLength (1 / t)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto sliceLength (𝓝[>] 0) atTop ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → stripArea a b = 1 / a - 1 / b) ∧
      (∀ X : ℝ, 0 < X → Tendsto (fun b : ℝ => stripArea X b) atTop (𝓝 (1 / X))) ∧
      (∀ X : ℝ, 0 < X → Tendsto (fun a : ℝ => stripArea a X) (𝓝[>] 0) atTop)) := by
  sorry

end
end OMA.S_mo_61737_c3
