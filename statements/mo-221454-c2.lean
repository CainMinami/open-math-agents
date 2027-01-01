-- corrects: mo-221454
import Mathlib

open scoped ContDiff

/-!
MathOverflow 221454. We use one-sided smoothness on [0,a) and a smooth ambient
representative along the sphere. The tip is described in normal polar coordinates, allowing a smooth
reparametrization of the unit directions. The distance condition identifies the
level spheres (and hence the open balls) in this chart.

For n > 0 the test below uses only f and the scale c. Writing R = ‖x‖, test
smoothness of ((c f(R)/R)² - 1) (1 - x₀²/R²), extended by zero.
A single fixed axis suffices by orthogonal invariance and polarization.
-/

namespace OMA.S_mo_221454_c2

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev Form (n : ℕ) := E n →L[ℝ] E n →L[ℝ] ℝ

def sphere (n : ℕ) : Set (E n) := Metric.sphere 0 1

def angularChange {n : ℕ} (φ ψ : E n → E n) : Prop :=
  ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧
  Set.MapsTo φ (sphere n) (sphere n) ∧ Set.MapsTo ψ (sphere n) (sphere n) ∧
  Set.InvOn ψ φ (sphere n) (sphere n)

noncomputable def tangentPart {n : ℕ} (θ u : E n) : E n :=
  u - inner ℝ θ u • θ

noncomputable def angularPullback {n : ℕ} (g : E n → Form n)
    (φ : E n → E n) (θ u v : E n) : ℝ :=
  g (φ θ) (fderiv ℝ φ θ u) (fderiv ℝ φ θ v)

noncomputable def polarForm {n : ℕ} (f : ℝ → ℝ) (g : E n → Form n)
    (φ : E n → E n) (x u v : E n) : ℝ :=
  let θ := ‖x‖⁻¹ • x
  inner ℝ θ u * inner ℝ θ v +
    (f ‖x‖ / ‖x‖)^2 * angularPullback g φ θ (tangentPart θ u) (tangentPart θ v)

noncomputable def pathLength {n : ℕ} (G : E n → Form n) (γ : ℝ → E n) : ℝ :=
  ∫ s in (0 : ℝ)..1, Real.sqrt (G (γ s) (deriv γ s) (deriv γ s))

def hasSmoothTip (a : ℝ) {n : ℕ} (f : ℝ → ℝ) (g : E n → Form n) : Prop :=
  ∃ (φ ψ : E n → E n) (G : E n → Form n),
    angularChange φ ψ ∧ ContDiffOn ℝ ∞ G (Metric.ball 0 a) ∧
    (∀ x ∈ Metric.ball 0 a, (∀ u v, G x u v = G x v u) ∧
      (∀ u, u ≠ 0 → 0 < G x u u)) ∧
    (∀ x ∈ Metric.ball 0 a, x ≠ 0 → ∀ u v, G x u v = polarForm f g φ x u v) ∧
    (∀ x ∈ Metric.ball 0 a,
      IsLeast {d | ∃ γ : ℝ → E n, ContDiff ℝ 1 γ ∧ γ 0 = 0 ∧ γ 1 = x ∧
        Set.MapsTo γ (Set.Icc 0 1) (Metric.ball 0 a) ∧ d = pathLength G γ} ‖x‖)

noncomputable def axisTest (n : ℕ) (f : ℝ → ℝ) (c : ℝ) (x : E n) : ℝ :=
  let e : E n := EuclideanSpace.single 0 1
  ((c * (f ‖x‖ / ‖x‖)) ^ 2 - 1) / ‖x‖ ^ 2 * (‖x‖ ^ 2 - inner ℝ x e ^ 2)

theorem main :
    ∀ (n : ℕ) (a : ℝ) (f : ℝ → ℝ) (g : E n → Form n),
      0 < a → ContDiffOn ℝ ∞ f (Set.Ico 0 a) → f 0 = 0 →
      (∀ t ∈ Set.Ioo 0 a, 0 < f t) →
      (∀ θ ∈ sphere n, ContDiffAt ℝ ∞ g θ) →
      (∀ θ ∈ sphere n, ∀ u v, g θ u v = g θ v u) →
      (∀ θ ∈ sphere n, ∀ u, inner ℝ θ u = 0 → u ≠ 0 → 0 < g θ u u) →
      (hasSmoothTip a f g ↔
        n = 0 ∨
          ∃ (φ ψ : E n → E n) (c : ℝ),
            angularChange φ ψ ∧ 0 < c ∧ c * derivWithin f (Set.Ico 0 a) 0 = 1 ∧
            ContDiffOn ℝ ∞ (axisTest n f c) (Metric.ball 0 a) ∧
            ∀ θ ∈ sphere n, ∀ u v, inner ℝ θ u = 0 → inner ℝ θ v = 0 →
              angularPullback g φ θ u v = c^2 * inner ℝ u v) := by
  sorry

end OMA.S_mo_221454_c2

