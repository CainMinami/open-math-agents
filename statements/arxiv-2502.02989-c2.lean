-- corrects: arxiv-2502.02989
import Mathlib

/-!
Fractal curvatures and short-time asymptotics of heat content, https://arxiv.org/abs/2502.02989
Credit: @Harry-Jing

What the source asks. A. Rozanova-Pierrat, A. Teplyaev, S. Winter and M. Zaehle conjecture (abstract and
introduction) that, under appropriate assumptions, fractal curvatures and their scaling exponents emerge in the
short-time asymptotics of the heat content `N(t)` of a domain `Ω` with fractal boundary. For the leading term this is
de Gennes' hypothesis discussed there: `N(t)` behaves like the volume `μ(∂Ω, r)` of the interior Minkowski sausage at
`r` comparable to the diffusion length `√(D t)`, hence like `t ^ ((n - d) / 2)` when `∂Ω` has Minkowski dimension `d`.
The conjecture has no precise formulation in the paper and is open.

What this edition states: a PARTIAL answer, namely what the paper itself establishes towards the conjecture for an
arbitrary bounded open set in the model with equal diffusion constants (Section 3.2: `u_t = D Δu` on `ℝⁿ` with
`u(x, 0) = 1_Ω(x)`), completed by a matching lower bound.
 1. (Proposition 4 of the paper, upper bound, in the form of the display just before polar coordinates are used.)
    `N(t) ≤ ∫ π^(-n/2) exp(-|v|²) μ(∂Ω, |v| √(4Dt)) dv` for every `t > 0`. The paper integrates over
    `|v| ≤ t^(-δ)` and adds an exponentially small error; integrating over all `v` makes the error term unnecessary.
 2. (Not in the paper, whose Proposition 4 has a lower bound of another form; the short argument is ours.) If the cold
    side has volume density at least `κ` at every boundary point, then
    `N(t) ≥ κ π^(-n/2) exp(-4) μ(∂Ω, √(4Dt))` as soon as `√(4Dt) ≤ r₀`.
 3. (Proposition 5 of the paper, upper bound.) If `∂Ω` is `d`-dimensional Minkowski measurable relative to `Ω` with
    content `M`, then `N(t) ≤ c M (4Dt)^((n-d)/2) + o(t^((n-d)/2))`, where `c = Γ(n - d/2) / Γ(n/2)` is the value of
    `∫ π^(-n/2) exp(-|v|²) |v|^(n-d) dv`; and if moreover the density condition of part 2 holds, then `N(t)` is of
    exact order `t^((n-d)/2)`: the scaling exponent of the sausage volume is the one of the heat content.

Constant. In the paper's polar form of the two upper bounds the factor is written `1/√π`; the surface area of the unit
sphere gives `2/Γ(n/2)`, and this edition uses the corrected value. (With `1/√π` the bound would fail for a disc in
the plane, where `N(t)` is asymptotic to `length(∂Ω) √(Dt/π)`, as Lemma 2 of the paper says.)

What the earlier statement got wrong: it stated only Proposition 1, the remark that a limit of `μ(∂Ω, r) / r^(n-d)`
can be rescaled, and did not mention heat at all.

What is NOT covered: the conjecture itself for the curvatures of order `k < n` (only the sausage volume, which is the
case `k = n`, appears); the existence or value of the limit of `N(t) / t^((n-d)/2)`; different diffusion constants or a
resistive interface; the paper's results for `C³` or approximated domains and on fractal curvatures of tilings.

Conventions. `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with `n ≥ 1`, volumes are real numbers, `N(t)` is the heat that has
reached the cold medium `ℝⁿ \ closure Ω` at time `t`, as in the paper. The paper assumes `Ω` connected; this is not
needed. The density condition is satisfied for example by Lipschitz domains and by the von Koch snowflake domain.
-/

open Filter Set MeasureTheory Asymptotics
open scoped Topology Real

namespace OMA.S_arxiv_2502_02989_c2

/-- `μ(∂Ω, r)`: the volume of the interior Minkowski sausage of width `r`, that is of the set of points of `Ω` at
distance less than `r` from the boundary of `Ω`. -/
noncomputable def sausageVolume {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) : ℝ :=
  volume.real {x | x ∈ Ω ∧ Metric.infDist x (frontier Ω) < r}

/-- The heat kernel `G(x, y, t) = (4Dπt)^(-n/2) exp(-|x - y|² / (4Dt))` of `∂_t - D Δ` on `ℝⁿ`. -/
noncomputable def heatKernel {n : ℕ} (D t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (4 * D * π * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * D * t))

/-- The solution `u(x, t) = ∫ G(x, y, t) 1_Ω(y) dy` of `∂_t u = D Δu` on `ℝⁿ` with initial value `1_Ω`. -/
noncomputable def temperature {n : ℕ} (D : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∫ y, heatKernel D t x y * Ω.indicator (fun _ => (1 : ℝ)) y

/-- The heat content `N(t)`: the integral of `u(x, t)` over the initially cold medium `ℝⁿ \ closure Ω`. -/
noncomputable def heatContent {n : ℕ} (D : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) : ℝ :=
  ∫ x in (closure Ω)ᶜ, temperature D Ω x t

/-- The boundary of `Ω` is `d`-dimensional Minkowski measurable relative to `Ω`, with relative Minkowski content `M`:
`μ(∂Ω, r) / r^(n-d)` tends to the positive real number `M` as `r → 0+`. -/
def IsMinkowskiMeasurable {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (d M : ℝ) : Prop :=
  0 < M ∧ Tendsto (fun r : ℝ => sausageVolume Ω r / r ^ ((n : ℝ) - d)) (𝓝[>] 0) (𝓝 M)

/-- Exterior volume density: every ball of radius `r ≤ r₀` centred at a boundary point of `Ω` contains a part of the
cold medium of volume at least `κ rⁿ`. -/
def HasExteriorDensity {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (κ r₀ : ℝ) : Prop :=
  0 < κ ∧ 0 < r₀ ∧ ∀ z ∈ frontier Ω, ∀ r : ℝ, 0 < r → r ≤ r₀ →
    κ * r ^ n ≤ volume.real (Metric.ball z r \ closure Ω)

/-- Short-time heat content versus interior Minkowski sausage for an arbitrary bounded open set: the Gaussian-average
upper bound, the lower bound under exterior density, and for a Minkowski measurable boundary of dimension `d` the
explicit upper bound of order `t^((n-d)/2)` and, under exterior density, the exact order `t^((n-d)/2)`. -/
theorem main : ∀ {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (D : ℝ),
    1 ≤ n → IsOpen Ω → Bornology.IsBounded Ω → 0 < D →
    (∀ t : ℝ, 0 < t → heatContent D Ω t ≤
      ∫ v : EuclideanSpace ℝ (Fin n),
        π ^ (-(n : ℝ) / 2) * Real.exp (-‖v‖ ^ 2) * sausageVolume Ω (‖v‖ * √(4 * D * t))) ∧
    (∀ κ r₀ : ℝ, HasExteriorDensity Ω κ r₀ → ∀ t : ℝ, 0 < t → √(4 * D * t) ≤ r₀ →
      κ * π ^ (-(n : ℝ) / 2) * Real.exp (-4) * sausageVolume Ω (√(4 * D * t)) ≤ heatContent D Ω t) ∧
    (∀ d M : ℝ, (n : ℝ) - 1 ≤ d → d < n → IsMinkowskiMeasurable Ω d M →
      (∃ e : ℝ → ℝ, e =o[𝓝[>] 0] (fun t : ℝ => t ^ (((n : ℝ) - d) / 2)) ∧
        ∀ t : ℝ, 0 < t → heatContent D Ω t ≤
          Real.Gamma (n - d / 2) / Real.Gamma (n / 2) * M * (4 * D * t) ^ (((n : ℝ) - d) / 2) + e t) ∧
      ((∃ κ r₀ : ℝ, HasExteriorDensity Ω κ r₀) →
        (fun t : ℝ => heatContent D Ω t) =Θ[𝓝[>] 0] (fun t : ℝ => t ^ (((n : ℝ) - d) / 2)))) := by
  sorry

end OMA.S_arxiv_2502_02989_c2
