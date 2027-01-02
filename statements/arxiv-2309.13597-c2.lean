-- corrects: arxiv-2309.13597
import Mathlib

/-!
On the Kolmogorov equation associated with Volterra equations and fractional Brownian motion,
https://arxiv.org/abs/2309.13597 (Alessandro Bondi, Franco Flandoli)

Open problem of the paper (Section 5): analyse the mild formulation (88) of the Kolmogorov equation for
SPDEs driven by the noise `σ(t) dW`, `σ(t) = k₂(· - t) 1_{t < ·}`, `k₂(u) = u^(α-1) / Γ(α)`, `α ∈ (1/2, 1)`.
Solving (88) by a fixed point rests on a gradient estimate for the transition operators `R_T(t, s)` in
the direction of the drift. Section 5.1 shows that for the two natural drifts, of direction
`σ(T - t)` and `1_{(T-t, T)}`, this direction is not in `Range (Q_T(t, s))`. The paper says that the less
restrictive condition "in `Range (Q_T(t, s)^(1/2))`" would also give the derivative, and leaves it aside
as more difficult.

Partial answer (negative): `main` says that the weaker condition fails too. For every
`α ∈ (1/2, 1)`, `0 ≤ s < t ≤ T` and `c ≠ 0`, neither `c σ(T - t)` nor `c 1_{(T-t, T)}` lies in
`Range (Q_T(t, s)^(1/2))`. So the Cameron-Martin route to the gradient estimate is closed for these two
drifts. The mild equation itself stays open: nothing is proved here about other drifts, about
existence, uniqueness or regularity of its solutions, or about other methods.

Modelling: dimension `d = 1`, `H = L²(0, T)`. The covariance is `Q = ∫_{T-t}^{T-s} σ(τ) σ(τ)^* dτ`, so
`⟨Q v, v⟩ = ∫_{T-t}^{T-s} ⟨σ(τ), v⟩² dτ`, which is `covForm`. Membership of `f` in `Range (Q^(1/2))` is
written by the standard criterion (Douglas' lemma): there is `C` with `⟨f, v⟩² ≤ C ⟨Q v, v⟩` for all
`v ∈ H`. The equivalence with the operator range is not formalized.
The parent stated only an `L^p` bound and an `L²` norm of `k₂`, not the mild equation or its obstruction.
We did not check whether this case is in the literature.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2309_13597_c2

open MeasureTheory

/-- The noise coefficient `σ(τ) ∈ L²(0, T)`: `σ(τ)(ξ) = (ξ - τ)^(α-1) / Γ(α)` for `ξ > τ`, else `0`. -/
noncomputable def sigma (α τ ξ : ℝ) : ℝ :=
  if τ < ξ then (ξ - τ) ^ (α - 1) / Real.Gamma α else 0

/-- The scalar product of `L²(0, T)`. -/
noncomputable def ip (T : ℝ) (f v : ℝ → ℝ) : ℝ := ∫ ξ in (0 : ℝ)..T, f ξ * v ξ

/-- `⟨Q_T(t, s) v, v⟩ = ∫_{T-t}^{T-s} ⟨σ(τ), v⟩² dτ`. -/
noncomputable def covForm (α T t s : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ τ in (T - t)..(T - s), (ip T (sigma α τ) v) ^ 2

/-- `f ∈ Range (Q_T(t, s)^(1/2))`, written by Douglas' criterion. -/
def InRangeSqrtCov (α T t s : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ v : ℝ → ℝ, MemLp v 2 (volume.restrict (Set.Ioo 0 T)) →
    (ip T f v) ^ 2 ≤ C * covForm α T t s v

theorem main : ∀ α T t s c : ℝ, 1 / 2 < α → α < 1 → 0 ≤ s → s < t → t ≤ T → c ≠ 0 →
    ¬ InRangeSqrtCov α T t s (fun ξ => c * sigma α (T - t) ξ) ∧
    ¬ InRangeSqrtCov α T t s (fun ξ => c * (Set.Ioo (T - t) T).indicator 1 ξ) := by sorry

end OMA.S_arxiv_2309_13597_c2
