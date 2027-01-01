-- corrects: arxiv-2411.09113
import Mathlib

/-!
# Convergence rates of Landweber-type methods for inverse problems in Banach spaces (arXiv:2411.09113)

Source: `https://arxiv.org/abs/2411.09113` (Qinian Jin, *Convergence rates of Landweber-type
methods for inverse problems in Banach spaces*, Section 2 and Section 3).

The parent statement `statements/arxiv-2411.09113.lean` (no `Credit:` line) states only
Lemma 3.6 (`Land:lem3`), an elementary discrete square-root Gronwall inequality quoted from
earlier work and used as a helper step in the proof of Lemma 3.7. The open review flag
(2026-12-13) notes that proving this auxiliary inequality does not address the paper's actual
subject: convergence rates for Landweber-type methods in Banach spaces under a priori stopping
rules and the discrepancy principle.

What is stated here (`main`, all conjuncts):
- (0) Parent statement (`Lemma 3.6`, `Land:lem3`) verbatim.
- (1) Section 2 Bregman-distance identities (`(Land.20)`, `(Land.24)`, `(Land.27)`) directly from
  strong convexity (`Assumption 1`, `ass0`): three-point identity, quadratic lower bound
  `σ * ‖x̄ - x‖^2 ≤ D_R^ξ(x̄, x)`, and dual quadratic upper bound
  `D_R^{ξ₂}(x₁, x₂) ≤ (1 / (4σ)) * ‖ξ₂ - ξ₁‖^2`.
- (2) Range-invariance implies tangential cone condition (`Assumption 3`, `ass1.5`, implies
  `Assumption 2(iii)` on `B_{2ρ}(x₀)` with `η = 6 κ₀ ρ / (1 - 3 κ₀ ρ)` when `9 κ₀ ρ < 1`).
  (The prose after `Assumption 3` states `5 κ₀ ρ / (1 - 8 κ₀ ρ)` for `8 κ₀ ρ < 1`; using the
  direct triangle-inequality bound `‖x - x_dag‖ < 3ρ` gives the unconditional bound stated here.)
- (3) `Lemma 3.4` (`Land:lem1`): stability `x_k^δ ∈ B_{2ρ}(x₀)` and one-step Bregman descent
  `Δ_{k+1}^δ - Δ_k^δ ≤ -c₀ γ_k^δ ‖F(x_k^δ) - y^δ‖^2 + c₁ δ^2` for `0 ≤ k < k̂_δ` when
  `c₁ δ^2 k̂_δ < σ ρ^2 / 2`.
- (4) `Lemma 3.5` (`Land:lem2`): dual-variable recursion under `Assumption 3` and the benchmark
  source condition `ξ^† = ξ₀ + F'(x^†)^* λ^† ∈ ∂R(x^†)` (`(sc0)`), for the explicit dual sequence
  `λ₀ = 0`, `λ_{k+1} = λ_k - γ_k Q_{x_k}^* (F(x_k) - y^δ)` satisfying
  `ξ_k = ξ₀ + F'(x^†)^* λ_k`.
- (5) `Lemma 3.7` (`Land:lem4`): uniform boundedness `‖λ_k^δ - λ^†‖ ≤ C` for `0 ≤ k ≤ k̂_δ` and
  `0 < δ ≤ δ̄` when `k̂_δ = ⌊c / δ⌋`.
- (6) `Theorem 3.8` (`Land:thm1`): a priori convergence rates `Δ_{k̂_δ}^δ ≤ C δ` and
  `‖x_{k̂_δ}^δ - x^†‖ ≤ C √δ` for `0 < δ ≤ δ̄` when `k̂_δ = ⌊c / δ⌋`.
- (7) `Lemma 3.11` (`Land:lem5`): finite termination of the discrepancy principle `(DP0)`,
  stability `x_k^δ ∈ B_{2ρ}(x₀)`, and monotone descent
  `Δ_{k+1}^δ - Δ_k^δ ≤ -c₅ γ_k^δ ‖F(x_k^δ) - y^δ‖^2` for `0 ≤ k < k_δ`.
- (8) `Theorem 3.12` (`Land:thm2`): discrepancy-principle convergence rates `Δ_{k_δ}^δ ≤ C δ` and
  `‖x_{k_δ}^δ - x^†‖ ≤ C √δ` for all `δ > 0`.
- (9) `Corollary 3.13` (`Land:cor1`): specialization of `Theorem 3.12` to constant step sizes
  `γ_k^δ = γ / L^2` and capped minimal-error step sizes
  `γ_k^δ = min {γ ‖r_k^δ‖^2 / ‖F'(x_k^δ)^* r_k^δ‖^2, γ̄}` (also covering `Remark 3.9(i)-(ii)`).
- (10) `Theorem 3.14` (`Land:thm3`): finite termination of `(DP0)` and convergence rates
  `Δ_{k_δ}^δ ≤ C δ` and `‖x_{k_δ}^δ - x^†‖ ≤ C √δ` for all `δ > 0` under the adaptive rule
  `(gamma3)` (extended after stopping as in `Remark 3.9(iii)`).

Conventions mapped to Mathlib:
- `X` is a real Banach space (`[NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]`) and
  `Y` is a real Hilbert space (`[NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]`).
- A proper strongly convex functional `R : X → (-∞, ∞]` is represented by its convex effective
  domain `dom : Set X` and finite restriction `R : X → ℝ`, with subdifferential
  `IsSubgrad dom R x ξ := x ∈ dom ∧ ∀ x̄ ∈ dom, R x + ξ (x̄ - x) ≤ R x̄` and Bregman distance
  `bregman R x ξ x̄ := R x̄ - R x - ξ (x̄ - x)`.
- The dual adjoint `T^* : Y →L[ℝ] StrongDual ℝ X` of `T : X →L[ℝ] Y` is `dualAdj T`, given by
  `dualAdj T r v = ⟪r, T v⟫_ℝ`.
- The step-size condition `(gamma)` is written division-free as
  `γ_lo ≤ γ k ∧ γ k ≤ γ_bar ∧ γ k * ‖dualAdj (F' (x k)) (F (x k) - yδ)‖^2 ≤ γ_c * ‖F (x k) - yδ‖^2`,
  which avoids `0 / 0` when `F'(x_k)^* (F(x_k) - y^δ) = 0`.
- Iterate sequences `(x, ξ, γ)` satisfying `IsLandweberIter` are quantified directly (existence
  and uniqueness of the primal subproblem minimizer from `dom (∂R^*) = X^*` is not assumed or
  re-proved; uniqueness follows directly from `IsSubgrad` and strong convexity).
- Universe parameters are fixed to `Type 0` so `main` stays universe-monomorphic.

Credit: @yhay81.

Not covered:
- `Theorem 3.1` (`Land.thm0`): convergence without source conditions under the discrepancy
  principle (and identification `x^* = x^†` under range inclusion).
- `Examples 3.2` and `3.3`: concrete choices of `R` (total variation, Boltzmann-Shannon entropy)
  and the nonlinear Neumann elliptic PDE example verifying `Assumption 3`.
- `Section 4` (`Assumption 4`, `Lemma 4.1`, `Lemma 4.2`, `Theorem 4.3` Robbins-Siegmund,
  `Theorem 4.4`): almost sure convergence rate of stochastic mirror descent.
- `Section 5`: numerical experiments.
- Note on prose details in `arXiv:2411.09113`: `Lemma 3.7` writes `c₁ δ^2 k̂_δ ≤ σ ρ^2 / 2`
  while invoking `Lemma 3.4` (which requires strict `<`); our proof chooses `δ̄` strictly smaller.
  `Theorem 3.14` and `Corollary 3.13` assume `L > 0` for the lower bound `γ / L^2` (for `L = 0`,
  `F' = 0` on `B_{2ρ}(x₀)` and `γ_k = γ̄`). `Lemma 3.4` and `Lemma 3.11` work with the open ball
  `Metric.ball x₀ (2 * ρ)`.
-/

namespace OMA.S_arxiv_2411_09113_c2

/-- Dual adjoint `T^* : Y →L[ℝ] StrongDual ℝ X` of `T : X →L[ℝ] Y` for a real Banach space `X`
and a real Hilbert space `Y`: `(dualAdj T r) v = ⟪r, T v⟫_ℝ`. -/
noncomputable def dualAdj {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (T : X →L[ℝ] Y) : Y →L[ℝ] StrongDual ℝ X :=
  ((ContinuousLinearMap.compL ℝ X Y ℝ).flip T).comp (innerSL ℝ)

/-- `ξ ∈ ∂R(x)` for `R` with effective domain `dom`. -/
def IsSubgrad {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (dom : Set X) (R : X → ℝ) (x : X) (ξ : StrongDual ℝ X) : Prop :=
  x ∈ dom ∧ ∀ xbar ∈ dom, R x + ξ (xbar - x) ≤ R xbar

/-- Bregman distance `D_R^ξ(xbar, x) := R xbar - R x - ξ (xbar - x)`. -/
def bregman {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : X → ℝ) (x : X) (ξ : StrongDual ℝ X) (xbar : X) : ℝ :=
  R xbar - R x - ξ (xbar - x)

/-- Strong convexity of `(dom, R)` with modulus `σ > 0` (`Assumption 1`, `ass0`). -/
def IsStronglyConvexOn {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (dom : Set X) (R : X → ℝ) (σ : ℝ) : Prop :=
  0 < σ ∧ Convex ℝ dom ∧
  ∀ xbar ∈ dom, ∀ x ∈ dom, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    R (t • xbar + (1 - t) • x) + σ * t * (1 - t) * ‖xbar - x‖ ^ 2 ≤
      t * R xbar + (1 - t) * R x

/-- Landweber-type iteration `(Land)` with step sizes `γ`. -/
def IsLandweberIter {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
    (x0 : X) (ξ0 : StrongDual ℝ X) (yδ : Y)
    (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (γ : ℕ → ℝ) : Prop :=
  x 0 = x0 ∧ ξ 0 = ξ0 ∧
  (∀ k, ξ (k + 1) = ξ k - γ k • dualAdj (F' (x k)) (F (x k) - yδ)) ∧
  (∀ k, IsSubgrad dom R (x k) (ξ k))

/-- Regularity assumptions on `F` around `x0` and `xdag` (`Assumption 2`, `ass1`). -/
def HasAss1 {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
    (x0 : X) (ξ0 : StrongDual ℝ X) (xdag : X) (y : Y)
    (σ ρ L η : ℝ) : Prop :=
  0 < ρ ∧ 0 ≤ L ∧ 0 ≤ η ∧ η < 1 ∧
  xdag ∈ dom ∧ F xdag = y ∧
  bregman R x0 ξ0 xdag ≤ σ * ρ ^ 2 / 2 ∧
  (∀ x ∈ Metric.ball x0 (2 * ρ), HasFDerivAt F (F' x) x ∧ ‖F' x‖ ≤ L) ∧
  (∀ x1 ∈ Metric.ball x0 (2 * ρ), ∀ x2 ∈ Metric.ball x0 (2 * ρ),
    ‖F x1 - F x2 - F' x2 (x1 - x2)‖ ≤ η * ‖F x1 - F x2‖)

/-- Range-invariance condition (`Assumption 3`, `ass1.5`). -/
def HasAss15 {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (F' : X → X →L[ℝ] Y) (x0 xdag : X) (ρ κ0 : ℝ) (Q : X → Y →L[ℝ] Y) : Prop :=
  0 ≤ κ0 ∧
  ∀ x ∈ Metric.ball x0 (2 * ρ),
    F' x = (Q x).comp (F' xdag) ∧
    ‖ContinuousLinearMap.id ℝ Y - Q x‖ ≤ κ0 * ‖x - xdag‖

/-- Benchmark source condition `(sc0)`. -/
def HasSourceCond {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (dom : Set X) (R : X → ℝ) (F' : X → X →L[ℝ] Y)
    (ξ0 : StrongDual ℝ X) (xdag : X) (lamdag : Y) : Prop :=
  IsSubgrad dom R xdag (ξ0 + dualAdj (F' xdag) lamdag)

/-- Division-free step-size bounds `(gamma)`. -/
def StepBounds {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F : X → Y) (F' : X → X →L[ℝ] Y) (yδ : Y)
    (x : ℕ → X) (γ : ℕ → ℝ) (γlo γc γbar : ℝ) (k : ℕ) : Prop :=
  γlo ≤ γ k ∧ γ k ≤ γbar ∧
  γ k * ‖dualAdj (F' (x k)) (F (x k) - yδ)‖ ^ 2 ≤ γc * ‖F (x k) - yδ‖ ^ 2

/-- Discrepancy principle `(DP0)` with stopping index `kd`. -/
def IsDPStop {X Y : Type} [NormedAddCommGroup Y]
    (F : X → Y) (yδ : Y) (τ δ : ℝ) (x : ℕ → X) (kd : ℕ) : Prop :=
  ‖F (x kd) - yδ‖ ≤ τ * δ ∧ ∀ k < kd, τ * δ < ‖F (x k) - yδ‖

/-- Adaptive step size of `Remark 3.9(ii)` / `Corollary 3.13(ii)`, guarding zero denominator. -/
noncomputable def minErrStep {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F : X → Y) (F' : X → X →L[ℝ] Y) (yδ : Y)
    (γc γbar : ℝ) (xk : X) : ℝ :=
  open scoped Classical in
  let r := F xk - yδ
  let g := dualAdj (F' xk) r
  if g = 0 then γbar else min (γc * ‖r‖ ^ 2 / ‖g‖ ^ 2) γbar

/-- Adaptive step size of `Theorem 3.14` / `Remark 3.9(iii)`, guarding zero denominator. -/
noncomputable def adaptiveStep {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F : X → Y) (F' : X → X →L[ℝ] Y) (yδ : Y)
    (γ0 γbar η τ L δ : ℝ) (xk : X) : ℝ :=
  open scoped Classical in
  let r := F xk - yδ
  if τ * δ < ‖r‖ then
    let g := dualAdj (F' xk) r
    if g = 0 then γbar
    else min (γ0 * ((1 - η) * ‖r‖ - (1 + η) * δ) * ‖r‖ / ‖g‖ ^ 2) γbar
  else min (γ0 * (1 - η) / L ^ 2) γbar

/-- Combined formalization of the parent discrete Gronwall lemma and Section 2–3 convergence-rate
theory of `arXiv:2411.09113`. -/
theorem main :
    -- (0) Parent statement verbatim (Lemma 3.6)
    (∀ (a b : ℕ → ℝ) (c : ℝ), (∀ k, 0 ≤ a k) → (∀ k, 0 ≤ b k) → 0 ≤ c →
      Monotone b → (∀ k, a k ^ 2 ≤ b k ^ 2 + c * ∑ j ∈ Finset.range k, a j) →
      ∀ k, a k ≤ b k + c * k) ∧
    -- (1) Bregman-distance identities from strong convexity (Section 2)
    (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (dom : Set X) (R : X → ℝ) (σ : ℝ),
      (∀ (x x1 x2 : X) (ξ1 ξ2 : StrongDual ℝ X),
        bregman R x2 ξ2 x - bregman R x1 ξ1 x =
          bregman R x2 ξ2 x1 + (ξ2 - ξ1) (x1 - x)) ∧
      (IsStronglyConvexOn dom R σ →
        (∀ xbar ∈ dom, ∀ x ξ, IsSubgrad dom R x ξ →
          σ * ‖xbar - x‖ ^ 2 ≤ bregman R x ξ xbar) ∧
        (∀ x1 ξ1 x2 ξ2, IsSubgrad dom R x1 ξ1 → IsSubgrad dom R x2 ξ2 →
          bregman R x2 ξ2 x1 ≤ (1 / (4 * σ)) * ‖ξ2 - ξ1‖ ^ 2))) ∧
    -- (2) Range invariance implies tangential cone condition on B_{2ρ}(x0)
    (∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (F : X → Y) (F' : X → X →L[ℝ] Y) (x0 xdag : X) (ρ κ0 : ℝ) (Q : X → Y →L[ℝ] Y),
      0 < ρ → ‖xdag - x0‖ ≤ ρ →
      (∀ x ∈ Metric.ball x0 (2 * ρ), HasFDerivAt F (F' x) x) →
      HasAss15 F' x0 xdag ρ κ0 Q →
      9 * κ0 * ρ < 1 →
      let η := 6 * κ0 * ρ / (1 - 3 * κ0 * ρ)
      0 ≤ η ∧ η < 1 ∧
      ∀ x1 ∈ Metric.ball x0 (2 * ρ), ∀ x2 ∈ Metric.ball x0 (2 * ρ),
        ‖F x1 - F x2 - F' x2 (x1 - x2)‖ ≤ η * ‖F x1 - F x2‖) ∧
    -- (3) Lemma 3.4 (Land_lem1)
    (∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
      (x0 : X) (ξ0 : StrongDual ℝ X) (xdag : X) (y yδ : Y)
      (σ ρ L η γlo γc γbar δ : ℝ) (khat : ℕ)
      (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (γ : ℕ → ℝ),
      IsStronglyConvexOn dom R σ →
      HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η →
      0 ≤ δ → ‖yδ - y‖ ≤ δ →
      0 < γlo → 0 < γc → 0 < γbar →
      let c0 := (1 - η - γc / (4 * σ)) / 2
      let c1 := (1 + η) ^ 2 * γbar / (4 * c0)
      0 < c0 → c1 * δ ^ 2 * khat < σ * ρ ^ 2 / 2 →
      IsLandweberIter dom R F F' x0 ξ0 yδ x ξ γ →
      (∀ k < khat, x k ∈ Metric.ball x0 (2 * ρ) → StepBounds F F' yδ x γ γlo γc γbar k) →
      (∀ k ≤ khat, x k ∈ Metric.ball x0 (2 * ρ)) ∧
      (∀ k < khat,
        bregman R (x (k + 1)) (ξ (k + 1)) xdag - bregman R (x k) (ξ k) xdag ≤
          -c0 * γ k * ‖F (x k) - yδ‖ ^ 2 + c1 * δ ^ 2)) ∧
    -- (4) Lemma 3.5 (Land_lem2)
    (∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
      (x0 : X) (ξ0 : StrongDual ℝ X) (xdag : X) (y yδ lamdag : Y)
      (Q : X → Y →L[ℝ] Y) (σ ρ L η κ0 γlo γc γbar δ : ℝ) (khat : ℕ)
      (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (γ : ℕ → ℝ),
      IsStronglyConvexOn dom R σ →
      HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η →
      HasAss15 F' x0 xdag ρ κ0 Q →
      HasSourceCond dom R F' ξ0 xdag lamdag →
      0 ≤ δ → ‖yδ - y‖ ≤ δ →
      0 < γlo → 0 < γc → 0 < γbar →
      let c0 := (1 - η - γc / (4 * σ)) / 2
      let c1 := (1 + η) ^ 2 * γbar / (4 * c0)
      let c2 := (1 + κ0 * ρ) ^ 2
      let c3 := 2 + (1 + η) * κ0 * ρ
      0 < c0 → c1 * δ ^ 2 * khat < σ * ρ ^ 2 / 2 →
      IsLandweberIter dom R F F' x0 ξ0 yδ x ξ γ →
      (∀ k < khat, x k ∈ Metric.ball x0 (2 * ρ) → StepBounds F F' yδ x γ γlo γc γbar k) →
      ∃ lam : ℕ → Y, lam 0 = 0 ∧
        (∀ k ≤ khat, ξ k = ξ0 + dualAdj (F' xdag) (lam k)) ∧
        (∀ k < khat,
          ‖lam (k + 1) - lamdag‖ ^ 2 ≤
            (1 + (3 + η) ^ 2 * κ0 ^ 2 / (8 * σ) * γ k * ‖F (x k) - yδ‖ ^ 2) *
              ‖lam k - lamdag‖ ^ 2 +
            c2 * γbar * γ k * ‖F (x k) - yδ‖ ^ 2 +
            c3 * γbar * δ * ‖lam k - lamdag‖ -
            2 * γ k * bregman R (x k) (ξ k) xdag)) ∧
    -- (5) Lemma 3.7 (Land_lem4)
    (∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
      (x0 : X) (ξ0 : StrongDual ℝ X) (xdag : X) (y lamdag : Y)
      (Q : X → Y →L[ℝ] Y) (σ ρ L η κ0 γlo γc γbar c : ℝ),
      IsStronglyConvexOn dom R σ →
      HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η →
      HasAss15 F' x0 xdag ρ κ0 Q →
      HasSourceCond dom R F' ξ0 xdag lamdag →
      0 < γlo → 0 < γc → 0 < γbar → 0 < c →
      0 < (1 - η - γc / (4 * σ)) / 2 →
      ∃ C δbar : ℝ, 0 < C ∧ 0 < δbar ∧
        ∀ (δ : ℝ) (yδ : Y) (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (γ : ℕ → ℝ),
          0 < δ → δ ≤ δbar → ‖yδ - y‖ ≤ δ →
          let khat := Nat.floor (c / δ)
          IsLandweberIter dom R F F' x0 ξ0 yδ x ξ γ →
          (∀ k < khat, x k ∈ Metric.ball x0 (2 * ρ) → StepBounds F F' yδ x γ γlo γc γbar k) →
          ∃ lam : ℕ → Y, lam 0 = 0 ∧
            (∀ k ≤ khat, ξ k = ξ0 + dualAdj (F' xdag) (lam k)) ∧
            (∀ k ≤ khat, ‖lam k - lamdag‖ ≤ C)) ∧
    -- (6) Theorem 3.8 (Land_thm1) - a priori stopping rule
    (∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
      (x0 : X) (ξ0 : StrongDual ℝ X) (xdag : X) (y lamdag : Y)
      (Q : X → Y →L[ℝ] Y) (σ ρ L η κ0 γlo γc γbar c : ℝ),
      IsStronglyConvexOn dom R σ →
      HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η →
      HasAss15 F' x0 xdag ρ κ0 Q →
      HasSourceCond dom R F' ξ0 xdag lamdag →
      0 < γlo → 0 < γc → 0 < γbar → 0 < c →
      0 < (1 - η - γc / (4 * σ)) / 2 →
      ∃ C δbar : ℝ, 0 < C ∧ 0 < δbar ∧
        ∀ (δ : ℝ) (yδ : Y) (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (γ : ℕ → ℝ),
          0 < δ → δ ≤ δbar → ‖yδ - y‖ ≤ δ →
          let khat := Nat.floor (c / δ)
          IsLandweberIter dom R F F' x0 ξ0 yδ x ξ γ →
          (∀ k < khat, x k ∈ Metric.ball x0 (2 * ρ) → StepBounds F F' yδ x γ γlo γc γbar k) →
          bregman R (x khat) (ξ khat) xdag ≤ C * δ ∧
          ‖x khat - xdag‖ ≤ C * Real.sqrt δ) ∧
    -- (7) Lemma 3.11 (Land_lem5) - discrepancy principle termination and descent
    (∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
      (x0 : X) (ξ0 : StrongDual ℝ X) (xdag : X) (y yδ : Y)
      (σ ρ L η γlo γc γbar τ δ : ℝ)
      (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (γ : ℕ → ℝ),
      IsStronglyConvexOn dom R σ →
      HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η →
      0 < δ → ‖yδ - y‖ ≤ δ →
      0 < γlo → 0 < γc → 0 < γbar →
      (1 + η) / (1 - η) < τ → γc < 4 * σ * (1 - η - (1 + η) / τ) →
      let c5 := 1 - η - (1 + η) / τ - γc / (4 * σ)
      IsLandweberIter dom R F F' x0 ξ0 yδ x ξ γ →
      (∀ k, x k ∈ Metric.ball x0 (2 * ρ) → StepBounds F F' yδ x γ γlo γc γbar k) →
      ∃ kd : ℕ, IsDPStop F yδ τ δ x kd ∧
        (∀ k ≤ kd, x k ∈ Metric.ball x0 (2 * ρ)) ∧
        (∀ k < kd,
          bregman R (x (k + 1)) (ξ (k + 1)) xdag - bregman R (x k) (ξ k) xdag ≤
            -c5 * γ k * ‖F (x k) - yδ‖ ^ 2)) ∧
    -- (8) Theorem 3.12 (Land_thm2) - discrepancy principle convergence rate
    (∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
      (x0 : X) (ξ0 : StrongDual ℝ X) (xdag : X) (y lamdag : Y)
      (Q : X → Y →L[ℝ] Y) (σ ρ L η κ0 γlo γc γbar τ : ℝ),
      IsStronglyConvexOn dom R σ →
      HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η →
      HasAss15 F' x0 xdag ρ κ0 Q →
      HasSourceCond dom R F' ξ0 xdag lamdag →
      0 < γlo → 0 < γc → 0 < γbar →
      (1 + η) / (1 - η) < τ → γc < 4 * σ * (1 - η - (1 + η) / τ) →
      ∃ C : ℝ, 0 < C ∧
        ∀ (δ : ℝ) (yδ : Y) (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (γ : ℕ → ℝ) (kd : ℕ),
          0 < δ → ‖yδ - y‖ ≤ δ →
          IsLandweberIter dom R F F' x0 ξ0 yδ x ξ γ →
          (∀ k, x k ∈ Metric.ball x0 (2 * ρ) → StepBounds F F' yδ x γ γlo γc γbar k) →
          IsDPStop F yδ τ δ x kd →
          bregman R (x kd) (ξ kd) xdag ≤ C * δ ∧
          ‖x kd - xdag‖ ≤ C * Real.sqrt δ) ∧
    -- (9) Corollary 3.13 (Land_cor1) - constant and capped minimal-error step sizes
    (∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
      (x0 : X) (ξ0 : StrongDual ℝ X) (xdag : X) (y lamdag : Y)
      (Q : X → Y →L[ℝ] Y) (σ ρ L η κ0 γc γbar τ : ℝ),
      IsStronglyConvexOn dom R σ →
      HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η →
      HasAss15 F' x0 xdag ρ κ0 Q →
      HasSourceCond dom R F' ξ0 xdag lamdag →
      0 < L → 0 < γc → 0 < γbar →
      (1 + η) / (1 - η) < τ → γc < 4 * σ * (1 - η - (1 + η) / τ) →
      (∃ C : ℝ, 0 < C ∧
        ∀ (δ : ℝ) (yδ : Y) (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (kd : ℕ),
          0 < δ → ‖yδ - y‖ ≤ δ →
          IsLandweberIter dom R F F' x0 ξ0 yδ x ξ (fun _ => γc / L ^ 2) →
          IsDPStop F yδ τ δ x kd →
          bregman R (x kd) (ξ kd) xdag ≤ C * δ ∧ ‖x kd - xdag‖ ≤ C * Real.sqrt δ) ∧
      (∃ C : ℝ, 0 < C ∧
        ∀ (δ : ℝ) (yδ : Y) (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (kd : ℕ),
          0 < δ → ‖yδ - y‖ ≤ δ →
          IsLandweberIter dom R F F' x0 ξ0 yδ x ξ
            (fun k => minErrStep F F' yδ γc γbar (x k)) →
          IsDPStop F yδ τ δ x kd →
          bregman R (x kd) (ξ kd) xdag ≤ C * δ ∧ ‖x kd - xdag‖ ≤ C * Real.sqrt δ)) ∧
    -- (10) Theorem 3.14 (Land_thm3) - adaptive step-size rule (gamma3)
    (∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (dom : Set X) (R : X → ℝ) (F : X → Y) (F' : X → X →L[ℝ] Y)
      (x0 : X) (ξ0 : StrongDual ℝ X) (xdag : X) (y lamdag : Y)
      (Q : X → Y →L[ℝ] Y) (σ ρ L η κ0 γ0 γbar τ : ℝ),
      IsStronglyConvexOn dom R σ →
      HasAss1 dom R F F' x0 ξ0 xdag y σ ρ L η →
      HasAss15 F' x0 xdag ρ κ0 Q →
      HasSourceCond dom R F' ξ0 xdag lamdag →
      0 < L → 0 < γ0 → γ0 < 4 * σ → 0 < γbar → (1 + η) / (1 - η) < τ →
      (∀ (δ : ℝ) (yδ : Y) (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X),
        0 < δ → ‖yδ - y‖ ≤ δ →
        IsLandweberIter dom R F F' x0 ξ0 yδ x ξ
          (fun k => adaptiveStep F F' yδ γ0 γbar η τ L δ (x k)) →
        ∃ kd : ℕ, IsDPStop F yδ τ δ x kd) ∧
      (∃ C : ℝ, 0 < C ∧
        ∀ (δ : ℝ) (yδ : Y) (x : ℕ → X) (ξ : ℕ → StrongDual ℝ X) (kd : ℕ),
          0 < δ → ‖yδ - y‖ ≤ δ →
          IsLandweberIter dom R F F' x0 ξ0 yδ x ξ
            (fun k => adaptiveStep F F' yδ γ0 γbar η τ L δ (x k)) →
          IsDPStop F yδ τ δ x kd →
          bregman R (x kd) (ξ kd) xdag ≤ C * δ ∧ ‖x kd - xdag‖ ≤ C * Real.sqrt δ)) := by
  sorry

end OMA.S_arxiv_2411_09113_c2
