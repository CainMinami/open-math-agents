-- corrects: arxiv-2605.30886
import Mathlib

/-!
# Analytical solution of the surrogate zero-sum LQ differential game via GRDE

Tao Xu, Wang Xi, and Jianping He,
*Near-Optimal Mixed Strategy for Zero-Sum Linear-Quadratic Differential Games*,
Theorem 3 (`thm:dg-lq-solution`), GRDE (`eq:generalized_riccati`),
Assumption `assump:actuation_capacity` (`eq:capacity_condition`), and
Appendix C (`app:thm:dg-lq-solution`).
https://arxiv.org/abs/2605.30886

Correction to `arxiv-2605.30886`: the parent statement formalizes only
Step 1(ii) of Appendix C, a routine trace-maximization lemma over PSD
matrices. The parent statement carries no `Credit:` line.
Credit: @yhay81

For a continuous, piecewise-differentiable symmetric solution `P` of the
backward generalized Riccati differential equation (GRDE) on `[t₀, T]` with
terminal condition `P T = Q_T` and finite exceptional set `F` (accommodating
piecewise-constant commitment-delay profiles `δ_π`), under `Q, Q_T ⪰ 0`,
`R₁, R₂ ≻ 0`, `γ₁, γ₂ > 0`, `δ_π ≥ 0`, spectral characterization of `μ₂`
as the top eigenvalue of `Q₂eq = δ_π B₂ᵀ P B₂ - R₂` (with unit principal
eigenvector `v₂` when `d₂ > 0`), and the actuation capacity condition
(`eq:capacity_condition`), this theorem states:

1. the parent statement `arxiv-2605.30886` verbatim (Appendix C Step 1(ii));
2. positive semidefiniteness of `P t` and positive definiteness of
   `Q₁eq t = δ_π t • (B₁ᵀ * P t * B₁) + R₁` for all `t ∈ [t₀, T]`;
3. Player 1 global minimization of the decoupled Hamiltonian `H₁`, exact
   optimal value, feasibility of `(K₁ t *ᵥ x, 0)`, and strict uniqueness
   (`eq:opt_strategy_1_new`, Appendix C Step 2);
4. Player 2 global maximization of the decoupled Hamiltonian `H₂`, exact
   optimal value, feasibility of `(K₂ t *ᵥ x, Σ₂*)`, strict mean uniqueness,
   complementary slackness and top-eigenspace alignment when `μ₂ t > 0`, and
   `Σ₂ = 0` when `μ₂ t < 0` (`eq:opt_strategy_2_new`, Appendix C Step 1(ii));
5. the exact derivative formula and monotonicity (strict for `x ≠ 0`) of the
   dual function `g lam = xᵀ P B₂ (R₂ + lam I)⁻¹ B₂ᵀ P x + lam γ₂² ‖x‖²` on
   `[lam₂ t, ∞)` (Appendix C Step 1(i));
6. the pointwise HJI PDE identity (`eq:HJI_original`) and local saddle-point
   inequalities, feasibility of the optimal feedback moments for any `S ⪰ 0`,
   and the second-moment / Lyapunov saddle-point verification
   `J_mom(u*, v) ≤ x₀ᵀ P(t₀) x₀ = J_mom(u*, v*) ≤ J_mom(u, v*)`
   (`thm:dg-lq-solution` (i)–(iii));
7. zero-delay degeneration (`δ_π t = 0 ⇒ Q₂eq t = -R₂, lam₂ t = 0, Σ₂* = 0`,
   recovering the classical continuous-time LQ Riccati right-hand side).

Not covered:
- Wiener-space construction of the stochastic differential game, Brownian
  motion, or Itô integrals; Theorem 3(i) is stated via the exact
  second-moment / Lyapunov saddle-point formulation for admissible moment
  trajectories `(S, M₁, W₁, Σ₁, M₂, W₂, Σ₂)` without asserting existence
  of a closed-loop SDE solution for arbitrary measurable `v₂`.
- Global existence and uniqueness of the GRDE solution `P` on `[t₀, T]`
  (asserted in Appendix C Step 3 without proof); `P` is assumed given.
- Uniqueness of the rank-1 form `c • v₂ v₂ᵀ` when the top eigenvalue `μ₂`
  has multiplicity greater than 1; only top-eigenspace alignment
  `(μ₂ • 1 - Q₂eq) * Σ₂ = 0` and active trace `‖Γ₂‖² + tr Σ₂ = γ₂² ‖x‖²`
  are stated alongside attainment by `c • v₂ v₂ᵀ`.
- Strict dual monotonicity at `x = 0` (where `g ≡ 0`).
- Sections II-B and III (Theorem 1 value existence and Theorem 2 order-2
  weak approximation) and Section IV-B (Lemma `lem:smooth_replacement` and
  suboptimality bounds).
- Positive definiteness of `Q, Q_T` is relaxed to positive semidefiniteness.
-/

open Matrix

namespace OMA.S_arxiv_2605_30886_c2

theorem main :
    (∀ (n : ℕ) (Qm : Matrix (Fin n) (Fin n) ℝ)
      (v : Fin n → ℝ) (eig c : ℝ), Qm.IsHermitian →
      v ⬝ᵥ v = 1 → Qm *ᵥ v = eig • v →
      (eig • (1 : Matrix (Fin n) (Fin n) ℝ) - Qm).PosSemidef →
      0 ≤ c →
      let candidate : Matrix (Fin n) (Fin n) ℝ := if 0 < eig then c • vecMulVec v v else 0
      candidate.PosSemidef ∧ candidate.trace ≤ c ∧
        (∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef → S.trace ≤ c →
          (Qm * S).trace ≤ (Qm * candidate).trace) ∧
        (0 < eig → candidate.trace = c)) ∧
    (∀ (d d₁ d₂ : ℕ)
      (A : Matrix (Fin d) (Fin d) ℝ)
      (B₁ : Matrix (Fin d) (Fin d₁) ℝ)
      (B₂ : Matrix (Fin d) (Fin d₂) ℝ)
      (Q Q_T : Matrix (Fin d) (Fin d) ℝ)
      (R₁ : Matrix (Fin d₁) (Fin d₁) ℝ)
      (R₂ : Matrix (Fin d₂) (Fin d₂) ℝ)
      (γ₁ γ₂ t₀ T : ℝ)
      (δ_π : ℝ → ℝ)
      (P P' : ℝ → Matrix (Fin d) (Fin d) ℝ)
      (μ₂ : ℝ → ℝ)
      (v₂ : ℝ → Fin d₂ → ℝ)
      (F : Finset ℝ),
      Q.PosSemidef →
      Q_T.PosSemidef →
      R₁.PosDef →
      R₂.PosDef →
      0 < γ₁ →
      0 < γ₂ →
      t₀ ≤ T →
      (∀ t ∈ Set.Icc t₀ T, 0 ≤ δ_π t) →
      (∀ t ∈ Set.Icc t₀ T, (P t).IsHermitian) →
      (∀ i j, ContinuousOn (fun t => P t i j) (Set.Icc t₀ T)) →
      (∀ t ∈ Set.Ioo t₀ T, t ∉ F →
        ∀ i j, HasDerivAt (fun s => P s i j) (P' t i j) t) →
      P T = Q_T →
      let Q₁eq : ℝ → Matrix (Fin d₁) (Fin d₁) ℝ :=
        fun t => δ_π t • (B₁ᵀ * P t * B₁) + R₁
      let Q₂eq : ℝ → Matrix (Fin d₂) (Fin d₂) ℝ :=
        fun t => δ_π t • (B₂ᵀ * P t * B₂) - R₂
      let lam₂ : ℝ → ℝ := fun t => max 0 (μ₂ t)
      let R₂eff : ℝ → Matrix (Fin d₂) (Fin d₂) ℝ :=
        fun t => R₂ + lam₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ)
      let K₁ : ℝ → Matrix (Fin d₁) (Fin d) ℝ :=
        fun t => -(R₁⁻¹ * B₁ᵀ * P t)
      let K₂ : ℝ → Matrix (Fin d₂) (Fin d) ℝ :=
        fun t => (R₂eff t)⁻¹ * B₂ᵀ * P t
      let P_rhs : ℝ → Matrix (Fin d) (Fin d) ℝ :=
        fun t => Aᵀ * P t + P t * A + Q -
          P t * B₁ * R₁⁻¹ * B₁ᵀ * P t +
          P t * B₂ * (R₂eff t)⁻¹ * B₂ᵀ * P t +
          lam₂ t • (γ₂ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))
      (∀ t ∈ Set.Ioo t₀ T, t ∉ F → -P' t = P_rhs t) →
      (∀ t ∈ Set.Icc t₀ T,
        (0 < d₂ → v₂ t ⬝ᵥ v₂ t = 1 ∧ Q₂eq t *ᵥ v₂ t = μ₂ t • v₂ t) ∧
        (d₂ = 0 → μ₂ t ≤ 0) ∧
        (μ₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq t).PosSemidef) →
      (∀ t ∈ Set.Icc t₀ T,
        (γ₁ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) -
          P t * B₁ * R₁⁻¹ * R₁⁻¹ * B₁ᵀ * P t).PosSemidef ∧
        (γ₂ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) -
          P t * B₂ * (R₂eff t)⁻¹ * (R₂eff t)⁻¹ * B₂ᵀ * P t).PosSemidef) →
      -- (2) Automatic PSD of P and PD of Q₁eq
      (∀ t ∈ Set.Icc t₀ T, (P t).PosSemidef ∧ (Q₁eq t).PosDef) ∧
      -- (3) Player 1 optimal strategy and strict uniqueness
      (∀ t ∈ Set.Icc t₀ T, ∀ x : Fin d → ℝ,
        let H₁ : (Fin d₁ → ℝ) → Matrix (Fin d₁) (Fin d₁) ℝ → ℝ :=
          fun Γ₁ Sig₁ =>
            2 * (x ⬝ᵥ (P t *ᵥ (B₁ *ᵥ Γ₁))) + Γ₁ ⬝ᵥ (R₁ *ᵥ Γ₁) + (Q₁eq t * Sig₁).trace
        let Γ₁s : Fin d₁ → ℝ := K₁ t *ᵥ x
        Γ₁s ⬝ᵥ Γ₁s + (0 : Matrix (Fin d₁) (Fin d₁) ℝ).trace ≤ γ₁ ^ 2 * (x ⬝ᵥ x) ∧
        H₁ Γ₁s 0 = -(x ⬝ᵥ ((P t * B₁ * R₁⁻¹ * B₁ᵀ * P t) *ᵥ x)) ∧
        (∀ Γ₁ Sig₁, Sig₁.PosSemidef →
          H₁ Γ₁s 0 ≤ H₁ Γ₁ Sig₁ ∧ (H₁ Γ₁ Sig₁ = H₁ Γ₁s 0 → Γ₁ = Γ₁s ∧ Sig₁ = 0))) ∧
      -- (4) Player 2 optimal strategy, mean uniqueness, and variance alignment
      (∀ t ∈ Set.Icc t₀ T, ∀ x : Fin d → ℝ,
        let H₂ : (Fin d₂ → ℝ) → Matrix (Fin d₂) (Fin d₂) ℝ → ℝ :=
          fun Γ₂ Sig₂ =>
            2 * (x ⬝ᵥ (P t *ᵥ (B₂ *ᵥ Γ₂))) - Γ₂ ⬝ᵥ (R₂ *ᵥ Γ₂) + (Q₂eq t * Sig₂).trace
        let Γ₂s : Fin d₂ → ℝ := K₂ t *ᵥ x
        let c : ℝ := γ₂ ^ 2 * (x ⬝ᵥ x) - Γ₂s ⬝ᵥ Γ₂s
        let Sig₂s : Matrix (Fin d₂) (Fin d₂) ℝ :=
          if 0 < μ₂ t then c • vecMulVec (v₂ t) (v₂ t) else 0
        0 ≤ c ∧ Sig₂s.PosSemidef ∧
        Γ₂s ⬝ᵥ Γ₂s + Sig₂s.trace ≤ γ₂ ^ 2 * (x ⬝ᵥ x) ∧
        H₂ Γ₂s Sig₂s =
          x ⬝ᵥ ((P t * B₂ * (R₂eff t)⁻¹ * B₂ᵀ * P t) *ᵥ x) +
            lam₂ t * γ₂ ^ 2 * (x ⬝ᵥ x) ∧
        (∀ Γ₂ Sig₂, Sig₂.PosSemidef → Γ₂ ⬝ᵥ Γ₂ + Sig₂.trace ≤ γ₂ ^ 2 * (x ⬝ᵥ x) →
          H₂ Γ₂ Sig₂ ≤ H₂ Γ₂s Sig₂s ∧
          (H₂ Γ₂ Sig₂ = H₂ Γ₂s Sig₂s →
            Γ₂ = Γ₂s ∧
            (0 < μ₂ t →
              Γ₂ ⬝ᵥ Γ₂ + Sig₂.trace = γ₂ ^ 2 * (x ⬝ᵥ x) ∧
              (μ₂ t • (1 : Matrix (Fin d₂) (Fin d₂) ℝ) - Q₂eq t) * Sig₂ = 0) ∧
            (μ₂ t < 0 → Sig₂ = 0)))) ∧
      -- (5) Dual function derivative and strict monotonicity on [lam₂ t, ∞)
      (∀ t ∈ Set.Icc t₀ T, ∀ x : Fin d → ℝ,
        let g : ℝ → ℝ := fun lam =>
          x ⬝ᵥ ((P t * B₂ * (R₂ + lam • (1 : Matrix (Fin d₂) (Fin d₂) ℝ))⁻¹ *
            B₂ᵀ * P t) *ᵥ x) + lam * γ₂ ^ 2 * (x ⬝ᵥ x)
        (∀ lam, lam₂ t ≤ lam →
          let Γlam : Fin d₂ → ℝ :=
            (R₂ + lam • (1 : Matrix (Fin d₂) (Fin d₂) ℝ))⁻¹ *ᵥ (B₂ᵀ *ᵥ (P t *ᵥ x))
          HasDerivAt g (γ₂ ^ 2 * (x ⬝ᵥ x) - Γlam ⬝ᵥ Γlam) lam) ∧
        (∀ l₁ l₂, lam₂ t ≤ l₁ → l₁ < l₂ →
          g l₁ ≤ g l₂ ∧ (x ≠ 0 → g l₁ < g l₂))) ∧
      -- (6) Pointwise HJI PDE, local saddle point, and moment-Lyapunov verification
      ((∀ t ∈ Set.Ioo t₀ T, t ∉ F → ∀ x : Fin d → ℝ,
        let H₁ : (Fin d₁ → ℝ) → Matrix (Fin d₁) (Fin d₁) ℝ → ℝ :=
          fun Γ₁ Sig₁ =>
            2 * (x ⬝ᵥ (P t *ᵥ (B₁ *ᵥ Γ₁))) + Γ₁ ⬝ᵥ (R₁ *ᵥ Γ₁) + (Q₁eq t * Sig₁).trace
        let H₂ : (Fin d₂ → ℝ) → Matrix (Fin d₂) (Fin d₂) ℝ → ℝ :=
          fun Γ₂ Sig₂ =>
            2 * (x ⬝ᵥ (P t *ᵥ (B₂ *ᵥ Γ₂))) - Γ₂ ⬝ᵥ (R₂ *ᵥ Γ₂) + (Q₂eq t * Sig₂).trace
        let Γ₁s := K₁ t *ᵥ x
        let Γ₂s := K₂ t *ᵥ x
        let Sig₂s := if 0 < μ₂ t then
          (γ₂ ^ 2 * (x ⬝ᵥ x) - Γ₂s ⬝ᵥ Γ₂s) • vecMulVec (v₂ t) (v₂ t) else 0
        (-(x ⬝ᵥ (P' t *ᵥ x)) =
          x ⬝ᵥ (Q *ᵥ x) + 2 * (x ⬝ᵥ (P t *ᵥ (A *ᵥ x))) + H₁ Γ₁s 0 + H₂ Γ₂s Sig₂s) ∧
        (∀ Γ₁ Sig₁, Sig₁.PosSemidef → Γ₁ ⬝ᵥ Γ₁ + Sig₁.trace ≤ γ₁ ^ 2 * (x ⬝ᵥ x) →
          H₁ Γ₁s 0 + H₂ Γ₂s Sig₂s ≤ H₁ Γ₁ Sig₁ + H₂ Γ₂s Sig₂s) ∧
        (∀ Γ₂ Sig₂, Sig₂.PosSemidef → Γ₂ ⬝ᵥ Γ₂ + Sig₂.trace ≤ γ₂ ^ 2 * (x ⬝ᵥ x) →
          H₁ Γ₁s 0 + H₂ Γ₂ Sig₂ ≤ H₁ Γ₁s 0 + H₂ Γ₂s Sig₂s)) ∧
      (∀ t ∈ Set.Icc t₀ T, ∀ S : Matrix (Fin d) (Fin d) ℝ, S.PosSemidef →
        let M₁s := S * (K₁ t)ᵀ
        let W₁s := K₁ t * S * (K₁ t)ᵀ
        let M₂s := S * (K₂ t)ᵀ
        let W₂s := K₂ t * S * (K₂ t)ᵀ
        let Sig₂s := if 0 < μ₂ t then
          (γ₂ ^ 2 * S.trace - W₂s.trace) • vecMulVec (v₂ t) (v₂ t) else 0
        (fromBlocks S M₁s M₁sᵀ W₁s).PosSemidef ∧
        W₁s.trace + (0 : Matrix (Fin d₁) (Fin d₁) ℝ).trace ≤ γ₁ ^ 2 * S.trace ∧
        (fromBlocks S M₂s M₂sᵀ W₂s).PosSemidef ∧
        Sig₂s.PosSemidef ∧
        W₂s.trace + Sig₂s.trace ≤ γ₂ ^ 2 * S.trace) ∧
      (∀ (x₀ : Fin d → ℝ)
        (S : ℝ → Matrix (Fin d) (Fin d) ℝ)
        (M₁ : ℝ → Matrix (Fin d) (Fin d₁) ℝ)
        (W₁ Sig₁ : ℝ → Matrix (Fin d₁) (Fin d₁) ℝ)
        (M₂ : ℝ → Matrix (Fin d) (Fin d₂) ℝ)
        (W₂ Sig₂ : ℝ → Matrix (Fin d₂) (Fin d₂) ℝ),
        let S_rhs : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t =>
          A * S t + S t * Aᵀ +
          B₁ * (M₁ t)ᵀ + M₁ t * B₁ᵀ +
          B₂ * (M₂ t)ᵀ + M₂ t * B₂ᵀ +
          δ_π t • (B₁ * Sig₁ t * B₁ᵀ + B₂ * Sig₂ t * B₂ᵀ)
        let h_mom : ℝ → ℝ := fun t =>
          (Q * S t).trace + (R₁ * W₁ t).trace + (R₁ * Sig₁ t).trace -
          (R₂ * W₂ t).trace - (R₂ * Sig₂ t).trace
        let J_mom : ℝ := (Q_T * S T).trace + ∫ t in t₀..T, h_mom t
        S t₀ = vecMulVec x₀ x₀ →
        (∀ t ∈ Set.Icc t₀ T,
          (S t).PosSemidef ∧
          (fromBlocks (S t) (M₁ t) (M₁ t)ᵀ (W₁ t)).PosSemidef ∧
          (fromBlocks (S t) (M₂ t) (M₂ t)ᵀ (W₂ t)).PosSemidef ∧
          (Sig₁ t).PosSemidef ∧ (Sig₂ t).PosSemidef ∧
          (W₁ t).trace + (Sig₁ t).trace ≤ γ₁ ^ 2 * (S t).trace ∧
          (W₂ t).trace + (Sig₂ t).trace ≤ γ₂ ^ 2 * (S t).trace) →
        (∀ i j, ContinuousOn (fun t => S t i j) (Set.Icc t₀ T)) →
        (∀ t ∈ Set.Ioo t₀ T, t ∉ F →
          ∀ i j, HasDerivAt (fun s => S s i j) (S_rhs t i j) t) →
        IntervalIntegrable h_mom MeasureTheory.volume t₀ T →
        IntervalIntegrable (fun t => (P' t * S t + P t * S_rhs t).trace)
          MeasureTheory.volume t₀ T →
        let opt₁ := ∀ t ∈ Set.Ioo t₀ T, t ∉ F →
          M₁ t = S t * (K₁ t)ᵀ ∧ W₁ t = K₁ t * S t * (K₁ t)ᵀ ∧ Sig₁ t = 0
        let opt₂ := ∀ t ∈ Set.Ioo t₀ T, t ∉ F →
          M₂ t = S t * (K₂ t)ᵀ ∧ W₂ t = K₂ t * S t * (K₂ t)ᵀ ∧
          Sig₂ t = if 0 < μ₂ t then
            (γ₂ ^ 2 * (S t).trace - (W₂ t).trace) • vecMulVec (v₂ t) (v₂ t) else 0
        (opt₁ → J_mom ≤ x₀ ⬝ᵥ (P t₀ *ᵥ x₀)) ∧
        (opt₂ → x₀ ⬝ᵥ (P t₀ *ᵥ x₀) ≤ J_mom) ∧
        (opt₁ → opt₂ → J_mom = x₀ ⬝ᵥ (P t₀ *ᵥ x₀)))) ∧
      -- (7) Zero-delay degeneration to classical continuous-time LQ Riccati RHS
      (∀ t ∈ Set.Icc t₀ T, δ_π t = 0 →
        Q₂eq t = -R₂ ∧ lam₂ t = 0 ∧
        (∀ x : Fin d → ℝ,
          (if 0 < μ₂ t then
            (γ₂ ^ 2 * (x ⬝ᵥ x) - (K₂ t *ᵥ x) ⬝ᵥ (K₂ t *ᵥ x)) •
              vecMulVec (v₂ t) (v₂ t)
          else 0) = 0) ∧
        P_rhs t = Aᵀ * P t + P t * A + Q -
          P t * B₁ * R₁⁻¹ * B₁ᵀ * P t +
          P t * B₂ * R₂⁻¹ * B₂ᵀ * P t)) := by
  sorry

end OMA.S_arxiv_2605_30886_c2
