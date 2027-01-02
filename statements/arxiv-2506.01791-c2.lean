-- corrects: arxiv-2506.01791
import Mathlib

/-!
# Tight sublinear and linear convergence rates for DCA (correcting `rate` in `arxiv-2506.01791`)

Source: https://arxiv.org/abs/2506.01791 (Teodor Rotaru, Panagiotis Patrinos, and François Glineur,
*Tight convergence rates for the difference-of-convex algorithm*, `ms.tex`, Sections 2–4).

Parent issue: `statements/arxiv-2506.01791.lean` (PR `#120065` by `@marcusbuffett`; disproof PR
`#120098` by `@marcusbuffett`, flagged `2026-12-13`) misstates
the factor `P_N(η, ρ)` of Conjecture 1 (eq. (9)): the paper defines
`P_N(η, ρ) = (1 + η)(1 + ρ)/(η + ρ) * (N + (1 - η)(1 - ρ)/(η - ρ) * ∑_{k=0}^N [E_k(η) - E_k(ρ)]_+)`,
with the leading factor multiplying the entire bracket, whereas the parent `rate` multiplies only
`N`. The merged disproof on the parent exploits the resulting negative denominator at
`μ₁ = 1, μ₂ = -9/10, L₂ = 2, N = 2` and says nothing about the paper's proved or conjectured rates.

What is stated here (preserving all parent definitions verbatim inside `OMA.S_arxiv_2506_01791_c2`):
1. Explicit separation between the misstated parent `rate` and `rateCorrected` at
   `μ₁ = 1, μ₂ = -9/10, L₂ = 2, N = 2` (negative vs. positive denominator in eq. (9)).
2. Lemma `lemma:nec_cycles_ineqs_dist1` (`B^k`, `C_{f₁}^k`, `C_{f₂}^k`) for all `L₁, L₂ : WithTop ℝ`,
   and Proposition `prop:sufficient_decrease` (`F(x^k) - F(x^{k+1}) ≥ (μ₁ + μ₂)/2 ‖x^k - x^{k+1}‖²`,
   with strict decrease when `μ₁ + μ₂ > 0` and `x^k ≠ x^{k+1}`).
3. All six two-iteration regime inequalities (`lemma:regime_p1` through `lemma:regime_p6`).
4. Theorem `thm:dca_rates_N_steps` (eq. (1)): all six sublinear rates `p₁, …, p₆` for every
   `N + 1 ≥ 2` iterations of DCA in any finite-dimensional real inner product space, covering the
   entire parameter domain `μ₁ ≥ 0, μ₁ + μ₂ > 0`.
5. Theorem `thm:regime_p4_N_geq_3`: linear rate `μ₁ E_N(L₂/μ₁)` in regime `p₄` for all `N + 1 ≥ 2`.
6. Theorem `thm:regime_p5_N_geq_3_dist_1`: linear rate `μ₁ E_N(μ₂/μ₁)` in the subdomain
   `L₂ + μ₂ ≤ 0` of regime `p₅` for all `N + 1 ≥ 2`.
7. Proposition `prop:curvature_shifting_PGD`: invariance of a proximal-gradient step under quadratic
   curvature shifting `φ' = φ - (λ/2)‖·‖²`, `h' = h + (λ/2)‖·‖²`, `γ'⁻¹ = γ⁻¹ - λ` (`λ < γ⁻¹`).
   (Note: `ms.tex` line 684 prints `φ̃ = φ + (λ/2)‖·‖²`, `h̃ = h - (λ/2)‖·‖²`, `γ̃⁻¹ = γ⁻¹ - λ`,
   which yields `gφ + gh + (γ⁻¹ - 2λ)(xNext - x)` instead of `gφ + gh + γ⁻¹(xNext - x)`; flipping
   the shift signs on `φ` and `h` makes `γ'⁻¹ = γ⁻¹ - λ` exact and matches `f_i^λ = f_i - (λ/2)‖·‖²`
   on `ms.tex` line 687.)

Not covered: the open Conjecture 1 (`conjecture:Regimes_p5_above_thr`, eqs. (9)–(11) with
`rateCorrected`) outside the proved subdomains (regimes `p₁, p₂, p₃`, `p₄`, `p₅` with `L₂ + μ₂ ≤ 0`);
and Lemma `lemma:descent_lemma_stepsizes_geq_1` (whose printed statement in `ms.tex` omits the
factor `γ` before `L_φ` and `μ_φ`).

Credit: @marcusbuffett, @yhay81
-/

open scoped RealInnerProductSpace

namespace OMA.S_arxiv_2506_01791_c2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def curvature (f : E → ℝ) (μ : ℝ) (L : WithTop ℝ) : Prop :=
  LowerSemicontinuous f ∧
  ConvexOn ℝ Set.univ (fun x => f x - μ / 2 * ‖x‖ ^ 2) ∧
  ∀ l : ℝ, L = l → ConvexOn ℝ Set.univ (fun x => l / 2 * ‖x‖ ^ 2 - f x)

def subgradient (f : E → ℝ) (μ : ℝ) (x g : E) : Prop :=
  ∀ y, f x + ⟪g, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y

def assumptions (f₁ f₂ : E → ℝ) (μ₁ μ₂ : ℝ) (L₁ L₂ : WithTop ℝ) : Prop :=
  0 ≤ μ₁ ∧ (μ₁ : WithTop ℝ) < L₁ ∧ (μ₂ : WithTop ℝ) < L₂ ∧
  curvature f₁ μ₁ L₁ ∧ curvature f₂ μ₂ L₂ ∧
  (∃ x g, subgradient f₁ μ₁ x g) ∧
  (∀ x, (∃ g, subgradient f₁ μ₁ x g) → ∃ g, subgradient f₂ μ₂ x g) ∧
  (∀ g, (∃ x, subgradient f₂ μ₂ x g) → ∃ x, subgradient f₁ μ₁ x g) ∧
  BddBelow (Set.range (f₁ - f₂))

def dca {N : ℕ} (f₁ f₂ : E → ℝ) (μ₁ μ₂ : ℝ) (x : Fin (N + 2) → E) : Prop :=
  (∃ g, subgradient f₁ μ₁ (x 0) g) ∧
  ∀ k : Fin (N + 1), ∃ g,
    subgradient f₂ μ₂ (x k.castSucc) g ∧ subgradient f₁ μ₁ (x k.succ) g

noncomputable def bestStep {N : ℕ} (x : Fin (N + 2) → E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (N + 1) =>
    ‖x k.castSucc - x k.succ‖ ^ 2)

noncomputable def geom (k : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 * k), (z ^ (j + 1))⁻¹

noncomputable def minGeom (N : ℕ) (a b : ℝ) : ℝ :=
  if a = 0 then geom N b else if b = 0 then geom N a else min (geom N a) (geom N b)

/-- The misstated parent `rate` (missing outer parentheses around `N + ...`). -/
noncomputable def rate (N : ℕ) (η ρ : ℝ) : ℝ :=
  (1 + η) * (1 + ρ) / (η + ρ) * N +
    (1 - η) * (1 - ρ) / (η - ρ) *
      ∑ k ∈ Finset.range (N + 1), max 0 (geom k η - geom k ρ)

/-- Corrected `P_N(η, ρ)` matching eq. (9) of arXiv:2506.01791. -/
noncomputable def rateCorrected (N : ℕ) (η ρ : ℝ) : ℝ :=
  (1 + η) * (1 + ρ) / (η + ρ) *
    (N + (1 - η) * (1 - ρ) / (η - ρ) *
      ∑ k ∈ Finset.range (N + 1), max 0 (geom k η - geom k ρ))

/-- Extended reciprocal gap `1 / (l - μ)` for `L = ↑l`, and `0` for `L = ⊤`. -/
noncomputable def invGap (μ : ℝ) (L : WithTop ℝ) : ℝ :=
  match L with
  | ⊤ => 0
  | WithTop.some l => (l - μ)⁻¹

/-- Sublinear rate coefficients `p₁, …, p₆` from Table 1 of arXiv:2506.01791. -/
noncomputable def p1 (μ₁ μ₂ : ℝ) (L₂ : WithTop ℝ) : ℝ :=
  μ₁ + μ₂ + (μ₁ - μ₂) ^ 2 * invGap μ₂ L₂

noncomputable def p2 (μ₁ μ₂ : ℝ) (L₁ : WithTop ℝ) : ℝ :=
  μ₁ + μ₂ + (μ₁ - μ₂) ^ 2 * invGap μ₁ L₁

noncomputable def p3 (μ₁ μ₂ l₂ : ℝ) : ℝ :=
  (μ₁ + μ₂) * (l₂ + μ₁) / (l₂ + μ₂)

noncomputable def p4 (μ₁ l₂ : ℝ) : ℝ :=
  μ₁ ^ 2 * (l₂ + μ₁) / l₂ ^ 2

noncomputable def p5 (μ₁ μ₂ : ℝ) : ℝ :=
  μ₁ ^ 2 * (μ₁ + μ₂) / μ₂ ^ 2

noncomputable def p6 (μ₂ l₁ : ℝ) : ℝ :=
  μ₂ ^ 2 * (l₁ + μ₂) / l₁ ^ 2

/-- One proximal-gradient step optimality condition with stepsize `γ > 0` on `φ + h`. -/
def pgdStep (φ h : E → ℝ) (μφ μh γ : ℝ) (x xNext : E) : Prop :=
  ∃ gφ gh : E,
    subgradient φ μφ x gφ ∧ subgradient h μh xNext gh ∧
    gφ + gh + γ⁻¹ • (xNext - x) = 0

theorem main :
    /- (1) Misstated parent `rate` vs. corrected `rateCorrected` at `μ₁=1, μ₂=-9/10, L₂=2, N=2` -/
    (1 + (-9 / 10 : ℝ) + min (rate 2 2 (-9 / 10)) (geom 2 (-9 / 10)) < 0 ∧
     0 < 1 + (-9 / 10 : ℝ) + min (rateCorrected 2 2 (-9 / 10)) (geom 2 (-9 / 10))) ∧
    /- (2) Base inequalities (`lemma:nec_cycles_ineqs_dist1`) and `prop:sufficient_decrease` -/
    (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (f₁ f₂ : E → ℝ) (μ₁ μ₂ : ℝ) (L₁ L₂ : WithTop ℝ) (x0 x1 : E) (g10 g11 g21 : E),
      (μ₁ : WithTop ℝ) < L₁ → (μ₂ : WithTop ℝ) < L₂ →
      curvature f₁ μ₁ L₁ → curvature f₂ μ₂ L₂ →
      subgradient f₁ μ₁ x0 g10 → subgradient f₁ μ₁ x1 g11 →
      subgradient f₂ μ₂ x0 g11 → subgradient f₂ μ₂ x1 g21 →
      let F := f₁ - f₂
      let dx := x0 - x1
      let G0 := g10 - g11
      let G1 := g11 - g21
      (μ₁ + μ₂) / 2 * ‖dx‖ ^ 2 +
        invGap μ₂ L₂ / 2 * ‖G1 - μ₂ • dx‖ ^ 2 +
        invGap μ₁ L₁ / 2 * ‖G0 - μ₁ • dx‖ ^ 2 ≤ F x0 - F x1 ∧
      μ₁ * ‖dx‖ ^ 2 + invGap μ₁ L₁ * ‖G0 - μ₁ • dx‖ ^ 2 ≤ ⟪G0, dx⟫ ∧
      μ₂ * ‖dx‖ ^ 2 + invGap μ₂ L₂ * ‖G1 - μ₂ • dx‖ ^ 2 ≤ ⟪G1, dx⟫ ∧
      (μ₁ + μ₂) / 2 * ‖dx‖ ^ 2 ≤ F x0 - F x1 ∧
      (0 < μ₁ + μ₂ → x0 ≠ x1 → F x1 < F x0)) ∧
    /- (3) Theorem 1 (`thm:dca_rates_N_steps`): all six sublinear rates `p₁, …, p₆` -/
    (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (f₁ f₂ : E → ℝ) (μ₁ μ₂ : ℝ) (L₁ L₂ : WithTop ℝ) {N : ℕ} (x : Fin (N + 2) → E),
      1 ≤ N → 0 < μ₁ + μ₂ → assumptions f₁ f₂ μ₁ μ₂ L₁ L₂ → dca f₁ f₂ μ₁ μ₂ x →
      let F := f₁ - f₂
      let gap := F (x 0) - F (x (Fin.last (N + 1)))
      (μ₂ ≤ μ₁ → 0 ≤ μ₂ → (μ₁ : WithTop ℝ) < L₂ →
        1 / 2 * bestStep x ≤ gap / (μ₁ + μ₂ + p1 μ₁ μ₂ L₂ * N)) ∧
      (μ₁ ≤ μ₂ → 0 ≤ μ₁ → (μ₂ : WithTop ℝ) < L₁ →
        1 / 2 * bestStep x ≤ gap / (μ₁ + μ₂ + p2 μ₁ μ₂ L₁ * N)) ∧
      (∀ l₂ : ℝ, L₂ = l₂ → μ₁ < l₂ → 0 < μ₁ → μ₂ < 0 → -l₂ * μ₁ / (l₂ + μ₁) ≤ μ₂ →
        1 / 2 * bestStep x ≤ gap / (μ₁ + μ₂ + p3 μ₁ μ₂ l₂ * N)) ∧
      (∀ l₂ : ℝ, L₂ = l₂ → 0 ≤ l₂ → l₂ ≤ μ₁ → -l₂ * μ₁ / (l₂ + μ₁) ≤ μ₂ → μ₂ < l₂ →
        1 / 2 * bestStep x ≤ gap / (μ₁ + μ₂ + p4 μ₁ l₂ * N)) ∧
      (∀ l₂ : ℝ, L₂ = l₂ → μ₂ < 0 → 0 < μ₁ → μ₂ ≤ -l₂ * μ₁ / (l₂ + μ₁) →
        1 / 2 * bestStep x ≤ gap / (μ₁ + μ₂ + p5 μ₁ μ₂ * N)) ∧
      (∀ l₁ : ℝ, L₁ = l₁ → 0 ≤ μ₁ → μ₁ ≤ μ₂ → 0 < l₁ → l₁ ≤ μ₂ →
        1 / 2 * bestStep x ≤ gap / (μ₁ + μ₂ + p6 μ₂ l₁ * N))) ∧
    /- (4) Theorem 2 (`thm:regime_p4_N_geq_3`): linear rate in regime `p₄` -/
    (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (f₁ f₂ : E → ℝ) (μ₁ μ₂ l₂ : ℝ) (L₁ : WithTop ℝ) {N : ℕ} (x : Fin (N + 2) → E),
      1 ≤ N → 0 < μ₁ + μ₂ → 0 ≤ l₂ → l₂ ≤ μ₁ →
      -l₂ * μ₁ / (l₂ + μ₁) ≤ μ₂ → μ₂ < l₂ →
      assumptions f₁ f₂ μ₁ μ₂ L₁ (l₂ : WithTop ℝ) → dca f₁ f₂ μ₁ μ₂ x →
      let F := f₁ - f₂
      let gap := F (x 0) - F (x (Fin.last (N + 1)))
      1 / 2 * ‖x (Fin.castSucc (Fin.last N)) - x (Fin.last (N + 1))‖ ^ 2 ≤
        gap / (μ₁ + μ₂ + μ₁ * geom N (l₂ / μ₁))) ∧
    /- (5) Theorem 3 (`thm:regime_p5_N_geq_3_dist_1`): linear rate for `L₂ + μ₂ ≤ 0` -/
    (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (f₁ f₂ : E → ℝ) (μ₁ μ₂ l₂ : ℝ) (L₁ : WithTop ℝ) {N : ℕ} (x : Fin (N + 2) → E),
      1 ≤ N → 0 < μ₁ + μ₂ → l₂ + μ₂ ≤ 0 →
      assumptions f₁ f₂ μ₁ μ₂ L₁ (l₂ : WithTop ℝ) → dca f₁ f₂ μ₁ μ₂ x →
      let F := f₁ - f₂
      let gap := F (x 0) - F (x (Fin.last (N + 1)))
      1 / 2 * ‖x (Fin.castSucc (Fin.last N)) - x (Fin.last (N + 1))‖ ^ 2 ≤
        gap / (μ₁ + μ₂ + μ₁ * geom N (μ₂ / μ₁))) ∧
    /- (6) Proposition `prop:curvature_shifting_PGD`: invariance of PGD step under shifting -/
    (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (φ h : E → ℝ) (μφ μh γ lam : ℝ) (x xNext : E),
      0 < γ → lam < γ⁻¹ →
      let φ' : E → ℝ := fun z => φ z - lam / 2 * ‖z‖ ^ 2
      let h' : E → ℝ := fun z => h z + lam / 2 * ‖z‖ ^ 2
      let γ' : ℝ := (γ⁻¹ - lam)⁻¹
      pgdStep φ h μφ μh γ x xNext ↔ pgdStep φ' h' (μφ - lam) (μh + lam) γ' x xNext) := by
  sorry

end OMA.S_arxiv_2506_01791_c2
