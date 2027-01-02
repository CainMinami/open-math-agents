-- corrects: arxiv-2611.02859
import Mathlib

/-!
# Osgood criterion, threshold estimates, and truncated Wasserstein bounds for McKean--Vlasov flights

Source: https://arxiv.org/abs/2611.02859 (Houssine El Jeddaoui, *McKean--Vlasov flights without
moments: well-posedness, propagation of chaos and law-dependent jumps*, `article_mckean_flights.tex`,
Sections 2 and 4).

Parent issue: `statements/arxiv-2611.02859.lean` (PR `#192098`; flagged `2026-12-13` in
`open_review.json`; no `Credit:` header in parent statement) states only the deterministic
Osgood uniqueness step of the Remark following Proposition `prop:counter` (that `g(v) ≤ M v` or
`g(v) ≤ C v log(1/v)` forces `S ≡ 0`). It omits the full Osgood characterization of uniqueness
versus non-uniqueness, the `s < 1/2` existence half and `m(v)`/`g(v)` tail bounds across all
three regimes `s < 1/2`, `s = 1/2`, `s > 1/2`, the truncated metric and coupling bounds of
Lemma `lem:Wrho`, and the radial stable-tail moment and `L^p` inequalities of Remark `rem:moments`
and Lemma `lem:Lp`.

What is stated here (in `theorem main`):
1. **Parent Osgood uniqueness step verbatim (Remark after `prop:counter`, Section 4):** if `g` is
   continuous on `[0, ∞)` and either `g v ≤ M v` on `[0, ∞)` (`s > 1/2`) or `g v ≤ C v log(1/v)`
   on `(0, v₀]` (`s = 1/2`), then every continuous `S : [0, ∞) → [0, ∞)` with
   `S t = ∫_0^t g (S r) dr` for all `t ≥ 0` vanishes identically on `[0, ∞)`.
2. **Full Osgood criterion (Remark after `prop:counter`, Section 4):** for any continuous bounded
   `g : [0, ∞) → [0, ∞)` with `g 0 = 0` and `g v > 0` for `v > 0`, uniqueness (`S ≡ 0` is the only
   nonnegative continuous integral solution on `[0, ∞)`) holds if and only if
   `u ↦ (g u)⁻¹` fails to be integrable on `(0, 1/2]`; in the convergent case, there exists a
   strictly increasing continuous solution `S` on `[0, ∞)` with `S 0 = 0`, `S t > 0`, and
   `HasDerivAt S (g (S t)) t` for all `t > 0`, satisfying `S t = ∫_0^t g (S r) dr`.
3. **Critical threshold integrability and `m(v)`/`g(v)` tail bounds (`prop:counter` and Remark):**
   - `u ↦ (u ^ α)⁻¹` is integrable on `(0, 1/2]` iff `α < 1` (for `α > 0`), whereas
     `u ↦ (u * log(1/u))⁻¹` is not integrable on `(0, 1/2]`;
   - any continuous `g` with `g 0 = 0`, `0 < g v ≤ 1` for `v > 0`, and `c v^α ≤ g v` on `(0, v₀]`
     (`c > 0`, `0 < α < 1`, `v₀ > 0`) admits a strictly increasing continuous nonzero solution `S`;
   - for any probability measure `μ` on `ℝ`, `m v = ∫ min (v^(1/α) |x|) 1 dμ`, and `g v = (m v)^α`:
     the `s > 1/2` bound `g v ≤ (∫ |x| dμ)^α v`, the `s = 1/2` bound
     `m v ≤ (C + 1) v log(1/v)` for `0 < v ≤ e⁻¹` from `μ(|x| > u) ≤ C / u`, and the `s < 1/2`
     lower bound `c^α v^α ≤ g v` for `0 < v ≤ u₀^(-α)` from `μ(|x| > u) ≥ c u^(-α)`.
4. **Truncated metric, coupling inequalities (`lem:Wrho`, `eq:Wrho`), and Frobenius norm (`prop:counter`):**
   - `truncDist x y = min ‖x - y‖ 1` is a bounded metric (`≤ 1`) satisfying
     `|min ‖x‖ 1 - min ‖y‖ 1| ≤ truncDist x y`;
   - for any bounded `L`-Lipschitz `f : E → ℝ` (`|f| ≤ M`),
     `|f x - f y| ≤ max L (2 M) * truncDist x y`;
   - for any probability measure `η` on `E × E` (coupling), the `min ‖·‖ 1` difference bound,
     the bounded-Lipschitz expectation bound, and `∫ truncDist p.1 p.2 dη ≤ √(∫ ‖p.1 - p.2‖² dη)`;
   - the `d × d` scalar identity matrix `a I_d` has Frobenius norm `√d * |a|`.
5. **Stable-tail radial moment integrability (`rem:moments`, `lem:Lp`) and discrete `L^p` bounds (`lem:Lp`):**
   - on `[1, ∞)`, `r ↦ r^p * r^(-1 - 2s)` is integrable iff `p < 2s`;
   - on `(0, 1]`, for `s < 1`, `r ↦ r^2 * r^(-1 - 2s)` is integrable;
   - for `p ∈ [1, 2]`, `(∑_{i < 5} a_i)^p ≤ 5^(p-1) ∑_{i < 5} a_i^p` and
     `(∑_{i ∈ s} a_i)^(p/2) ≤ ∑_{i ∈ s} a_i^(p/2)` for nonnegative terms.

Not covered: the open critical case `s = 1/2` for uniqueness of McKean--Vlasov SDEs with
law-dependent jumps; the stochastic well-posedness, propagation of chaos, martingale-problem,
and symbol theorems (`thm:main-wp`, `thm:main-chaos`, `thm:main-jump`, `thm:wellposed`,
`thm:chaos`, `thm:chaos-rate`, `thm:MP`, `thm:nl-symbol`, `thm:jump-wp`, `thm:jump-chaos`,
`prop:ito`, `prop:analytic`, `prop:schilling`, `cor:explicit`); and the Lévy--Itô stochastic
integral construction realizing `X_t = ∫_0^t h_r dL_r` in `prop:counter`.

Credit: @yhay81.
-/

namespace OMA.S_arxiv_2611_02859_c2

open MeasureTheory
open scoped BigOperators

/-- Truncated distance `ρ(x, y) = min ‖x - y‖ 1` from `eq:Wrho`. -/
noncomputable def truncDist {E : Type} [NormedAddCommGroup E] (x y : E) : ℝ :=
  min ‖x - y‖ 1

/-- Truncated moment function `m(v) = ∫ min (v^(1/α) |x|) 1 dμ` from `prop:counter`. -/
noncomputable def truncMoment (μ : Measure ℝ) (α v : ℝ) : ℝ :=
  ∫ x : ℝ, min (v ^ (1 / α) * |x|) 1 ∂μ

/-- Auxiliary ODE right-hand side `g(v) = m(v)^α` from `prop:counter`. -/
noncomputable def counterG (μ : Measure ℝ) (α v : ℝ) : ℝ :=
  (truncMoment μ α v) ^ α

/-- Predicate that `S` is a nonnegative continuous integral solution of `S' = g(S), S(0) = 0`. -/
def IsNonnegIntSol (g S : ℝ → ℝ) : Prop :=
  ContinuousOn S (Set.Ici 0) ∧
  (∀ t, 0 ≤ t → 0 ≤ S t) ∧
  (∀ t, 0 ≤ t → S t = ∫ r in (0 : ℝ)..t, g (S r))

/-- Core Osgood criterion, threshold estimates, truncated Wasserstein bounds, and stable-tail
moment inequalities from El Jeddaoui (arXiv:2611.02859). -/
theorem main :
    -- 1. Parent Osgood uniqueness step verbatim
    (∀ (g S : ℝ → ℝ),
      ContinuousOn g (Set.Ici 0) →
      ((∃ M : ℝ, ∀ v, 0 ≤ v → g v ≤ M * v) ∨
        (∃ C v₀ : ℝ, 0 < v₀ ∧ ∀ v, 0 < v → v ≤ v₀ → g v ≤ C * v * Real.log (1 / v))) →
      ContinuousOn S (Set.Ici 0) →
      (∀ t, 0 ≤ t → 0 ≤ S t) →
      (∀ t, 0 ≤ t → S t = ∫ r in (0 : ℝ)..t, g (S r)) →
      ∀ t, 0 ≤ t → S t = 0) ∧
    -- 2. Full Osgood characterization (uniqueness vs nonzero strictly increasing C¹ solution)
    (∀ (g : ℝ → ℝ),
      ContinuousOn g (Set.Ici 0) →
      g 0 = 0 →
      (∀ v, 0 < v → 0 < g v) →
      (∃ B : ℝ, 0 < B ∧ ∀ v, 0 ≤ v → g v ≤ B) →
      ((∀ S : ℝ → ℝ, IsNonnegIntSol g S → ∀ t, 0 ≤ t → S t = 0) ↔
        ¬ IntegrableOn (fun u : ℝ => (g u)⁻¹) (Set.Ioc 0 (1 / 2)) volume) ∧
      (IntegrableOn (fun u : ℝ => (g u)⁻¹) (Set.Ioc 0 (1 / 2)) volume →
        ∃ S : ℝ → ℝ,
          IsNonnegIntSol g S ∧
          S 0 = 0 ∧
          StrictMonoOn S (Set.Ici 0) ∧
          (∀ t, 0 < t → 0 < S t) ∧
          (∀ t, 0 < t → HasDerivAt S (g (S t)) t))) ∧
    -- 3. Critical threshold integrability, s < 1/2 existence, and m(v)/g(v) tail bounds
    ((∀ α : ℝ, 0 < α →
      (IntegrableOn (fun u : ℝ => (u ^ α)⁻¹) (Set.Ioc 0 (1 / 2)) volume ↔ α < 1)) ∧
    (¬ IntegrableOn (fun u : ℝ => (u * Real.log (1 / u))⁻¹) (Set.Ioc 0 (1 / 2)) volume) ∧
    (∀ (g : ℝ → ℝ) (α c v₀ : ℝ),
      ContinuousOn g (Set.Ici 0) →
      g 0 = 0 →
      (∀ v, 0 < v → 0 < g v) →
      (∀ v, 0 ≤ v → g v ≤ 1) →
      0 < α → α < 1 → 0 < c → 0 < v₀ →
      (∀ v, 0 < v → v ≤ v₀ → c * v ^ α ≤ g v) →
      ∃ S : ℝ → ℝ,
        IsNonnegIntSol g S ∧
        S 0 = 0 ∧
        StrictMonoOn S (Set.Ici 0) ∧
        (∀ t, 0 < t → 0 < S t) ∧
        (∀ t, 0 < t → HasDerivAt S (g (S t)) t)) ∧
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (α : ℝ), 0 < α →
      (Integrable (fun x : ℝ => |x|) μ →
        ∀ v, 0 ≤ v →
          truncMoment μ α v ≤ v ^ (1 / α) * ∫ x : ℝ, |x| ∂μ ∧
          counterG μ α v ≤ (∫ x : ℝ, |x| ∂μ) ^ α * v)) ∧
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (C : ℝ), 0 ≤ C →
      (∀ u : ℝ, 0 < u → (μ {x : ℝ | u < |x|}).toReal ≤ C / u) →
      ∀ v : ℝ, 0 < v → v ≤ Real.exp (-1) →
        truncMoment μ 1 v ≤ (C + 1) * v * Real.log (1 / v)) ∧
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (α c u₀ : ℝ),
      0 < α → 0 < c → 0 < u₀ →
      (∀ u : ℝ, u₀ ≤ u → c * u ^ (-α) ≤ (μ {x : ℝ | u < |x|}).toReal) →
      ∀ v : ℝ, 0 < v → v ≤ u₀ ^ (-α) →
        c * v ≤ truncMoment μ α v ∧ c ^ α * v ^ α ≤ counterG μ α v)) ∧
    -- 4. Truncated metric, coupling inequalities (Lemma Wrho), and Frobenius norm (prop counter)
    ((∀ {E : Type} [NormedAddCommGroup E] (x y z : E),
      0 ≤ truncDist x y ∧
      truncDist x y ≤ 1 ∧
      (truncDist x y = 0 ↔ x = y) ∧
      truncDist x y = truncDist y x ∧
      truncDist x z ≤ truncDist x y + truncDist y z ∧
      |min ‖x‖ 1 - min ‖y‖ 1| ≤ truncDist x y) ∧
    (∀ {E : Type} [NormedAddCommGroup E] (f : E → ℝ) (L M : ℝ),
      0 ≤ L → 0 ≤ M →
      (∀ x, |f x| ≤ M) →
      (∀ x y, |f x - f y| ≤ L * ‖x - y‖) →
      ∀ x y, |f x - f y| ≤ max L (2 * M) * truncDist x y) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
      (η : Measure (E × E)) [IsProbabilityMeasure η],
      (Integrable (fun p : E × E => truncDist p.1 p.2) η →
        |∫ p : E × E, min ‖p.1‖ 1 ∂η - ∫ p : E × E, min ‖p.2‖ 1 ∂η| ≤
          ∫ p : E × E, truncDist p.1 p.2 ∂η ∧
        ∫ p : E × E, truncDist p.1 p.2 ∂η ≤ 1) ∧
      (∀ (f : E → ℝ) (L M : ℝ),
        0 ≤ L → 0 ≤ M →
        (∀ x, |f x| ≤ M) →
        (∀ x y, |f x - f y| ≤ L * ‖x - y‖) →
        AEStronglyMeasurable (fun p : E × E => f p.1) η →
        AEStronglyMeasurable (fun p : E × E => f p.2) η →
        Integrable (fun p : E × E => truncDist p.1 p.2) η →
        |∫ p : E × E, f p.1 ∂η - ∫ p : E × E, f p.2 ∂η| ≤
          max L (2 * M) * ∫ p : E × E, truncDist p.1 p.2 ∂η) ∧
      (Integrable (fun p : E × E => truncDist p.1 p.2) η →
        Integrable (fun p : E × E => ‖p.1 - p.2‖ ^ 2) η →
        Integrable (fun p : E × E => ‖p.1 - p.2‖) η →
        ∫ p : E × E, truncDist p.1 p.2 ∂η ≤
          Real.sqrt (∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂η))) ∧
    (∀ (d : ℕ) (a : ℝ),
      Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (if i = j then a else 0) ^ 2) =
        Real.sqrt (d : ℝ) * |a|)) ∧
    -- 5. Stable-tail radial moment integrability (Remark moments, Lemma Lp) and discrete L^p bounds
    ((∀ (s p : ℝ),
      IntegrableOn (fun r : ℝ => r ^ p * r ^ (-1 - 2 * s)) (Set.Ici 1) volume ↔ p < 2 * s) ∧
    (∀ s : ℝ, s < 1 →
      IntegrableOn (fun r : ℝ => r ^ (2 : ℝ) * r ^ (-1 - 2 * s)) (Set.Ioc 0 1) volume) ∧
    (∀ (p : ℝ) (a : Fin 5 → ℝ), 1 ≤ p → (∀ i, 0 ≤ a i) →
      (∑ i : Fin 5, a i) ^ p ≤ (5 : ℝ) ^ (p - 1) * ∑ i : Fin 5, (a i) ^ p) ∧
    (∀ {ι : Type} (t : Finset ι) (p : ℝ) (a : ι → ℝ),
      0 < p → p ≤ 2 → (∀ i ∈ t, 0 ≤ a i) →
      (∑ i ∈ t, a i) ^ (p / 2) ≤ ∑ i ∈ t, (a i) ^ (p / 2))) := by
  sorry

end OMA.S_arxiv_2611_02859_c2
