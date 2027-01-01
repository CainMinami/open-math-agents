-- corrects: arxiv-2506.05036
import Mathlib

/-!
# Ideal circle patterns, two-circle angle estimates, and the infinite-graph maximum principle

Source: https://arxiv.org/abs/2506.05036 (Huabin Ge, Bobo Hua, Puchun Yu, and Ze Zhou,
*Infinite combinatorial Ricci flows for ideal circle patterns*, `main.tex`, Sections 2 and 3).

Parent issue: `statements/arxiv-2506.05036.lean` (PR `#245525`; flagged `2026-12-13` in
`open_review.json`; no `Credit:` header in parent statement) states only the equal-radius
hyperbolic angle `equalRadiusAngle Θ t = arctan (tan (Θ / 2) / cosh t)` (citing Lemma 2.13 in
the parent file; `character_theta_dec` in `main.tex`). It omits the general two-circle
variational, Lipschitz, asymptotic, and comparison theory of Section 2, the infinite-graph
parabolic maximum principle (`maximumprin`, `cor0`, `equequi`), and the discrete energy lemmas
of Section 3.

What is stated here (in `theorem main`):
1. **Parent equal-radius hyperbolic angle verbatim (`character_theta_dec`):** for `Θ ∈ (0, π)`,
   `equalRadiusAngle Θ` is `C¹` and strictly decreasing on `(0, ∞)`, tends to `Θ / 2` as
   `t → 0⁺` and to `0` as `t → ∞`, and satisfies the exact sine-squared identity
   `sin (equalRadiusAngle Θ t)^2 = sin Θ^2 / (2 (1 + cos Θ) + (1 + cos Θ)^2 sinh t^2)`.
2. **Euclidean two-circle configuration (`vari`, `key1`, `key2`, `eucconstri`,
   `character_theta_dec`, `character_min_ineq`):** for `Θ ∈ (0, π)` and `r_i, r_j > 0`,
   with `u_i = log r_i`, `u_j = log r_j`:
   - `eucAngle Θ t t = Θ / 2` and `0 < eucAngle Θ r_i r_j < π`;
   - exact variational formulas `∂θ_{ij}/∂u_j = d_{ij} / l_{ij} > 0` and
     `∂θ_{ij}/∂u_i = -d_{ij} / l_{ij} < 0`;
   - uniform bounds `0 < ∂θ_{ij}/∂u_j ≤ θ_{ij} / sin Θ` and
     `-θ_{ij} / sin Θ ≤ ∂θ_{ij}/∂u_i < 0`;
   - multiplicative stability (`eucconstri`): for every `C > 1` there exists `ε > 0` such that
     `|u_i' - u_i| ≤ ε` and `|u_j' - u_j| ≤ ε` imply
     `eucAngle Θ (exp u_i') (exp u_j') ≤ C * eucAngle Θ (exp u_i) (exp u_j)`;
   - comparison principle (`character_min_ineq`, Euclidean case).
3. **Hyperbolic two-circle configuration (`vari`, `key1`, `key3`, `hyperconstr`,
   `hyperconstr_u`, `hyperconstri`, `character_min_ineq`):** for `Θ ∈ (0, π)` and `r_i, r_j > 0`,
   with `u_i = log tanh (r_i / 2)`, `u_j = log tanh (r_j / 2)`:
   - `hypAngle Θ t t = equalRadiusAngle Θ t`, `0 < hypAngle Θ r_i r_j < π`, and
     `sin (hypAngle Θ r_i r_j) = sinh r_j * sin Θ / sinh l_{ij}`;
   - exact variational formulas `∂θ_{ij}/∂u_j = sinh r_i sinh r_j sin Θ / sinh^2 l_{ij} > 0` and
     `∂θ_{ij}/∂u_i = -cosh l_{ij} sinh r_i sinh r_j sin Θ / sinh^2 l_{ij} < 0`;
   - bounds `0 < ∂θ_{ij}/∂u_j ≤ θ_{ij} / sin Θ` and
     `-cosh (r_i + r_j) / sin Θ * θ_{ij} ≤ ∂θ_{ij}/∂u_i < 0`;
   - uniform decay (`hyperconstr`, `hyperconstr_u`): for every `ε > 0` there exist `L > 0` and
     `δ < 0` such that `r_i > L` (resp. `δ < u_i < 0`) forces `hypAngle Θ r_i r_j < ε` for all
     `r_j > 0`;
   - multiplicative stability (`hyperconstri`) and comparison principle (`character_min_ineq`,
     hyperbolic case).
4. **Maximum principle for infinite locally finite connected graphs (`maximumprin`, `cor0`,
   `equequi`):** for any nonempty locally finite connected `SimpleGraph V`, `T > 0`, nonnegative
   edge weights `ω` with uniform sum bound `< C`, and bounded `f : V → ℝ → ℝ` continuous on
   `[0, T]` and differentiable on `(0, T]` with `f' i t ≤ Δ_{ω(t)} f i t + g i t * f i t` and
   `g ≤ C₀`, `f(·, 0) ≤ 0` implies `f ≤ 0` on `V × [0, T]`; equality with `f(·, 0) = 0` implies
   `f = 0`; and equality with `C₁ ≤ f(·, 0) ≤ C₂` (`C₁ ≤ 0 ≤ C₂`) and `g ≤ 0` implies
   `C₁ ≤ f ≤ C₂`.
5. **Discrete analysis lemmas (`analysis_lemma`, `final_lemma_for`):**
   - for any `C²` function `F : ℝ → ℝ` with `F 0 = 0` and `F' 0 = 0`, there exist `δ₀, C₀ > 0`
     such that `|x| ≤ δ₀` implies `|F x| ≤ C₀ x^2` and `|F' x| ≤ C₀ |x|`;
   - on any infinite locally finite connected `SimpleGraph V`, if `u : ℕ → V → ℝ` satisfies
     `∑' v, (u n v)^2 ≤ M^2` (with summability) and edge energy `∑_{[i,j] ∈ E} (u n i - u n j)^2 → 0`,
     then `u n v → 0` uniformly in `v`.

Not covered: Rivin's characterization and existence theorems for infinite ideal and half-ideal
polyhedra (`riv`, `polyhedra_euc`, `polyhedra_hyp`, `infiniteICP`), long-time existence,
uniqueness, and convergence of infinite combinatorial Ricci flows (`existence`, `uniq`,
`convergence1`, `convergence2`, `ch_hyper_exist`, `ch_hyper`, `ch_euclid`), the `l^2` lattice
Sobolev and parabolic energy estimates (`energy_est`, `energy_est2`), and the a.e. locally
Lipschitz maximum principle (`ghlemma`).

Credit: @yhay81.
-/

namespace OMA.S_arxiv_2506_05036_c2

open Filter
open scoped Topology BigOperators

/-- The center angle for two equal hyperbolic radii (parent verbatim). -/
noncomputable def equalRadiusAngle (Θ t : ℝ) : ℝ :=
  Real.arctan (Real.tan (Θ / 2) / Real.cosh t)

/-- Euclidean center-to-center distance `l_{ij}(r_i, r_j)` for intersection angle `Θ`. -/
noncomputable def eucLen (Θ ri rj : ℝ) : ℝ :=
  Real.sqrt (ri ^ 2 + rj ^ 2 + 2 * ri * rj * Real.cos Θ)

/-- Euclidean angle `θ_{ij}(r_i, r_j)` in the two-circle configuration. -/
noncomputable def eucAngle (Θ ri rj : ℝ) : ℝ :=
  Real.arccos ((ri + rj * Real.cos Θ) / eucLen Θ ri rj)

/-- Hyperbolic `cosh l_{ij}(r_i, r_j)` for intersection angle `Θ`. -/
noncomputable def hypCoshLen (Θ ri rj : ℝ) : ℝ :=
  Real.cosh ri * Real.cosh rj + Real.cos Θ * Real.sinh ri * Real.sinh rj

/-- Hyperbolic `sinh l_{ij}(r_i, r_j)`. -/
noncomputable def hypSinhLen (Θ ri rj : ℝ) : ℝ :=
  Real.sqrt ((hypCoshLen Θ ri rj) ^ 2 - 1)

/-- Hyperbolic angle `θ_{ij}(r_i, r_j)` in the two-circle configuration. -/
noncomputable def hypAngle (Θ ri rj : ℝ) : ℝ :=
  Real.arccos ((Real.cosh ri * hypCoshLen Θ ri rj - Real.cosh rj) /
    (Real.sinh ri * hypSinhLen Θ ri rj))

/-- Radius recovered from hyperbolic conformal factor `u = log tanh (r / 2) < 0`. -/
noncomputable def hypRadOfU (u : ℝ) : ℝ :=
  Real.log ((1 + Real.exp u) / (1 - Real.exp u))

/-- Weighted graph Laplacian `(Δ_ω f)_i = ∑_{j ~ i} ω_{ij} (f_j - f_i)` (`delta_lap`). -/
noncomputable def graphLap {V : Type} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (ω : V → V → ℝ) (f : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ G.neighborFinset i, ω i j * (f j - f i)

/-- Dirichlet edge energy `∑_{[i, j] ∈ E} (f i - f j)^2` on a simple graph. -/
noncomputable def edgeEnergy {V : Type} (G : SimpleGraph V) (f : V → ℝ) : ℝ :=
  ∑' e : G.edgeSet, Sym2.lift ⟨fun i j => (f i - f j) ^ 2, fun i j => by ring⟩ e.val

/-- Core ideal circle pattern, variational, stability, maximum-principle, and discrete energy
results from Ge, Hua, Yu, and Zhou (arXiv:2506.05036). -/
theorem main :
    -- 1. Parent equal-radius hyperbolic angle verbatim and exact sin^2 formula
    (∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
      ContDiffOn ℝ 1 (equalRadiusAngle Θ) (Set.Ioi 0) ∧
      StrictAntiOn (equalRadiusAngle Θ) (Set.Ioi 0) ∧
      Tendsto (equalRadiusAngle Θ) (𝓝[>] 0) (𝓝 (Θ / 2)) ∧
      Tendsto (equalRadiusAngle Θ) atTop (𝓝 0) ∧
      ∀ t : ℝ, (Real.sin (equalRadiusAngle Θ t)) ^ 2 =
        (Real.sin Θ) ^ 2 / (2 * (1 + Real.cos Θ) + (1 + Real.cos Θ) ^ 2 * (Real.sinh t) ^ 2)) ∧
    -- 2. Euclidean two-circle angle theory
    (∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
      (∀ t : ℝ, 0 < t → eucAngle Θ t t = Θ / 2) ∧
      (∀ ri rj : ℝ, 0 < ri → 0 < rj →
        0 < eucAngle Θ ri rj ∧ eucAngle Θ ri rj < Real.pi ∧
        Real.sin (eucAngle Θ ri rj) = rj * Real.sin Θ / eucLen Θ ri rj) ∧
      (∀ ui uj : ℝ,
        let ri := Real.exp ui
        let rj := Real.exp uj
        let d := ri * rj * Real.sin Θ / eucLen Θ ri rj
        let l := eucLen Θ ri rj
        HasDerivAt (fun x => eucAngle Θ (Real.exp x) rj) (-(d / l)) ui ∧
        HasDerivAt (fun y => eucAngle Θ ri (Real.exp y)) (d / l) uj ∧
        0 < d / l ∧ d / l ≤ eucAngle Θ ri rj / Real.sin Θ ∧
        -(eucAngle Θ ri rj / Real.sin Θ) ≤ -(d / l) ∧ -(d / l) < 0) ∧
      (∀ C : ℝ, 1 < C → ∃ ε : ℝ, 0 < ε ∧
        ∀ ui uj ui' uj' : ℝ, |ui' - ui| ≤ ε → |uj' - uj| ≤ ε →
          eucAngle Θ (Real.exp ui') (Real.exp uj') ≤
            C * eucAngle Θ (Real.exp ui) (Real.exp uj)) ∧
      (∀ ri rj : ℝ, 0 < ri → 0 < rj →
        (ri ≤ rj → eucAngle Θ ri ri ≤ eucAngle Θ ri rj ∧ eucAngle Θ rj rj ≤ eucAngle Θ ri rj) ∧
        (rj ≤ ri → eucAngle Θ ri rj ≤ eucAngle Θ ri ri ∧ eucAngle Θ ri rj ≤ eucAngle Θ rj rj))) ∧
    -- 3. Hyperbolic two-circle angle theory
    (∀ Θ : ℝ, 0 < Θ → Θ < Real.pi →
      (∀ t : ℝ, 0 < t → hypAngle Θ t t = equalRadiusAngle Θ t) ∧
      (∀ ri rj : ℝ, 0 < ri → 0 < rj →
        0 < hypAngle Θ ri rj ∧ hypAngle Θ ri rj < Real.pi ∧
        Real.sin (hypAngle Θ ri rj) = Real.sinh rj * Real.sin Θ / hypSinhLen Θ ri rj) ∧
      (∀ ui uj : ℝ, ui < 0 → uj < 0 →
        let ri := hypRadOfU ui
        let rj := hypRadOfU uj
        let cl := hypCoshLen Θ ri rj
        let sl := hypSinhLen Θ ri rj
        let sd := Real.sinh ri * Real.sinh rj * Real.sin Θ / sl
        HasDerivAt (fun x => hypAngle Θ (hypRadOfU x) rj) (-(cl * sd / sl)) ui ∧
        HasDerivAt (fun y => hypAngle Θ ri (hypRadOfU y)) (sd / sl) uj ∧
        0 < sd / sl ∧ sd / sl ≤ hypAngle Θ ri rj / Real.sin Θ ∧
        -(Real.cosh (ri + rj) / Real.sin Θ * hypAngle Θ ri rj) ≤ -(cl * sd / sl) ∧
        -(cl * sd / sl) < 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧
        ∀ ri rj : ℝ, L < ri → 0 < rj → hypAngle Θ ri rj < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, δ < 0 ∧
        ∀ ui uj : ℝ, δ < ui → ui < 0 → uj < 0 →
          hypAngle Θ (hypRadOfU ui) (hypRadOfU uj) < ε) ∧
      (∀ C : ℝ, 1 < C → ∃ ε : ℝ, 0 < ε ∧
        ∀ ri uj uj' : ℝ, 0 < ri → uj < 0 → uj' < 0 → |uj' - uj| ≤ ε →
          hypAngle Θ ri (hypRadOfU uj') ≤ C * hypAngle Θ ri (hypRadOfU uj)) ∧
      (∀ ri rj : ℝ, 0 < ri → 0 < rj →
        (ri ≤ rj → hypAngle Θ ri ri ≤ hypAngle Θ ri rj ∧ hypAngle Θ rj rj ≤ hypAngle Θ ri rj) ∧
        (rj ≤ ri → hypAngle Θ ri rj ≤ hypAngle Θ ri ri ∧ hypAngle Θ ri rj ≤ hypAngle Θ rj rj))) ∧
    -- 4. Maximum principle and corollaries for infinite locally finite connected graphs
    (∀ {V : Type} [Nonempty V] (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
      (_hconn : G.Connected) (T : ℝ) (ω : V → V → ℝ → ℝ) (C C₀ : ℝ)
      (f g : V → ℝ → ℝ),
      0 < T →
      (∀ i j t, t ∈ Set.Icc 0 T → 0 ≤ ω i j t) →
      (∀ i t, t ∈ Set.Icc 0 T → ∑ j ∈ G.neighborFinset i, ω i j t < C) →
      (∀ i t, t ∈ Set.Icc 0 T → g i t ≤ C₀) →
      (∃ M : ℝ, ∀ i t, t ∈ Set.Icc 0 T → |f i t| ≤ M) →
      (∀ i, ContinuousOn (f i) (Set.Icc 0 T)) →
      (∀ i t, t ∈ Set.Ioc 0 T → HasDerivAt (f i) (deriv (f i) t) t) →
      ((∀ i t, t ∈ Set.Ioc 0 T → deriv (f i) t ≤ graphLap G (fun a b => ω a b t) (fun v => f v t) i + g i t * f i t) →
        (∀ i, f i 0 ≤ 0) →
        ∀ i t, t ∈ Set.Icc 0 T → f i t ≤ 0) ∧
      ((∀ i t, t ∈ Set.Ioc 0 T → deriv (f i) t = graphLap G (fun a b => ω a b t) (fun v => f v t) i + g i t * f i t) →
        (∀ i, f i 0 = 0) →
        ∀ i t, t ∈ Set.Icc 0 T → f i t = 0) ∧
      (∀ C₁ C₂ : ℝ, C₁ ≤ 0 → 0 ≤ C₂ →
        (∀ i t, t ∈ Set.Icc 0 T → g i t ≤ 0) →
        (∀ i t, t ∈ Set.Ioc 0 T → deriv (f i) t = graphLap G (fun a b => ω a b t) (fun v => f v t) i + g i t * f i t) →
        (∀ i, C₁ ≤ f i 0 ∧ f i 0 ≤ C₂) →
        ∀ i t, t ∈ Set.Icc 0 T → C₁ ≤ f i t ∧ f i t ≤ C₂)) ∧
    -- 5. Discrete Taylor estimate and uniform l2 energy decay
    ((∀ F : ℝ → ℝ, ContDiff ℝ 2 F → F 0 = 0 → deriv F 0 = 0 →
      ∃ δ₀ C₀ : ℝ, 0 < δ₀ ∧ 0 < C₀ ∧
        ∀ x : ℝ, |x| ≤ δ₀ → |F x| ≤ C₀ * x ^ 2 ∧ |deriv F x| ≤ C₀ * |x|) ∧
    (∀ {V : Type} [Infinite V] (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
      (_hconn : G.Connected) (u : ℕ → V → ℝ) (M : ℝ),
      0 ≤ M →
      (∀ n, Summable fun v : V => (u n v) ^ 2) →
      (∀ n, ∑' v : V, (u n v) ^ 2 ≤ M ^ 2) →
      (∀ n, Summable fun e : G.edgeSet =>
        Sym2.lift ⟨fun i j => (u n i - u n j) ^ 2, fun i j => by ring⟩ e.val) →
      Tendsto (fun n => edgeEnergy G (u n)) atTop (𝓝 0) →
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n : ℕ, K ≤ n → ∀ v : V, |u n v| ≤ ε)) := by
  sorry

end OMA.S_arxiv_2506_05036_c2
