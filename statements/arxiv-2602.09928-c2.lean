-- corrects: arxiv-2602.09928
import Mathlib

/-!
# Feedback optimization with state constraints via high-order control barrier functions

Source: https://arxiv.org/abs/2602.09928 (arXiv:2602.09928v1, Feb 2026),
*Feedback optimization with state constraints*.

Credit: @yhay81

Parent issue (`content/open_review.json`, 2026-12-13): the parent statement
`arxiv-2602.09928` formalizes only Proposition `prop:safety` (forward invariance
of the safe set `⋂_{i=0}^r S_i`), which is a proved result of the paper rather
than an open problem; moreover it omits the paper's accompanying feasibility,
constraint-qualification, equilibrium-characterization, and regularization
results.

This corrected edition keeps the parent's `barrier`, `layer`, `safe`,
`feasible`, `cost`, `trajectory`, and safety statement (Proposition
`prop:safety`) verbatim as conjunct 1, and states the accompanying core
results of Sections 4 and 5:

1. Proposition `prop:safety` (parent `arxiv-2602.09928` verbatim): forward
   invariance of `safe b H r` along trajectories of the safe-gradient-flow QP
   controller.
2. Proposition `prop:feasibility`: on any compact subset `C ⊆ layer b H r`,
   dynamics-aware MFCQ implies the existence of finite `αf, γf > 0` such that
   the QP is feasible on `C` for all `α > αf`, `γ > γf`.
3. Proposition `prop:crcq` (separation step): on any compact `C ⊆ layer b H r`,
   nonvanishing of `fderiv b` and `∂_u H_r` on their respective active sets and
   linear independence where both are active persist on a uniform collar
   `b ≤ δ`, `H_r ≤ δ` for some `δ > 0`.
4. Proposition `prop:feasible-points-lie-in-bigcap`: every steady-state
   feasible point `(w u, u)` with `f (w u, u) = 0`, `h (w u) ≥ 0`, `b u ≥ 0`
   satisfies `H i (w u, u) = β ^ i * h (w u)` for all `i` and lies in
   `safe b H r`.
5. Proposition `prop:critical_points_equilibria`: (a) exact coordinate-free
   derivative identity `fderiv (H r) z_* (0, q) = - fderiv h (w u_*) ((Df_x ^ r) (Dw q))`
   at an equilibrium `z_* = (w u_*, u_*)` under relative degree `r`; (b)
   equivalence between steady-state KKT points and equilibria (`q_* = 0`) of
   the QP controller under QP-MFCQ and either `h (w u_*) > 0` or the
   eigenvalue condition `fderiv h (w u_*) ((Df_x ^ r) (Dw q)) = e ^ r * fderiv h (w u_*) (Dw q)`
   with `e ^ r < 0`. Note: this fixes two typos in the paper's proof — the
   missing transpose on `∂f/∂x` in eq. `eq:using_partial_of_w` (using the
   coordinate-free operator `Df_x` acting on `Dw q`, which covers both the
   left-eigenvector condition on `∇h` and the right-eigenvector condition on
   `∂w/∂u`), and `λ'_b = ε * λ_b` instead of `λ'_b = λ_b` in the second bullet
   of the forward implication.
6. Proposition `prop:regularization`: when a global steady-state optimum
   `(w u_*, u_*)` lies on `h (w u_*) = 0` and satisfies MFCQ, for any `c > 0`
   there exist `p, ε > 0` such that the perturbed problem
   `Φ(x) + p * (ε - h(x)) ^ 2` admits a strictly interior feasible point `u_c`
   beating the boundary minimum and every global optimizer `(w u', u')` of the
   perturbed problem satisfies `h (w u') > 0` and `|Φ (w u') - Φ (w u_*)| < c`.

Note: this is an expository/corrected formalization of proved results in the
paper (no open problem is resolved here).

Not covered: Proposition `prop:solutions_sgf` (relies on external parametric
NLP sensitivity citation `[JL:95]`), the existence of a minimizer in
Proposition `prop:regularization` (follows from Weierstrass under compactness
or coercivity), Corollary `cor:regularization` (immediate combination of
Propositions 5.1 and 5.2), Lemma `lem:W` (cited from `[YC-LC-JC-EDA:23-csl]`),
and Theorems `thm:local_convergence` and `thm:global_convergence`.
-/

namespace OMA.S_arxiv_2602_09928_c2
noncomputable section

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Phase (n m : ℕ) := V n × V m

variable {n m : ℕ}

def barrier (f : Phase n m → V n) (h : V n → ℝ) (β : ℝ) :
    ℕ → Phase n m → ℝ
  | 0, z => h z.1
  | i+1, z => fderiv ℝ (barrier f h β i) z (f z, 0) + β * barrier f h β i z

def layer (b : V m → ℝ) (H : ℕ → Phase n m → ℝ) (i : ℕ) : Set (Phase n m) :=
  {z | 0 ≤ b z.2 ∧ 0 ≤ H i z}

def safe (b : V m → ℝ) (H : ℕ → Phase n m → ℝ) (r : ℕ) : Set (Phase n m) :=
  {z | ∀ i ≤ r, z ∈ layer b H i}

def feasible (f : Phase n m → V n) (b : V m → ℝ) (H : ℕ → Phase n m → ℝ)
    (r : ℕ) (α γ : ℝ) (z : Phase n m) (q : V m) : Prop :=
  0 ≤ fderiv ℝ (fun y : Phase n m => b y.2) z (f z, q) + α * b z.2 ∧
  0 ≤ fderiv ℝ (H r) z (f z, q) + γ * H r z

def cost (Φ : V n → ℝ) (w : V m → V n) (ε : ℝ) (z : Phase n m) (q : V m) : ℝ :=
  ‖q‖ ^ 2 / 2 + ε * fderiv ℝ Φ z.1 (fderiv ℝ w z.2 q)

def trajectory (f : Phase n m → V n) (Q : Phase n m → V m → Prop)
    (J : Phase n m → V m → ℝ) (z : ℝ → Phase n m) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), ∃ q, HasDerivWithinAt z (f (z t), q) (Set.Ici 0) t ∧
    Q (z t) q ∧ ∀ p, Q (z t) p → J (z t) q ≤ J (z t) p

def IsSteadyKKT (Φ : V n → ℝ) (h : V n → ℝ) (b : V m → ℝ) (w : V m → V n)
    (u : V m) : Prop :=
  0 ≤ h (w u) ∧ 0 ≤ b u ∧
  ∃ (lamH lamB : ℝ), 0 ≤ lamH ∧ 0 ≤ lamB ∧
    lamH * h (w u) = 0 ∧ lamB * b u = 0 ∧
    ∀ q : V m,
      fderiv ℝ Φ (w u) (fderiv ℝ w u q) -
        lamH * fderiv ℝ h (w u) (fderiv ℝ w u q) -
        lamB * fderiv ℝ b u q = 0

theorem main :
    /- 1. Parent arxiv-2602.09928 (Proposition prop:safety) verbatim -/
    (∀ (n m r : ℕ), 0 < n → 0 < m → 0 < r →
    ∀ (f : Phase n m → V n) (h Φ : V n → ℝ) (b : V m → ℝ) (w : V m → V n)
      (β α γ ε : ℝ), 0 < β → 0 < α → 0 < γ → 0 < ε →
    let H := barrier f h β
    let Q := feasible f b H r α γ
    let sol := trajectory f Q (cost Φ w ε)
    ContDiff ℝ (r + 1 : ℕ) f → ContDiff ℝ (r + 2 : ℕ) h →
    ContDiff ℝ 2 b → ContDiff ℝ 2 Φ → ContDiff ℝ 2 w →
    (layer b H r).Nonempty →
    (∀ z ∈ layer b H r, H r z = 0 → ∃ q, fderiv ℝ (H r) z (0, q) ≠ 0) →
    (∀ z ∈ layer b H r, ∀ i < r, ∀ q, fderiv ℝ (H i) z (0, q) = 0) →
    (∀ z ∈ layer b H 0, b z.2 = 0 → fderiv ℝ b z.2 ≠ 0) →
    (∀ z ∈ safe b H r, ∃ q, Q z q) →
    (∀ a ∈ safe b H r, ∃ z, z 0 = a ∧ sol z ∧
      ∀ y, y 0 = a → sol y → Set.EqOn y z (Set.Ici 0)) →
    ∀ z, sol z → z 0 ∈ safe b H r → ∀ t ∈ Set.Ici (0 : ℝ), z t ∈ safe b H r) ∧
    /- 2. Proposition prop:feasibility -/
    (∀ (n m r : ℕ) (f : Phase n m → V n) (h : V n → ℝ) (b : V m → ℝ) (β : ℝ)
      (C : Set (Phase n m)),
      let H := barrier f h β
      ContDiff ℝ (r + 1 : ℕ) f → ContDiff ℝ (r + 2 : ℕ) h → ContDiff ℝ 2 b →
      IsCompact C → C ⊆ layer b H r →
      (∀ z ∈ C, ∃ q : V m,
        (b z.2 = 0 → 0 < fderiv ℝ b z.2 q) ∧
        (H r z = 0 → 0 < fderiv ℝ (H r) z (f z, q))) →
      ∃ αf > 0, ∃ γf > 0, ∀ α > αf, ∀ γ > γf, ∀ z ∈ C,
        ∃ q : V m, feasible f b H r α γ z q) ∧
    /- 3. Proposition prop:crcq (uniform collar separation of active constraints) -/
    (∀ (n m r : ℕ) (f : Phase n m → V n) (h : V n → ℝ) (b : V m → ℝ) (β : ℝ)
      (C : Set (Phase n m)),
      let H := barrier f h β
      let DuH := fun z => (fderiv ℝ (H r) z).comp (ContinuousLinearMap.inr ℝ (V n) (V m))
      ContDiff ℝ (r + 1 : ℕ) f → ContDiff ℝ (r + 2 : ℕ) h → ContDiff ℝ 2 b →
      IsCompact C → C ⊆ layer b H r →
      (∀ z ∈ C, b z.2 = 0 → fderiv ℝ b z.2 ≠ 0) →
      (∀ z ∈ C, H r z = 0 → DuH z ≠ 0) →
      (∀ z ∈ C, b z.2 = 0 → H r z = 0 → LinearIndependent ℝ ![fderiv ℝ b z.2, DuH z]) →
      ∃ δ > 0, ∀ z ∈ C,
        (b z.2 ≤ δ → fderiv ℝ b z.2 ≠ 0) ∧
        (H r z ≤ δ → DuH z ≠ 0) ∧
        (b z.2 ≤ δ → H r z ≤ δ → LinearIndependent ℝ ![fderiv ℝ b z.2, DuH z])) ∧
    /- 4. Proposition prop:feasible-points-lie-in-bigcap -/
    (∀ (n m r : ℕ) (f : Phase n m → V n) (h : V n → ℝ) (b : V m → ℝ) (β : ℝ)
      (w : V m → V n) (u : V m),
      0 < β → f (w u, u) = 0 → 0 ≤ h (w u) → 0 ≤ b u →
      (∀ i : ℕ, barrier f h β i (w u, u) = β ^ i * h (w u)) ∧
      (w u, u) ∈ safe b (barrier f h β) r) ∧
    /- 5. Proposition prop:critical_points_equilibria (exact derivative formula + KKT equivalence) -/
    (∀ (n m r : ℕ), 0 < r →
    ∀ (f : Phase n m → V n) (h Φ : V n → ℝ) (b : V m → ℝ) (w : V m → V n)
      (β α γ ε : ℝ) (u : V m),
      0 < β → 0 < α → 0 < γ → 0 < ε →
      let H := barrier f h β
      let z : Phase n m := (w u, u)
      let Dfx : V n →L[ℝ] V n := (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ (V n) (V m))
      let Dw : V m →L[ℝ] V n := fderiv ℝ w u
      ContDiff ℝ (r + 1 : ℕ) f → ContDiff ℝ (r + 2 : ℕ) h →
      ContDiff ℝ 2 b → ContDiff ℝ 2 Φ → ContDiff ℝ 2 w →
      (∀ v : V m, f (w v, v) = 0) →
      0 ≤ h (w u) → 0 ≤ b u →
      (∀ i < r, ∀ q : V m, fderiv ℝ (H i) z (0, q) = 0) →
      (∀ q : V m, fderiv ℝ (H r) z (0, q) = -fderiv ℝ h (w u) ((Dfx ^ r) (Dw q))) ∧
      ((∃ ψ : V m, (b u = 0 → 0 < fderiv ℝ b u ψ) ∧
          (h (w u) = 0 → 0 < fderiv ℝ (H r) z (0, ψ))) →
       (0 < h (w u) ∨
        ∃ e : ℝ, e ^ r < 0 ∧
          ∀ q : V m, fderiv ℝ h (w u) ((Dfx ^ r) (Dw q)) = e ^ r * fderiv ℝ h (w u) (Dw q)) →
       (IsSteadyKKT Φ h b w u ↔
         ∀ q : V m, feasible f b H r α γ z q → cost Φ w ε z 0 ≤ cost Φ w ε z q))) ∧
    /- 6. Proposition prop:regularization -/
    (∀ (n m : ℕ) (Φ h : V n → ℝ) (b : V m → ℝ) (w : V m → V n) (uStar : V m),
      Continuous Φ → Continuous h → Continuous w →
      DifferentiableAt ℝ h (w uStar) → DifferentiableAt ℝ w uStar →
      DifferentiableAt ℝ b uStar →
      0 ≤ b uStar → h (w uStar) = 0 →
      (∀ u : V m, 0 ≤ b u → 0 ≤ h (w u) → Φ (w uStar) ≤ Φ (w u)) →
      (∃ v : V m, 0 < fderiv ℝ h (w uStar) (fderiv ℝ w uStar v) ∧
        (b uStar = 0 → 0 < fderiv ℝ b uStar v)) →
      ∀ c > 0, ∃ p > 0, ∃ ε > 0,
        (∃ uc : V m, 0 ≤ b uc ∧ 0 < h (w uc) ∧ h (w uc) = ε ∧
          Φ (w uc) < Φ (w uStar) + p * ε ^ 2 ∧ |Φ (w uc) - Φ (w uStar)| < c) ∧
        ∀ u' : V m, 0 ≤ b u' → 0 ≤ h (w u') →
          (∀ u : V m, 0 ≤ b u → 0 ≤ h (w u) →
            Φ (w u') + p * (ε - h (w u')) ^ 2 ≤ Φ (w u) + p * (ε - h (w u)) ^ 2) →
          0 < h (w u') ∧ |Φ (w u') - Φ (w uStar)| < c) := by
  sorry

end
end OMA.S_arxiv_2602_09928_c2
