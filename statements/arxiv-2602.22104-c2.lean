-- corrects: arxiv-2602.22104
import Mathlib

/-!
On the absence of time-translation symmetry breaking in some non-reversible interacting particle systems, https://arxiv.org/abs/2602.22104
Credit: @Harry-Jing

What the source asks: can an interacting particle system on the lattice `ℤ^d` with short-range interactions and
strictly positive rates have a non-trivial time-periodic orbit in the space of probability measures (time-translation
symmetry breaking)? The general conjecture is that this is impossible for `d = 1` and `d = 2`, also without
reversibility.

What this edition states: a PARTIAL answer, namely the main result of the source, Theorem 2.1 together with
Corollary 2.2 of Jonas Köppl, arXiv:2602.22104. If `d` is 1 or 2, the rates satisfy the conditions (R1)-(R4) of the
paper, and some product measure `μ` is time-stationary, then every measure on a time-periodic orbit equals `μ` and every
time-stationary measure equals `μ` (in the notation of the paper `𝒪 = 𝒮 = {μ}`); in particular the system has no
time-translation symmetry breaking. Neither reversibility nor translation invariance is assumed.

What the earlier statement got wrong: it was only Lemma 5.7 of the paper, an elementary fact about real sequences, in
which no particle system and no periodic orbit occur.

What is NOT covered: the full conjecture, which drops the hypothesis that a product measure is stationary, remains open
and is not claimed here. Nothing is said about `d ≥ 3`.

Conventions.
* A site is a function `Fin d → ℤ`, the local state space `{1, ..., q}` is `Fin q`, a configuration is a function from
  sites to `Fin q` with the product topology and the product sigma-algebra. `‖y‖` is the sup norm of a site; all norms
  on `ℤ^d` give the same condition (R4).
* The rate `c x i η` is the rate `c_x(η, i)` at which the spin at `x` jumps to `i` when the configuration is `η`. Rates
  are elements of `C(Config d q, ℝ)`; this is the continuity condition (R2).
* In (R4) the oscillations of the rates are summed over the target state `i`, as in condition (L2) of the paper and as
  its proof uses them. The display (R4) of the paper writes only the total rate `c_x`; the proof (Lemmas 5.2 and 5.3)
  needs the oscillations of the individual rates, so they are what is assumed here. For `q = 2` the two readings agree
  up to the rates `c_x(η, η_x)` of jumps which change nothing and do not enter the dynamics.
* The semigroup of the process is a hypothesis, not a construction: `P` is any Markov semigroup on `C(Config d q, ℝ)`
  (Liggett, Interacting Particle Systems, Definition I.1.4) whose generator is given on local functions by the formula
  of the paper. That such a semigroup exists is the classical theorem of Liggett quoted in the paper.
* The evolved measure `ν P_t` is characterised, as in Liggett, by `∫ f d(ν P_t) = ∫ P_t f dν` for all continuous `f`.
-/

namespace OMA.S_arxiv_2602_22104_c2

open MeasureTheory Filter Topology NNReal

/-- The sites of the lattice `ℤ^d`. -/
abbrev Site (d : ℕ) : Type := Fin d → ℤ

/-- The configurations `{1, ..., q}^(ℤ^d)`. -/
abbrev Config (d q : ℕ) : Type := Site d → Fin q

/-- The oscillation `δ_y f` of `f` at the site `y`: the supremum of `|f η - f ξ|` over all pairs of configurations
which agree at every site other than `y`. -/
noncomputable def osc {d q : ℕ} (y : Site d) (f : C(Config d q, ℝ)) : ℝ :=
  ⨆ p : {p : Config d q × Config d q // ∀ z, z ≠ y → p.1 z = p.2 z}, |f p.1.1 - f p.1.2|

/-- The conditions (R1), (R3), (R4) on the rates; the continuity (R2) is part of the type of `c`. -/
structure RateAssumptions {d q : ℕ} (c : Site d → Fin q → C(Config d q, ℝ)) : Prop where
  /-- (R1): the sum over `i` of the sup norms of `c x i` is bounded uniformly in the site `x`. -/
  bounded : BddAbove (Set.range fun x : Site d => ∑ i, ‖c x i‖)
  /-- (R3): the rates are bounded away from zero. -/
  positive : ∃ κ : ℝ, 0 < κ ∧ ∀ x i η, κ ≤ c x i η
  /-- (R4): the interaction is short-range, the sum over `y` of `|y| sup_x δ_(x+y) c_x` is finite. -/
  shortRange : Summable fun y : Site d => ‖y‖ * ⨆ x : Site d, ∑ i, osc (x + y) (c x i)

/-- A local function: it depends only on the spins in a finite set of sites. -/
def IsLocal {d q : ℕ} (f : C(Config d q, ℝ)) : Prop :=
  ∃ Λ : Finset (Site d), ∀ η ξ : Config d q, (∀ x ∈ Λ, η x = ξ x) → f η = f ξ

/-- The formula for the generator: the sum over sites `x` and states `i` of `c_x(η, i) (f(η^(x,i)) - f(η))`, where
`η^(x,i)` is `η` with the spin at `x` replaced by `i`. For local `f` only finitely many sites contribute. -/
noncomputable def generatorFormula {d q : ℕ} (c : Site d → Fin q → C(Config d q, ℝ))
    (f : C(Config d q, ℝ)) (η : Config d q) : ℝ :=
  ∑' x : Site d, ∑ i : Fin q, c x i η * (f (Function.update η x i) - f η)

/-- Markov semigroups on the continuous functions (Liggett, Definition I.1.4). -/
structure IsMarkovSemigroup {d q : ℕ} (P : ℝ≥0 → C(Config d q, ℝ) →ₗ[ℝ] C(Config d q, ℝ)) : Prop where
  /-- `P_0` is the identity. -/
  zero : ∀ f, P 0 f = f
  /-- The semigroup property. -/
  add : ∀ s t f, P (s + t) f = P s (P t f)
  /-- Constants are preserved. -/
  one : ∀ t, P t 1 = 1
  /-- Positivity. -/
  nonneg : ∀ t f, 0 ≤ f → 0 ≤ P t f
  /-- Right continuity in the sup norm. -/
  rightCont : ∀ f t, ContinuousWithinAt (fun s => P s f) (Set.Ici t) t

/-- `P` is the semigroup of the particle system with rates `c`: for every local function `f`, the quotients
`(P_t f - f) / t` converge in sup norm, as `t` decreases to zero, to the function given by the generator formula. -/
def HasGenerator {d q : ℕ} (P : ℝ≥0 → C(Config d q, ℝ) →ₗ[ℝ] C(Config d q, ℝ))
    (c : Site d → Fin q → C(Config d q, ℝ)) : Prop :=
  ∀ f g : C(Config d q, ℝ), IsLocal f → (∀ η, g η = generatorFormula c f η) →
    Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (P t f - f)) (𝓝[>] 0) (𝓝 g)

/-- `EvolvesTo P t ν ν'` says `ν' = ν P_t`: started from `ν`, the law at time `t` is `ν'`. -/
def EvolvesTo {d q : ℕ} (P : ℝ≥0 → C(Config d q, ℝ) →ₗ[ℝ] C(Config d q, ℝ)) (t : ℝ≥0)
    (ν ν' : ProbabilityMeasure (Config d q)) : Prop :=
  ∀ f : C(Config d q, ℝ), ∫ η, f η ∂(ν' : Measure (Config d q)) = ∫ η, P t f η ∂(ν : Measure (Config d q))

/-- The set `𝒮` of time-stationary measures. -/
def stationaryMeasures {d q : ℕ} (P : ℝ≥0 → C(Config d q, ℝ) →ₗ[ℝ] C(Config d q, ℝ)) :
    Set (ProbabilityMeasure (Config d q)) :=
  {ν | ∀ s : ℝ≥0, EvolvesTo P s ν ν}

/-- The set `𝒪` of measures which lie on a time-periodic orbit: `ν P_T = ν` for some `T > 0`. -/
def periodicMeasures {d q : ℕ} (P : ℝ≥0 → C(Config d q, ℝ) →ₗ[ℝ] C(Config d q, ℝ)) :
    Set (ProbabilityMeasure (Config d q)) :=
  {ν | ∃ T : ℝ≥0, 0 < T ∧ EvolvesTo P T ν ν}

/-- Time-translation symmetry breaking (TTSB): there are `ν` and `τ > 0` with `ν P_τ = ν`, and `ν P_s ≠ ν` for all
`0 < s < τ`. -/
def TimeTranslationSymmetryBreaking {d q : ℕ}
    (P : ℝ≥0 → C(Config d q, ℝ) →ₗ[ℝ] C(Config d q, ℝ)) : Prop :=
  ∃ (ν : ProbabilityMeasure (Config d q)) (τ : ℝ≥0), 0 < τ ∧ EvolvesTo P τ ν ν ∧
    ∀ s : ℝ≥0, 0 < s → s < τ → ¬ EvolvesTo P s ν ν

/-- A product measure: the spins at different sites are independent, with arbitrary single-site laws `m x`. -/
def IsProductMeasure {d q : ℕ} (μ : ProbabilityMeasure (Config d q)) : Prop :=
  ∃ m : Site d → ProbabilityMeasure (Fin q),
    (μ : Measure (Config d q)) = Measure.infinitePi fun x => (m x : Measure (Fin q))

/-- Köppl, Theorem 2.1 and Corollary 2.2: in dimensions one and two, if a product measure `μ` is stationary, then
`𝒪 = 𝒮 = {μ}` and there is no time-translation symmetry breaking. -/
theorem main : ∀ (d q : ℕ), (d = 1 ∨ d = 2) →
    ∀ c : Site d → Fin q → C(Config d q, ℝ), RateAssumptions c →
    ∀ P : ℝ≥0 → C(Config d q, ℝ) →ₗ[ℝ] C(Config d q, ℝ), IsMarkovSemigroup P → HasGenerator P c →
    ∀ μ : ProbabilityMeasure (Config d q), IsProductMeasure μ → μ ∈ stationaryMeasures P →
      periodicMeasures P = {μ} ∧ stationaryMeasures P = {μ} ∧ ¬ TimeTranslationSymmetryBreaking P := by sorry

end OMA.S_arxiv_2602_22104_c2
