-- corrects: arxiv-2110.14008
import Mathlib

/-!
Exact sampling and fast mixing of Activated Random Walk (Lionel Levine, Feng Liang), https://arxiv.org/abs/2110.14008
Credit: @pankajarm

A reduction of the cutoff conjecture to its upper half. `ParticleChain V` is any Markov chain on the sets of occupied
sites of a finite set `V` in which one step raises the number of particles by at most one, with a stationary law `π`;
the Activated Random Walk chain is of this kind, because a step adds one particle and particles are never created.
Part 1: the worst-case total variation distance at time `t` is at least `(mean number of particles under π - t) / |V|`.
Part 2: let such chains on `V 0, V 1, ...` have stationary particle density converging to `ζ > 0` in probability. Then
there is cutoff at time `ζ |V n|` if and only if for every `δ > 0` the distance at time `(1 + δ) ζ |V n|` tends to `0`.
This is a partial answer: the upper bound on the mixing time stays open, the convergence of the density in probability
is a hypothesis, and the Activated Random Walk dynamics itself is not formalized.
-/

namespace OMA.S_arxiv_2110_14008_c2
open Filter Topology

/-- A Markov chain on subsets of `V` (occupied sites) gaining at most one particle per step, with a stationary law. -/
structure ParticleChain (V : Type) [Fintype V] [DecidableEq V] where
  P : Matrix (Finset V) (Finset V) ℝ
  nonneg : ∀ s u, 0 ≤ P s u
  row : ∀ s, ∑ u, P s u = 1
  step : ∀ s u, P s u ≠ 0 → u.card ≤ s.card + 1
  π : Finset V → ℝ
  π_nonneg : ∀ s, 0 ≤ π s
  π_sum : ∑ s, π s = 1
  stationary : ∀ u, ∑ s, π s * P s u = π u

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Worst-case total variation distance to the stationary law after `t` steps. -/
noncomputable def ParticleChain.dist (C : ParticleChain V) (t : ℕ) : ℝ :=
  ⨆ s, (∑ u, |(C.P ^ t) s u - C.π u|) / 2

/-- The `ε`-mixing time. -/
noncomputable def ParticleChain.tmix (C : ParticleChain V) (ε : ℝ) : ℕ := sInf {t | C.dist t ≤ ε}

theorem main :
    (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (C : ParticleChain V) (t : ℕ),
      ((∑ s, C.π s * (s.card : ℝ)) - t) / Fintype.card V ≤ C.dist t) ∧
    ∀ (V : ℕ → Type) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (C : ∀ n, ParticleChain (V n)) (ζ : ℝ), 0 < ζ →
      Tendsto (fun n => Fintype.card (V n)) atTop atTop →
      (∀ δ : ℝ, 0 < δ → Tendsto (fun n => ∑ s with δ * Fintype.card (V n) <
        |(s.card : ℝ) - ζ * Fintype.card (V n)|, (C n).π s) atTop (𝓝 0)) →
      ((∀ ε : ℝ, 0 < ε → ε < 1 →
          Tendsto (fun n => ((C n).tmix ε : ℝ) / (ζ * Fintype.card (V n))) atTop (𝓝 1)) ↔
        ∀ δ : ℝ, 0 < δ → Tendsto (fun n => (C n).dist ⌈(1 + δ) * (ζ * Fintype.card (V n))⌉₊) atTop (𝓝 0)) := by sorry

end OMA.S_arxiv_2110_14008_c2
