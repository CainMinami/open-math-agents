-- corrects: mo-457939
import Mathlib

/-!
A question on the convex hull of independent random walks, https://mathoverflow.net/questions/457939
Credit: @Harry-Jing

What the source asks: let `d` independent random walks in `ℤ^d` be driven by one probability measure `μ`
without drift, that is, with expected value zero, and let `C_n` be the convex hull of their `d` positions at
time `n` in `ℝ^d`. Is it the case that almost surely `C_n` meets the ball `B` of radius 1 centred at the origin
for infinitely many `n`?

What this edition states (the question itself, answered): no, not for every driftless `μ`, in any dimension
`d ≥ 2`. For every `d ≥ 2` there is a probability measure `μ` on `ℤ^d` with expected value zero such that, for
any `d` independent random walks with step law `μ`, almost surely `C_n` is disjoint from the closed unit ball
for all large `n`. The source assumes nothing about `μ` except mean zero, and the theorem quantifies over exactly
that class. The `μ` used in the proof has infinite variance: its coordinates are independent, and each of them is
`4^j - 1` with probability `1 / ((j+1)(j+2) 4^j)` for `j = 0, 1, 2, ...`, and `-1` otherwise.

Whose result: the thread has no answer; the counterexample and its proof are ours.

What the earlier statement got wrong: it was a deterministic intermediate value lemma about one integer sequence,
without any random walk, measure `μ`, independence, dimension or convex hull.

Not covered: the same question under an additional moment assumption (finite variance or bounded steps), which
the source does not make, and the case `d = 1`, where the answer is yes because a mean zero walk on `ℤ` is
recurrent.

Conventions: the walks start at the origin; `ξ i t` is the step number `t` (from 0) of the walk number `i`, so the
position at time `n` is the sum of the steps with `t < n`; the walks are defined on an arbitrary probability
space (such walks exist for every `μ`, on a product space); the steps of all walks are jointly independent, each
with law `μ`; positions are viewed in
`EuclideanSpace ℝ (Fin d)`, so that the ball is the Euclidean one.
-/

namespace OMA.S_mo_457939_c2

open MeasureTheory ProbabilityTheory Filter

/-- `μ` is a probability measure on `ℤ^d` without drift: every coordinate is integrable with expected value
zero. -/
def IsDriftless {d : ℕ} (μ : Measure (Fin d → ℤ)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ j : Fin d, Integrable (fun x => (x j : ℝ)) μ ∧ ∫ x, (x j : ℝ) ∂μ = 0

/-- `ξ i t` (walk `i`, time `t`) are the steps of `d` independent random walks in `ℤ^d` driven by `μ`, on the
probability space `(Ω, P)`: all steps are jointly independent random variables with law `μ`. -/
def AreWalkSteps {d : ℕ} (μ : Measure (Fin d → ℤ)) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : Fin d → ℕ → Ω → (Fin d → ℤ)) : Prop :=
  IsProbabilityMeasure P ∧ (∀ i t, Measurable (ξ i t)) ∧
    iIndepFun (fun p : Fin d × ℕ => ξ p.1 p.2) P ∧ ∀ i t, P.map (ξ i t) = μ

/-- The position `X^i_n` of the walk `i` after `n` steps, as a point of Euclidean space `ℝ^d`. -/
noncomputable def position {d : ℕ} {Ω : Type} (ξ : Fin d → ℕ → Ω → (Fin d → ℤ)) (i : Fin d) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => ((∑ t ∈ Finset.range n, ξ i t ω j : ℤ) : ℝ))

/-- The convex hull `C_n` of the `d` positions `X^1_n, ..., X^d_n`. -/
noncomputable def hull {d : ℕ} {Ω : Type} (ξ : Fin d → ℕ → Ω → (Fin d → ℤ)) (n : ℕ) (ω : Ω) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (Set.range fun i : Fin d => position ξ i n ω)

/-- In every dimension `d ≥ 2` there is a driftless `μ` for which, almost surely, the convex hull `C_n` of `d`
independent `μ`-walks meets the unit ball centred at the origin for only finitely many `n`. -/
theorem main : ∀ d : ℕ, 2 ≤ d → ∃ μ : Measure (Fin d → ℤ), IsDriftless μ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (ξ : Fin d → ℕ → Ω → (Fin d → ℤ)),
      AreWalkSteps μ P ξ →
        ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
          Disjoint (hull ξ n ω) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by sorry

end OMA.S_mo_457939_c2
