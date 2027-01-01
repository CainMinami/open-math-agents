-- corrects: mo-418206
import Mathlib

/-!
# Asymptotic uniform convexity conditions for subsets of the unit ball `B_X`
Source: https://mathoverflow.net/questions/418206, asked by Kevin Beanland.

Let `B_X` be the closed unit ball of a Banach space `X`, let `K ⊆ B_X` have closed convex hull
`B_X`, and let `0 < τ, σ < 1`. Consider the conditions
(1) whenever a net `(x_λ) ⊆ B_X` converges weakly to some `x ∈ X` and `inf_λ ‖x_λ - x‖ ≥ τ`,
    then `‖x‖ ≤ 1 - σ`;
(2) whenever a net `(x_λ) ⊆ K` converges weakly to some `x ∈ X` and `inf_λ ‖x_λ - x‖ ≥ bτ`,
    then `‖x‖ ≤ 1 - aσ`.
The question asks to show that there are constants `0 < b < 1 < a` such that (1) and (2) are
equivalent for every Banach space `X`, every such `K` and all such `τ, σ`. The asker names the
obstruction: how to pass from the statement about nets in `K` to the statement about `B_X`, that
is, how to prove (2) ⇒ (1).

The earlier statement mo-418206 stated the literal equivalence, which community review
(issue 201862) found false for a trivial reason: for `K = B_X` in `ℓ²` the direction (1) ⇒ (2)
fails because `b < 1 < a`.

How `main` matches the question. `main` says: there are constants `0 < b < 1 < a` such that for
every real Banach space `X`, every `K ⊆ B_X` with `closure (convexHull ℝ K) = B_X` and all
`τ, σ ∈ (0, 1)`, condition (2) for `K` with the constants `b * τ, a * σ` implies condition (1) for
`B_X` with `τ, σ`. This is the direction the asker asks about, and it is weaker than the literal
equivalence, so a refutation of `main` refutes the literal equivalence as well. (The refutation
in the proof file uses one example, in `c₀`, that works for every `b > 0` and every real `a`, so
it does not depend on the ordering `b < 1 < a` that made the literal version trivially false.)
`NetCondition S τ σ` is the common shape of (1) (with `S = B_X`) and (2) (with `S = K`). A net
is a map from a nonempty directed preorder `I`; weak convergence means convergence of
`φ (x_λ)` to `φ x` for every continuous linear functional `φ`. Since `I` is nonempty,
`inf_λ ‖x_λ - x‖ ≥ τ` is the same as `‖x_λ - x‖ ≥ τ` for every `λ`, which is how it is written.
Banach spaces are real; a complex Banach space is a real one with the same norm and the same
weak topology.
Prior work: none found on the question itself (the page has no answers and no comments). The
`ℓ²` remark about the literal equivalence is from the community review of mo-418206
(issue 201862).
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_418206_c2

open Filter
open scoped Topology

/-- `NetCondition S τ σ`: whenever a net `(u i)` in `S`, indexed by a nonempty directed preorder,
converges weakly to some `x` (that is, `φ (u i) → φ x` for every continuous linear functional
`φ`) and `‖u i - x‖ ≥ τ` for every index `i`, then `‖x‖ ≤ 1 - σ`. -/
def NetCondition {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Set X) (τ σ : ℝ) : Prop :=
  ∀ (I : Type) [Preorder I] [IsDirectedOrder I] [Nonempty I] (u : I → X) (x : X),
    (∀ i, u i ∈ S) → (∀ φ : X →L[ℝ] ℝ, Tendsto (fun i => φ (u i)) atTop (𝓝 (φ x))) →
    (∀ i, τ ≤ ‖u i - x‖) → ‖x‖ ≤ 1 - σ

/-- There are constants `0 < b < 1 < a` such that for every real Banach space `X`, every
`K ⊆ B_X` whose closed convex hull is `B_X`, and all `τ, σ ∈ (0, 1)`: if condition (2) holds for
`K` with `b * τ, a * σ`, then condition (1) holds for `B_X` with `τ, σ`. -/
theorem main : ∃ b a : ℝ, 0 < b ∧ b < 1 ∧ 1 < a ∧
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (K : Set X), K ⊆ Metric.closedBall 0 1 →
      closure (convexHull ℝ K) = Metric.closedBall 0 1 →
      ∀ τ σ : ℝ, 0 < τ → τ < 1 → 0 < σ → σ < 1 →
      NetCondition K (b * τ) (a * σ) → NetCondition (Metric.closedBall (0 : X) 1) τ σ := by
  sorry

end OMA.S_mo_418206_c2
