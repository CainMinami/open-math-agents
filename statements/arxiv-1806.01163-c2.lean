-- corrects: arxiv-1806.01163
import Mathlib

/-!
# Eberhard's common strongly exposing projection: the case of a compact set and a ball

Source: https://arxiv.org/abs/1806.01163
Credit: @pankajarm; the problem is Andrew Eberhard's, from the VADU 2018 open problem session
written up by the source's authors.

Eberhard conjectures that for compact convex sets `C₁`, `C₂` in a Hilbert space there is a point `x`
whose nearest points `p₁ ∈ C₁`, `p₂ ∈ C₂` are strongly exposed by the normals `x - p₁`, `x - p₂`.
This is a partial answer: it proves the conjecture when `C₂` is a closed ball of positive radius
(in a nonzero space), with `C₁` any nonempty compact set, convex or not. The idea: `p₁` is a
farthest point of `C₁` from the centre `q` and `x` lies far out on the ray from `q` through `p₁`.
`StronglyExposingProjection C x p` says: `p` is a nearest point of `C` to `x ≠ p`, the hyperplane
with normal `x - p` supports `C` at `p`, and every sequence in `C` along which `⟪x - p, ·⟫` tends to
its maximum converges to `p`. The case of two general compact convex sets is not covered.
-/

namespace OMA.S_arxiv_1806_01163_c2

open Filter Set Metric
open scoped Topology RealInnerProductSpace

def StronglyExposingProjection {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (x p : E) : Prop :=
  p ∈ C ∧ x ≠ p ∧ (∀ y ∈ C, dist x p ≤ dist x y) ∧
    (∀ y ∈ C, ⟪x - p, y⟫ ≤ ⟪x - p, p⟫) ∧
    ∀ u : ℕ → E, (∀ n, u n ∈ C) →
      Tendsto (fun n => ⟪x - p, u n⟫) atTop (𝓝 ⟪x - p, p⟫) → Tendsto u atTop (𝓝 p)

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Nontrivial E] (C : Set E) (q : E) (r : ℝ), C.Nonempty → IsCompact C → 0 < r →
    ∃ x p₁ p₂ : E, StronglyExposingProjection C x p₁ ∧
      StronglyExposingProjection (closedBall q r) x p₂ := by
  sorry

end OMA.S_arxiv_1806_01163_c2
