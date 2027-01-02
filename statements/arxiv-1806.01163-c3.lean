-- corrects: arxiv-1806.01163-c2
import Mathlib

/-!
Eberhard's conjecture on simultaneously strongly exposing projection normals
(Section 4, Projections onto compact convex sets, of the VADU 2018 Open Problem
Session, https://arxiv.org/abs/1806.01163, pp. 3-4).

Given two compact convex sets `C₁`, `C₂` in a real Hilbert space `E`, the
conjecture asks whether there always exists a point `x : E` whose metric
projections `p₁ ∈ C₁` and `p₂ ∈ C₂` have normals `x - p₁` and `x - p₂`
defining supporting hyperplanes that strongly expose `{p₁}` in `C₁` and `{p₂}`
in `C₂` respectively (in the sense of Fabian et al., Definition 8.27:
`⟪x - pᵢ, ·⟫` attains its supremum on `Cᵢ` at `pᵢ`, and every sequence in `Cᵢ`
along which `⟪x - pᵢ, ·⟫` converges to `⟪x - pᵢ, pᵢ⟫` converges in norm to `pᵢ`).

The prior edition `arxiv-1806.01163-c2` only proved the special case where `C₂`
is a closed ball of positive radius, leaving two general compact convex sets
unresolved. This edition states the full two-set theorem (indeed for any two
nonempty closed bounded convex sets in a nontrivial real Hilbert space, which
in particular implies the conjecture for any two nonempty compact convex sets
since every compact set in a Hilbert space is closed and bounded, and also
covers closed balls in infinite dimensions). The predicate
`StronglyExposingProjection` is adapted from `arxiv-1806.01163-c2` (generalized
to an arbitrary universe `Type*`).
-/

namespace OMA.S_arxiv_1806_01163_c3

open Filter Set Metric
open scoped Topology RealInnerProductSpace

def StronglyExposingProjection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (x p : E) : Prop :=
  p ∈ C ∧ x ≠ p ∧ (∀ y ∈ C, dist x p ≤ dist x y) ∧
    (∀ y ∈ C, ⟪x - p, y⟫ ≤ ⟪x - p, p⟫) ∧
    ∀ u : ℕ → E, (∀ n, u n ∈ C) →
      Tendsto (fun n => ⟪x - p, u n⟫) atTop (𝓝 ⟪x - p, p⟫) → Tendsto u atTop (𝓝 p)

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Nontrivial E] (C₁ C₂ : Set E),
    C₁.Nonempty → C₂.Nonempty →
    IsClosed C₁ → IsClosed C₂ →
    Bornology.IsBounded C₁ → Bornology.IsBounded C₂ →
    Convex ℝ C₁ → Convex ℝ C₂ →
    ∃ x p₁ p₂ : E, StronglyExposingProjection C₁ x p₁ ∧ StronglyExposingProjection C₂ x p₂ := by
  sorry

end OMA.S_arxiv_1806_01163_c3
