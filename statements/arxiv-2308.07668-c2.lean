-- corrects: arxiv-2308.07668
import Mathlib

/-!
# A hyperlateral nonseparable Banach space

Source: https://arxiv.org/abs/2308.07668 (version 2), Introduction, Question (E′): "Is there in
ZFC a nonseparable Banach space which is hyperlateral?" Hyperlateral is Definition 7 of the
source.

**What was wrong.** The statement was Lemma 20, Theorem 29 and Theorem 30 of the source, which are
proved there or classical. Banach spaces did not appear.

**What changed.** Question (E′) is stated, with the positive answer, which the source expects:
"one could expect that the answer to Question (E′) is positive".

Notes.
* A set is separated if its distinct points have distances ≥ s for one s > 0. It is
  ε-approximately equilateral if, for one r > 0, all distances of distinct points are between r -
  ε and r + ε. These are items (3), (6) and (7) of Definition 1.
* A Banach space is hyperlateral if for every uncountable separated subset N there is ε > 0 such
  that N has no uncountable ε-approximately equilateral subset. The number ε may depend on N.
* A separable space has no uncountable separated subset, so it is hyperlateral for a trivial
  reason. The space asked for is not separable.
* Banach spaces are real. The type of the space is in the lowest universe. This is no restriction:
  a closed subspace with density ω₁ of a hyperlateral space is hyperlateral, and has at most the
  cardinality of the continuum.
* The source gives examples under the continuum hypothesis (Theorem 8). The question is for a
  construction without additional axioms. A large density does not help: the theorem of Erdős and
  Rado gives uncountable approximately equilateral sets.
-/

namespace OMA.S_arxiv_2308_07668_c2

/-- The distances of distinct points of N are at least s, for one s > 0. -/
def IsSeparatedSet {X : Type} [NormedAddCommGroup X] (N : Set X) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ x ∈ N, ∀ y ∈ N, x ≠ y → s ≤ ‖x - y‖

/-- The distances of distinct points of N are in (r - ε, r + ε), for one r > 0. -/
def IsApproxEquilateral {X : Type} [NormedAddCommGroup X] (ε : ℝ) (N : Set X) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ x ∈ N, ∀ y ∈ N, x ≠ y → r - ε < ‖x - y‖ ∧ ‖x - y‖ < r + ε

/-- Hyperlateral spaces (Definition 7 of the source). -/
def IsHyperlateral (X : Type) [NormedAddCommGroup X] : Prop :=
  ∀ N : Set X, ¬ N.Countable → IsSeparatedSet N →
    ∃ ε : ℝ, 0 < ε ∧ ∀ N' : Set X, N' ⊆ N → ¬ N'.Countable → ¬ IsApproxEquilateral ε N'

/-- There is a nonseparable hyperlateral Banach space. -/
theorem main : ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
    CompleteSpace X ∧ ¬ TopologicalSpace.SeparableSpace X ∧ IsHyperlateral X := by
  sorry

end OMA.S_arxiv_2308_07668_c2
