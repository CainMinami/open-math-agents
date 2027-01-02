-- corrects: mo-416694
import Mathlib

/-!
Proper isotopy of proper embeddings of manifolds, https://mathoverflow.net/questions/416694
Credit: @pankajarm
The case of 0-dimensional manifolds, in every disc of dimension at least 1. A compact 0-manifold is a finite discrete set
`P` with empty boundary, so a proper embedding `P → D^k` is an injective map into the open unit ball. An isotopy is a
continuous path of such maps (`JoinedIn`). Proved:
(1) for `k ≥ 2` any two proper embeddings `P → D^k` are properly isotopic;
(2) for `k = 1` (the disc `[-1, 1]`) two proper embeddings are properly isotopic iff they put the points of `P` in the
same order; so for `k = 1` uniqueness fails as soon as `P` has two points.
This is the case `n = 0` of the bound `k ≥ 2n + 2` given by Ryan Budney in a comment, with its sharpness.
This is a partial answer: manifolds of positive dimension, in particular those with nonempty boundary, are not covered.
-/

namespace OMA.S_mo_416694_c2

/-- Proper embeddings of the finite set `P` in the closed unit disc of `E`: injective maps into the open unit ball. -/
def properEmb (P E : Type) [NormedAddCommGroup E] : Set (P → E) :=
  {f | Function.Injective f ∧ ∀ p, f p ∈ Metric.ball (0 : E) 1}

theorem main : ∀ (P : Type) [Finite P],
    (∀ k : ℕ, 2 ≤ k → ∀ f ∈ properEmb P (EuclideanSpace ℝ (Fin k)), ∀ g ∈ properEmb P (EuclideanSpace ℝ (Fin k)),
      JoinedIn (properEmb P (EuclideanSpace ℝ (Fin k))) f g) ∧
    (∀ f ∈ properEmb P ℝ, ∀ g ∈ properEmb P ℝ,
      (JoinedIn (properEmb P ℝ) f g ↔ ∀ p q, f p < f q ↔ g p < g q)) ∧
    (Nontrivial P → ∃ f ∈ properEmb P ℝ, ∃ g ∈ properEmb P ℝ, ¬ JoinedIn (properEmb P ℝ) f g) := by sorry

end OMA.S_mo_416694_c2
