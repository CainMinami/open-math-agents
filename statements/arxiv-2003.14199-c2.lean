-- corrects: arxiv-2003.14199
import Mathlib

/-!
# The coupling term of the consensus lane-change problem is a closed convex indicator

Source: https://arxiv.org/abs/2003.14199
Credit: @pankajarm; Alexander Katriniok, whose consensus reformulation (equations (12)-(15)) is used.

Background result for the claim that the reformulation admits convergence guarantees: one structural
ingredient. The headway cost on the auxiliary position copies `z`, the sum over prediction
steps and agents of `0` if `distance ≤ z l j - z i j` for each predecessor `l` of `i` and `⊤`
otherwise, is exactly the indicator of the headway set, and that set is convex and closed (an
intersection of half-spaces). So all nonconvexity sits in the local agent costs. A convergence
theorem for nonconvex consensus ADMM is not covered.
-/

namespace OMA.S_arxiv_2003_14199_c2

/-- Auxiliary position copies: one per agent and prediction step. -/
abbrev Positions (agents horizon : ℕ) := Fin agents → Fin horizon → ℝ

/-- The headway cost of equation (12) on the position copies. -/
noncomputable def headwayCost {A N : ℕ} (pred : Fin A → Finset (Fin A))
    (distance : ℝ) (z : Positions A N) : ENNReal := by
  classical
  exact ∑ j : Fin N, ∑ i : Fin A, ∑ l ∈ pred i,
    if distance ≤ z l j - z i j then 0 else ⊤

/-- The set of position copies meeting every headway constraint. -/
def headwaySet {A N : ℕ} (pred : Fin A → Finset (Fin A)) (distance : ℝ) : Set (Positions A N) :=
  {z | ∀ j i, ∀ l ∈ pred i, distance ≤ z l j - z i j}

theorem main : ∀ {A N : ℕ} (pred : Fin A → Finset (Fin A)) (distance : ℝ),
    (∀ z : Positions A N, z ∈ headwaySet pred distance → headwayCost pred distance z = 0) ∧
    (∀ z : Positions A N, z ∉ headwaySet pred distance → headwayCost pred distance z = ⊤) ∧
    Convex ℝ (headwaySet (N := N) pred distance) ∧
    IsClosed (headwaySet (N := N) pred distance) := by
  sorry

end OMA.S_arxiv_2003_14199_c2
