import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R3

-- Reduction GracefulLabeling.graceful_tree_conjecture.R3.H2.R3.H1.R1 of step GracefulLabeling.graceful_tree_conjecture.R3.H2.R3.H1
-- Credit: @adavidzh


namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R3_H1_R1

open SimpleGraph Finset
open OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R3

/-- First half. -/
def H1 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W) [DecidableRel S.Adj] (p u : W), Nonempty W → S.IsTree → S.Adj p u → (∀ y, S.Adj p y → y = u) →
    let m := S.edgeFinset.card
    let good := fun g : W → ℕ => Function.Injective g ∧ (∀ x, g x ≤ m) ∧
      ∀ d ∈ Icc 1 m, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d
    (∃ g, good g) → (¬∃ g, good g ∧ g p = 0) →
    (∃ x y, S.Adj u x ∧ S.Adj u y ∧ x ≠ p ∧ y ≠ p ∧ x ≠ y) →
    (∀ x, x = u ∨ S.Adj u x ∨ ∃ y, S.Adj u y ∧ S.Adj y x)

-- In radius two, does the obstruction force exactly two nontrivial star arms
-- besides the indicated leaf? No classification by the sizes of those arms is needed.

/-- Second half. -/
def H2 : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W) [DecidableRel S.Adj] (p u : W), ¬ Nonempty W → S.IsTree → S.Adj p u → (∀ y, S.Adj p y → y = u) →
    let m := S.edgeFinset.card
    let good := fun g : W → ℕ => Function.Injective g ∧ (∀ x, g x ≤ m) ∧
      ∀ d ∈ Icc 1 m, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d
    (∃ g, good g) → (¬∃ g, good g ∧ g p = 0) →
    (∃ x y, S.Adj u x ∧ S.Adj u y ∧ x ≠ p ∧ y ≠ p ∧ x ≠ y) →
    (∀ x, x = u ∨ S.Adj u x ∨ ∃ y, S.Adj u y ∧ S.Adj y x)

-- In radius two, does the obstruction force exactly two nontrivial star arms
-- besides the indicated leaf? No classification by the sizes of those arms is needed.

theorem main : H1 → H2 →
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R3.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro W _inst1 _inst2 S _inst4 p u
  by_cases hc : Nonempty W
  · exact @h1 W _inst1 _inst2 S _inst4 p u hc
  · exact @h2 W _inst1 _inst2 S _inst4 p u hc

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R3_H1_R1
