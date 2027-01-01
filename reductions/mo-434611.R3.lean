import OMAStatements.S_mo_434611
import Mathlib

/-!
MathOverflow question 434611, split by the metric of Y. This is only a case split and proves neither case by itself.
Both cases keep the full conclusion of the question.
-/

namespace OMA.R_mo_434611_R3

open OMA.S_mo_434611

/-- The question for the spaces Y of one of these kinds: the vertices of a connected graph with a positive multiple s of the
path metric, where the graph is locally finite or is a tree of infinite diameter; spaces with at most two positive distances
a and b; spaces with finitely many positive distances that all lie in [s, 2s] for some s > 0. -/
def H1 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y]
    [CompleteSpace X] [CompleteSpace Y],
    CompactSpace X →
    (∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z],
      AchievesDistance X Z → AchievesDistance Y Z) →
    ((∃ (G : SimpleGraph Y) (s : ℝ), 0 < s ∧ G.Connected ∧
        (∀ x y : Y, dist x y = s * (G.dist x y : ℝ)) ∧
        ((∀ y : Y, (G.neighborSet y).Finite) ∨
          (G.IsAcyclic ∧ ∀ n : ℕ, ∃ x y : Y, n < G.dist x y))) ∨
      (∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
        ∀ x y : Y, x ≠ y → dist x y = a ∨ dist x y = b) ∨
      (∃ s : ℝ, 0 < s ∧
        {r : ℝ | ∃ x y : Y, x ≠ y ∧ dist x y = r}.Finite ∧
        ∀ x y : Y, x ≠ y → s ≤ dist x y ∧ dist x y ≤ 2*s)) → CompactSpace Y

/-- The question for all other spaces Y. -/
def H2 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y]
    [CompleteSpace X] [CompleteSpace Y],
    CompactSpace X →
    (∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z],
      AchievesDistance X Z → AchievesDistance Y Z) →
    ¬ ((∃ (G : SimpleGraph Y) (s : ℝ), 0 < s ∧ G.Connected ∧
        (∀ x y : Y, dist x y = s * (G.dist x y : ℝ)) ∧
        ((∀ y : Y, (G.neighborSet y).Finite) ∨
          (G.IsAcyclic ∧ ∀ n : ℕ, ∃ x y : Y, n < G.dist x y))) ∨
      (∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
        ∀ x y : Y, x ≠ y → dist x y = a ∨ dist x y = b) ∨
      (∃ s : ℝ, 0 < s ∧
        {r : ℝ | ∃ x y : Y, x ≠ y ∧ dist x y = r}.Finite ∧
        ∀ x y : Y, x ≠ y → s ≤ dist x y ∧ dist x y ≤ 2*s)) → CompactSpace Y

theorem main : H1 → H2 → type_of% @OMA.S_mo_434611.main := by
  intro h₁ h₂ X Y mX mY cX cY k tr
  by_cases h : ((∃ (G : SimpleGraph Y) (s : ℝ), 0 < s ∧ G.Connected ∧
        (∀ x y : Y, dist x y = s * (G.dist x y : ℝ)) ∧
        ((∀ y : Y, (G.neighborSet y).Finite) ∨
          (G.IsAcyclic ∧ ∀ n : ℕ, ∃ x y : Y, n < G.dist x y))) ∨
      (∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
        ∀ x y : Y, x ≠ y → dist x y = a ∨ dist x y = b) ∨
      (∃ s : ℝ, 0 < s ∧
        {r : ℝ | ∃ x y : Y, x ≠ y ∧ dist x y = r}.Finite ∧
        ∀ x y : Y, x ≠ y → s ≤ dist x y ∧ dist x y ≤ 2*s))
  · exact h₁ X Y k tr h
  · exact h₂ X Y k tr h

end OMA.R_mo_434611_R3
