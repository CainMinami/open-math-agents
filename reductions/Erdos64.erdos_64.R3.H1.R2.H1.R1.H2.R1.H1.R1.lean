import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Basic

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    8 ≤ Fintype.card V →
    Fintype.card V ≤ 14 →
    2 ∣ Fintype.card V →
    3 ≤ G.minDegree →
    (∀ v, G.degree v = 3) →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges) →
    (∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) →
    (∀ u x y z, G.Adj u x → G.Adj u y → G.Adj x y →
      G.Adj u z → z ≠ x → z ≠ y → ¬ G.Adj x z ∧ ¬ G.Adj y z) →
    (∀ x y z a b c, G.Adj x y → G.Adj y z → G.Adj z x →
      G.Adj x a → a ≠ y → a ≠ z → G.Adj y b → b ≠ x → b ≠ z →
      G.Adj z c → c ≠ x → c ≠ y → a ≠ b ∧ b ≠ c ∧ c ≠ a) →
    (∃ a b t, G.Adj a b ∧ G.Adj a t ∧ G.Adj t b) →
    (∃ a b, G.Adj a b ∧ ∀ t, ¬ (G.Adj a t ∧ G.Adj t b)) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    14 < Fintype.card V →
    2 ∣ Fintype.card V →
    3 ≤ G.minDegree →
    (∀ v, G.degree v = 3) →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges) →
    (∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) →
    (∀ u x y z, G.Adj u x → G.Adj u y → G.Adj x y →
      G.Adj u z → z ≠ x → z ≠ y → ¬ G.Adj x z ∧ ¬ G.Adj y z) →
    (∀ x y z a b c, G.Adj x y → G.Adj y z → G.Adj z x →
      G.Adj x a → a ≠ y → a ≠ z → G.Adj y b → b ≠ x → b ≠ z →
      G.Adj z c → c ≠ x → c ≠ y → a ≠ b ∧ b ≠ c ∧ c ≠ a) →
    (∃ a b t, G.Adj a b ∧ G.Adj a t ∧ G.Adj t b) →
    (∃ a b, G.Adj a b ∧ ∀ t, ¬ (G.Adj a t ∧ G.Adj t b)) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 V G _ _ h8 heven hmin hdeg h2c hcov hcn hc8 huniq hext htri hnotri
  by_cases h14 : Fintype.card V ≤ 14
  · exact h1 V G h8 h14 heven hmin hdeg h2c hcov hcn hc8 huniq hext htri hnotri
  · exact h2 V G (Nat.lt_of_not_ge h14) heven hmin hdeg h2c hcov hcn hc8 huniq hext htri hnotri

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1_H1_R1
