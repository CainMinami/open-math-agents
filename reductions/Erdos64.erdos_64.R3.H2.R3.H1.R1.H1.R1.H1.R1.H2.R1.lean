import OMAReductions.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Basic

namespace OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    10 < Fintype.card V → Fintype.card V ≤ 14 → 3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ v, G.degree v = 3) →
    2 ∣ Fintype.card V →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    14 < Fintype.card V → 3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ v, G.degree v = 3) →
    2 ∣ Fintype.card V →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 V G _ _ h10 hmin h2c hab hdeg heven
  by_cases h14 : Fintype.card V ≤ 14
  · exact h1 V G h10 h14 hmin h2c hab hdeg heven
  · exact h2 V G (Nat.lt_of_not_ge h14) hmin h2c hab hdeg heven

end OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1
