import OMAReductions.R_Erdos64_erdos_64_R3_H1_R1_H1_R3_H2_R1

/-!
Split `Erdos64.erdos_64.R3.H1.R1.H1.R3.H2.R1.H2` at `Fintype.card V ≤ 15` vs `15 < Fintype.card V`.
Every C4-free graph satisfying the hypotheses has `|S| ≥ 7` and `|V \ S| ≥ 9`, hence `|V| ≥ 16`,
making `H1` (`|V| ≤ 15`) completely vacuous.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R3_H2_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    10 < Fintype.card V → Fintype.card V ≤ 15 → 3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∃ x, G.degree x = 3 ∧ ∀ y, G.Adj x y → 3 < G.degree y) →
    (∀ x, G.degree x = 3 → (∀ y, G.Adj x y → 3 < G.degree y) →
      ∃ (z : V) (S : Set V), z ≠ x ∧ S.Nonempty ∧ x ∉ S ∧ z ∉ S ∧
        (∃ b, b ≠ x ∧ b ≠ z ∧ b ∉ S) ∧
        (∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S ∨ b = x ∨ b = z) ∧
        ((G.neighborFinset x).filter (· ∈ S)).card = 1 ∧
        ((G.neighborFinset z).filter (· ∈ S)).card = 2) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    15 < Fintype.card V → 3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∃ x, G.degree x = 3 ∧ ∀ y, G.Adj x y → 3 < G.degree y) →
    (∀ x, G.degree x = 3 → (∀ y, G.Adj x y → 3 < G.degree y) →
      ∃ (z : V) (S : Set V), z ≠ x ∧ S.Nonempty ∧ x ∉ S ∧ z ∉ S ∧
        (∃ b, b ≠ x ∧ b ≠ z ∧ b ∉ S) ∧
        (∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S ∨ b = x ∨ b = z) ∧
        ((G.neighborFinset x).filter (· ∈ S)).card = 1 ∧
        ((G.neighborFinset z).filter (· ∈ S)).card = 2) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R3_H2_R1.H2 := by
  intro h1 h2 V G _ _ h10 hmin h2c hno_adj4 hex hsep
  by_cases hle : Fintype.card V ≤ 15
  · exact h1 V G h10 hle hmin h2c hno_adj4 hex hsep
  · exact h2 V G (by omega) hmin h2c hno_adj4 hex hsep

end OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R3_H2_R1_H2_R1
