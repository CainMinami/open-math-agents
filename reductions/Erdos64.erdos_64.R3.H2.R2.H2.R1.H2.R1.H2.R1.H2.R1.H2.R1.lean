-- PROVENANCE by Odysseus, source erdos64/reductions/Erdos64.erdos_64.R3.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean, 2026-12-31
import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Three-way cap-split of Erdos64.erdos_64.R3.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2 (14 < n) into n = 15, n = 16, and 16 < n.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    14 < Fintype.card V → Fintype.card V ≤ 15 → G.degree r = 2 → (∀ x, x ≠ r → 3 ≤ G.degree x) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) →
    (∀ x, G.Adj r x → G.degree x = 3) →
    (∀ w, w ≠ r → ∃ x, G.Adj w x ∧ G.degree x = 3) →
    (∃ x, x ≠ r ∧ 4 ≤ G.degree x) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    15 < Fintype.card V → Fintype.card V ≤ 16 → G.degree r = 2 → (∀ x, x ≠ r → 3 ≤ G.degree x) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) →
    (∀ x, G.Adj r x → G.degree x = 3) →
    (∀ w, w ≠ r → ∃ x, G.Adj w x ∧ G.degree x = 3) →
    (∃ x, x ≠ r ∧ 4 ≤ G.degree x) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    16 < Fintype.card V → G.degree r = 2 → (∀ x, x ≠ r → 3 ≤ G.degree x) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) →
    (∀ x, G.Adj r x → G.degree x = 3) →
    (∀ w, w ≠ r → ∃ x, G.Adj w x ∧ G.degree x = 3) →
    (∃ x, x ≠ r ∧ 4 ≤ G.degree x) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 V G _ _ r h14
  by_cases h15 : Fintype.card V ≤ 15
  · exact h1 V G r h14 h15
  · have h15' : 15 < Fintype.card V := Nat.lt_of_not_ge h15
    by_cases h16 : Fintype.card V ≤ 16
    · exact h2 V G r h15' h16
    · exact h3 V G r (Nat.lt_of_not_ge h16)

end OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
