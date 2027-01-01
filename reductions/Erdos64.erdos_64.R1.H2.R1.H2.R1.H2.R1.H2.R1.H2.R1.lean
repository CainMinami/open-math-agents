import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H2_R1_H2_R1_H2_R1

/- Split H2 at Fintype.card V = 10. -/

namespace OMA.R_Erdos64_erdos_64_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    9 < Fintype.card V →
    Fintype.card V ≤ 10 →
    3 ≤ G.minDegree →
    (∀ v, 1 + 2 * G.degree v ≤ Fintype.card V) →
    (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ x, ∃ y, G.Adj x y ∧ G.degree y = 3) →
    4 * Fintype.card V ≤ 7 * (Finset.univ.filter (fun v => G.degree v = 3)).card →
    (∀ S : Set V, S.Nonempty → S ≠ Set.univ → ∃ v ∈ S, (G.neighborSet v ∩ S).ncard < 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) →
    (∀ u x y z, G.degree u = 3 → G.Adj u x → G.Adj u y → G.Adj x y →
      G.Adj u z → z ≠ x → z ≠ y → ¬ G.Adj x z ∧ ¬ G.Adj y z) →
    (∀ x y z a b c, G.Adj x y → G.Adj y z → G.Adj z x →
      G.Adj x a → a ≠ y → a ≠ z → G.Adj y b → b ≠ x → b ≠ z →
      G.Adj z c → c ≠ x → c ≠ y → a ≠ b ∧ b ≠ c ∧ c ≠ a) →
    (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
      (G.degree a = 3 ∧ G.degree b = 3) ∨
      (G.degree b = 3 ∧ G.degree c = 3) ∨
      (G.degree c = 3 ∧ G.degree a = 3)) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      3 < G.degree a ∧ G.degree b = 3 ∧ G.degree c = 3) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    10 < Fintype.card V →
    3 ≤ G.minDegree →
    (∀ v, 1 + 2 * G.degree v ≤ Fintype.card V) →
    (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ x, ∃ y, G.Adj x y ∧ G.degree y = 3) →
    4 * Fintype.card V ≤ 7 * (Finset.univ.filter (fun v => G.degree v = 3)).card →
    (∀ S : Set V, S.Nonempty → S ≠ Set.univ → ∃ v ∈ S, (G.neighborSet v ∩ S).ncard < 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) →
    (∀ u x y z, G.degree u = 3 → G.Adj u x → G.Adj u y → G.Adj x y →
      G.Adj u z → z ≠ x → z ≠ y → ¬ G.Adj x z ∧ ¬ G.Adj y z) →
    (∀ x y z a b c, G.Adj x y → G.Adj y z → G.Adj z x →
      G.Adj x a → a ≠ y → a ≠ z → G.Adj y b → b ≠ x → b ≠ z →
      G.Adj z c → c ≠ x → c ≠ y → a ≠ b ∧ b ≠ c ∧ c ≠ a) →
    (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
      (G.degree a = 3 ∧ G.degree b = 3) ∨
      (G.degree b = 3 ∧ G.degree c = 3) ∨
      (G.degree c = 3 ∧ G.degree a = 3)) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      3 < G.degree a ∧ G.degree b = 3 ∧ G.degree c = 3) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V G _ _ hconn hgt9
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G hconn hgt9 h
  · exact h2 V G hconn (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
