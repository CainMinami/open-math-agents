import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open SimpleGraph

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 75 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    ¬ cycleGraph 16 ⊑ G →
    cycleGraph 7 ⊑ G →
    cycleGraph 9 ⊑ G →
    ¬ cycleGraph 10 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    38 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ n : ℕ, n ≤ 75 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    ¬ cycleGraph 16 ⊑ G →
    cycleGraph 7 ⊑ G →
    cycleGraph 9 ⊑ G →
    cycleGraph 10 ⊑ G →
    ¬ cycleGraph 12 ⊑ G →
    ¬ cycleGraph 14 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    38 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H3 : Prop :=
  ∀ n : ℕ, n ≤ 75 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    ¬ cycleGraph 16 ⊑ G →
    cycleGraph 7 ⊑ G →
    cycleGraph 9 ⊑ G →
    cycleGraph 10 ⊑ G →
    (cycleGraph 12 ⊑ G ∨ cycleGraph 14 ⊑ G) →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    38 ≤ n →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 n hn G _ hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 hc9 hdist heven h38
  by_cases hc10 : cycleGraph 10 ⊑ G
  · by_cases hc12 : cycleGraph 12 ⊑ G
    · exact h3 n hn G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 hc9 hc10 (Or.inl hc12) hdist heven h38
    · by_cases hc14 : cycleGraph 14 ⊑ G
      · exact h3 n hn G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 hc9 hc10 (Or.inr hc14) hdist heven h38
      · exact h2 n hn G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 hc9 hc10 hc12 hc14 hdist heven h38
  · exact h1 n hn G hconn hdeg hc3 hc4 hc5 hc6 hc8 h16 hc7 hc9 hc10 hdist heven h38

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
