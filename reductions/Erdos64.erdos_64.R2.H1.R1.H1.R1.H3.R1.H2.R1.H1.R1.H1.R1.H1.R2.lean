import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1

/-!
Proposed `R2` of `Erdos64.erdos_64.R2.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1`
(connected cubic, girth ≥ 7, `C₈`-free, `25 ≤ n ≤ 75`, `Even n`). Not yet checked.

Split on whether some 7-cycle copy and some 9-cycle copy of `G` share a vertex.
- `H1`: parent hypotheses + every 7-cycle copy is vertex-disjoint from every 9-cycle copy.
- `H2`: parent hypotheses + the exact negation (some 7-cycle copy and some 9-cycle copy share a vertex).
-/

namespace OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R2

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 75 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    25 ≤ n →
    (∀ a : Fin 7 → Fin n, Function.Injective a → (∀ i : Fin 7, G.Adj (a i) (a (i + 1))) →
      ∀ b : Fin 9 → Fin n, Function.Injective b → (∀ j : Fin 9, G.Adj (b j) (b (j + 1))) →
      ∀ i j, a i ≠ b j) →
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
    (∀ x : Fin n, ∃ y : Fin n, y ≠ x ∧ ¬ G.Adj x y ∧ ∀ b, ¬ (G.Adj x b ∧ G.Adj b y)) →
    Even n →
    25 ≤ n →
    ¬ (∀ a : Fin 7 → Fin n, Function.Injective a → (∀ i : Fin 7, G.Adj (a i) (a (i + 1))) →
      ∀ b : Fin 9 → Fin n, Function.Injective b → (∀ j : Fin 9, G.Adj (b j) (b (j + 1))) →
      ∀ i j, a i ≠ b j) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hn G _ hconn hdeg hc3 hc4 hc5 hc6 hc8 hdist heven h25
  by_cases hsep : (∀ a : Fin 7 → Fin n, Function.Injective a → (∀ i : Fin 7, G.Adj (a i) (a (i + 1))) →
      ∀ b : Fin 9 → Fin n, Function.Injective b → (∀ j : Fin 9, G.Adj (b j) (b (j + 1))) →
      ∀ i j, a i ≠ b j)
  · exact h1 n hn G hconn hdeg hc3 hc4 hc5 hc6 hc8 hdist heven h25 hsep
  · exact h2 n hn G hconn hdeg hc3 hc4 hc5 hc6 hc8 hdist heven h25 hsep

end OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R2
