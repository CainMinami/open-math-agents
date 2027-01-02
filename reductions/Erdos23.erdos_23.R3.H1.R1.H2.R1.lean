import OMAReductions.R_Erdos23_erdos_23_R3_H1_R1

/-!
Refine H2 at k = 10.
-/

namespace OMA.R_Erdos23_erdos_23_R3_H1_R1_H2_R1

open SimpleGraph Finset OMA.R_Erdos23_erdos_23_R3
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 10 → ∃ B : ℕ, ∀ m : ℕ, B ≤ m →
    ∀ (V : Type) [Fintype V], Fintype.card V = 5 * m →
    ∀ (G : SimpleGraph V), Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G →
      2 * m ^ 2 < G.edgeFinset.card → G.edgeFinset.card < 5 * m ^ 2 →
      (20000 * G.edgeFinset.card ≤ 2486 * (5 * m) ^ 2 ∨
        3197 * (5 * m) ^ 2 ≤ 20000 * G.edgeFinset.card) →
      (∑ u, G.degree u ^ 2) + 5 * m * m ^ 2 < 5 * m * G.edgeFinset.card →
      ∃ p : V × Bool → Bool, k * (∑ u : V × Bool, ∑ v : V × Bool,
        if G.Adj u.1 v.1 ∧ p u = p v then 1 else 0) ≤ 8 * (k + 1) * m ^ 2

def H2 : Prop :=
  ∀ k : ℕ, 10 < k → ∃ B : ℕ, ∀ m : ℕ, B ≤ m →
    ∀ (V : Type) [Fintype V], Fintype.card V = 5 * m →
    ∀ (G : SimpleGraph V), Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G →
      2 * m ^ 2 < G.edgeFinset.card → G.edgeFinset.card < 5 * m ^ 2 →
      (20000 * G.edgeFinset.card ≤ 2486 * (5 * m) ^ 2 ∨
        3197 * (5 * m) ^ 2 ≤ 20000 * G.edgeFinset.card) →
      (∑ u, G.degree u ^ 2) + 5 * m * m ^ 2 < 5 * m * G.edgeFinset.card →
      ∃ p : V × Bool → Bool, k * (∑ u : V × Bool, ∑ v : V × Bool,
        if G.Adj u.1 v.1 ∧ p u = p v then 1 else 0) ≤ 8 * (k + 1) * m ^ 2

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R3_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 10
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos23_erdos_23_R3_H1_R1_H2_R1
