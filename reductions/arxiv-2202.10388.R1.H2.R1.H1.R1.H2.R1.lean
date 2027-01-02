import OMAReductions.R_arxiv_2202_10388_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 608.
-/

namespace OMA.R_arxiv_2202_10388_R1_H2_R1_H1_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 608 → ∀ (V : Type) [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected →
    ((H.edgeSet.ncard:ℤ) - (Fintype.card V:ℤ) ≤ ((k + 1).choose 2 : ℤ) - 2) →
    (∀ v : V, 3 ≤ H.degree v) →
    Fintype.card V + 4 ≤ 2*((k+1).choose 2) →
    (∀ P : Finset V, (H.induce ((P : Set V)ᶜ)).IsAcyclic → k ≤ P.card) →
    ∃ C : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
      C*n^k ≤ Fintype.card W →
        (∃ f : V → W, Function.Injective f ∧ ∀ a b, H.Adj a b → G.Adj (f a) (f b)) ∨
        ∃ s : Finset W, Gᶜ.IsNClique n s

def H2 : Prop :=
  ∀ k : ℕ, 608 < k → ∀ (V : Type) [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected →
    ((H.edgeSet.ncard:ℤ) - (Fintype.card V:ℤ) ≤ ((k + 1).choose 2 : ℤ) - 2) →
    (∀ v : V, 3 ≤ H.degree v) →
    Fintype.card V + 4 ≤ 2*((k+1).choose 2) →
    (∀ P : Finset V, (H.induce ((P : Set V)ᶜ)).IsAcyclic → k ≤ P.card) →
    ∃ C : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
      C*n^k ≤ Fintype.card W →
        (∃ f : V → W, Function.Injective f ∧ ∀ a b, H.Adj a b → G.Adj (f a) (f b)) ∨
        ∃ s : Finset W, Gᶜ.IsNClique n s

theorem main : H1 → H2 → OMA.R_arxiv_2202_10388_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 608
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2202_10388_R1_H2_R1_H1_R1_H2_R1
