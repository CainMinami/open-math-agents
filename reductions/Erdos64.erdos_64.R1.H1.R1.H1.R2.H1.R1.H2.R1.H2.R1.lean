import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1_H2_R1

/-
Cap-split Erdos64.erdos_64.R1.H1.R1.H1.R2.H1.R1.H2.R1.H2 (cubic, bridgeless, girth >= 6, 14 <= |V|)
at Fintype.card V <= 15 vs 15 < Fintype.card V.
-/

-- Reduction Erdos64.erdos_64.R1.H1.R1.H1.R2.H1.R1.H2.R1.H2.R1 of step Erdos64.erdos_64.R1.H1.R1.H1.R2.H1.R1.H2.R1.H2

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    10 < Fintype.card V → Fintype.card V ≤ 15 → G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →
    (¬∃ e : Fin 3 ↪ V, ∀ i j, i ≠ j → G.Adj (e i) (e j)) →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 8 ⊑ G) →
    ¬ cycleGraph 5 ⊑ G →
    14 ≤ Fintype.card V →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    15 < Fintype.card V → G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b)) →
    (¬∃ e : Fin 3 ↪ V, ∀ i j, i ≠ j → G.Adj (e i) (e j)) →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 8 ⊑ G) →
    ¬ cycleGraph 5 ⊑ G →
    14 ≤ Fintype.card V →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 V G _ _ h10 hconn hreg hbr hno3 hno4 hno8 hno5 h14
  by_cases h15 : Fintype.card V ≤ 15
  · exact h1 V G h10 h15 hconn hreg hbr hno3 hno4 hno8 hno5 h14
  · exact h2 V G (Nat.lt_of_not_ge h15) hconn hreg hbr hno3 hno4 hno8 hno5 h14

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1
