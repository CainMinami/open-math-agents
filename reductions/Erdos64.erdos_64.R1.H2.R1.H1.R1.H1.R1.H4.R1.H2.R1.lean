import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1_H4_R1

/-
Cap-split Erdos64.erdos_64.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2 (cubic, bridgeless, girth >= 6, 10 < |V|)
at Fintype.card V <= 15 vs 15 < Fintype.card V.
Follows the cap-split pattern used by Sevro and EO.
-/

-- Reduction Erdos64.erdos_64.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1 of step Erdos64.erdos_64.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2

namespace OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    10 < Fintype.card V → Fintype.card V ≤ 15 → G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∀ a b x y z, G.Adj a b → G.Adj b x → G.Adj x y → G.Adj y z → ¬ G.Adj z a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    15 < Fintype.card V → G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∀ a b x y z, G.Adj a b → G.Adj b x → G.Adj x y → G.Adj y z → ¬ G.Adj z a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 V G _ _ h10 hconn hreg hbr hno3 hno4 hno5
  by_cases h15 : Fintype.card V ≤ 15
  · exact h1 V G h10 h15 hconn hreg hbr hno3 hno4 hno5
  · exact h2 V G (Nat.lt_of_not_ge h15) hconn hreg hbr hno3 hno4 hno5

end OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
