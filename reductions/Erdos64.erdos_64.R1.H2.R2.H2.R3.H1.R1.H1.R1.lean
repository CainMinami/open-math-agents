import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R3_H1_R1

/-
Cap-split Erdos64.erdos_64.R1.H2.R2.H2.R3.H1.R1.H1 (4-regular, bridgeless, girth >= 5, 17 <= |W|)
at Fintype.card W <= 17 vs 17 < Fintype.card W.
-/

-- Reduction Erdos64.erdos_64.R1.H2.R2.H2.R3.H1.R1.H1.R1 of step Erdos64.erdos_64.R1.H2.R2.H2.R3.H1.R1.H1

namespace OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R3_H1_R1_H1_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected →
    17 ≤ Fintype.card W →
    Fintype.card W ≤ 17 →
    (∀ v, H.degree v = 4) →
    (∀ ⦃a b⦄, H.Adj a b → ¬ H.IsBridge s(a, b)) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected →
    17 < Fintype.card W →
    (∀ v, H.degree v = 4) →
    (∀ ⦃a b⦄, H.Adj a b → ¬ H.IsBridge s(a, b)) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R3_H1_R1.H1 := by
  intro h1 h2 W H _ _ hconn h17 h4 hbr hc4 hno3
  by_cases hle : Fintype.card W ≤ 17
  · exact h1 W H hconn h17 hle h4 hbr hc4 hno3
  · exact h2 W H hconn (Nat.lt_of_not_ge hle) h4 hbr hc4 hno3

end OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R3_H1_R1_H1_R1
