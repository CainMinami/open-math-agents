import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H1_R1_H2_R1

/-
Cap-split Erdos64.erdos_64.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2 (4-regular, bridgeless, girth >= 6, 26 <= |W|)
at Fintype.card W <= 26 vs 26 < Fintype.card W.
-/

-- Reduction Erdos64.erdos_64.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1 of step Erdos64.erdos_64.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2

namespace OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    10 < Fintype.card W → Fintype.card W ≤ 26 → H.Connected → (∀ v, H.degree v = 4) →
    (∀ ⦃a b⦄, H.Adj a b → ¬ H.IsBridge s(a, b)) →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    ¬ cycleGraph 8 ⊑ H →
    (∃ u v : W, u ≠ v ∧ ¬ H.Adj u v ∧ (∀ w, ¬ (H.Adj u w ∧ H.Adj w v)) ∧
      (∀ w z, ¬ (H.Adj u w ∧ H.Adj w z ∧ H.Adj z v))) →
    26 ≤ Fintype.card W →
    (¬ ∃ σ : H ≃g H, (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) ∧ (∀ x, ¬ H.Adj x (σ x))) →
    ¬ cycleGraph 5 ⊑ H →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    26 < Fintype.card W → H.Connected → (∀ v, H.degree v = 4) →
    (∀ ⦃a b⦄, H.Adj a b → ¬ H.IsBridge s(a, b)) →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    ¬ cycleGraph 8 ⊑ H →
    (∃ u v : W, u ≠ v ∧ ¬ H.Adj u v ∧ (∀ w, ¬ (H.Adj u w ∧ H.Adj w v)) ∧
      (∀ w z, ¬ (H.Adj u w ∧ H.Adj w z ∧ H.Adj z v))) →
    26 ≤ Fintype.card W →
    (¬ ∃ σ : H ≃g H, (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) ∧ (∀ x, ¬ H.Adj x (σ x))) →
    ¬ cycleGraph 5 ⊑ H →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 W H _ _ h10 hconn h4 hbr hno3 hc4 hno8 hdist h26 hinv hno5
  by_cases hle : Fintype.card W ≤ 26
  · exact h1 W H h10 hle hconn h4 hbr hno3 hc4 hno8 hdist h26 hinv hno5
  · exact h2 W H (Nat.lt_of_not_ge hle) hconn h4 hbr hno3 hc4 hno8 hdist h26 hinv hno5

end OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1
