import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H1_R1_H2_R1

/-
Cap-split Erdos64.erdos_64.R2.H2.R1.H1.R2.H1.R1.H2.R1.H1 (4-regular, girth >= 6, 28 <= |W|, even)
at Fintype.card W <= 28 vs 28 < Fintype.card W.
-/

-- Reduction Erdos64.erdos_64.R2.H2.R1.H1.R2.H1.R1.H2.R1.H1.R1 of step Erdos64.erdos_64.R2.H2.R1.H1.R2.H1.R1.H2.R1.H1

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H1_R1_H2_R1_H1_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    ¬ cycleGraph 5 ⊑ H →
    28 ≤ Fintype.card W → Fintype.card W ≤ 28 → Even (Fintype.card W) →
    ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    ¬ cycleGraph 5 ⊑ H →
    28 < Fintype.card W → Even (Fintype.card W) →
    ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 W H _ _ hne hdeg hsq htf h5 h28 hev
  by_cases hle : Fintype.card W ≤ 28
  · exact h1 W H hne hdeg hsq htf h5 h28 hle hev
  · exact h2 W H hne hdeg hsq htf h5 (Nat.lt_of_not_ge hle) hev

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H1_R1_H2_R1_H1_R1
