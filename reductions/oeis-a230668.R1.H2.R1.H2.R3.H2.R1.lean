import OMAReductions.R_oeis_a230668_R1_H2_R1_H2_R3

/-!
Refine H2 at s = 11.
-/

namespace OMA.R_oeis_a230668_R1_H2_R1_H2_R3_H2_R1

open OMA.S_oeis_a230668

def H1 : Prop :=
  ∀ s p : ℕ, 1 < s → s ≤ 11 → ¬ 2 ∣ s → ¬ 3 ∣ s → ¬ 5 ∣ s →
    p.Prime → 7 ≤ p → p ∣ 2^(15*s)-2 →
    (∀ q : ℕ, q.Prime → q ∣ s → q ∣ 2^(15*p*(s/q))-2) →
    (15*p*s)%20 = 5 → ¬ ∀ i : ℕ, i < 5 → Good (15*p*s-6+2*i)

def H2 : Prop :=
  ∀ s p : ℕ, 11 < s → ¬ 2 ∣ s → ¬ 3 ∣ s → ¬ 5 ∣ s →
    p.Prime → 7 ≤ p → p ∣ 2^(15*s)-2 →
    (∀ q : ℕ, q.Prime → q ∣ s → q ∣ 2^(15*p*(s/q))-2) →
    (15*p*s)%20 = 5 → ¬ ∀ i : ℕ, i < 5 → Good (15*p*s-6+2*i)

theorem main : H1 → H2 → OMA.R_oeis_a230668_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2 s p hlo
  by_cases h : s ≤ 11
  · exact h1 s p hlo h
  · exact h2 s p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a230668_R1_H2_R1_H2_R3_H2_R1
