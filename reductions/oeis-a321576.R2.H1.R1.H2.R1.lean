import OMAReductions.R_oeis_a321576_R2_H1_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a321576_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → (2^p - 1 ≡ 1 [MOD p*p]) →
    ∃ d : ℕ, d ∣ 2^(p*p) - 1 ∧ ¬ (d ≡ 1 [MOD p*p])

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → p.Prime → (2^p - 1 ≡ 1 [MOD p*p]) →
    ∃ d : ℕ, d ∣ 2^(p*p) - 1 ∧ ¬ (d ≡ 1 [MOD p*p])

theorem main : H1 → H2 → OMA.R_oeis_a321576_R2_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 600
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a321576_R2_H1_R1_H2_R1
