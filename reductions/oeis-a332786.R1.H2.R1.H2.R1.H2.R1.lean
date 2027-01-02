import OMAReductions.R_oeis_a332786_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a332786_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a332786

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → ¬ n.Prime → ¬ 2 ∣ n → ¬ 3 ∣ n → (¬ ∃ p e : ℕ, p.Prime ∧ n = p^e) → ∃ p e m : ℕ, p.Prime ∧ 5 ≤ p ∧ 1 < m ∧ ¬ p ∣ m ∧ n = p^(e+1)*m ∧ ¬ (p : ℤ)^(2*e+3) ∣ a (p^e*m)

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → ¬ n.Prime → ¬ 2 ∣ n → ¬ 3 ∣ n → (¬ ∃ p e : ℕ, p.Prime ∧ n = p^e) → ∃ p e m : ℕ, p.Prime ∧ 5 ≤ p ∧ 1 < m ∧ ¬ p ∣ m ∧ n = p^(e+1)*m ∧ ¬ (p : ℤ)^(2*e+3) ∣ a (p^e*m)

theorem main : H1 → H2 → OMA.R_oeis_a332786_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a332786_R1_H2_R1_H2_R1_H2_R1
