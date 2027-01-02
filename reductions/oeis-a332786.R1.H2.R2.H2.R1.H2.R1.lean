import OMAReductions.R_oeis_a332786_R1_H2_R2_H2_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_oeis_a332786_R1_H2_R2_H2_R1_H2_R1

open OMA.S_oeis_a332786

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 600 → ¬ m.Prime → ¬ 2 ∣ m → ¬ 3 ∣ m → (¬ ∃ p e : ℕ, p.Prime ∧ m = p^e) → (∀ p J : ℕ, p.Prime → p ∣ m → p^J < m → 3*p^J < m) → ¬ ((m : ℤ)^2 ∣ a m)

def H2 : Prop :=
  ∀ m : ℕ, 600 < m → ¬ m.Prime → ¬ 2 ∣ m → ¬ 3 ∣ m → (¬ ∃ p e : ℕ, p.Prime ∧ m = p^e) → (∀ p J : ℕ, p.Prime → p ∣ m → p^J < m → 3*p^J < m) → ¬ ((m : ℤ)^2 ∣ a m)

theorem main : H1 → H2 → OMA.R_oeis_a332786_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 600
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a332786_R1_H2_R2_H2_R1_H2_R1
