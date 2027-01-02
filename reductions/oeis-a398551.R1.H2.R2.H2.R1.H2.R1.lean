import OMAReductions.R_oeis_a398551_R1_H2_R2_H2_R1

/-!
Refine H2 at n = 12000.
-/

namespace OMA.R_oeis_a398551_R1_H2_R2_H2_R1_H2_R1

open OMA.S_oeis_a398551

def H1 : Prop :=
  ∀ n : ℕ, 6000 < n → n ≤ 12000 → Even n →
    ¬ (∃ r s : Fin 2310,
      Nat.gcd r.val 2310 = 1 ∧ 1 < Nat.gcd (r.val + 2308) 2310 ∧
      1 < Nat.gcd (r.val + 2) 2310 ∧
      Nat.gcd s.val 2310 = 1 ∧ 1 < Nat.gcd (s.val + 2308) 2310 ∧
      1 < Nat.gcd (s.val + 2) 2310 ∧ (r.val + s.val) % 2310 = n % 2310) →
    ∃ p q : ℕ, IsIsolated p ∧ IsIsolated q ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 12000 < n → Even n →
    ¬ (∃ r s : Fin 2310,
      Nat.gcd r.val 2310 = 1 ∧ 1 < Nat.gcd (r.val + 2308) 2310 ∧
      1 < Nat.gcd (r.val + 2) 2310 ∧
      Nat.gcd s.val 2310 = 1 ∧ 1 < Nat.gcd (s.val + 2308) 2310 ∧
      1 < Nat.gcd (s.val + 2) 2310 ∧ (r.val + s.val) % 2310 = n % 2310) →
    ∃ p q : ℕ, IsIsolated p ∧ IsIsolated q ∧ p + q = n

theorem main : H1 → H2 → OMA.R_oeis_a398551_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 12000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a398551_R1_H2_R2_H2_R1_H2_R1
