import OMAReductions.R_mo_273933_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 672.
-/

namespace OMA.R_mo_273933_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 336 < n → n ≤ 672 → ∀ p : ℕ, Nat.Prime p → Odd p → p ∣ Nat.fib n →
    ¬ (n.properDivisors.lcm Nat.fib) * (p * p) ∣ Nat.fib n

def H2 : Prop :=
  ∀ n : ℕ, 672 < n → ∀ p : ℕ, Nat.Prime p → Odd p → p ∣ Nat.fib n →
    ¬ (n.properDivisors.lcm Nat.fib) * (p * p) ∣ Nat.fib n

theorem main : H1 → H2 → OMA.R_mo_273933_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 672
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_273933_R1_H2_R1_H2_R1_H2_R1
