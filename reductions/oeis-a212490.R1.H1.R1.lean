import OMAReductions.R_oeis_a212490_R1
import Mathlib

/-! # Perfect numbers from small odd divisors of a quadratic recurrence

The Lucas–Lehmer sequence starts at 4 and iterates x ↦ x² - 2.
The order of a root of the associated quadratic bounds every odd
prime divisor from below. This makes a small odd divisor unique.
-/

namespace OMA.R_oeis_a212490_R1_H1_R1

open LucasLehmer

/-- Lower bound for the odd prime divisors of the recurrence. -/
def H1 : Prop := ∀ i q : ℕ, q.Prime → 2 < q → (q:ℤ) ∣ s i → 2^(i+2) ≤ q+1

/-- Euclid's construction in terms of the successor of the prime. -/
def H2 : Prop := ∀ i q : ℕ, q.Prime → q+1 = 2^(i+2) → Nat.Perfect (2^(i+1)*q)

/-- Infinitely often the recurrence admits a nontrivial odd divisor
strictly below the exponential threshold. -/
def H3 : Prop := ∀ N : ℕ, ∃ i d : ℕ, N ≤ i ∧ 1 < d ∧ Odd d ∧
    d < 2^(i+2) ∧ (d:ℤ) ∣ s i

theorem main : H1 → H2 → H3 → OMA.R_oeis_a212490_R1.H1 := by
  intro lower build small
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨i,d,hN,hd,ho,hu,hdiv⟩ := small N
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  have hqt : 2 < q := by
    have ht := hq.two_le
    by_contra! h
    have : 2 ∣ d := (show q = 2 by omega) ▸ hqd
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr this)
  have hsmall := Nat.le_of_dvd (by omega : 0 < d) hqd
  have hcast : (q:ℤ) ∣ (d:ℤ) := by exact_mod_cast hqd
  have hl := lower i q hq hqt (hcast.trans hdiv)
  refine ⟨_, build i q hq (by omega), ?_⟩
  have hpow : i+1 < 2^(i+1) := Nat.lt_two_pow_self
  exact lt_of_lt_of_le (by omega : N < 2^(i+1)) (Nat.le_mul_of_pos_right _ hq.pos)

end OMA.R_oeis_a212490_R1_H1_R1
