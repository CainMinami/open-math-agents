import OMAReductions.R_oeis_a104772_R2_H2_R1
import Mathlib

/-!
Structural split of `oeis-a104772.R2.H2.R1.H2` on small offsets `t ≤ 10`.

`H1` is the case where `k - 3t` and `k + 3t` are both prime for some `0 < t ≤ 10`; then
`k^2 - 9 t^2 = (k - 3t) (k + 3t)` has exactly two prime factors, so `t` is a witness. It is proved
below as `H1_holds`. `H2` is the open remainder.
-/

namespace OMA.R_oeis_a104772_R2_H2_R1_H2_R1

open OMA.S_oeis_a104772 ArithmeticFunction

private theorem two_primes {k d : ℕ} (hd : d ≤ k) (h1 : (k - d).Prime) (h2 : (k + d).Prime) :
    cardFactors (k ^ 2 - d ^ 2) ≤ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = d + m := ⟨k - d, by omega⟩
  have e : (d + m) ^ 2 - d ^ 2 = m * (d + m + d) := by
    have h : (d + m) ^ 2 = d ^ 2 + m * (d + m + d) := by ring
    rw [h, Nat.add_sub_cancel_left]
  rw [Nat.add_sub_cancel_left] at h1
  rw [e, cardFactors_mul h1.ne_zero h2.ne_zero, cardFactors_apply_prime h1,
    cardFactors_apply_prime h2]

def H1 : Prop :=
  ∀ k : ℕ, 4000 < k → ¬ k.Prime → ¬ 3 ∣ k → ¬ (2*k - 3).Prime →
    (∃ t : ℕ, 0 < t ∧ t ≤ 10 ∧ (k - 3*t).Prime ∧ (k + 3*t).Prime) →
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2

def H2 : Prop :=
  ∀ k : ℕ, 4000 < k → ¬ k.Prime → ¬ 3 ∣ k → ¬ (2*k - 3).Prime →
    (∀ t : ℕ, 0 < t → t ≤ 10 → (k - 3*t).Prime → ¬ (k + 3*t).Prime) →
    ∃ t : ℕ, 0 < t ∧ 3*t + 2 ≤ k ∧ cardFactors (k^2 - 9*t^2) ≤ 2

theorem H1_holds : H1 := by
  rintro k hk _ _ _ ⟨t, ht0, ht, h1, h2⟩
  refine ⟨t, ht0, by omega, ?_⟩
  rw [show 9 * t ^ 2 = (3 * t) ^ 2 by ring]
  exact two_primes (by omega) h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a104772_R2_H2_R1.H2 := by
  intro h1 h2 k hk hp h3 h23
  by_cases h : ∃ t : ℕ, 0 < t ∧ t ≤ 10 ∧ (k - 3*t).Prime ∧ (k + 3*t).Prime
  · exact h1 k hk hp h3 h23 h
  · exact h2 k hk hp h3 h23 fun t ht0 ht ha hb => h ⟨t, ht0, ht, ha, hb⟩

end OMA.R_oeis_a104772_R2_H2_R1_H2_R1
