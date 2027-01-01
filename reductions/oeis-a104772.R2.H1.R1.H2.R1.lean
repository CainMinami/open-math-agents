import OMAReductions.R_oeis_a104772_R2_H1_R1
import Mathlib

/-!
Structural split of `oeis-a104772.R2.H1.R1.H2` on small offsets `d ≤ 20`.

`H1` is the case where `k - d` and `k + d` are both prime for some `0 < d ≤ 20` with `3 ∤ d`; then
`k^2 - d^2 = (k - d) (k + d)` has exactly two prime factors, so `d` is a witness. It is proved
below as `H1_holds`. `H2` is the open remainder.
-/

namespace OMA.R_oeis_a104772_R2_H1_R1_H2_R1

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
  ∀ k : ℕ, 5000 < k → ¬ k.Prime → 3 ∣ k →
    (∃ d : ℕ, 0 < d ∧ d ≤ 20 ∧ ¬ 3 ∣ d ∧ (k - d).Prime ∧ (k + d).Prime) →
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2

def H2 : Prop :=
  ∀ k : ℕ, 5000 < k → ¬ k.Prime → 3 ∣ k →
    (∀ d : ℕ, 0 < d → d ≤ 20 → ¬ 3 ∣ d → (k - d).Prime → ¬ (k + d).Prime) →
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2

theorem H1_holds : H1 := by
  rintro k hk _ _ ⟨d, hd0, hd, h3, h1, h2⟩
  exact ⟨d, hd0, by omega, h3, two_primes (by omega) h1 h2⟩

theorem main : H1 → H2 → OMA.R_oeis_a104772_R2_H1_R1.H2 := by
  intro h1 h2 k hk hp h3
  by_cases h : ∃ d : ℕ, 0 < d ∧ d ≤ 20 ∧ ¬ 3 ∣ d ∧ (k - d).Prime ∧ (k + d).Prime
  · exact h1 k hk hp h3 h
  · exact h2 k hk hp h3 fun d hd0 hd hd3 ha hb => h ⟨d, hd0, hd, hd3, ha, hb⟩

end OMA.R_oeis_a104772_R2_H1_R1_H2_R1
