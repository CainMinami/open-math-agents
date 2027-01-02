import OMAReductions.R_oeis_a350755_R1
import Mathlib

/-!
# The repunit cofactor is 1 modulo twice the prime length

Write the cofactor in the target as `s = 9 * t`.  Every prime divisor
of `t` other than `3` has multiplicative order of `10` equal to the
prime length `m`, and is odd, so it is `1` modulo `2 * m`; hence so
is `t` itself.  The first hypothesis isolates that order-theoretic
fact.  The second is the remaining exclusion, now with the extra
congruences `t % (2 * m) = 1`, `t % 9 = m % 9` and `¬ 3 ∣ t` available.
-/

namespace OMA.R_oeis_a350755_R1_H1_R2

/-- A divisor of `10 ^ m - 1` with no prime factor `3` is `1` modulo
`2 * m`, for prime `m` coprime to `6`: each prime factor is odd and
`1` modulo `m` by the order of `10`, and the congruence survives
taking prime powers and products. -/
def H1 : Prop :=
  ∀ m t : ℕ, m.Prime → ¬ 2 ∣ m → ¬ 3 ∣ m → 1 < t →
    t ∣ 10 ^ m - 1 → (∀ q : ℕ, q.Prime → q ∣ t → q ≠ 3) →
    t % (2 * m) = 1

/-- Exclude the factorisation in the forced residue classes for the
cofactor `t = s / 9`. -/
def H2 : Prop :=
  ∀ m p t k : ℕ, m.Prime → 5 ≤ m → p.Prime → 1 < t →
    t % (2 * m) = 1 → t % 9 = m % 9 → ¬ 3 ∣ t → 0 < k →
    p = 1 + 9 * t * k → 10 ^ m = 1 + 9 * p * t → False

section Helpers

private theorem pow_ten_expansion (n : ℕ) :
    ∃ a : ℕ, 10 ^ n = 1 + 9 * n + 81 * a := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨n + 10 * a, ?_⟩
    rw [pow_succ, ha]
    ring

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a350755_R1.H1 := by
  intro cofactor core m p s k hm hm2 hm3 hp h9 hs hk e eq
  obtain ⟨t, rfl⟩ := h9
  have hm5 : 5 ≤ m := by
    have h2 := hm.two_le
    omega
  have ht : 1 < t := by omega
  have hid : 10 ^ m = 1 + 9 * t + 81 * (t * t * k) := by
    rw [e, eq]
    ring
  obtain ⟨a, expansion⟩ := pow_ten_expansion m
  have mod9 : t % 9 = m % 9 := by omega
  have h3t : ¬ 3 ∣ t := by
    rintro ⟨u, rfl⟩
    omega
  have hfact : 10 ^ m = 1 + t * (9 * p) := by rw [e]; ring
  have hdvd : t ∣ 10 ^ m - 1 := ⟨9 * p, by omega⟩
  have hcong : t % (2 * m) = 1 :=
    cofactor m t hm hm2 hm3 ht hdvd (fun q _ hq hq3 => h3t (hq3 ▸ hq))
  exact core m p t k hm hm5 hp ht hcong mod9 h3t hk eq
    (by rw [e]; ring)

end OMA.R_oeis_a350755_R1_H1_R2
