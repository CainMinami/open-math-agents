import OMAReductions.R_oeis_a384955_R2_H1_R1

-- Step oeis-a384955.R2.H1.R1.H1
-- Reduction by @djinyus. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- Finite check: for each of the five digit sums s, the exponent of 5 in s! is computed
-- from two divisibility facts, the decimal digit sum is replaced by a fuelled digit sum
-- (s! has fewer than 70 digits), and all pairs (i, k) are checked by kernel evaluation.

namespace OMA.A384955_R2_H1_R1_H1

/-- Digit sum in base 10 with a fuel bound on the number of digits. -/
def dsum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => n % 10 + dsum f (n / 10)

theorem dsum_zero : ∀ f, dsum f 0 = 0
  | 0 => rfl
  | f + 1 => by simp [dsum, dsum_zero f]

theorem dsum_eq : ∀ f n, n < 10 ^ f → (Nat.digits 10 n).sum = dsum f n
  | 0, n, h => by
      have h0 : n = 0 := by simpa using h
      subst h0
      simp [dsum]
  | f + 1, n, h => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [dsum, dsum_zero]
      · have hlt : n / 10 < 10 ^ f := by
          rw [Nat.div_lt_iff_lt_mul (by norm_num)]
          rw [pow_succ] at h
          exact h
        rw [Nat.digits_def' (by norm_num) hn, List.sum_cons, dsum_eq f (n / 10) hlt]
        simp [dsum]

theorem fac5 (s e : ℕ) (h1 : 5 ^ e ∣ s.factorial) (h2 : ¬ 5 ^ (e + 1) ∣ s.factorial) :
    s.factorial.factorization 5 = e := by
  have hp : Nat.Prime 5 := by norm_num
  have hne := Nat.factorial_ne_zero s
  apply le_antisymm
  · by_contra h
    push_neg at h
    exact h2 ((hp.pow_dvd_iff_le_factorization hne).mpr h)
  · exact (hp.pow_dvd_iff_le_factorization hne).mp h1

theorem key (s e j : ℕ) (hb : s.factorial < 10 ^ 70)
    (hc : ∀ i < 39, ∀ k < 8, 10 ^ e * 2 ^ i * 3 ^ j * 7 ^ k ∣ s.factorial →
      dsum 70 (s.factorial / (10 ^ e * 2 ^ i * 3 ^ j * 7 ^ k)) ≠ s)
    (i k : ℕ) (hi : i < 39) (hk : k < 8) :
    10 ^ e * 2 ^ i * 3 ^ j * 7 ^ k ∣ s.factorial →
      (Nat.digits 10 (s.factorial / (10 ^ e * 2 ^ i * 3 ^ j * 7 ^ k))).sum ≠ s := by
  intro hd
  rw [dsum_eq 70 _ (lt_of_le_of_lt (Nat.div_le_self _ _) hb)]
  exact hc i hi k hk hd

end OMA.A384955_R2_H1_R1_H1

open OMA.A384955_R2_H1_R1_H1 in
theorem OMA.solution :
    OMA.R_oeis_a384955_R2_H1_R1.H1 := by
  intro s hs i k hi hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · dsimp only
    rw [fac5 33 7 (by decide +kernel) (by decide +kernel)]
    exact key 33 7 14 (by decide +kernel) (by decide +kernel) i k (by omega) (by omega)
  · dsimp only
    rw [fac5 39 8 (by decide +kernel) (by decide +kernel)]
    exact key 39 8 17 (by decide +kernel) (by decide +kernel) i k (by omega) (by omega)
  · dsimp only
    rw [fac5 42 9 (by decide +kernel) (by decide +kernel)]
    exact key 42 9 18 (by decide +kernel) (by decide +kernel) i k (by omega) (by omega)
  · dsimp only
    rw [fac5 48 10 (by decide +kernel) (by decide +kernel)]
    exact key 48 10 21 (by decide +kernel) (by decide +kernel) i k (by omega) (by omega)
  · dsimp only
    rw [fac5 51 12 (by decide +kernel) (by decide +kernel)]
    exact key 51 12 22 (by decide +kernel) (by decide +kernel) i k (by omega) (by omega)
