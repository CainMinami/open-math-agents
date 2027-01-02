import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R2
import Mathlib
-- Credit: @Qwert-ly

/-!
# Step H1 of the even-descent reduction for the Erdős--Moser equation

For positive even `k` and even positive `n`, the power sum `S_k(n)` is never
divisible by `n`. The proof pairs terms modulo `2` at the top level and, when
`n = 2 * t` with `t` even, translates the second half by `t` modulo `2 * t` to
descend the divisibility statement to `t`. This excludes the branch `m % 8 = 0`.
-/

namespace ErdosMoserEvenDescent

open ErdosMoser Finset OMA.R_ErdosMoser_erdos_moser_conjecture_R2

-- Each successive pair contributes 0 + 1 modulo 2.
private lemma parity {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (powerSum k (2 * t) : ZMod 2) = (t : ZMod 2) := by
  rw [powerSum_eq_sum_range hk, Nat.cast_sum]
  induction t with
  | zero => simp
  | succ t ih =>
    have htwo : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
    rw [Nat.cast_succ, show 2 * t.succ = 2 * t + 1 + 1 by omega,
      sum_range_succ, sum_range_succ, ih]
    simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one, htwo,
      zero_mul, zero_add, zero_pow hk.ne', one_pow, add_zero]

-- When t is even, translation by t preserves squares modulo 2t.
private lemma shift_pow {k t : ℕ} (hk : Even k) (ht : Even t) (i : ℕ) :
    (((t + i) ^ k : ℕ) : ZMod (2 * t)) = ((i ^ k : ℕ) : ZMod (2 * t)) := by
  obtain ⟨u, hu⟩ := even_iff_exists_two_mul.mp ht
  have hsquare : (t + i) ^ 2 = i ^ 2 + (2 * t) * (u + i) := by
    rw [hu]
    ring
  have hcast : (((t + i) ^ 2 : ℕ) : ZMod (2 * t)) = ((i ^ 2 : ℕ) : ZMod (2 * t)) := by
    rw [hsquare, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨s, rfl⟩ := even_iff_exists_two_mul.mp hk
  simp only [Nat.cast_pow] at hcast ⊢
  rw [pow_mul, pow_mul, hcast]

private lemma dvd_half {k t : ℕ} (hk : 0 < k) (he : Even k) (ht : Even t)
    (h : 2 * t ∣ powerSum k (2 * t)) : t ∣ powerSum k t := by
  have hsplit : powerSum k (2 * t) = powerSum k t + ∑ i ∈ range t, (t + i) ^ k := by
    rw [powerSum_eq_sum_range hk, powerSum_eq_sum_range hk, two_mul, sum_range_add]
  have htail : ((∑ i ∈ range t, (t + i) ^ k : ℕ) : ZMod (2 * t)) =
      (powerSum k t : ZMod (2 * t)) := by
    rw [powerSum_eq_sum_range hk, Nat.cast_sum, Nat.cast_sum]
    exact sum_congr rfl fun i _ => shift_pow he ht i
  rw [← ZMod.natCast_eq_zero_iff, hsplit, Nat.cast_add, htail] at h
  apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
  rw [two_mul (powerSum k t), ← ZMod.natCast_eq_zero_iff, Nat.cast_add]
  exact h

private theorem not_dvd_powerSum {k : ℕ} (hk : 0 < k) (he : Even k) (n : ℕ) :
    0 < n → Even n → ¬ n ∣ powerSum k n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hnEven h
    obtain ⟨t, rfl⟩ := even_iff_exists_two_mul.mp hnEven
    have ht : Even t := by
      rw [← ZMod.natCast_eq_zero_iff_even, ← parity hk t, ZMod.natCast_eq_zero_iff]
      exact dvd_trans (dvd_mul_right 2 t) h
    exact ih t (by omega) (by omega) ht (dvd_half hk he ht h)

end ErdosMoserEvenDescent

theorem OMA.solution : OMA.R_ErdosMoser_erdos_moser_conjecture_R2.H1 := by
  intro k m he hk hm hm8 _ _ h
  have hkpos : 0 < k := by omega
  have hmEven : Even m :=
    even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 8) (Nat.dvd_of_mod_eq_zero hm8))
  apply ErdosMoserEvenDescent.not_dvd_powerSum hkpos he m hm hmEven
  rw [h]
  exact dvd_pow_self m hkpos.ne'
