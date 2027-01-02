import OMAReductions.R_mo_370047_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Prime

namespace OMA.P_mo_370047_window

open ArithmeticFunction Finset

private lemma s_35 : sigma 1 ((35 * 35) ^ 2) = 2187581 := by
  have h5 : sigma 1 (5 ^ 4) = 781 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]; norm_num [sum_range_succ]
  have h7 : sigma 1 (7 ^ 4) = 2801 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]; norm_num [sum_range_succ]
  have hcop : Nat.Coprime (5 ^ 4) (7 ^ 4) := ((by decide : Nat.Coprime 5 7).pow_left 4).pow_right 4
  rw [show (35 * 35 : ℕ) ^ 2 = 5 ^ 4 * 7 ^ 4 by norm_num,
    isMultiplicative_sigma.map_mul_of_coprime hcop, h5, h7]
  norm_num

private lemma s_37 : sigma 1 ((37 * 37) ^ 2) = 1926221 := by
  rw [show (37 * 37 : ℕ) ^ 2 = 37 ^ 4 by norm_num,
    sigma_one_apply_prime_pow (by norm_num : Nat.Prime 37)]
  norm_num [sum_range_succ]

private lemma s_39 : sigma 1 ((39 * 39) ^ 2) = 3743861 := by
  have h3 : sigma 1 (3 ^ 4) = 121 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]; norm_num [sum_range_succ]
  have h13 : sigma 1 (13 ^ 4) = 30941 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]; norm_num [sum_range_succ]
  have hcop : Nat.Coprime (3 ^ 4) (13 ^ 4) := ((by decide : Nat.Coprime 3 13).pow_left 4).pow_right 4
  rw [show (39 * 39 : ℕ) ^ 2 = 3 ^ 4 * 13 ^ 4 by norm_num,
    isMultiplicative_sigma.map_mul_of_coprime hcop, h3, h13]
  norm_num

private lemma s_39_2 : sigma 1 3743861 = 4115286 := by
  have hp30941 : Nat.Prime 30941 := by norm_num
  have h11p : sigma 1 (11 ^ 2) = 133 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]; norm_num [sum_range_succ]
  have h30p : sigma 1 (30941 ^ 1) = 30942 := by
    rw [sigma_one_apply_prime_pow hp30941]; norm_num [sum_range_succ]
  have hcop2 : Nat.Coprime (11 ^ 2) (30941 ^ 1) := by
    rw [pow_one]
    exact (((by norm_num : Nat.Prime 11).coprime_iff_not_dvd.mpr (by norm_num)).pow_left 2)
  rw [show (3743861 : ℕ) = 11 ^ 2 * 30941 ^ 1 by norm_num,
    isMultiplicative_sigma.map_mul_of_coprime hcop2, h11p, h30p]
  norm_num

private lemma s_41 : sigma 1 ((41 * 41) ^ 2) = 2896405 := by
  rw [show (41 * 41 : ℕ) ^ 2 = 41 ^ 4 by norm_num,
    sigma_one_apply_prime_pow (by norm_num : Nat.Prime 41)]
  norm_num [sum_range_succ]

private lemma s_43 : sigma 1 ((43 * 43) ^ 2) = 3500201 := by
  rw [show (43 * 43 : ℕ) ^ 2 = 43 ^ 4 by norm_num,
    sigma_one_apply_prime_pow (by norm_num : Nat.Prime 43)]
  norm_num [sum_range_succ]

private lemma p_3500201 : Nat.Prime 3500201 := by norm_num

private lemma s_45 : sigma 1 ((45 * 45) ^ 2) = 7685821 := by
  have h3 : sigma 1 (3 ^ 8) = 9841 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]; norm_num [sum_range_succ]
  have h5 : sigma 1 (5 ^ 4) = 781 := by
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]; norm_num [sum_range_succ]
  have hcop : Nat.Coprime (3 ^ 8) (5 ^ 4) := ((by decide : Nat.Coprime 3 5).pow_left 8).pow_right 4
  rw [show (45 * 45 : ℕ) ^ 2 = 3 ^ 8 * 5 ^ 4 by norm_num,
    isMultiplicative_sigma.map_mul_of_coprime hcop, h3, h5]
  norm_num

private lemma s_47 : sigma 1 ((47 * 47) ^ 2) = 4985761 := by
  rw [show (47 * 47 : ℕ) ^ 2 = 47 ^ 4 by norm_num,
    sigma_one_apply_prime_pow (by norm_num : Nat.Prime 47)]
  norm_num [sum_range_succ]

end OMA.P_mo_370047_window

theorem OMA.solution : OMA.R_mo_370047_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  open ArithmeticFunction Finset OMA.P_mo_370047_window in
  intro x q α s hlo hhi hodd _ hsquare hq _ hα _ hfactor _ heq
  have unique {n : ℕ} (hn : sigma 1 (x ^ 2) = n) (p : ℕ) (hp : p.Prime)
      (hd : p ∣ n) (hs : ¬ p ^ 2 ∣ n) : p = q := by
    rw [← hn, hfactor] at hd hs
    rcases hp.dvd_mul.mp hd with h | h
    · exact Nat.prime_eq_prime_of_dvd_pow hp hq h
    · exact (hs (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2) _)).elim
  have hx_le : x ≤ sigma 1 x := by
    rw [sigma_one_apply]
    exact single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_refl x, by omega⟩)
  have small {n : ℕ} (hn : sigma 1 (x ^ 2) = n) (hp : n.Prime)
      (hlt : 1 + n < 2 * x * x) : False := by
    have hn' : sigma 1 n = 1 + n := by
      simpa [sum_range_succ] using (sigma_one_apply_prime_pow (i := 1) hp)
    rw [hn, hn'] at heq
    exact (hlt.trans_le (Nat.mul_le_mul_left (2 * x) hx_le)).ne heq
  obtain ⟨k, rfl⟩ := hsquare
  have hklo : 35 ≤ k := by
    by_contra! h
    have := Nat.mul_le_mul (show k ≤ 34 by omega) (show k ≤ 34 by omega)
    omega
  have hkhi : k ≤ 48 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  obtain ⟨j, hj⟩ := (Nat.odd_mul.mp hodd).1
  have cases : k = 35 ∨ k = 37 ∨ k = 39 ∨ k = 41 ∨ k = 43 ∨ k = 45 ∨ k = 47 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h11 := unique s_35 11 (by norm_num) (by norm_num) (by norm_num)
    have h71 := unique s_35 71 (by norm_num) (by norm_num) (by norm_num)
    omega
  · have h11 := unique s_37 11 (by norm_num) (by norm_num) (by norm_num)
    have h41 := unique s_37 41 (by norm_num) (by norm_num) (by norm_num)
    omega
  · rw [s_39, s_39_2] at heq
    have hlt : 4115286 < 2 * (39 * 39) * (39 * 39) := by norm_num
    exact (hlt.trans_le (Nat.mul_le_mul_left (2 * (39 * 39)) hx_le)).ne heq
  · have hq5 : 5 = q := unique s_41 5 (by norm_num) (by norm_num) (by norm_num)
    subst hq5
    rw [s_41] at hfactor
    have hα1 : α = 1 := by
      by_contra hne
      have hge : 2 ≤ α := by omega
      have h25 : 25 ∣ 2896405 := by
        rw [hfactor]
        exact dvd_mul_of_dvd_left (show 5 ^ 2 ∣ 5 ^ α from Nat.pow_dvd_pow 5 hge) _
      norm_num at h25
    subst hα1
    rw [pow_one] at hfactor
    have hs2 : s ^ 2 = 579281 := by omega
    rw [sq] at hs2
    have : s ≤ 761 ∨ 762 ≤ s := by omega
    rcases this with hs | hs
    · have := Nat.mul_le_mul hs hs; omega
    · have := Nat.mul_le_mul hs hs; omega
  · exact small s_43 p_3500201 (by norm_num)
  · have h11 := unique s_45 11 (by norm_num) (by norm_num) (by norm_num)
    have h13 := unique s_45 13 (by norm_num) (by norm_num) (by norm_num)
    omega
  · have h11 := unique s_47 11 (by norm_num) (by norm_num) (by norm_num)
    have h31 := unique s_47 31 (by norm_num) (by norm_num) (by norm_num)
    omega
