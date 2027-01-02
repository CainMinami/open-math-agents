import OMAReductions.R_oeis_a278919_R1_H2_R1_H2_R1
import Mathlib

open OMA.S_oeis_a278919

theorem OMA.solution : OMA.R_oeis_a278919_R1_H2_R1_H2_R1.H1 := by
  intro e he hd
  by_cases h1 : e = 1
  · exact ⟨0,by decide,h1⟩
  have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ e by omega)
  let m := 2^e-1
  have hm : 1 < m := by unfold m; omega
  have hs : sigma (2^e)+1 = 2^(e+1) := by
    unfold sigma
    rw [← ArithmeticFunction.sigma_one_apply,ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    clear * - e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_range_succ,pow_succ 2 (e+1)]
      omega
  rw [hs] at hd
  have hc : Nat.Coprime 2 m := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    have hh : 2 ∣ 2^e := dvd_pow_self _ he.ne'
    unfold m
    omega
  have hp : 2^e ≡ 1 [MOD m] := by
    rw [show 2^e = m+1 by unfold m; omega]
    unfold Nat.ModEq
    simp
  have hre : 2^(m.totient%e) ≡ 1 [MOD m] := by
    have hq := (hp.pow (m.totient/e)).mul_left (2^(m.totient%e))
    rw [← pow_mul,← pow_add,Nat.mod_add_div,one_pow,mul_one] at hq
    exact hq.symm.trans (Nat.ModEq.pow_totient hc)
  have hlt : 2^(m.totient%e) < m := by
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show m.totient%e+1 ≤ e from Nat.mod_lt _ he)
    rw [pow_succ] at ht
    unfold m at ht ⊢
    omega
  have heq := hre.eq_of_lt_of_lt hlt hm
  have hz : m.totient % e = 0 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m.totient%e by omega)
    omega
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (dvd_trans (Nat.dvd_of_mod_eq_zero hz) hd)
  refine ⟨j,?_,hj⟩
  by_contra! h
  have he64 : 64 ∣ e := by rw [hj]; exact pow_dvd_pow 2 (by omega : 6 ≤ j)
  have h641 : 641 ∣ m := dvd_trans (by decide : 641 ∣ 2^64-1)
    (Nat.pow_sub_one_dvd_pow_sub_one 2 he64)
  have h5 := dvd_trans (by rw [Nat.totient_prime (by norm_num : Nat.Prime 641)]; decide : 5 ∣ (641:ℕ).totient) (Nat.totient_dvd_of_dvd h641)
  have := Nat.prime_five.dvd_of_dvd_pow (dvd_trans h5 hd)
  omega
