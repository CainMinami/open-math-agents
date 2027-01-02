import OMAReductions.R_oeis_a246907_R1_H1_R1_H1_R1
import Mathlib

open ArithmeticFunction Finset OMA.R_oeis_a246907_R1_H1_R1

namespace OddCycleB1

lemma threeSum (k : ℕ) : 2 * sigma 1 (3^k) + 1 = 3 * 3^k := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    omega

lemma avoidThree (n m : ℕ) (hn : 2 ≤ n) (h : m = n + sigma 1 n)
    (e : sigma 1 m = 3*n) : ¬3 ∣ m := by
  intro hd
  let k := m.factorization 3
  let b := m / 3^k
  have hp : Nat.Prime 3 := by decide
  have hm : 3^k * b = m := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hb : b ≠ 0 := by intro he; rw [he,mul_zero] at hm; omega
  have hcop : Nat.Coprime 3 b := Nat.coprime_ordCompl hp (by omega)
  have hk : k ≠ 0 := by
    intro hz
    rw [hz,pow_zero,one_mul] at hm
    exact (hp.coprime_iff_not_dvd.mp hcop) (hm.symm ▸ hd)
  have e' : sigma 1 (3^k) * sigma 1 b = 3*n := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left k),hm,e]
  have D := threeSum k
  have nd : ¬3 ∣ sigma 1 (3^k) := by omega
  have dv : 3 ∣ sigma 1 b :=
    (hp.dvd_mul.mp (show 3 ∣ sigma 1 (3^k)*sigma 1 b by rw [e']; simp)).resolve_left nd
  have hb' : 2 ≤ b := by
    by_contra! h'
    have : b = 1 := le_antisymm (Nat.le_of_lt_succ h') (Nat.one_le_iff_ne_zero.mpr hb)
    rw [this,isMultiplicative_sigma.map_one] at dv
    norm_num at dv
  obtain ⟨c,hc⟩ := dv
  have nc : n = sigma 1 (3^k) * c := by
    rw [hc,show sigma 1 (3^k)*(3*c) = 3*(sigma 1 (3^k)*c) by ring] at e'
    omega
  have cpos : 0 < c := Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at nc; omega)
  have dgt : 1 < sigma 1 (3^k) := by
    have := Nat.one_lt_pow hk (by decide : 1 < (3:ℕ))
    omega
  have lt : c < n := by simpa only [one_mul,← nc] using Nat.mul_lt_mul_of_pos_right dgt cpos
  have low := pair_le_sigma (n:=n) (by omega) (dvd_refl n) (show c ∣ n from ⟨_,nc.trans (mul_comm _ _)⟩) lt.ne'
  have bound : 2*n+c = 3^k * sigma 1 b := by rw [nc,hc]; nlinarith [congrArg (· * c) D]
  have := Nat.mul_lt_mul_of_pos_left (self_lt_sigma hb') (show 0 < 3^k by positivity)
  omega

end OddCycleB1

theorem OMA.solution : OMA.R_oeis_a246907_R1_H1_R1_H1_R1.H1 :=
  OddCycleB1.avoidThree

