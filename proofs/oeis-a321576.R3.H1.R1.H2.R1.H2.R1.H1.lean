import OMAReductions.R_oeis_a321576_R3_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
For prime p with 600 < p <= 1200 there is no x with x^p = 2 in ZMod (2^p - 1).
If such an x existed, its image in ZMod r for every prime r | 2^p - 1 would have
multiplicative order p^2, so p^2 | r - 1 for all such r; hence every divisor of
2^p - 1 is 1 modulo p^2 and 2^p = 2 modulo p^2. A kernel computation shows that
among 601 <= p <= 1200 only p = 1093 satisfies 2^p = 2 (mod p^2). For p = 1093
the prime 43721 divides 2^1093 - 1 but 1093^2 does not divide 43721 - 1 = 43720.
-/

namespace Aux

lemma p_sq_dvd {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hrd : r ∣ 2 ^ p - 1)
    (x : ZMod (2 ^ p - 1)) (hx : x ^ p = 2) : p ^ 2 ∣ r - 1 := by
  haveI : Fact r.Prime := ⟨hr⟩
  have h2p : (2 : ZMod (2 ^ p - 1)) ^ p = 1 := by
    have h : ((2 ^ p : ℕ) : ZMod (2 ^ p - 1)) = ((1 : ℕ) : ZMod (2 ^ p - 1)) := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr dvd_rfl).symm
    simpa using h
  have hr2 : r ≠ 2 := by
    intro h
    rw [h] at hrd
    obtain ⟨k, hk⟩ := hrd
    have hpos : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have hk2 : 2 ^ p = 2 * k + 1 := by omega
    have hpow : 2 ^ p = 2 * 2 ^ (p - 1) := by
      rw [← pow_succ' 2 (p - 1)]
      congr 1
      have := hp.ne_zero
      omega
    omega
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    omega
  have h2ne1 : (2 : ZMod r) ≠ 1 := by
    intro h
    have h' : ((2 : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by simpa using h
    have h'' := (ZMod.natCast_eq_natCast_iff' 2 1 r).mp h'
    rw [Nat.mod_eq_of_lt (by omega : 2 < r), Nat.mod_eq_of_lt (by omega : 1 < r)] at h''
    omega
  have h2ne0 : (2 : ZMod r) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod r) = 0 := by simpa using h
    have h2d := (ZMod.natCast_eq_zero_iff 2 r).mp h'
    rcases (Nat.dvd_prime Nat.prime_two).mp h2d with h1 | h1
    · exact hr.ne_one h1
    · exact hr2 h1
  set y : ZMod r := ZMod.castHom hrd (ZMod r) x with hy
  have hyp : y ^ p = 2 := by
    rw [hy, ← map_pow, hx]
    simpa using ZMod.cast_natCast hrd 2
  have hxq : x ^ (p * p) = 1 := by
    rw [pow_mul, hx, h2p]
  have hyq : y ^ (p * p) = 1 := by
    rw [hy, ← map_pow, hxq, map_one]
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0] at hyp
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    simp at hyp
    exact h2ne0 hyp.symm
  have hdvd1 : orderOf y ∣ p ^ 2 := by
    have h := orderOf_dvd_of_pow_eq_one hyq
    rwa [pow_two]
  have hdvd2 : orderOf y ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one hy0
  obtain ⟨i, hi2, hio⟩ := (Nat.dvd_prime_pow hp).mp hdvd1
  have hi : i = 2 := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with h | h | h
    · rw [h] at hio
      simp only [pow_zero] at hio
      have hd : orderOf y ∣ 1 := by rw [hio]
      rw [orderOf_dvd_iff_pow_eq_one, pow_one] at hd
      rw [hd, one_pow] at hyp
      exact absurd hyp.symm h2ne1
    · rw [h] at hio
      simp only [pow_one] at hio
      have hd : y ^ p = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one, hio]
      rw [hd] at hyp
      exact absurd hyp.symm h2ne1
    · exact h
  rw [hi] at hio
  rw [hio] at hdvd2
  exact hdvd2

lemma all_divisors_modEq {N n : ℕ} (hN : N ≠ 0)
    (h : ∀ r : ℕ, r.Prime → r ∣ N → r ≡ 1 [MOD n]) :
    ∀ d : ℕ, d ∣ N → d ≡ 1 [MOD n] := by
  apply Nat.recOnMul
  · intro h0
    exact absurd (zero_dvd_iff.mp h0) hN
  · intro _
    rfl
  · exact h
  · intro a b ha hb hd
    simpa only [one_mul] using
      (ha (dvd_trans (dvd_mul_right a b) hd)).mul (hb (dvd_trans (dvd_mul_left b a) hd))

lemma two_pow_sub_two {p : ℕ} (hp : p.Prime)
    (h : ∀ r : ℕ, r.Prime → r ∣ 2 ^ p - 1 → p ^ 2 ∣ r - 1) :
    p ^ 2 ∣ 2 ^ p - 2 := by
  have h2 : 2 ≤ 2 ^ p := by
    have := Nat.one_lt_two_pow hp.ne_zero
    omega
  have hN : 2 ^ p - 1 ≠ 0 := by omega
  have hmod : 2 ^ p - 1 ≡ 1 [MOD p ^ 2] :=
    all_divisors_modEq hN
      (fun r hr hrd => ((Nat.modEq_iff_dvd' hr.one_le).mpr (h r hr hrd)).symm)
      (2 ^ p - 1) dvd_rfl
  have h1 : 1 ≤ 2 ^ p - 1 := by omega
  have hd := (Nat.modEq_iff_dvd' h1).mp hmod.symm
  rwa [show 2 ^ p - 1 - 1 = 2 ^ p - 2 by omega] at hd

/-- For 601 <= p <= 1200, if p^2 divides 2^p - 2 then p = 1093. -/
def rangeChk (i : ℕ) : Bool :=
  let p := 601 + i
  (p == 1093) || ((2 ^ p) % (p * p) != 2)

lemma rangeChk_all : (List.range 600).all rangeChk = true := by decide +kernel

lemma range_ok (p : ℕ) (h1 : 600 < p) (h2 : p ≤ 1200) (hdiv : p ^ 2 ∣ 2 ^ p - 2) :
    p = 1093 := by
  have hmem : p - 601 ∈ List.range 600 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp rangeChk_all (p - 601) hmem
  have hp' : 601 + (p - 601) = p := by omega
  simp only [rangeChk, hp'] at hall
  have h2le : 2 ≤ 2 ^ p := by
    have := Nat.one_lt_two_pow (by omega : p ≠ 0)
    omega
  have hp2 : 2 < p * p := by
    have h : 2 * 2 ≤ p * p := Nat.mul_le_mul (by omega : 2 ≤ p) (by omega : 2 ≤ p)
    omega
  rw [pow_two] at hdiv
  have hmod : (2 ^ p) % (p * p) = 2 := by
    have hm : 2 ≡ 2 ^ p [MOD p * p] := (Nat.modEq_iff_dvd' h2le).mpr hdiv
    rw [Nat.ModEq] at hm
    rw [← hm, Nat.mod_eq_of_lt hp2]
  simp [hmod] at hall
  simpa using hall

lemma prime_43721 : Nat.Prime 43721 := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by norm_num, fun m hm2 hmle hdvd => ?_⟩
  have hm209 : m ≤ 209 := by
    by_contra hc
    have h1 : 210 ≤ m := by omega
    have h2 : m * m ≤ 43721 := Nat.le_sqrt.mp hmle
    have h3 : 210 * 210 ≤ m * m := Nat.mul_le_mul h1 h1
    omega
  have hall : (List.range 208).all (fun i => (43721 % (i + 2)) != 0) = true := by
    decide +kernel
  have hmem : m - 2 ∈ List.range 208 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp hall (m - 2) hmem
  have hm : m - 2 + 2 = m := by omega
  simp only [hm, bne_iff_ne] at h
  exact h (Nat.mod_eq_zero_of_dvd hdvd)

lemma dvd_43721 : 43721 ∣ 2 ^ 1093 - 1 := by decide +kernel

lemma not_dvd_43720 : ¬ (1093 ^ 2 ∣ 43721 - 1) := by decide +kernel

end Aux

theorem OMA.solution : OMA.R_oeis_a321576_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro p h1 h2 hp x hx
  have hkey : ∀ r : ℕ, r.Prime → r ∣ 2 ^ p - 1 → p ^ 2 ∣ r - 1 :=
    fun r hr hrd => Aux.p_sq_dvd hp hr hrd x hx
  have hdiv : p ^ 2 ∣ 2 ^ p - 2 := Aux.two_pow_sub_two hp hkey
  have hp1093 : p = 1093 := Aux.range_ok p (by omega) (by omega) hdiv
  rw [hp1093] at hkey
  exact Aux.not_dvd_43720 (hkey 43721 Aux.prime_43721 Aux.dvd_43721)
