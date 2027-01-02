import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
If 4 t^5 = s^10 + 3 (2a + s^5)^2 and 2^k = a + s^5, then t^5 = s^10 + 3 a 2^k,
so t^5 ≡ (s^2)^5 (mod 2^k).  Both t and s^2 are odd and lie in (0, 2^k).
For odd x, y with y ≤ x < 2^k the difference
x^5 - y^5 = (x - y)(x^4 + x^3 y + x^2 y^2 + x y^3 + y^4) has an odd second
factor, so x^5 ≡ y^5 (mod 2^k) forces 2^k | x - y, hence x = y.  That gives
t = s^2 and then 3 a 2^k = 0, contradicting a > 1.
-/

namespace Aux

private lemma pow5_eq_of_mod {k x y : ℕ} (hk : 0 < k) (hOx : Odd x) (hOy : Odd y)
    (hxlt : x < 2 ^ k) (hyx : y ≤ x) (hmod : x ^ 5 % 2 ^ k = y ^ 5 % 2 ^ k) : x = y := by
  have hy5x5 : y ^ 5 ≤ x ^ 5 := Nat.pow_le_pow_left hyx 5
  have hdvd : 2 ^ k ∣ x ^ 5 - y ^ 5 :=
    (Nat.modEq_iff_dvd' hy5x5).mp (show y ^ 5 ≡ x ^ 5 [MOD 2 ^ k] from hmod.symm)
  have hfac : x ^ 5 - y ^ 5 =
      (x - y) * (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) := by
    have hd : y + (x - y) = x := Nat.add_sub_cancel' hyx
    have h1 : (y + (x - y)) ^ 5 =
        y ^ 5 + (x - y) * ((y + (x - y)) ^ 4 + (y + (x - y)) ^ 3 * y +
          (y + (x - y)) ^ 2 * y ^ 2 + (y + (x - y)) * y ^ 3 + y ^ 4) := by ring
    calc x ^ 5 - y ^ 5 = (y + (x - y)) ^ 5 - y ^ 5 := by rw [hd]
      _ = (y ^ 5 + (x - y) * ((y + (x - y)) ^ 4 + (y + (x - y)) ^ 3 * y +
            (y + (x - y)) ^ 2 * y ^ 2 + (y + (x - y)) * y ^ 3 + y ^ 4)) - y ^ 5 := by rw [h1]
      _ = (x - y) * ((y + (x - y)) ^ 4 + (y + (x - y)) ^ 3 * y +
            (y + (x - y)) ^ 2 * y ^ 2 + (y + (x - y)) * y ^ 3 + y ^ 4) :=
          Nat.add_sub_cancel_left _ _
      _ = (x - y) * (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) := by rw [hd]
  rw [hfac] at hdvd
  have hx1 : Odd (x ^ 4) := hOx.pow
  have hx2 : Odd (x ^ 3 * y) := hOx.pow.mul hOy
  have hx3 : Odd (x ^ 2 * y ^ 2) := hOx.pow.mul hOy.pow
  have hx4 : Odd (x * y ^ 3) := hOx.mul hOy.pow
  have hx5 : Odd (y ^ 4) := hOy.pow
  have he1 : Even (x ^ 4 + x ^ 3 * y) := hx1.add_odd hx2
  have he2 : Even (x ^ 2 * y ^ 2 + x * y ^ 3) := hx3.add_odd hx4
  have he3 : Even ((x ^ 4 + x ^ 3 * y) + (x ^ 2 * y ^ 2 + x * y ^ 3)) := by
    rw [Nat.even_add]; exact iff_of_true he1 he2
  have hQodd : Odd (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) := by
    have h := he3.add_odd hx5
    convert h using 1
    ring
  have hcop : Nat.Coprime (2 ^ k) (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4) := by
    rw [Nat.coprime_pow_left_iff hk]
    exact Nat.coprime_two_left.mpr hQodd
  have hdvd2 : 2 ^ k ∣ x - y := hcop.dvd_of_dvd_mul_right hdvd
  have hzero : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
  omega

private lemma pow5_inj_mod {k x y : ℕ} (hk : 0 < k) (hOx : Odd x) (hOy : Odd y)
    (hxlt : x < 2 ^ k) (hylt : y < 2 ^ k) (hmod : x ^ 5 % 2 ^ k = y ^ 5 % 2 ^ k) : x = y := by
  rcases le_total y x with h | h
  · exact pow5_eq_of_mod hk hOx hOy hxlt h hmod
  · exact (pow5_eq_of_mod hk hOy hOx hylt h hmod.symm).symm

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro a k s t ha hao hs ht hst h3s hk hko h2k hst1 hstodd hcop hsum h8 h512 hres hmod9 hN
  have hcancel : t ^ 5 = s ^ 10 + 3 * a * 2 ^ k := by
    have h4 : 4 * t ^ 5 = 4 * (s ^ 10 + 3 * a * 2 ^ k) := by
      rw [hN, h2k]
      ring
    exact Nat.mul_left_cancel (by norm_num : 0 < 4) h4
  have hsq : (s ^ 2) ^ 5 = s ^ 10 := by rw [← pow_mul]
  have hmod : t ^ 5 % 2 ^ k = (s ^ 2) ^ 5 % 2 ^ k := by
    rw [hsq, hcancel, Nat.add_mul_mod_self_right]
  have hOdds : Odd s := (Nat.odd_mul.mp (Nat.odd_iff.mpr hstodd)).1
  have hOddt : Odd t := (Nat.odd_mul.mp (Nat.odd_iff.mpr hstodd)).2
  have hs5pos : 0 < s ^ 5 := pow_pos hs 5
  have hs5lt : s ^ 5 < 2 ^ k := by omega
  have ha2k : a < 2 ^ k := by omega
  have hs2lt : s ^ 2 < 2 ^ k := by
    have h1 : s ^ 2 ≤ s ^ 5 := Nat.pow_le_pow_right hs (by norm_num : 2 ≤ 5)
    omega
  have hs10lt : s ^ 10 < (2 ^ k) ^ 2 := by
    have h := Nat.pow_lt_pow_left hs5lt (by norm_num : (2 : ℕ) ≠ 0)
    rwa [show (s ^ 5) ^ 2 = s ^ 10 from by rw [← pow_mul]] at h
  have h3a : 3 * a * 2 ^ k < 3 * (2 ^ k) ^ 2 := by
    have hpos2 : 0 < 2 ^ k := pow_pos (by norm_num : (0 : ℕ) < 2) k
    have h2 : a * 2 ^ k < (2 ^ k) * (2 ^ k) := Nat.mul_lt_mul_of_pos_right ha2k hpos2
    calc 3 * a * 2 ^ k = 3 * (a * 2 ^ k) := by ring
      _ < 3 * ((2 ^ k) * (2 ^ k)) := Nat.mul_lt_mul_of_pos_left h2 (by norm_num)
      _ = 3 * (2 ^ k) ^ 2 := by ring
  have ht5lt : t ^ 5 < 2 ^ (2 * k + 2) := by
    calc t ^ 5 = s ^ 10 + 3 * a * 2 ^ k := hcancel
      _ < (2 ^ k) ^ 2 + 3 * (2 ^ k) ^ 2 := Nat.add_lt_add hs10lt h3a
      _ = 4 * (2 ^ k) ^ 2 := by ring
      _ = 2 ^ (2 * k + 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
        congr 1
        ring
  have htlt : t < 2 ^ k := by
    by_contra hcon
    push_neg at hcon
    have h1 : (2 ^ k) ^ 5 ≤ t ^ 5 := Nat.pow_le_pow_left hcon 5
    have h2 : (2 ^ k) ^ 5 = 2 ^ (5 * k) := by
      rw [← pow_mul]
      congr 1
      ring
    have h3 : 2 ^ (5 * k) < 2 ^ (2 * k + 2) := by
      calc 2 ^ (5 * k) = (2 ^ k) ^ 5 := h2.symm
        _ ≤ t ^ 5 := h1
        _ < 2 ^ (2 * k + 2) := ht5lt
    have h4 : 5 * k < 2 * k + 2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
    omega
  have hs2let : s ^ 2 ≤ t := by
    have h1 : (s ^ 2) ^ 5 ≤ t ^ 5 := by
      rw [hsq, hcancel]
      omega
    exact (Nat.pow_le_pow_iff_left (by norm_num : 5 ≠ 0)).mp h1
  have htsq : t = s ^ 2 := Aux.pow5_inj_mod (by omega) hOddt hOdds.pow htlt hs2lt hmod
  rw [htsq, hsq] at hcancel
  have hzero : 3 * a * 2 ^ k = 0 := by omega
  have hpos : 0 < 3 * a * 2 ^ k := by
    apply Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (pow_pos (by norm_num) k)
  omega
