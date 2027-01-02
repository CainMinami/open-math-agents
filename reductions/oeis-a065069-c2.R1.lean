import OMAStatements.S_oeis_a065069_c2
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Squarefree.Basic

-- Reduction oeis-a065069-c2.R1 of A065069: Numbers n such that Fibonacci(n) is not squarefree, but for all proper divisors k of n, Fibonacci(k) is squarefree.
-- Credit: @dayi233
-- Source: https://oeis.org/A065069
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Unconditional reduction of OEIS A065069 (`a(13) = 1431`):
1. We prove `PrimitiveIndex 1431` completely in Lean 4:
   - `53^2 ∣ Nat.fib 1431` via binary modular Fibonacci doubling, so `¬ Squarefree (Nat.fib 1431)`.
   - Every proper divisor `k` of `1431 = 27 * 53` divides either `27` or `477`.
   - `Nat.fib 27 = 2 * 17 * 53 * 109` and `Nat.fib 477` (a 100-digit product of 9 distinct primes
     up to 51 digits, certified via Pocklington `p - 1` primality certificates) are both squarefree.
   - By `Nat.fib_dvd` and `Squarefree.squarefree_of_dvd`, every proper divisor `k` of `1431` has
     `Squarefree (Nat.fib k)`.
2. We prove `¬ PrimitiveIndex n` for all 103 branch-(a) indices in `(979, 1431)` divisible by any
   of the 12 primitive squareful seeds `[6, 25, 56, 91, 110, 153, 406, 703, 752, 820, 915, 979]`.
3. This reduces `main` to:
   - `H1`: squarefreeness of the 346 clean indices in `(979, 1431)` excluding `1427` and `1429`
     (all of which have complete factorizations in the Fibonacci factorization tables).
   - `H2`: squarefreeness of `Nat.fib 1427` and `Nat.fib 1429` (the two remaining unfactored
     prime-index composite holes in `fibholes.txt`).
-/

namespace OMA.R_oeis_a065069_c2_R1

open OMA.S_oeis_a065069_c2

/-! ### Part 1: Fast binary modular exponentiation and Pocklington primality -/

private lemma modPow_bits_aux (a p : ℕ) (bs : List Bool) :
    ∀ e0 acc0 : ℕ, a ^ e0 % p = acc0 →
      a ^ (bs.foldl (fun n b => 2 * n + if b then 1 else 0) e0) % p =
        bs.foldl (fun acc b => (acc * acc * if b then a else 1) % p) acc0 := by
  induction bs with
  | nil =>
    intro e0 acc0 h
    simpa using h
  | cons b bs ih =>
    intro e0 acc0 h
    apply ih
    have hsq : a ^ (2 * e0) % p = (acc0 * acc0) % p := by
      rw [two_mul, pow_add, Nat.mul_mod, h]
    cases b with
    | false =>
      simpa [Nat.mul_mod] using hsq
    | true =>
      simp only [ite_true]
      have h1 : a ^ (2 * e0 + 1) % p = (a ^ (2 * e0) % p * (a % p)) % p := by
        rw [pow_succ, Nat.mul_mod]
      rw [h1, hsq]
      simp [Nat.mul_mod]

private lemma modPow_bits (a p : ℕ) (bs : List Bool) (e v : ℕ)
    (he : bs.foldl (fun n b => 2 * n + if b then 1 else 0) 0 = e)
    (hv : bs.foldl (fun acc b => (acc * acc * if b then a else 1) % p) (1 % p) = v) :
    a ^ e % p = v := by
  rw [← he, ← hv]
  exact modPow_bits_aux a p bs 0 (1 % p) (by simp)

private lemma pocklington_dvd_sub_one {p q k a r v u w : ℕ}
    (hp2 : 2 ≤ p) (hq : q.Prime) (hr : r.Prime) (hrp : r ∣ p)
    (h1 : a ^ (q * k) % p = 1)
    (h2 : a ^ k % p = v) (hv1 : 1 ≤ v) (hbez : (v - 1) * u = p * w + 1) :
    q ∣ r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have : Fact q.Prime := ⟨hq⟩
  have h1r : ((a : ZMod r) ^ k) ^ q = 1 := by
    rw [← pow_mul, mul_comm]
    have hmod : a ^ (q * k) ≡ 1 [MOD r] := by
      have hp : a ^ (q * k) ≡ 1 [MOD p] := by
        show a ^ (q * k) % p = 1 % p
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      exact hp.of_dvd hrp
    simpa [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  have h2r : (a : ZMod r) ^ k ≠ 1 := by
    intro heq
    have hmod : a ^ k ≡ 1 [MOD r] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using heq)
    have hmod2 : v ≡ 1 [MOD r] := by
      have hp : a ^ k ≡ v [MOD p] := by
        show a ^ k % p = v % p
        rw [h2, Nat.mod_eq_of_lt (by rw [← h2]; exact Nat.mod_lt _ (by omega))]
      exact (hp.of_dvd hrp).symm.trans hmod
    have hdvd : r ∣ v - 1 := (Nat.modEq_iff_dvd' hv1).mp hmod2.symm
    have hd1 : r ∣ (v - 1) * u := dvd_mul_of_dvd_left hdvd u
    have hd2 : r ∣ p * w := dvd_mul_of_dvd_left hrp w
    rw [hbez] at hd1
    have hd3 : r ∣ 1 := (Nat.dvd_add_right hd2).mp hd1
    exact hr.not_dvd_one hd3
  have hord : orderOf ((a : ZMod r) ^ k) = q :=
    orderOf_eq_prime h1r h2r
  have hne0 : (a : ZMod r) ^ k ≠ 0 := by
    intro h0
    rw [h0, zero_pow hq.ne_zero] at h1r
    exact zero_ne_one h1r
  have hflt : ((a : ZMod r) ^ k) ^ (r - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one hne0
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one hflt

private lemma pow_mul_mod_eq {a p q k v : ℕ} (hk : a ^ k % p = v) (hq : v ^ q % p = 1) :
    a ^ (q * k) % p = 1 := by
  rw [mul_comm, pow_mul, Nat.pow_mod, hk, hq]

private lemma pocklington1 {p q k a v u w : ℕ}
    (hp2 : 2 ≤ p) (hq : q.Prime) (hsq : p < q * q)
    (h1 : a ^ (q * k) % p = 1) (h2 : a ^ k % p = v)
    (hv1 : 1 ≤ v) (hbez : (v - 1) * u = p * w + 1) : p.Prime := by
  by_contra hnp
  have hrp : p.minFac ∣ p := Nat.minFac_dvd p
  have hr : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hle : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hdvd : q ∣ p.minFac - 1 := pocklington_dvd_sub_one hp2 hq hr hrp h1 h2 hv1 hbez
  have hqle : q ≤ p.minFac - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hdvd
  have hqlt : q < p.minFac := lt_of_le_of_lt hqle (Nat.sub_lt (Nat.pos_of_ne_zero hr.ne_zero) Nat.one_pos)
  have hlt : q * q < p.minFac * p.minFac := Nat.mul_lt_mul'' hqlt hqlt
  linarith

private lemma pocklington2 {p q1 q2 k1 k2 a v1 u1 w1 v2 u2 w2 : ℕ}
    (hp2 : 2 ≤ p) (hq1 : q1.Prime) (hq2 : q2.Prime) (hne : q1 ≠ q2)
    (hsq : p < (q1 * q2) * (q1 * q2))
    (h11 : a ^ (q1 * k1) % p = 1) (h12 : a ^ k1 % p = v1)
    (hv1 : 1 ≤ v1) (hbez1 : (v1 - 1) * u1 = p * w1 + 1)
    (h21 : a ^ (q2 * k2) % p = 1) (h22 : a ^ k2 % p = v2)
    (hv2 : 1 ≤ v2) (hbez2 : (v2 - 1) * u2 = p * w2 + 1) : p.Prime := by
  by_contra hnp
  have hrp : p.minFac ∣ p := Nat.minFac_dvd p
  have hr : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hle : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hd1 : q1 ∣ p.minFac - 1 := pocklington_dvd_sub_one hp2 hq1 hr hrp h11 h12 hv1 hbez1
  have hd2 : q2 ∣ p.minFac - 1 := pocklington_dvd_sub_one hp2 hq2 hr hrp h21 h22 hv2 hbez2
  have hcopq : Nat.Coprime q1 q2 := (hq1.coprime_iff_not_dvd).mpr (fun h => hne ((hq2.dvd_iff_eq hq1.ne_one).mp h).symm)
  have hd12 : q1 * q2 ∣ p.minFac - 1 := hcopq.mul_dvd_of_dvd_of_dvd hd1 hd2
  have hqle : q1 * q2 ≤ p.minFac - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hd12
  have hqlt : q1 * q2 < p.minFac := lt_of_le_of_lt hqle (Nat.sub_lt (Nat.pos_of_ne_zero hr.ne_zero) Nat.one_pos)
  have hlt : (q1 * q2) * (q1 * q2) < p.minFac * p.minFac := Nat.mul_lt_mul'' hqlt hqlt
  linarith

private lemma prime_55945741 : Nat.Prime 55945741 := by
  have hk1 : 2 ^ 232140 % 55945741 = 50804597 :=
    modPow_bits 2 55945741 [true, true, true, false, false, false, true, false, true, false, true, true, false, false, true, true, false, false] 232140 50804597 (by decide +kernel) (by decide +kernel)
  have hq1 : 50804597 ^ 241 % 55945741 = 1 :=
    modPow_bits 50804597 55945741 [true, true, true, true, false, false, false, true] 241 1 (by decide +kernel) (by decide +kernel)
  have hk2 : 2 ^ 766380 % 55945741 = 28268880 :=
    modPow_bits 2 55945741 [true, false, true, true, true, false, true, true, false, false, false, true, true, false, true, false, true, true, false, false] 766380 28268880 (by decide +kernel) (by decide +kernel)
  have hq2 : 28268880 ^ 73 % 55945741 = 1 :=
    modPow_bits 28268880 55945741 [true, false, false, true, false, false, true] 73 1 (by decide +kernel) (by decide +kernel)
  exact pocklington2 (u1 := 13058038) (w1 := 11858067) (u2 := 12894556) (w2 := 6515503) (by decide) (by norm_num : Nat.Prime 241) (by norm_num : Nat.Prime 73) (by decide) (by decide +kernel) (pow_mul_mod_eq hk1 hq1) hk1 (by decide) (by decide +kernel) (pow_mul_mod_eq hk2 hq2) hk2 (by decide) (by decide +kernel)

private lemma prime_97639037 : Nat.Prime 97639037 := by
  have hk : 2 ^ 4268 % 97639037 = 18007255 :=
    modPow_bits 2 97639037 [true, false, false, false, false, true, false, true, false, true, true, false, false] 4268 18007255 (by decide +kernel) (by decide +kernel)
  have hq : 18007255 ^ 22877 % 97639037 = 1 :=
    modPow_bits 18007255 97639037 [true, false, true, true, false, false, true, false, true, false, true, true, true, false, true] 22877 1 (by decide +kernel) (by decide +kernel)
  exact pocklington1 (u := 83122648) (w := 15330043) (by decide) (by norm_num : Nat.Prime 22877) (by decide +kernel) (pow_mul_mod_eq hk hq) hk (by decide) (by decide +kernel)

private lemma prime_229602768949 : Nat.Prime 229602768949 := by
  have hk1 : 2 ^ 3592764 % 229602768949 = 77754444858 :=
    modPow_bits 2 229602768949 [true, true, false, true, true, false, true, true, false, true, false, false, true, false, false, false, true, true, true, true, false, false] 3592764 77754444858 (by decide +kernel) (by decide +kernel)
  have hq1 : 77754444858 ^ 63907 % 229602768949 = 1 :=
    modPow_bits 77754444858 229602768949 [true, true, true, true, true, false, false, true, true, false, true, false, false, false, true, true] 63907 1 (by decide +kernel) (by decide +kernel)
  have hk2 : 2 ^ 853541892 % 229602768949 = 208421062749 :=
    modPow_bits 2 229602768949 [true, true, false, false, true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false] 853541892 208421062749 (by decide +kernel) (by decide +kernel)
  have hq2 : 208421062749 ^ 269 % 229602768949 = 1 :=
    modPow_bits 208421062749 229602768949 [true, false, false, false, false, true, true, false, true] 269 1 (by decide +kernel) (by decide +kernel)
  exact pocklington2 (u1 := 151935390917) (w1 := 51452567532) (u2 := 61643318917) (w2 := 55956494335) (by decide) (by norm_num : Nat.Prime 63907) (by norm_num : Nat.Prime 269) (by decide) (by decide +kernel) (pow_mul_mod_eq hk1 hq1) hk1 (by decide) (by decide +kernel) (pow_mul_mod_eq hk2 hq2) hk2 (by decide) (by decide +kernel)

private lemma prime_1638311 : Nat.Prime 1638311 := by
  have hk1 : 2 ^ 1730 % 1638311 = 483353 :=
    modPow_bits 2 1638311 [true, true, false, true, true, false, false, false, false, true, false] 1730 483353 (by decide +kernel) (by decide +kernel)
  have hq1 : 483353 ^ 947 % 1638311 = 1 :=
    modPow_bits 483353 1638311 [true, true, true, false, true, true, false, false, true, true] 947 1 (by decide +kernel) (by decide +kernel)
  have hk2 : 2 ^ 9470 % 1638311 = 1250851 :=
    modPow_bits 2 1638311 [true, false, false, true, false, false, true, true, true, true, true, true, true, false] 9470 1250851 (by decide +kernel) (by decide +kernel)
  have hq2 : 1250851 ^ 173 % 1638311 = 1 :=
    modPow_bits 1250851 1638311 [true, false, true, false, true, true, false, true] 173 1 (by decide +kernel) (by decide +kernel)
  exact pocklington2 (u1 := 16300) (w1 := 4809) (u2 := 1618218) (w2 := 1235509) (by decide) (by norm_num : Nat.Prime 947) (by norm_num : Nat.Prime 173) (by decide) (by decide +kernel) (pow_mul_mod_eq hk1 hq1) hk1 (by decide) (by decide +kernel) (pow_mul_mod_eq hk2 hq2) hk2 (by decide) (by decide +kernel)

private lemma prime_1558450527658669 : Nat.Prime 1558450527658669 := by
  have hk1 : 2 ^ 951254388 % 1558450527658669 = 1128358373773258 :=
    modPow_bits 2 1558450527658669 [true, true, true, false, false, false, true, false, true, true, false, false, true, false, true, true, true, true, true, true, false, true, false, true, true, true, false, true, false, false] 951254388 1128358373773258 (by decide +kernel) (by decide +kernel)
  have hq1 : 1128358373773258 ^ 1638311 % 1558450527658669 = 1 :=
    modPow_bits 1128358373773258 1558450527658669 [true, true, false, false, false, true, true, true, true, true, true, true, true, true, false, true, false, false, true, true, true] 1638311 1 (by decide +kernel) (by decide +kernel)
  have hk2 : 2 ^ 65643845148 % 1558450527658669 = 1376618032812047 :=
    modPow_bits 2 1558450527658669 [true, true, true, true, false, true, false, false, true, false, false, false, true, false, true, false, true, true, false, true, true, false, false, true, false, true, true, false, false, false, false, true, true, true, false, false] 65643845148 1376618032812047 (by decide +kernel) (by decide +kernel)
  have hq2 : 1376618032812047 ^ 23741 % 1558450527658669 = 1 :=
    modPow_bits 1376618032812047 1558450527658669 [true, false, true, true, true, false, false, true, false, true, true, true, true, false, true] 23741 1 (by decide +kernel) (by decide +kernel)
  exact pocklington2 (u1 := 67197457819896) (w1 := 48652692454259) (u2 := 218080208955455) (w2 := 192635661459541) (by decide) prime_1638311 (by norm_num : Nat.Prime 23741) (by decide) (by decide +kernel) (pow_mul_mod_eq hk1 hq1) hk1 (by decide) (by decide +kernel) (pow_mul_mod_eq hk2 hq2) hk2 (by decide) (by decide +kernel)

private lemma prime_247923119 : Nat.Prime 247923119 := by
  have hk1 : 2 ^ 28474 % 247923119 = 218738940 :=
    modPow_bits 2 247923119 [true, true, false, true, true, true, true, false, false, true, true, true, false, true, false] 28474 218738940 (by decide +kernel) (by decide +kernel)
  have hq1 : 218738940 ^ 8707 % 247923119 = 1 :=
    modPow_bits 218738940 247923119 [true, false, false, false, true, false, false, false, false, false, false, false, true, true] 8707 1 (by decide +kernel) (by decide +kernel)
  have hk2 : 2 ^ 400522 % 247923119 = 51795218 :=
    modPow_bits 2 247923119 [true, true, false, false, false, false, true, true, true, false, false, true, false, false, false, true, false, true, false] 400522 51795218 (by decide +kernel) (by decide +kernel)
  have hq2 : 51795218 ^ 619 % 247923119 = 1 :=
    modPow_bits 51795218 247923119 [true, false, false, true, true, false, true, false, true, true] 619 1 (by decide +kernel) (by decide +kernel)
  exact pocklington2 (u1 := 220325523) (w1 := 194389984) (u2 := 13075366) (w2 := 2731659) (by decide) (by norm_num : Nat.Prime 8707) (by norm_num : Nat.Prime 619) (by decide) (by decide +kernel) (pow_mul_mod_eq hk1 hq1) hk1 (by decide) (by decide +kernel) (pow_mul_mod_eq hk2 hq2) hk2 (by decide) (by decide +kernel)

private lemma prime_22160360068697 : Nat.Prime 22160360068697 := by
  have hk : 2 ^ 89384 % 22160360068697 = 12376332555579 :=
    modPow_bits 2 22160360068697 [true, false, true, false, true, true, true, false, true, false, false, true, false, true, false, false, false] 89384 12376332555579 (by decide +kernel) (by decide +kernel)
  have hq : 12376332555579 ^ 247923119 % 22160360068697 = 1 :=
    modPow_bits 12376332555579 22160360068697 [true, true, true, false, true, true, false, false, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, false, true, true, true, true] 247923119 1 (by decide +kernel) (by decide +kernel)
  exact pocklington1 (u := 19352278540476) (w := 10808047982191) (by decide) prime_247923119 (by decide +kernel) (pow_mul_mod_eq hk hq) hk (by decide) (by decide +kernel)

private lemma prime_38957913000769327 : Nat.Prime 38957913000769327 := by
  have hk : 2 ^ 1758 % 38957913000769327 = 322318518333282 :=
    modPow_bits 2 38957913000769327 [true, true, false, true, true, false, true, true, true, true, false] 1758 322318518333282 (by decide +kernel) (by decide +kernel)
  have hq : 322318518333282 ^ 22160360068697 % 38957913000769327 = 1 :=
    modPow_bits 322318518333282 38957913000769327 [true, false, true, false, false, false, false, true, false, false, true, true, true, true, false, false, true, true, true, false, false, false, true, true, false, false, false, true, true, true, true, false, true, false, true, true, false, false, true, false, true, true, false, false, true] 22160360068697 1 (by decide +kernel) (by decide +kernel)
  exact pocklington1 (u := 2627794961677241) (w := 21741076800360) (by decide) prime_22160360068697 (by decide +kernel) (pow_mul_mod_eq hk hq) hk (by decide) (by decide +kernel)

private lemma prime_1324942784219119216527803923 : Nat.Prime 1324942784219119216527803923 := by
  have hk : 2 ^ 34009593486 % 1324942784219119216527803923 = 490713876650126592699200855 :=
    modPow_bits 2 1324942784219119216527803923 [true, true, true, true, true, true, false, true, false, true, true, false, false, true, false, false, false, false, true, false, false, true, true, false, true, true, false, true, false, false, false, true, true, true, false] 34009593486 490713876650126592699200855 (by decide +kernel) (by decide +kernel)
  have hq : 490713876650126592699200855 ^ 38957913000769327 % 1324942784219119216527803923 = 1 :=
    modPow_bits 490713876650126592699200855 1324942784219119216527803923 [true, false, false, false, true, false, true, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, false, true, false, true, true, false, false, true, true, false, false, true, true, true, true, true, false, true, true, true, false, false, true, false, true, true, true, true] 38957913000769327 1 (by decide +kernel) (by decide +kernel)
  exact pocklington1 (u := 1271004503822550141356241604) (w := 470736966712206878291967405) (by decide) prime_38957913000769327 (by decide +kernel) (pow_mul_mod_eq hk hq) hk (by decide) (by decide +kernel)

private lemma prime_1546955496914011708926068859553573 : Nat.Prime 1546955496914011708926068859553573 := by
  have hk : 2 ^ 1167564 % 1546955496914011708926068859553573 = 1111330008474856773138942450258498 :=
    modPow_bits 2 1546955496914011708926068859553573 [true, false, false, false, true, true, true, false, true, false, false, false, false, true, true, false, false, true, true, false, false] 1167564 1111330008474856773138942450258498 (by decide +kernel) (by decide +kernel)
  have hq : 1111330008474856773138942450258498 ^ 1324942784219119216527803923 % 1546955496914011708926068859553573 = 1 :=
    modPow_bits 1111330008474856773138942450258498 1546955496914011708926068859553573 [true, false, false, false, true, false, false, false, true, true, true, true, true, true, true, false, true, true, true, true, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false, true, true, true, false, false, false, true, true, false, true, false, false, true, false, false, true, false, false, false, false, true, false, true, false, true, false, true, true, false, true, true, true, true, false, false, true, true, false, true, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, true, true] 1324942784219119216527803923 1 (by decide +kernel) (by decide +kernel)
  exact pocklington1 (u := 947949901991555590858742775475692) (w := 681005481227863415272729236959951) (by decide) prime_1324942784219119216527803923 (by decide +kernel) (pow_mul_mod_eq hk hq) hk (by decide) (by decide +kernel)

private lemma prime_3749820124519564382436790915557860953 : Nat.Prime 3749820124519564382436790915557860953 := by
  have hk : 2 ^ 2424 % 3749820124519564382436790915557860953 = 1486610680649045556548932455563459761 :=
    modPow_bits 2 3749820124519564382436790915557860953 [true, false, false, true, false, true, true, true, true, false, false, false] 2424 1486610680649045556548932455563459761 (by decide +kernel) (by decide +kernel)
  have hq : 1486610680649045556548932455563459761 ^ 1546955496914011708926068859553573 % 3749820124519564382436790915557860953 = 1 :=
    modPow_bits 1486610680649045556548932455563459761 3749820124519564382436790915557860953 [true, false, false, true, true, false, false, false, true, false, false, false, true, false, true, false, true, false, true, false, false, true, false, true, true, false, false, true, false, true, true, true, false, false, false, false, true, true, true, true, false, false, true, false, true, false, false, false, false, true, true, true, false, true, false, false, false, true, false, true, true, false, true, false, false, false, true, true, false, true, false, true, true, true, true, false, false, false, true, true, true, false, true, true, false, true, false, true, true, true, false, true, true, true, true, false, true, false, false, false, true, true, true, false, false, true, false, false, true, false, true] 1546955496914011708926068859553573 1 (by decide +kernel) (by decide +kernel)
  exact pocklington1 (u := 3522606766278315555902590159096495132) (w := 1396532278504127947899143118701908823) (by decide) prime_1546955496914011708926068859553573 (by decide +kernel) (pow_mul_mod_eq hk hq) hk (by decide) (by decide +kernel)

private lemma prime_44997841494234772589241490986694331437 : Nat.Prime 44997841494234772589241490986694331437 := by
  have hk : 2 ^ 12 % 44997841494234772589241490986694331437 = 4096 :=
    modPow_bits 2 44997841494234772589241490986694331437 [true, true, false, false] 12 4096 (by decide +kernel) (by decide +kernel)
  have hq : 4096 ^ 3749820124519564382436790915557860953 % 44997841494234772589241490986694331437 = 1 :=
    modPow_bits 4096 44997841494234772589241490986694331437 [true, false, true, true, false, true, false, false, true, false, false, false, true, true, false, false, false, false, false, true, true, false, false, true, true, true, true, true, true, true, false, true, true, true, false, false, true, false, true, false, true, true, true, true, false, false, false, false, true, true, true, false, false, false, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, true, false, true, true, true, false, false, true, false, false, false, true, false, false, false, false, true, false, false, false, true, false, false, false, false, true, false, false, true, true, false, true, false, true, false, false, true, true, false, true, false, false, true, true, false, false, true, false, true, true, false, false, true] 3749820124519564382436790915557860953 1 (by decide +kernel) (by decide +kernel)
  exact pocklington1 (u := 15350911982282289940700943323177528942) (w := 1397) (by decide) prime_3749820124519564382436790915557860953 (by decide +kernel) (pow_mul_mod_eq hk hq) hk (by decide) (by decide +kernel)

private lemma prime_162751072978203956526214336056099206378553569 : Nat.Prime 162751072978203956526214336056099206378553569 := by
  have hk : 2 ^ 3616864 % 162751072978203956526214336056099206378553569 = 7613841429935596059323979501748281750394005 :=
    modPow_bits 2 162751072978203956526214336056099206378553569 [true, true, false, true, true, true, false, false, true, true, false, false, false, false, false, true, true, false, false, false, false, false] 3616864 7613841429935596059323979501748281750394005 (by decide +kernel) (by decide +kernel)
  have hq : 7613841429935596059323979501748281750394005 ^ 44997841494234772589241490986694331437 % 162751072978203956526214336056099206378553569 = 1 :=
    modPow_bits 7613841429935596059323979501748281750394005 162751072978203956526214336056099206378553569 [true, false, false, false, false, true, true, true, false, true, true, false, true, false, false, true, false, false, false, true, false, false, true, true, false, true, true, true, true, true, true, false, false, true, false, true, true, false, false, false, false, false, true, true, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, false, true, false, false, true, false, false, false, true, false, true, false, false, false, true, false, true, false, true, true, false, false, true, true, false, false, false, true, true, false, false, true, true, false, false, false, true, true, true, false, false, true, true, true, true, true, true, false, false, true, true, true, true, false, false, true, true, false, false, false, false, true, false, true, true, false, true] 44997841494234772589241490986694331437 1 (by decide +kernel) (by decide +kernel)
  exact pocklington1 (u := 99819163379387259547450301108174114713031905) (w := 4669752817797219147725467786243929949102451) (by decide) prime_44997841494234772589241490986694331437 (by decide +kernel) (pow_mul_mod_eq hk hq) hk (by decide) (by decide +kernel)

private lemma prime_P51 : Nat.Prime 108374637487602189019153916665068012733827793168549 := by
  have hk : 2 ^ 665892 % 108374637487602189019153916665068012733827793168549 = 61659291230269574596866097799496892729189437031543 :=
    modPow_bits 2 108374637487602189019153916665068012733827793168549 [true, false, true, false, false, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false] 665892 61659291230269574596866097799496892729189437031543 (by decide +kernel) (by decide +kernel)
  have hq : 61659291230269574596866097799496892729189437031543 ^ 162751072978203956526214336056099206378553569 % 108374637487602189019153916665068012733827793168549 = 1 :=
    modPow_bits 61659291230269574596866097799496892729189437031543 108374637487602189019153916665068012733827793168549 [true, true, true, false, true, false, false, true, true, false, false, false, true, false, false, true, false, true, false, false, true, true, false, true, false, true, false, true, true, false, false, true, true, false, false, true, true, true, true, true, true, false, false, true, true, false, false, true, true, true, false, true, true, false, true, false, true, false, false, true, false, false, false, true, true, false, false, false, false, true, false, false, false, true, true, false, true, true, true, false, false, false, true, true, true, false, false, true, false, false, false, true, false, true, false, true, true, false, false, true, false, false, false, true, false, true, true, true, true, false, false, true, false, true, false, false, false, false, false, true, true, true, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, true] 162751072978203956526214336056099206378553569 1 (by decide +kernel) (by decide +kernel)
  exact pocklington1 (u := 16996807258065803370543493430595621992317535646722) (w := 9670261539096074196233593620518666248108282920527) (by decide) prime_162751072978203956526214336056099206378553569 (by decide +kernel) (pow_mul_mod_eq hk hq) hk (by decide) (by decide +kernel)

/-! ### Part 2: Fast binary Fibonacci computation (exact and modular) -/

private lemma fib_pair_bits_aux (bs : List Bool) :
    ∀ k0 u0 v0 : ℕ, Nat.fib k0 = u0 → Nat.fib (k0 + 1) = v0 →
      (Nat.fib (bs.foldl (fun n b => 2 * n + if b then 1 else 0) k0),
       Nat.fib (bs.foldl (fun n b => 2 * n + if b then 1 else 0) k0 + 1)) =
        bs.foldl (fun p b =>
          let u := p.1 * (2 * p.2 - p.1)
          let v := p.2 * p.2 + p.1 * p.1
          if b then (v, u + v) else (u, v)) (u0, v0) := by
  induction bs with
  | nil =>
    intro k0 u0 v0 hu hv
    simp [hu, hv]
  | cons b bs ih =>
    intro k0 u0 v0 hu hv
    have h2 : Nat.fib (2 * k0) = u0 * (2 * v0 - u0) := by
      rw [Nat.fib_two_mul, hu, hv]
    have h21 : Nat.fib (2 * k0 + 1) = v0 * v0 + u0 * u0 := by
      rw [Nat.fib_two_mul_add_one, hu, hv, sq, sq]
    cases b with
    | false =>
      simpa using ih (2 * k0) (u0 * (2 * v0 - u0)) (v0 * v0 + u0 * u0) h2 h21
    | true =>
      have h22 : Nat.fib (2 * k0 + 1 + 1) = u0 * (2 * v0 - u0) + (v0 * v0 + u0 * u0) := by
        rw [Nat.fib_add_two, h2, h21]
      simpa using ih (2 * k0 + 1) (v0 * v0 + u0 * u0)
        (u0 * (2 * v0 - u0) + (v0 * v0 + u0 * u0)) h21 h22

private lemma fib_bits (bs : List Bool) (n v : ℕ)
    (hn : bs.foldl (fun k b => 2 * k + if b then 1 else 0) 0 = n)
    (hv : (bs.foldl (fun p b =>
        let u := p.1 * (2 * p.2 - p.1)
        let v := p.2 * p.2 + p.1 * p.1
        if b then (v, u + v) else (u, v)) (0, 1)).1 = v) :
    Nat.fib n = v := by
  have h := fib_pair_bits_aux bs 0 0 1 rfl rfl
  rw [hn] at h
  have h1 := congrArg Prod.fst h
  simpa [hv] using h1

private lemma fib_mod_double (k m u v : ℕ) (hm : 0 < m)
    (hu : Nat.fib k % m = u) (hv : Nat.fib (k + 1) % m = v) :
    Nat.fib (2 * k) % m = (u * (2 * v + m - u)) % m ∧
      Nat.fib (2 * k + 1) % m = (v * v + u * u) % m := by
  constructor
  · have hle : Nat.fib k ≤ 2 * Nat.fib (k + 1) := by
      have := Nat.fib_mono (Nat.le_succ k)
      simp only [Nat.succ_eq_add_one] at this
      omega
    have hu_lt : u < m := by rw [← hu]; exact Nat.mod_lt _ hm
    have hsub : (2 * Nat.fib (k + 1) - Nat.fib k) % m = (2 * v + m - u) % m := by
      have h1 : 2 * Nat.fib (k + 1) - Nat.fib k + Nat.fib k = 2 * Nat.fib (k + 1) := Nat.sub_add_cancel hle
      have h2 : (2 * Nat.fib (k + 1) - Nat.fib k + Nat.fib k) % m = (2 * v) % m := by
        rw [h1, Nat.mul_mod, hv, Nat.mul_mod 2 v m]
        have hv_lt : v < m := by rw [← hv]; exact Nat.mod_lt _ hm
        rw [Nat.mod_eq_of_lt hv_lt]
      have h3 : ((2 * v + m - u) + u) % m = (2 * v) % m := by
        rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right]
      have hadd1 : ((2 * Nat.fib (k + 1) - Nat.fib k) % m + u) % m = (2 * v) % m := by
        calc ((2 * Nat.fib (k + 1) - Nat.fib k) % m + u) % m
            = ((2 * Nat.fib (k + 1) - Nat.fib k) % m + Nat.fib k % m) % m := by rw [hu]
          _ = (2 * Nat.fib (k + 1) - Nat.fib k + Nat.fib k) % m := (Nat.add_mod _ _ _).symm
          _ = (2 * v) % m := h2
      have hadd2 : ((2 * v + m - u) % m + u) % m = (2 * v) % m := by
        calc ((2 * v + m - u) % m + u) % m
            = ((2 * v + m - u) % m + u % m) % m := by rw [Nat.mod_eq_of_lt hu_lt]
          _ = (2 * v + m - u + u) % m := (Nat.add_mod _ _ _).symm
          _ = (2 * v) % m := h3
      have ha : (2 * Nat.fib (k + 1) - Nat.fib k) % m < m := Nat.mod_lt _ hm
      have hb : (2 * v + m - u) % m < m := Nat.mod_lt _ hm
      have hmod_eq : (2 * Nat.fib (k + 1) - Nat.fib k) % m + u ≡ (2 * v + m - u) % m + u [MOD m] :=
        hadd1.trans hadd2.symm
      have hcancel : (2 * Nat.fib (k + 1) - Nat.fib k) % m ≡ (2 * v + m - u) % m [MOD m] :=
        Nat.ModEq.add_right_cancel' u hmod_eq
      rw [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hcancel
      exact hcancel
    rw [Nat.fib_two_mul, Nat.mul_mod, hu, hsub, Nat.mul_mod_mod]
  · rw [Nat.fib_two_mul_add_one, sq, sq, Nat.add_mod, Nat.mul_mod (Nat.fib (k + 1)),
        Nat.mul_mod (Nat.fib k), hu, hv]
    simp [Nat.add_mod, Nat.mul_mod]

private lemma fib_mod_bits_aux (m : ℕ) (hm : 0 < m) (bs : List Bool) :
    ∀ k0 u0 v0 : ℕ, Nat.fib k0 % m = u0 → Nat.fib (k0 + 1) % m = v0 →
      (Nat.fib (bs.foldl (fun n b => 2 * n + if b then 1 else 0) k0) % m,
       Nat.fib (bs.foldl (fun n b => 2 * n + if b then 1 else 0) k0 + 1) % m) =
        bs.foldl (fun p b =>
          let u := (p.1 * (2 * p.2 + m - p.1)) % m
          let v := (p.2 * p.2 + p.1 * p.1) % m
          if b then (v, (u + v) % m) else (u, v)) (u0, v0) := by
  induction bs with
  | nil =>
    intro k0 u0 v0 hu hv
    simp [hu, hv]
  | cons b bs ih =>
    intro k0 u0 v0 hu hv
    obtain ⟨h2, h21⟩ := fib_mod_double k0 m u0 v0 hm hu hv
    cases b with
    | false =>
      simpa using ih (2 * k0) _ _ h2 h21
    | true =>
      have h22 : Nat.fib (2 * k0 + 1 + 1) % m =
          ((u0 * (2 * v0 + m - u0)) % m + (v0 * v0 + u0 * u0) % m) % m := by
        rw [Nat.fib_add_two, Nat.add_mod, h2, h21]
      simpa using ih (2 * k0 + 1) _ _ h21 h22

private lemma fib_mod_eq_zero (n m : ℕ) (hm : 0 < m) (bs : List Bool)
    (hn : bs.foldl (fun k b => 2 * k + if b then 1 else 0) 0 = n)
    (hv : (bs.foldl (fun p b =>
        let u := (p.1 * (2 * p.2 + m - p.1)) % m
        let v := (p.2 * p.2 + p.1 * p.1) % m
        if b then (v, (u + v) % m) else (u, v)) (0 % m, 1 % m)).1 = 0) :
    m ∣ Nat.fib n := by
  have h := fib_mod_bits_aux m hm bs 0 (0 % m) (1 % m) (by simp) (by simp)
  rw [hn] at h
  have h1 := congrArg Prod.fst h
  simp only [hv] at h1
  exact Nat.dvd_of_mod_eq_zero h1

private lemma not_squarefree_fib_of_sq_dvd (n p : ℕ) (hp : 1 < p) (hd : p * p ∣ Nat.fib n) :
    ¬ Squarefree (Nat.fib n) := by
  intro hsq
  have hu : IsUnit p := hsq p hd
  rw [Nat.isUnit_iff] at hu
  omega

/-! ### Part 3: Unconditional proof of `PrimitiveIndex 1431` -/

private lemma squarefree_mul_prime {p m : ℕ} (hp : p.Prime) (hm : Squarefree m) (hnd : m % p ≠ 0) :
    Squarefree (p * m) := by
  refine Nat.squarefree_mul_iff.mpr ⟨?_, hp.squarefree, hm⟩
  exact hp.coprime_iff_not_dvd.mpr (fun hd => hnd (Nat.mod_eq_zero_of_dvd hd))

private lemma squarefree_fib_27 : Squarefree (Nat.fib 27) := by
  have hf : Nat.fib 27 = 2 * (17 * (53 * (109 * 1))) :=
    fib_bits [true, true, false, true, true] 27 196418 (by decide) (by decide)
  rw [hf]
  exact squarefree_mul_prime (by norm_num)
    (squarefree_mul_prime (by norm_num)
      (squarefree_mul_prime (by norm_num)
        (squarefree_mul_prime (by norm_num) squarefree_one (by decide))
        (by decide))
      (by decide))
    (by decide)

private lemma squarefree_fib_477 : Squarefree (Nat.fib 477) := by
  have hf : Nat.fib 477 =
      2 * (17 * (317 * (953 * (55945741 * (97639037 * (229602768949 *
        (1558450527658669 * (108374637487602189019153916665068012733827793168549 * 1)))))))) :=
    fib_bits [true, true, true, false, true, true, true, false, true] 477 2175802127494856116713672426425688880595219724476419600966267302098624954951397614199316858899137282 (by decide) (by decide +kernel)
  rw [hf]
  exact squarefree_mul_prime (by norm_num)
    (squarefree_mul_prime (by norm_num)
      (squarefree_mul_prime (by norm_num)
        (squarefree_mul_prime (by norm_num)
          (squarefree_mul_prime prime_55945741
            (squarefree_mul_prime prime_97639037
              (squarefree_mul_prime prime_229602768949
                (squarefree_mul_prime prime_1558450527658669
                  (squarefree_mul_prime prime_P51 squarefree_one (by decide))
                  (by decide))
                (by decide))
              (by decide))
            (by decide))
          (by decide))
        (by decide))
      (by decide))
    (by decide)

private lemma primitive_1431 : PrimitiveIndex 1431 := by
  refine ⟨?_, ?_⟩
  · exact not_squarefree_fib_of_sq_dvd 1431 53 (by decide)
      (fib_mod_eq_zero 1431 (53 * 53) (by decide) [true, false, true, true, false, false, true, false, true, true, true] (by decide) (by decide))
  · intro k hk0 hklt hkdvd
    have hcases : k ∣ 27 ∨ k ∣ 477 := by
      obtain ⟨q, hq⟩ := hkdvd
      have hqgt : 1 < q := by nlinarith
      have h3or53 : 3 ∣ q ∨ 53 ∣ q := by
        have hqdiv : q ∣ 3 ^ 3 * 53 := ⟨k, by linarith⟩
        have hm : q.minFac.Prime := Nat.minFac_prime (by omega)
        have hmd : q.minFac ∣ 3 ^ 3 * 53 := dvd_trans (Nat.minFac_dvd q) hqdiv
        rcases hm.dvd_mul.mp hmd with h3 | h53
        · have h3' : q.minFac ∣ 3 := hm.dvd_of_dvd_pow h3
          have heq : q.minFac = 3 := ((Nat.prime_three.dvd_iff_eq hm.ne_one).mp h3').symm
          left; rw [← heq]; exact Nat.minFac_dvd q
        · have heq : q.minFac = 53 := (((by norm_num : Nat.Prime 53).dvd_iff_eq hm.ne_one).mp h53).symm
          right; rw [← heq]; exact Nat.minFac_dvd q
      rcases h3or53 with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · right; exact ⟨r, by linarith⟩
      · left; exact ⟨r, by linarith⟩
    rcases hcases with h27 | h477
    · exact squarefree_fib_27.squarefree_of_dvd (Nat.fib_dvd k 27 h27)
    · exact squarefree_fib_477.squarefree_of_dvd (Nat.fib_dvd k 477 h477)

/-! ### Part 4: Unconditional exclusion of all 103 branch-(a) seed multiples -/

private lemma seed_not_squarefree (s : ℕ)
    (hs : s ∈ ([6, 25, 56, 91, 110, 153, 406, 703, 752, 820, 915, 979] : List ℕ)) :
    ¬ Squarefree (Nat.fib s) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_squarefree_fib_of_sq_dvd 6 2 (by decide)
      (fib_mod_eq_zero 6 (2 * 2) (by decide) [true, true, false] (by decide) (by decide))
  · exact not_squarefree_fib_of_sq_dvd 25 5 (by decide)
      (fib_mod_eq_zero 25 (5 * 5) (by decide) [true, true, false, false, true] (by decide) (by decide))
  · exact not_squarefree_fib_of_sq_dvd 56 7 (by decide)
      (fib_mod_eq_zero 56 (7 * 7) (by decide) [true, true, true, false, false, false] (by decide) (by decide))
  · exact not_squarefree_fib_of_sq_dvd 91 13 (by decide)
      (fib_mod_eq_zero 91 (13 * 13) (by decide) [true, false, true, true, false, true, true] (by decide) (by decide))
  · exact not_squarefree_fib_of_sq_dvd 110 11 (by decide)
      (fib_mod_eq_zero 110 (11 * 11) (by decide) [true, true, false, true, true, true, false] (by decide) (by decide))
  · exact not_squarefree_fib_of_sq_dvd 153 17 (by decide)
      (fib_mod_eq_zero 153 (17 * 17) (by decide) [true, false, false, true, true, false, false, true] (by decide) (by decide))
  · exact not_squarefree_fib_of_sq_dvd 406 29 (by decide)
      (fib_mod_eq_zero 406 (29 * 29) (by decide) [true, true, false, false, true, false, true, true, false] (by decide) (by decide))
  · exact not_squarefree_fib_of_sq_dvd 703 37 (by decide)
      (fib_mod_eq_zero 703 (37 * 37) (by decide) [true, false, true, false, true, true, true, true, true, true] (by decide) (by decide))
  · exact not_squarefree_fib_of_sq_dvd 752 47 (by decide)
      (fib_mod_eq_zero 752 (47 * 47) (by decide) [true, false, true, true, true, true, false, false, false, false] (by decide) (by decide))
  · exact not_squarefree_fib_of_sq_dvd 820 41 (by decide)
      (fib_mod_eq_zero 820 (41 * 41) (by decide) [true, true, false, false, true, true, false, true, false, false] (by decide) (by decide))
  · exact not_squarefree_fib_of_sq_dvd 915 61 (by decide)
      (fib_mod_eq_zero 915 (61 * 61) (by decide) [true, true, true, false, false, true, false, false, true, true] (by decide) (by decide))
  · exact not_squarefree_fib_of_sq_dvd 979 89 (by decide)
      (fib_mod_eq_zero 979 (89 * 89) (by decide) [true, true, true, true, false, true, false, false, true, true] (by decide) (by decide))

/-! ### Part 5: Hypotheses and main reduction theorem -/

def H1 : Prop :=
  ∀ n : ℕ, 979 < n → n < 1431 → n ≠ 1427 → n ≠ 1429 →
    (∀ s ∈ ([6, 25, 56, 91, 110, 153, 406, 703, 752, 820, 915, 979] : List ℕ), ¬ s ∣ n) →
    Squarefree (Nat.fib n)

def H2 : Prop :=
  Squarefree (Nat.fib 1427) ∧ Squarefree (Nat.fib 1429)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a065069_c2.main := by
  intro h1 h2
  refine ⟨primitive_1431, ?_⟩
  intro n hnlo hnhi hprim
  by_cases hseed : ∃ s ∈ ([6, 25, 56, 91, 110, 153, 406, 703, 752, 820, 915, 979] : List ℕ), s ∣ n
  · obtain ⟨s, hs, hsdvd⟩ := hseed
    have hspos : 0 < s := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      omega
    have hslt : s < n := by
      have hsle : s ≤ 979 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        omega
      omega
    exact seed_not_squarefree s hs (hprim.2 s hspos hslt hsdvd)
  · push Not at hseed
    by_cases h1427 : n = 1427
    · rw [h1427] at hprim
      exact hprim.1 h2.1
    · by_cases h1429 : n = 1429
      · rw [h1429] at hprim
        exact hprim.1 h2.2
      · exact hprim.1 (h1 n hnlo hnhi h1427 h1429 hseed)

end OMA.R_oeis_a065069_c2_R1
