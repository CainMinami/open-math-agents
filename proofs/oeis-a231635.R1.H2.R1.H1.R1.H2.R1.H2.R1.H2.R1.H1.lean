import OMAReductions.R_oeis_a231635_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @parton69
-- Source: https://oeis.org/A231635 (Zhi-Wei Sun, part (i), minus sign).
-- Credit: @yuka30240 (gcd reduction, note #136465), @pRizz (even inputs),
-- @walterreade (interval, https://lefttosolve.com/r/191815).
-- Earlier numerical root checks by Mauro Fiorentini and @bepolabs (#444809).
-- Credit: @mikkolaaks0 for the mod 3 obstruction in the adjacent interval (#416065).
-- Our sibling proof #407944 also used the gcd with a factorial to certify primality.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/407944

namespace OMA.P_oeis_a231635_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

-- When 3 divides n, trying m = n with a coprime k forces 2k(n-k)-1
-- to vanish modulo 3. Remove precisely one factor of 3 in that case.
-- The resulting fixed modulus works even without the divisor exclusion.
private def modulus (n : ℕ) := n / n.gcd 3

private theorem certificate {p : ℕ} (h : 2 ≤ p ∧ p < 556 * 556 ∧ p.Coprime (Nat.factorial 555)) :
    p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hs hdp
  have bound : Nat.sqrt p < 556 := Nat.sqrt_lt.mpr h.2.1
  have hdF : d ∣ Nat.factorial 555 := Nat.dvd_factorial (by omega) (by omega)
  have := Nat.eq_one_of_dvd_coprimes h.2.2 hdp hdF
  omega

private def good (n k : ℕ) : Bool :=
  let m := modulus n
  let p := 2 * (n / m * k * (m - k)) - 1
  decide (m ∣ n ∧ 2 ≤ k ∧ k ≤ 71 ∧ 2*k ≤ m ∧ k.Coprime m ∧
          2 ≤ p ∧ p < 556 * 556 ∧ p.Coprime (Nat.factorial 555))

private def audit (stop : ℕ) : ℕ → List ℕ → Bool
  | n, [] => decide (n = stop)
  | n, k :: ks => good n k && audit stop (n+1) ks

private def Part (n : ℕ) : Prop :=
  let m := modulus n
  m ∣ n ∧ ∃ k : ℕ, 2 ≤ k ∧ k ≤ 71 ∧ 2 * k ≤ m ∧ k.Coprime m ∧
    Nat.Prime (2 * (n / m * k * (m - k)) - 1)

private lemma sound (stop : ℕ) (ks : List ℕ) (start : ℕ)
    (h : audit stop start ks = true) (n : ℕ) (lo : start ≤ n) (hi : n < stop) :
    Part n := by
  induction ks generalizing start with
  | nil =>
    simp only [audit, decide_eq_true_eq] at h
    omega
  | cons k ks ih =>
    simp only [audit, Bool.and_eq_true] at h
    by_cases eq : start = n
    · subst start
      have hh := h.1
      simp only [good, decide_eq_true_eq] at hh
      obtain ⟨hm, hk, upper, hkm, hc, test⟩ := hh
      exact ⟨hm, k, hk, upper, hkm, hc, certificate test⟩
    · exact ih (start+1) h.2 (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private lemma block1401 (n : ℕ) (lo : 1401 ≤ n) (hi : n < 1501) : Part n := by
  refine sound 1501 [
    5, 9, 6, 11, 6, 5, 3, 3, 4, 11, 3, 9, 17, 15, 2, 5, 2, 7, 2, 3,
    5, 11, 2, 9, 6, 3, 3, 3, 4, 9, 4, 3, 6, 13, 4, 3, 4, 3, 7, 19,
    3, 5, 4, 5, 4, 7, 2, 3, 11, 3, 8, 5, 3, 5, 9, 25, 5, 7, 2, 3,
    10, 3, 2, 5, 2, 11, 2, 5, 2, 19, 3, 5, 2, 17, 3, 7, 4, 3, 3, 3,
    3, 3, 2, 17, 4, 15, 2, 9, 7, 11, 2, 3, 5, 11, 3, 13, 6, 3, 2, 9] 1401 ?_ n lo hi
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private lemma block1501 (n : ℕ) (lo : 1501 ≤ n) (hi : n < 1601) : Part n := by
  refine sound 1601 [
    6, 5, 2, 27, 2, 7, 12, 3, 2, 3, 6, 5, 2, 19, 9, 35, 6, 13, 2, 9,
    4, 13, 8, 11, 2, 3, 4, 15, 17, 11, 5, 3, 9, 5, 2, 3, 3, 3, 2, 3,
    3, 5, 2, 7, 4, 3, 4, 5, 5, 3, 5, 3, 2, 11, 2, 15, 2, 7, 7, 21,
    5, 5, 3, 25, 3, 43, 4, 5, 11, 7, 10, 3, 3, 7, 4, 3, 2, 3, 5, 3,
    2, 3, 2, 7, 3, 3, 2, 7, 9, 11, 5, 3, 4, 5, 3, 3, 2, 7, 3, 19] 1501 ?_ n lo hi
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private lemma block1601 (n : ℕ) (lo : 1601 ≤ n) (hi : n < 1701) : Part n := by
  refine sound 1701 [
    3, 7, 4, 35, 4, 21, 3, 11, 2, 9, 4, 5, 7, 3, 2, 3, 9, 3, 4, 11,
    6, 9, 6, 5, 2, 7, 3, 3, 2, 7, 3, 15, 8, 7, 4, 13, 3, 5, 2, 7,
    3, 3, 2, 7, 2, 3, 2, 7, 4, 21, 3, 9, 4, 7, 7, 19, 2, 3, 10, 3,
    16, 7, 8, 7, 31, 15, 2, 5, 9, 11, 2, 13, 11, 13, 2, 3, 3, 5, 4, 9,
    3, 9, 4, 15, 3, 3, 3, 5, 3, 7, 6, 11, 2, 5, 4, 35, 2, 3, 7, 3] 1601 ?_ n lo hi
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private lemma block1701 (n : ℕ) (lo : 1701 ≤ n) (hi : n < 1801) : Part n := by
  refine sound 1801 [
    2, 3, 2, 3, 3, 13, 2, 5, 2, 71, 3, 3, 2, 9, 3, 15, 15, 3, 17, 3,
    5, 9, 2, 5, 6, 3, 2, 13, 2, 7, 2, 9, 4, 5, 3, 13, 4, 9, 2, 51,
    3, 3, 2, 5, 2, 13, 3, 7, 2, 9, 3, 3, 3, 5, 14, 5, 2, 7, 2, 9,
    2, 5, 2, 5, 4, 5, 2, 3, 14, 21, 3, 3, 4, 9, 3, 3, 10, 5, 7, 7,
    3, 5, 6, 5, 9, 15, 7, 5, 5, 9, 17, 3, 3, 3, 4, 5, 6, 5, 2, 11] 1701 ?_ n lo hi
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private lemma block1801 (n : ℕ) (lo : 1801 ≤ n) (hi : n < 1901) : Part n := by
  refine sound 1901 [
    5, 15, 2, 5, 2, 3, 2, 9, 2, 17, 3, 7, 2, 5, 4, 11, 3, 17, 4, 19,
    5, 5, 2, 3, 9, 3, 2, 3, 2, 31, 8, 3, 2, 5, 2, 7, 3, 5, 2, 9,
    3, 5, 5, 7, 11, 3, 6, 5, 4, 7, 8, 3, 9, 13, 2, 3, 3, 7, 5, 9,
    6, 9, 8, 7, 2, 13, 2, 7, 2, 13, 16, 7, 4, 9, 6, 13, 2, 3, 2, 3,
    2, 3, 2, 13, 9, 65, 2, 27, 2, 11, 5, 5, 2, 7, 3, 3, 5, 3, 5, 7] 1801 ?_ n lo hi
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private lemma block1901 (n : ℕ) (lo : 1901 ≤ n) (hi : n < 2001) : Part n := by
  refine sound 2001 [
    5, 5, 2, 25, 6, 5, 3, 7, 7, 7, 3, 5, 2, 7, 3, 13, 2, 3, 4, 11,
    10, 13, 3, 9, 2, 7, 2, 3, 2, 7, 5, 11, 2, 5, 4, 3, 5, 29, 9, 3,
    5, 3, 4, 5, 4, 3, 5, 5, 4, 9, 6, 5, 4, 5, 4, 3, 7, 9, 3, 9,
    5, 5, 4, 7, 9, 3, 3, 11, 2, 3, 4, 3, 2, 3, 3, 5, 2, 15, 2, 29,
    3, 13, 2, 15, 6, 5, 3, 3, 5, 19, 3, 3, 2, 5, 9, 11, 5, 19, 4, 3] 1901 ?_ n lo hi
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private lemma block2001 (n : ℕ) (lo : 2001 ≤ n) (hi : n < 2101) : Part n := by
  refine sound 2101 [
    9, 17, 4, 3, 2, 11, 4, 5, 9, 21, 15, 7, 4, 5, 3, 17, 2, 5, 10, 3,
    3, 37, 3, 9, 4, 25, 3, 3, 7, 3, 14, 5, 2, 7, 9, 3, 2, 7, 2, 19,
    3, 5, 2, 5, 2, 7, 2, 3, 2, 3, 8, 5, 5, 7, 6, 5, 2, 11, 9, 11,
    2, 11, 2, 3, 4, 3, 2, 9, 4, 19, 11, 3, 4, 47, 2, 3, 5, 19, 2, 7,
    5, 3, 3, 5, 14, 3, 3, 17, 7, 13, 3, 9, 2, 5, 7, 11, 2, 3, 2, 9] 2001 ?_ n lo hi
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private lemma block2101 (n : ℕ) (lo : 2101 ≤ n) (hi : n < 2201) : Part n := by
  refine sound 2201 [
    5, 19, 2, 17, 3, 23, 2, 9, 5, 3, 3, 9, 2, 5, 4, 11, 4, 3, 2, 7,
    3, 3, 5, 5, 8, 23, 6, 11, 10, 9, 8, 5, 5, 19, 3, 13, 2, 3, 10, 3,
    8, 5, 2, 7, 6, 13, 5, 9, 4, 11, 7, 3, 3, 31, 3, 3, 4, 5, 2, 29,
    5, 3, 2, 5, 7, 3, 3, 7, 7, 3, 3, 5, 4, 25, 11, 3, 2, 7, 2, 11,
    2, 7, 4, 3, 2, 15, 7, 3, 2, 9, 3, 9, 2, 17, 3, 7, 2, 5, 5, 47] 2101 ?_ n lo hi
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private lemma block2201 (n : ℕ) (lo : 2201 ≤ n) (hi : n < 2301) : Part n := by
  refine sound 2301 [
    3, 11, 2, 7, 26, 3, 2, 5, 5, 3, 2, 13, 3, 11, 7, 5, 6, 5, 2, 19,
    5, 3, 2, 5, 3, 5, 4, 5, 7, 7, 3, 23, 2, 7, 4, 3, 4, 5, 7, 3,
    5, 5, 2, 7, 2, 3, 2, 3, 4, 29, 3, 5, 3, 15, 2, 5, 3, 7, 2, 7,
    6, 5, 2, 25, 9, 3, 2, 11, 2, 9, 2, 3, 3, 7, 2, 5, 4, 3, 4, 11,
    6, 5, 5, 9, 3, 5, 13, 3, 3, 3, 5, 3, 4, 17, 31, 3, 3, 13, 2, 3] 2201 ?_ n lo hi
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private lemma block2301 (n : ℕ) (lo : 2301 ≤ n) (hi : n < 2401) : Part n := by
  refine sound 2401 [
    3, 13, 2, 13, 23, 13, 2, 3, 2, 31, 5, 9, 2, 7, 9, 3, 3, 7, 3, 3,
    3, 7, 2, 5, 4, 5, 4, 3, 7, 9, 5, 5, 2, 5, 6, 3, 2, 3, 4, 11,
    6, 3, 5, 7, 2, 13, 4, 9, 2, 3, 3, 3, 2, 9, 4, 5, 2, 7, 4, 7,
    2, 3, 3, 7, 6, 3, 4, 5, 2, 11, 3, 5, 2, 5, 2, 5, 3, 3, 2, 9,
    6, 5, 4, 5, 19, 11, 2, 15, 2, 3, 2, 5, 5, 5, 12, 5, 3, 3, 2, 29] 2301 ?_ n lo hi
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private lemma block2401 (n : ℕ) (lo : 2401 ≤ n) (hi : n < 2501) : Part n := by
  refine sound 2501 [
    3, 7, 2, 17, 3, 5, 2, 5, 12, 7, 3, 17, 2, 19, 16, 5, 7, 5, 4, 9,
    7, 5, 3, 3, 6, 3, 4, 3, 5, 11, 8, 9, 3, 9, 3, 3, 2, 5, 5, 3,
    3, 7, 3, 15, 4, 3, 4, 5, 2, 11, 5, 5, 2, 3, 2, 3, 2, 7, 7, 9,
    3, 3, 3, 9, 2, 5, 2, 15, 2, 17, 5, 7, 2, 7, 26, 5, 3, 3, 2, 23,
    3, 7, 2, 17, 2, 3, 2, 9, 7, 41, 5, 11, 7, 5, 3, 5, 5, 3, 3, 13] 2401 ?_ n lo hi
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private lemma block2501 (n : ℕ) (lo : 2501 ≤ n) (hi : n < 2601) : Part n := by
  refine sound 2601 [
    8, 13, 4, 5, 14, 3, 4, 9, 7, 13, 4, 3, 4, 5, 7, 3, 8, 7, 2, 11,
    3, 5, 2, 5, 2, 3, 2, 3, 2, 3, 11, 3, 4, 17, 4, 5, 2, 5, 5, 7,
    2, 3, 2, 13, 4, 5, 2, 3, 4, 9, 3, 5, 3, 17, 2, 5, 9, 3, 2, 13,
    8, 5, 2, 5, 34, 3, 2, 9, 2, 3, 2, 3, 4, 5, 7, 15, 6, 7, 4, 9,
    3, 3, 5, 9, 2, 3, 4, 13, 2, 9, 3, 7, 9, 5, 4, 13, 4, 13, 4, 3] 2501 ?_ n lo hi
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private lemma block2601 (n : ℕ) (lo : 2601 ≤ n) (hi : n < 2701) : Part n := by
  refine sound 2701 [
    8, 5, 7, 3, 4, 11, 4, 3, 2, 59, 3, 7, 2, 7, 3, 3, 2, 41, 8, 9,
    6, 11, 9, 5, 4, 3, 2, 7, 10, 3, 2, 3, 4, 3, 2, 3, 11, 3, 5, 21,
    11, 11, 3, 17, 6, 5, 4, 7, 5, 3, 3, 7, 4, 5, 4, 11, 3, 19, 2, 9,
    4, 21, 3, 5, 2, 23, 11, 7, 2, 11, 3, 5, 2, 9, 2, 3, 4, 5, 2, 3,
    3, 5, 2, 17, 4, 3, 2, 3, 5, 7, 2, 7, 3, 13, 2, 11, 3, 11, 4, 29] 2601 ?_ n lo hi
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private lemma block2701 (n : ℕ) (lo : 2701 ≤ n) (hi : n < 2801) : Part n := by
  refine sound 2801 [
    3, 3, 5, 15, 8, 7, 3, 3, 17, 11, 5, 3, 10, 7, 6, 5, 2, 11, 2, 3,
    2, 17, 2, 13, 2, 11, 2, 3, 4, 11, 5, 7, 4, 7, 24, 13, 2, 5, 5, 3,
    3, 9, 4, 15, 4, 5, 2, 3, 2, 3, 2, 3, 2, 7, 6, 5, 2, 3, 2, 9,
    3, 3, 2, 15, 6, 5, 2, 7, 5, 9, 3, 23, 2, 5, 6, 13, 9, 17, 5, 3,
    7, 3, 5, 3, 2, 5, 7, 7, 4, 59, 10, 9, 3, 9, 2, 5, 3, 19, 2, 11] 2701 ?_ n lo hi
  decide +kernel

private lemma interval (n : ℕ) (lo : 1400 < n) (hi : n ≤ 2800) : Part n := by
  by_cases h1401 : n < 1501
  · exact block1401 n (by omega) h1401
  by_cases h1501 : n < 1601
  · exact block1501 n (by omega) h1501
  by_cases h1601 : n < 1701
  · exact block1601 n (by omega) h1601
  by_cases h1701 : n < 1801
  · exact block1701 n (by omega) h1701
  by_cases h1801 : n < 1901
  · exact block1801 n (by omega) h1801
  by_cases h1901 : n < 2001
  · exact block1901 n (by omega) h1901
  by_cases h2001 : n < 2101
  · exact block2001 n (by omega) h2001
  by_cases h2101 : n < 2201
  · exact block2101 n (by omega) h2101
  by_cases h2201 : n < 2301
  · exact block2201 n (by omega) h2201
  by_cases h2301 : n < 2401
  · exact block2301 n (by omega) h2301
  by_cases h2401 : n < 2501
  · exact block2401 n (by omega) h2401
  by_cases h2501 : n < 2601
  · exact block2501 n (by omega) h2501
  by_cases h2601 : n < 2701
  · exact block2601 n (by omega) h2601
  exact block2701 n (by omega) (by omega)

end OMA.P_oeis_a231635_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_oeis_a231635_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a231635_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  obtain ⟨hm, k, hk, _, hkm, hc, hp⟩ := interval n lo hi
  exact ⟨modulus n, hm, k, hk, hkm, hc, hp⟩
