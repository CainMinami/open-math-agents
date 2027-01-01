import OMAReductions.R_oeis_a078611_R3_H2_R2_H1_R1_H2_R1
import Mathlib

/-!
# Computational split of oeis-a078611.R3.H2.R2.H1.R1.H2.R1.H2 at n = 2450

Discharges all 1,000 even integers 450 < n <= 2450 using explicit prime witnesses q <= 200
and a verified odd-trial-division prime checker, leaving H2 (n > 2450) as the open tail.
-/

namespace OMA.R_oeis_a078611_R3_H2_R2_H1_R1_H2_R1_H2_R1

private def noOddDivUp (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
      if n < d * d then true
      else (n % d != 0) && noOddDivUp n (d + 2) fuel

private def isPrimeFast (n : ℕ) : Bool :=
  (n == 2) || (decide (3 ≤ n) && (n % 2 != 0) && noOddDivUp n 3 25)

private lemma noOddDivUp_sound (n : ℕ) :
    ∀ (fuel d : ℕ), Odd d → Nat.sqrt n + 1 ≤ d + 2 * fuel →
      noOddDivUp n d fuel = true →
      ∀ m : ℕ, Odd m → d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hcov _ m _ hm hmsq _
    have h1 : Nat.sqrt n + 1 ≤ m := by omega
    have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have h3 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ m * m := Nat.mul_le_mul h1 h1
    omega
  | succ k ih =>
    intro d hd hcov hres m hm hdm hmsq hdvd
    dsimp only [noOddDivUp] at hres
    split_ifs at hres with hlt
    · have h3 : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hres
      rcases eq_or_lt_of_le hdm with rfl | hlt_m
      · exact hres.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · have hd2 : Odd (d + 2) := by
          obtain ⟨j, rfl⟩ := hd
          exact ⟨j + 1, by ring⟩
        have hdm2 : d + 2 ≤ m := by
          obtain ⟨j, rfl⟩ := hd
          obtain ⟨l, rfl⟩ := hm
          omega
        exact ih (d + 2) hd2 (by omega) hres.2 m hm hdm2 hmsq hdvd

private lemma isPrimeFast_sound {n : ℕ} (hbound : n ≤ 2450) (h : isPrimeFast n = true) : n.Prime := by
  unfold isPrimeFast at h
  rw [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact Nat.prime_two
  · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    rcases h with ⟨⟨hn3, hn2⟩, hno⟩
    by_contra hnp
    have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_sq : n.minFac * n.minFac ≤ n := by
      simpa [Nat.pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hm_ne2 : n.minFac ≠ 2 := by
      rintro heq
      rw [heq] at hm_dvd
      exact hn2 (Nat.mod_eq_zero_of_dvd hm_dvd)
    have hm_odd : Odd n.minFac := Nat.odd_iff.mpr (hm_prime.eq_two_or_odd.resolve_left hm_ne2)
    have hm3 : 3 ≤ n.minFac := by
      have := hm_prime.two_le
      omega
    have hsqrt : Nat.sqrt n ≤ 52 := by have := Nat.sqrt_le n; nlinarith
    exact noOddDivUp_sound n 25 3 ⟨1, by ring⟩ (by omega) hno n.minFac hm_odd hm3 hm_sq hm_dvd

private def checkBlockN (start : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | m + 1, q :: qs => decide (q ≤ 200) && isPrimeFast q && isPrimeFast (start - q) && checkBlockN (start + 2) m qs

private lemma checkBlockN_sound :
    ∀ (m : ℕ) (qs : List ℕ) (start j : ℕ), start + 2 * j ≤ 2450 → checkBlockN start m qs = true → j < m →
      ∃ q : ℕ, q.Prime ∧ q ≤ 9781 ∧ (start + 2 * j - q).Prime
  | 0, _, _, _, _, _, hj => by omega
  | _ + 1, [], _, _, _, h, _ => by simp [checkBlockN] at h
  | m + 1, q :: qs, start, 0, hbd, h, _ => by
      simp only [checkBlockN, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨q, isPrimeFast_sound (by omega) h.1.1.2, by omega, by simpa using isPrimeFast_sound (by omega) h.1.2⟩
  | m + 1, q :: qs, start, j + 1, hbd, h, hj => by
      simp only [checkBlockN, Bool.and_eq_true] at h
      have ih := checkBlockN_sound m qs (start + 2) j (by omega) h.2 (by omega)
      have heq : start + 2 + 2 * j = start + 2 * (j + 1) := by omega
      rw [heq] at ih; exact ih

private def ws0 : List ℕ := [3,5,7,19,3,5,3,3,5,3,5,7,13,11,13,3,5,7,31,3,5,3,5,7,13,3,5,3,5,7,3,5,7,19,11,13,3,3,5,7,11,11,13,17,17,19,3,5,7,3,5,7,47,11,3,5,7,3,5,7,3,3,5,7,3,5,7,17,11,3,5,7,3,5,7,3,3,5,7,3,5,7,3,5,3,3,5,7,11,11,13,3,5,7,23,11,3,3,5,3]
private lemma ok0 : checkBlockN 452 100 ws0 = true := by decide +kernel
private def ws1 : List ℕ := [5,7,3,5,7,3,3,5,7,11,11,13,3,5,3,5,7,3,5,7,19,3,5,7,17,11,3,5,7,19,3,5,7,17,11,3,5,7,19,3,5,7,3,5,7,3,5,3,5,7,13,3,5,7,3,5,3,5,7,13,3,5,3,5,7,13,11,13,19,3,5,7,23,11,3,5,7,19,11,13,3,3,5,7,11,11,3,3,5,3,3,5,7,11,11,3,5,7,19,11]
private lemma ok1 : checkBlockN 652 100 ws1 = true := by decide +kernel
private def ws2 : List ℕ := [13,31,3,5,3,3,5,3,5,7,13,11,13,19,3,5,3,3,5,3,5,7,13,11,13,19,17,19,31,3,5,3,5,7,13,3,5,7,17,11,3,5,7,19,3,5,3,5,7,3,5,7,3,5,7,43,11,13,31,3,5,3,5,7,3,5,7,3,5,7,73,3,5,7,3,5,7,23,11,13,3,5,3,5,7,3,3,5,7,11,11,3,3,5,7,3,5,7,17,11]
private lemma ok2 : checkBlockN 852 100 ws2 = true := by decide +kernel
private def ws3 : List ℕ := [3,3,5,7,11,11,3,3,5,7,3,5,7,17,11,13,23,17,19,3,5,3,3,5,3,5,7,3,5,7,3,5,7,31,3,5,7,3,5,7,3,5,7,29,11,13,41,17,19,41,23,3,3,5,7,11,11,3,5,7,19,3,5,7,17,11,3,5,7,3,5,7,3,5,7,31,3,5,7,17,11,13,3,5,3,5,7,3,5,7,3,3,5,7,3,5,7,17,11,13]
private lemma ok3 : checkBlockN 1052 100 ws3 = true := by decide +kernel
private def ws4 : List ℕ := [3,5,7,29,11,3,5,7,19,11,13,37,17,19,3,3,5,3,5,7,3,3,5,7,3,5,3,3,5,3,5,7,13,11,13,3,3,5,7,3,5,7,17,11,13,23,17,19,29,23,31,47,29,31,41,41,3,5,7,3,5,7,3,5,7,61,3,5,7,17,11,13,23,17,19,3,5,7,41,11,3,5,7,19,11,13,43,3,5,3,3,5,3,5,7,3,5,7,19,3]
private lemma ok4 : checkBlockN 1252 100 ws4 = true := by decide +kernel
private def ws5 : List ℕ := [5,3,3,5,7,3,5,7,17,11,13,3,5,7,29,11,3,3,5,3,3,5,3,5,7,3,5,7,19,11,13,3,5,7,31,11,13,3,5,7,43,3,5,7,17,11,13,3,5,7,3,5,3,5,7,3,5,7,19,3,5,3,5,7,13,3,5,3,5,7,13,11,13,19,3,5,3,5,7,3,3,5,3,5,7,3,3,5,7,3,5,7,17,11,3,5,7,19,11,13]
private lemma ok5 : checkBlockN 1452 100 ws5 = true := by decide +kernel
private def ws6 : List ℕ := [31,17,19,31,3,5,7,3,5,3,3,5,7,11,11,13,17,17,19,23,23,31,3,5,3,3,5,7,11,11,3,5,7,19,11,13,3,3,5,7,11,11,3,5,7,19,3,5,7,3,5,7,3,5,7,3,5,7,47,11,13,41,17,19,3,5,7,3,5,3,3,5,7,11,11,13,3,5,7,23,11,3,5,7,19,11,13,3,5,7,31,3,5,7,17,11,13,23,17,3]
private lemma ok6 : checkBlockN 1652 100 ws6 = true := by decide +kernel
private def ws7 : List ℕ := [5,7,67,11,13,31,3,5,7,3,5,3,3,5,3,3,5,7,11,11,3,5,7,19,11,13,3,5,7,3,5,7,3,5,7,43,11,13,61,17,19,3,3,5,7,11,11,13,17,17,3,3,5,7,11,11,13,17,17,19,23,23,3,5,7,3,5,7,37,3,5,7,3,5,3,3,5,3,5,7,13,3,5,7,3,5,7,23,11,3,3,5,7,11,11,3,5,7,19,11]
private lemma ok7 : checkBlockN 1852 100 ws7 = true := by decide +kernel
private def ws8 : List ℕ := [13,37,3,5,7,23,11,3,5,7,3,5,7,61,11,13,3,3,5,3,3,5,7,11,11,3,5,7,19,11,13,3,3,5,7,11,11,13,17,17,3,3,5,7,3,5,3,3,5,7,11,11,3,5,7,19,3,5,7,17,11,13,23,17,19,3,5,7,47,11,13,41,17,19,47,23,43,3,5,3,5,7,3,5,7,19,3,5,7,17,11,13,23,17,3,3,5,3,5,7]
private lemma ok8 : checkBlockN 2052 100 ws8 = true := by decide +kernel
private def ws9 : List ℕ := [13,3,5,7,17,11,13,23,17,3,3,5,3,5,7,13,3,5,7,3,5,7,3,5,3,5,7,13,11,13,3,3,5,7,11,11,13,17,17,19,23,23,3,5,7,3,3,5,7,3,5,3,5,7,3,5,7,19,11,13,31,3,5,7,3,5,3,3,5,7,3,5,3,5,7,3,5,7,19,11,13,3,5,7,3,5,7,3,5,7,43,11,13,61,3,5,3,5,7,3]
private lemma ok9 : checkBlockN 2252 100 ws9 = true := by decide +kernel

def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 2450 → Even n → 6 ≤ n → n ≤ 4 * 10^18 →
    ∃ q : ℕ, q.Prime ∧ q ≤ 9781 ∧ (n - q).Prime

def H2 : Prop :=
  ∀ n : ℕ, 2450 < n → Even n → 6 ≤ n → n ≤ 4 * 10^18 →
    ∃ q : ℕ, q.Prime ∧ q ≤ 9781 ∧ (n - q).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi he _ _
  obtain ⟨t, ht⟩ := he
  let j := t - 226
  have hj : 452 + 2 * j = n := by omega
  by_cases h_0_5 : j < 500
  ·
    by_cases h_0_2 : j < 200
    ·
      by_cases h_0_1 : j < 100
      ·
        have h := checkBlockN_sound 100 ws0 452 (j - 0) (by omega) ok0 (by omega)
        have heq : 452 + 2 * (j - 0) = n := by omega
        rw [heq] at h; exact h
      ·
        have h := checkBlockN_sound 100 ws1 652 (j - 100) (by omega) ok1 (by omega)
        have heq : 652 + 2 * (j - 100) = n := by omega
        rw [heq] at h; exact h
    ·
      by_cases h_2_3 : j < 300
      ·
        have h := checkBlockN_sound 100 ws2 852 (j - 200) (by omega) ok2 (by omega)
        have heq : 852 + 2 * (j - 200) = n := by omega
        rw [heq] at h; exact h
      ·
        by_cases h_3_4 : j < 400
        ·
          have h := checkBlockN_sound 100 ws3 1052 (j - 300) (by omega) ok3 (by omega)
          have heq : 1052 + 2 * (j - 300) = n := by omega
          rw [heq] at h; exact h
        ·
          have h := checkBlockN_sound 100 ws4 1252 (j - 400) (by omega) ok4 (by omega)
          have heq : 1252 + 2 * (j - 400) = n := by omega
          rw [heq] at h; exact h
  ·
    by_cases h_5_7 : j < 700
    ·
      by_cases h_5_6 : j < 600
      ·
        have h := checkBlockN_sound 100 ws5 1452 (j - 500) (by omega) ok5 (by omega)
        have heq : 1452 + 2 * (j - 500) = n := by omega
        rw [heq] at h; exact h
      ·
        have h := checkBlockN_sound 100 ws6 1652 (j - 600) (by omega) ok6 (by omega)
        have heq : 1652 + 2 * (j - 600) = n := by omega
        rw [heq] at h; exact h
    ·
      by_cases h_7_8 : j < 800
      ·
        have h := checkBlockN_sound 100 ws7 1852 (j - 700) (by omega) ok7 (by omega)
        have heq : 1852 + 2 * (j - 700) = n := by omega
        rw [heq] at h; exact h
      ·
        by_cases h_8_9 : j < 900
        ·
          have h := checkBlockN_sound 100 ws8 2052 (j - 800) (by omega) ok8 (by omega)
          have heq : 2052 + 2 * (j - 800) = n := by omega
          rw [heq] at h; exact h
        ·
          have h := checkBlockN_sound 100 ws9 2252 (j - 900) (by omega) ok9 (by omega)
          have heq : 2252 + 2 * (j - 900) = n := by omega
          rw [heq] at h; exact h

theorem main : H1 → H2 → OMA.R_oeis_a078611_R3_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo he h6 hbig
  by_cases hle : n ≤ 2450
  · exact h1 n hlo hle he h6 hbig
  · exact h2 n (by omega) he h6 hbig

end OMA.R_oeis_a078611_R3_H2_R2_H1_R1_H2_R1_H2_R1
