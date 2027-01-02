import OMAReductions.R_oeis_a100570_R1_H2_R1
import Mathlib

/-!
# Computational split of oeis-a100570.R1.H2.R1.H1 at m = 2031

Discharges all 1,000 odd integers 32 <= m <= 2031 (even targets 2*m <= 4062) via explicit
Goldbach witnesses and a verified odd-trial-division prime checker, leaving H2 (m > 2031).
-/

namespace OMA.R_oeis_a100570_R1_H2_R1_H1_R1

private def noOddDivUp (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
      if n < d * d then true
      else (n % d != 0) && noOddDivUp n (d + 2) fuel

private def isPrimeFast (n : ℕ) : Bool :=
  (n == 2) || (decide (3 ≤ n) && (n % 2 != 0) && noOddDivUp n 3 33)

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

private lemma isPrimeFast_sound {n : ℕ} (hbound : n ≤ 4062) (h : isPrimeFast n = true) : n.Prime := by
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
    have hsqrt : Nat.sqrt n ≤ 68 := by have := Nat.sqrt_le n; nlinarith
    exact noOddDivUp_sound n 33 3 ⟨1, by ring⟩ (by omega) hno n.minFac hm_odd hm3 hm_sq hm_dvd

private def checkBlockN (start : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | k + 1, p :: ps => decide (p < 2 * start) && isPrimeFast p && isPrimeFast (2 * start - p) && checkBlockN (start + 2) k ps

private lemma checkBlockN_sound :
    ∀ (k : ℕ) (ps : List ℕ) (start j : ℕ), 2 * (start + 2 * j) ≤ 4062 → checkBlockN start k ps = true → j < k →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * (start + 2 * j) = p + q
  | 0, _, _, _, _, _, hj => by omega
  | _ + 1, [], _, _, _, h, _ => by simp [checkBlockN] at h
  | k + 1, p :: ps, start, 0, hbd, h, _ => by
      simp only [checkBlockN, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨p, 2 * start - p, isPrimeFast_sound (by omega) h.1.1.2, isPrimeFast_sound (by omega) h.1.2, by omega⟩
  | k + 1, p :: ps, start, j + 1, hbd, h, hj => by
      simp only [checkBlockN, Bool.and_eq_true] at h
      have ih := checkBlockN_sound k ps (start + 2) j (by omega) h.2 (by omega)
      have heq : start + 2 + 2 * j = start + 2 * (j + 1) := by omega
      rw [heq] at ih; exact ih

private def ws0 : List ℕ := [5,3,3,5,3,3,7,5,19,5,3,3,5,5,13,13,3,3,7,3,7,11,3,7,5,3,3,7,5,3,5,11,3,5,3,7,11,3,7,11,3,3,5,5,3,5,11,3,7,5,3,7,3,7,5,3,7,11,5,19,13,3,3,5,5,13,13,3,7,5,29,3,5,5,3,7,3,7,5,3,3,7,5,19,5,5,13,5,17,3,5,11,3,5,3,3,7,5,19,5]
private lemma ok0 : checkBlockN 33 100 ws0 = true := by decide +kernel
private lemma block0 {m : ℕ} (hlo : 33 ≤ m) (hhi : m < 233) (hodd : m % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * m = p + q := by
  have hj1 : 2 * (33 + 2 * ((m - 33) / 2)) ≤ 4062 := by omega
  have hj2 : (m - 33) / 2 < 100 := by omega
  have h := checkBlockN_sound 100 ws0 33 ((m - 33) / 2) hj1 ok0 hj2
  have heq : 33 + 2 * ((m - 33) / 2) = m := by omega
  rw [heq] at h; exact h
private def ws1 : List ℕ := [3,3,7,11,3,7,3,3,7,3,3,7,5,19,13,3,7,11,17,19,5,3,7,11,5,3,7,3,7,5,17,3,7,5,3,5,3,7,5,3,7,11,3,7,11,3,3,7,5,3,5,11,13,5,5,3,7,3,7,11,5,19,5,17,3,7,3,7,5,3,3,7,3,7,5,5,13,5,5,13,13,3,7,11,5,19,13,3,7,11,3,3,5,11,3,7,11,31,5,3]
private lemma ok1 : checkBlockN 233 100 ws1 = true := by decide +kernel
private lemma block1 {m : ℕ} (hlo : 233 ≤ m) (hhi : m < 433) (hodd : m % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * m = p + q := by
  have hj1 : 2 * (233 + 2 * ((m - 233) / 2)) ≤ 4062 := by omega
  have hj2 : (m - 233) / 2 < 100 := by omega
  have h := checkBlockN_sound 100 ws1 233 ((m - 233) / 2) hj1 ok1 hj2
  have heq : 233 + 2 * ((m - 233) / 2) = m := by omega
  rw [heq] at h; exact h
private def ws2 : List ℕ := [3,7,11,19,5,3,3,7,11,19,19,3,3,7,3,7,11,5,19,5,5,3,7,5,43,13,3,3,7,5,3,7,3,7,5,23,13,5,5,3,5,11,3,5,3,7,11,3,7,11,3,7,5,17,13,17,3,3,5,5,3,7,5,31,5,3,7,5,29,13,17,41,3,5,11,3,7,3,7,11,5,3,7,5,31,5,17,13,5,5,3,7,3,7,5,17,13,5,29,3]
private lemma ok2 : checkBlockN 433 100 ws2 = true := by decide +kernel
private lemma block2 {m : ℕ} (hlo : 433 ≤ m) (hhi : m < 633) (hodd : m % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * m = p + q := by
  have hj1 : 2 * (433 + 2 * ((m - 433) / 2)) ≤ 4062 := by omega
  have hj2 : (m - 433) / 2 < 100 := by omega
  have h := checkBlockN_sound 100 ws2 433 ((m - 433) / 2) hj1 ok2 hj2
  have heq : 433 + 2 * ((m - 433) / 2) = m := by omega
  rw [heq] at h; exact h
private def ws3 : List ℕ := [7,11,37,19,3,3,7,3,7,5,3,3,7,11,3,5,3,7,11,23,19,23,47,31,41,5,3,7,5,61,5,17,13,17,3,7,11,5,19,13,3,3,5,5,3,7,3,3,5,3,7,11,3,7,11,3,3,5,5,3,7,11,3,7,11,3,7,3,7,11,3,7,5,5,3,7,3,3,7,3,3,7,11,19,5,5,3,5,5,3,5,3,7,11,5,19,13,17,31,5]
private lemma ok3 : checkBlockN 633 100 ws3 = true := by decide +kernel
private lemma block3 {m : ℕ} (hlo : 633 ≤ m) (hhi : m < 833) (hodd : m % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * m = p + q := by
  have hj1 : 2 * (633 + 2 * ((m - 633) / 2)) ≤ 4062 := by omega
  have hj2 : (m - 633) / 2 < 100 := by omega
  have h := checkBlockN_sound 100 ws3 633 ((m - 633) / 2) hj1 ok3 hj2
  have heq : 633 + 2 * ((m - 633) / 2) = m := by omega
  rw [heq] at h; exact h
private def ws4 : List ℕ := [3,3,5,11,13,17,23,31,5,3,7,11,5,19,13,3,7,11,5,19,5,3,7,5,3,7,11,41,19,5,3,3,5,11,13,5,23,3,7,11,3,7,3,7,11,23,3,7,11,31,5,3,3,5,3,7,11,5,19,13,5,3,7,5,43,13,17,3,5,11,13,17,3,7,11,17,19,23,5,3,7,3,7,5,3,3,7,3,7,5,23,3,5,11,3,7,11,37,5,23]
private lemma ok4 : checkBlockN 833 100 ws4 = true := by decide +kernel
private lemma block4 {m : ℕ} (hlo : 833 ≤ m) (hhi : m < 1033) (hodd : m % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * m = p + q := by
  have hj1 : 2 * (833 + 2 * ((m - 833) / 2)) ≤ 4062 := by omega
  have hj2 : (m - 833) / 2 < 100 := by omega
  have h := checkBlockN_sound 100 ws4 833 ((m - 833) / 2) hj1 ok4 hj2
  have heq : 833 + 2 * ((m - 833) / 2) = m := by omega
  rw [heq] at h; exact h
private def ws5 : List ℕ := [3,7,5,61,13,3,3,5,11,3,7,11,3,5,11,13,17,3,7,5,3,7,11,5,19,5,17,13,17,3,7,11,41,19,23,3,3,7,5,19,5,17,13,17,3,3,7,3,7,11,23,3,5,5,13,5,3,7,5,5,13,13,3,7,11,17,19,23,5,3,5,3,3,7,5,19,13,3,7,5,3,7,5,5,3,7,11,3,7,5,3,7,11,61,5,5,3,7,11,3]
private lemma ok5 : checkBlockN 1033 100 ws5 = true := by decide +kernel
private lemma block5 {m : ℕ} (hlo : 1033 ≤ m) (hhi : m < 1233) (hodd : m % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * m = p + q := by
  have hj1 : 2 * (1033 + 2 * ((m - 1033) / 2)) ≤ 4062 := by omega
  have hj2 : (m - 1033) / 2 < 100 := by omega
  have h := checkBlockN_sound 100 ws5 1033 ((m - 1033) / 2) hj1 ok5 hj2
  have heq : 1033 + 2 * ((m - 1033) / 2) = m := by omega
  rw [heq] at h; exact h
private def ws6 : List ℕ := [7,3,7,5,5,13,13,17,31,29,3,7,11,41,19,5,53,3,7,3,3,7,3,7,5,17,13,17,29,3,7,11,3,5,11,13,17,5,61,5,5,13,13,5,103,13,3,7,11,3,3,7,3,7,5,3,3,5,5,3,7,3,3,5,3,7,11,3,7,11,5,19,5,5,13,13,3,7,11,5,19,13,3,7,5,3,7,11,17,3,7,11,31,5,5,3,7,3,7,5]
private lemma ok6 : checkBlockN 1233 100 ws6 = true := by decide +kernel
private lemma block6 {m : ℕ} (hlo : 1233 ≤ m) (hhi : m < 1433) (hodd : m % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * m = p + q := by
  have hj1 : 2 * (1233 + 2 * ((m - 1233) / 2)) ≤ 4062 := by omega
  have hj2 : (m - 1233) / 2 < 100 := by omega
  have h := checkBlockN_sound 100 ws6 1233 ((m - 1233) / 2) hj1 ok6 hj2
  have heq : 1233 + 2 * ((m - 1233) / 2) = m := by omega
  rw [heq] at h; exact h
private def ws7 : List ℕ := [5,13,13,17,3,7,3,7,11,5,3,7,5,31,5,17,3,7,11,3,7,11,37,5,5,3,7,3,7,11,17,19,23,29,3,5,11,3,7,3,3,7,11,19,5,5,13,5,17,13,5,3,7,11,3,3,7,5,19,13,17,31,5,29,3,5,11,13,17,5,37,13,17,37,41,3,3,5,11,13,5,3,3,7,11,3,7,5,31,5,5,13,5,17,13,17,29,3,5,3]
private lemma ok7 : checkBlockN 1433 100 ws7 = true := by decide +kernel
private lemma block7 {m : ℕ} (hlo : 1433 ≤ m) (hhi : m < 1633) (hodd : m % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * m = p + q := by
  have hj1 : 2 * (1433 + 2 * ((m - 1433) / 2)) ≤ 4062 := by omega
  have hj2 : (m - 1433) / 2 < 100 := by omega
  have h := checkBlockN_sound 100 ws7 1433 ((m - 1433) / 2) hj1 ok7 hj2
  have heq : 1433 + 2 * ((m - 1433) / 2) = m := by omega
  rw [heq] at h; exact h
private def ws8 : List ℕ := [7,11,3,7,11,29,19,23,41,3,5,3,7,5,3,3,7,3,7,11,3,3,7,11,3,5,11,3,5,11,13,17,3,7,11,17,3,7,5,31,13,17,43,5,29,13,17,5,67,5,3,3,5,11,13,17,23,3,7,3,7,11,3,7,5,59,3,5,5,3,5,3,7,11,3,7,11,3,7,11,3,7,11,5,19,13,3,7,5,5,3,7,3,7,5,3,7,11,41,3]
private lemma ok8 : checkBlockN 1633 100 ws8 = true := by decide +kernel
private lemma block8 {m : ℕ} (hlo : 1633 ≤ m) (hhi : m < 1833) (hodd : m % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * m = p + q := by
  have hj1 : 2 * (1633 + 2 * ((m - 1633) / 2)) ≤ 4062 := by omega
  have hj2 : (m - 1633) / 2 < 100 := by omega
  have h := checkBlockN_sound 100 ws8 1633 ((m - 1633) / 2) hj1 ok8 hj2
  have heq : 1633 + 2 * ((m - 1633) / 2) = m := by omega
  rw [heq] at h; exact h
private def ws9 : List ℕ := [7,11,3,5,5,13,13,3,7,5,5,13,5,17,3,7,3,7,5,3,7,11,53,19,23,5,3,5,11,3,7,11,61,5,5,3,7,11,79,19,3,7,11,5,19,13,3,3,5,11,3,7,11,31,5,5,13,5,17,13,17,3,3,7,3,3,7,3,7,11,3,3,7,11,19,19,3,7,11,53,19,23,5,31,13,3,3,7,5,3,5,3,7,11,23,19,23,3,7,5]
private lemma ok9 : checkBlockN 1833 100 ws9 = true := by decide +kernel
private lemma block9 {m : ℕ} (hlo : 1833 ≤ m) (hhi : m < 2033) (hodd : m % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * m = p + q := by
  have hj1 : 2 * (1833 + 2 * ((m - 1833) / 2)) ≤ 4062 := by omega
  have hj2 : (m - 1833) / 2 < 100 := by omega
  have h := checkBlockN_sound 100 ws9 1833 ((m - 1833) / 2) hj1 ok9 hj2
  have heq : 1833 + 2 * ((m - 1833) / 2) = m := by omega
  rw [heq] at h; exact h

def H1 : Prop :=
  ∀ m : ℕ, 32 ≤ m → m ≤ 2031 → m%2 = 1 → (¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m-1 = p*q) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p+q

def H2 : Prop :=
  ∀ m : ℕ, 2031 < m → m%2 = 1 → (¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m-1 = p*q) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*m = p+q

theorem H1_holds : H1 := by
  intro m hlo hhi hodd _
  let j := (m - 33) / 2
  have hj : 33 + 2 * j = m := by omega
  by_cases h_0_5 : j < 500
  ·
    by_cases h_0_2 : j < 200
    ·
      by_cases h_0_1 : j < 100
      ·
        exact block0 (by omega) (by omega) hodd
      ·
        exact block1 (by omega) (by omega) hodd
    ·
      by_cases h_2_3 : j < 300
      ·
        exact block2 (by omega) (by omega) hodd
      ·
        by_cases h_3_4 : j < 400
        ·
          exact block3 (by omega) (by omega) hodd
        ·
          exact block4 (by omega) (by omega) hodd
  ·
    by_cases h_5_7 : j < 700
    ·
      by_cases h_5_6 : j < 600
      ·
        exact block5 (by omega) (by omega) hodd
      ·
        exact block6 (by omega) (by omega) hodd
    ·
      by_cases h_7_8 : j < 800
      ·
        exact block7 (by omega) (by omega) hodd
      ·
        by_cases h_8_9 : j < 900
        ·
          exact block8 (by omega) (by omega) hodd
        ·
          exact block9 (by omega) (by omega) hodd

theorem main : H1 → H2 → OMA.R_oeis_a100570_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hodd hns
  by_cases hle : m ≤ 2031
  · exact h1 m hlo hle hodd hns
  · exact h2 m (by omega) hodd hns

end OMA.R_oeis_a100570_R1_H2_R1_H1_R1
