import OMAReductions.R_oeis_a104772_R2_H1_R1_H2_R1
import Mathlib

/-!
# Computational split of oeis-a104772.R2.H1.R1.H2.R1.H2 at k = 8000

Discharges all 1,000 multiples of 3 in 5000 < k <= 8000 via explicit prime-pair offsets d
with 3 nmid d and both k - d and k + d prime, leaving H2 (8000 < k) as the open tail.
-/

namespace OMA.R_oeis_a104772_R2_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a104772 ArithmeticFunction

private def noOddDivUp (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
      if n < d * d then true
      else (n % d != 0) && noOddDivUp n (d + 2) fuel

private def isPrimeFast (n : ℕ) : Bool :=
  (n == 2) || (decide (3 ≤ n) && (n % 2 != 0) && noOddDivUp n 3 46)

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

private lemma isPrimeFast_sound {n : ℕ} (hbound : n ≤ 8200) (h : isPrimeFast n = true) : n.Prime := by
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
    have hsqrt : Nat.sqrt n ≤ 94 := by have := Nat.sqrt_le n; nlinarith
    exact noOddDivUp_sound n 46 3 ⟨1, by ring⟩ (by omega) hno n.minFac hm_odd hm3 hm_sq hm_dvd

private theorem two_primes {k d : ℕ} (hd : d ≤ k) (h1 : (k - d).Prime) (h2 : (k + d).Prime) :
    cardFactors (k ^ 2 - d ^ 2) ≤ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = d + m := ⟨k - d, by omega⟩
  have e : (d + m) ^ 2 - d ^ 2 = m * (d + m + d) := by
    have h : (d + m) ^ 2 = d ^ 2 + m * (d + m + d) := by ring
    rw [h, Nat.add_sub_cancel_left]
  rw [Nat.add_sub_cancel_left] at h1
  rw [e, cardFactors_mul h1.ne_zero h2.ne_zero, cardFactors_apply_prime h1,
    cardFactors_apply_prime h2]

private def checkBlockN (start : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | m + 1, d :: ds => decide (0 < d) && decide (d ≤ 200) && decide (d + 2 ≤ start) && (d % 3 != 0) &&
      isPrimeFast (start - d) && isPrimeFast (start + d) && checkBlockN (start + 3) m ds

private lemma checkBlockN_sound :
    ∀ (m : ℕ) (ds : List ℕ) (start j : ℕ), start + 3 * j ≤ 8000 → checkBlockN start m ds = true → j < m →
      ∃ d : ℕ, 0 < d ∧ d + 2 ≤ start + 3 * j ∧ ¬ 3 ∣ d ∧ cardFactors ((start + 3 * j)^2 - d^2) ≤ 2
  | 0, _, _, _, _, _, hj => by omega
  | _ + 1, [], _, _, _, h, _ => by simp [checkBlockN] at h
  | m + 1, d :: ds, start, 0, hbd, h, _ => by
      simp only [checkBlockN, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
      refine ⟨d, h.1.1.1.1.1.1, by simpa using h.1.1.1.1.2, ?_, ?_⟩
      · intro hdvd; exact h.1.1.1.2 (Nat.mod_eq_zero_of_dvd hdvd)
      · simpa using two_primes (by omega) (isPrimeFast_sound (by omega) h.1.1.2) (isPrimeFast_sound (by omega) h.1.2)
  | m + 1, d :: ds, start, j + 1, hbd, h, hj => by
      simp only [checkBlockN, Bool.and_eq_true] at h
      have ih := checkBlockN_sound m ds (start + 3) j (by omega) h.2 (by omega)
      have heq : start + 3 + 3 * j = start + 3 * (j + 1) := by omega
      rw [heq] at ih; exact ih

private def ws0 : List ℕ := [2,5,4,1,10,5,20,1,14,59,8,25,14,19,34,35,10,29,4,19,38,13,46,11,14,25,2,5,34,11,10,7,10,1,4,7,10,35,38,79,110,23,20,17,14,17,32,29,26,41,38,35,10,7,16,13,2,25,4,11,28,5,40,19,4,77,10,31,26,19,22,17,20,11,14,47,2,1,2,41,32,17,14,23,20,23,22,35,32,35,10,77,4,1,50,107,8,11,14,25]
private lemma ok0 : checkBlockN 5001 100 ws0 = true := by decide +kernel
private lemma block0 {k : ℕ} (hlo : 5001 ≤ k) (hhi : k < 5301) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  obtain ⟨t, ht⟩ := h3
  have hj1 : 5001 + 3 * (t - 1667) ≤ 8000 := by omega
  have hj2 : t - 1667 < 100 := by omega
  have h := checkBlockN_sound 100 ws0 5001 (t - 1667) hj1 ok0 hj2
  have heq : 5001 + 3 * (t - 1667) = k := by omega
  rw [heq] at h; exact h
private def ws1 : List ℕ := [22,43,26,13,10,7,88,25,22,5,50,53,14,7,64,67,2,29,32,35,38,17,20,23,26,43,28,31,34,55,40,13,10,7,4,7,10,5,2,1,22,7,10,11,16,5,2,1,4,29,20,17,14,11,14,17,32,29,4,1,2,35,16,11,10,25,20,1,2,65,8,7,10,1,4,5,2,25,28,19,22,13,16,19,70,25,32,61,8,5,2,17,4,11,56,5,58,61,64,25]
private lemma ok1 : checkBlockN 5301 100 ws1 = true := by decide +kernel
private lemma block1 {k : ℕ} (hlo : 5301 ≤ k) (hhi : k < 5601) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  obtain ⟨t, ht⟩ := h3
  have hj1 : 5301 + 3 * (t - 1767) ≤ 8000 := by omega
  have hj2 : t - 1767 < 100 := by omega
  have h := checkBlockN_sound 100 ws1 5301 (t - 1767) hj1 ok1 hj2
  have heq : 5301 + 3 * (t - 1767) = k := by omega
  rw [heq] at h; exact h
private def ws2 : List ℕ := [38,35,16,29,40,25,28,31,34,55,8,77,14,1,4,5,2,1,2,1,8,5,16,13,16,7,10,29,16,5,2,43,4,11,14,5,8,29,22,25,20,13,10,13,16,43,2,1,4,31,40,37,56,19,20,17,32,29,26,29,2,43,4,11,14,5,8,11,22,59,10,7,4,7,16,13,22,11,8,11,2,5,4,1,4,5,2,5,4,1,10,5,20,1,14,17,8,11,28,29]
private lemma ok2 : checkBlockN 5601 100 ws2 = true := by decide +kernel
private lemma block2 {k : ℕ} (hlo : 5601 ≤ k) (hhi : k < 5901) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  obtain ⟨t, ht⟩ := h3
  have hj1 : 5601 + 3 * (t - 1867) ≤ 8000 := by omega
  have hj2 : t - 1867 < 100 := by omega
  have h := checkBlockN_sound 100 ws2 5601 (t - 1867) hj1 ok2 hj2
  have heq : 5601 + 3 * (t - 1867) = k := by omega
  rw [heq] at h; exact h
private def ws3 : List ℕ := [22,23,46,13,10,37,62,65,2,25,8,53,70,13,64,7,80,29,32,79,82,83,14,17,34,53,100,29,58,49,38,13,10,47,50,67,2,25,28,11,68,13,16,23,4,7,28,5,2,5,22,25,10,7,10,13,22,19,38,11,8,5,14,1,20,5,32,11,16,35,10,85,4,31,10,5,82,1,62,5,10,53,4,49,10,43,38,11,32,5,28,23,26,17,20,13,58,19,22,1]
private lemma ok3 : checkBlockN 5901 100 ws3 = true := by decide +kernel
private lemma block3 {k : ℕ} (hlo : 5901 ≤ k) (hhi : k < 6201) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  obtain ⟨t, ht⟩ := h3
  have hj1 : 5901 + 3 * (t - 1967) ≤ 8000 := by omega
  have hj2 : t - 1967 < 100 := by omega
  have h := checkBlockN_sound 100 ws3 5901 (t - 1967) hj1 ok3 hj2
  have heq : 5901 + 3 * (t - 1967) = k := by omega
  rw [heq] at h; exact h
private def ws4 : List ℕ := [2,7,4,7,16,5,2,25,4,29,32,13,20,23,14,17,20,5,8,11,40,7,4,1,4,47,8,5,14,11,20,7,20,1,26,5,8,11,14,19,22,13,10,7,4,7,22,19,8,5,8,25,4,1,4,7,10,49,14,11,8,5,34,31,4,53,70,49,16,19,38,35,56,31,26,47,40,59,14,11,80,47,26,1,94,35,10,11,16,79,2,47,4,11,86,5,40,71,26,49]
private lemma ok4 : checkBlockN 6201 100 ws4 = true := by decide +kernel
private lemma block4 {k : ℕ} (hlo : 6201 ≤ k) (hhi : k < 6501) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  obtain ⟨t, ht⟩ := h3
  have hj1 : 6201 + 3 * (t - 2067) ≤ 8000 := by omega
  have hj2 : t - 2067 < 100 := by omega
  have h := checkBlockN_sound 100 ws4 6201 (t - 2067) hj1 ok4 hj2
  have heq : 6201 + 3 * (t - 2067) = k := by omega
  rw [heq] at h; exact h
private def ws5 : List ℕ := [20,77,56,19,40,35,28,31,4,79,40,13,16,11,94,17,2,1,8,5,8,13,4,1,4,5,2,91,14,11,28,13,76,19,4,53,10,41,38,19,40,55,46,23,26,17,20,61,8,11,52,35,4,1,10,7,10,19,14,25,8,5,14,1,40,5,10,1,4,29,8,5,16,17,14,7,50,29,2,65,22,35,14,13,50,23,22,1,28,35,8,55,14,1,20,5,52,1,32,5]
private lemma ok5 : checkBlockN 6501 100 ws5 = true := by decide +kernel
private lemma block5 {k : ℕ} (hlo : 6501 ≤ k) (hhi : k < 6801) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  obtain ⟨t, ht⟩ := h3
  have hj1 : 6501 + 3 * (t - 2167) ≤ 8000 := by omega
  have hj2 : t - 2167 < 100 := by omega
  have h := checkBlockN_sound 100 ws5 6501 (t - 2167) hj1 ok5 hj2
  have heq : 6501 + 3 * (t - 2167) = k := by omega
  rw [heq] at h; exact h
private def ws6 : List ℕ := [22,23,16,17,10,13,38,19,2,1,2,7,4,17,14,17,8,11,14,25,38,7,4,1,10,7,38,25,14,19,8,23,14,17,4,43,2,5,32,49,38,25,20,19,16,25,22,25,38,1,40,5,10,1,4,5,2,5,8,19,10,7,4,7,26,5,2,11,8,11,28,13,26,7,4,13,10,71,8,19,2,25,56,7,26,13,20,65,38,11,32,5,50,23,26,17,20,35,26,29]
private lemma ok6 : checkBlockN 6801 100 ws6 = true := by decide +kernel
private lemma block6 {k : ℕ} (hlo : 6801 ≤ k) (hhi : k < 7101) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  obtain ⟨t, ht⟩ := h3
  have hj1 : 6801 + 3 * (t - 2267) ≤ 8000 := by omega
  have hj2 : t - 2267 < 100 := by omega
  have h := checkBlockN_sound 100 ws6 6801 (t - 2267) hj1 ok6 hj2
  have heq : 6801 + 3 * (t - 2267) = k := by omega
  rw [heq] at h; exact h
private def ws7 : List ℕ := [58,25,80,41,74,13,10,65,4,1,28,25,110,11,16,67,28,25,4,29,32,13,40,41,14,17,28,5,8,59,62,17,10,7,10,13,2,1,4,11,8,5,16,17,4,7,110,5,2,5,32,43,50,23,20,55,40,25,22,31,28,37,34,7,40,13,52,5,112,1,58,7,34,11,26,5,20,1,14,31,8,107,64,1,106,103,10,31,68,121,22,43,56,31,34,65,68,41,62,89]
private lemma ok7 : checkBlockN 7101 100 ws7 = true := by decide +kernel
private lemma block7 {k : ℕ} (hlo : 7101 ≤ k) (hhi : k < 7401) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  obtain ⟨t, ht⟩ := h3
  have hj1 : 7101 + 3 * (t - 2367) ≤ 8000 := by omega
  have hj2 : t - 2367 < 100 := by omega
  have h := checkBlockN_sound 100 ws7 7101 (t - 2367) hj1 ok7 hj2
  have heq : 7101 + 3 * (t - 2367) = k := by omega
  rw [heq] at h; exact h
private def ws8 : List ℕ := [32,53,74,41,20,65,68,11,8,59,20,17,20,47,74,13,32,35,4,1,28,13,10,11,14,65,2,5,4,1,32,5,10,23,4,17,20,5,8,11,40,17,10,7,4,13,2,5,4,1,10,5,16,1,14,7,8,11,2,5,8,7,4,1,10,7,8,19,2,31,28,7,26,29,16,23,40,11,14,31,2,5,26,67,46,13,10,19,16,19,2,25,4,7,34,5,2,11,4,25]
private lemma ok8 : checkBlockN 7401 100 ws8 = true := by decide +kernel
private lemma block8 {k : ℕ} (hlo : 7401 ≤ k) (hhi : k < 7701) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  obtain ⟨t, ht⟩ := h3
  have hj1 : 7401 + 3 * (t - 2467) ≤ 8000 := by omega
  have hj2 : t - 2467 < 100 := by omega
  have h := checkBlockN_sound 100 ws8 7401 (t - 2467) hj1 ok8 hj2
  have heq : 7401 + 3 * (t - 2467) = k := by omega
  rw [heq] at h; exact h
private def ws9 : List ℕ := [2,13,16,7,10,25,38,5,2,25,28,7,20,13,16,43,8,65,2,1,62,65,26,47,16,17,38,41,32,29,2,35,44,41,14,17,20,55,26,59,32,83,74,37,40,43,80,25,22,19,22,13,16,7,10,13,80,5,2,1,2,17,14,11,14,23,20,25,22,25,38,13,10,13,4,7,22,5,2,11,8,7,46,1,86,7,52,55,28,41,22,37,40,29,34,23,70,109,44,61]
private lemma ok9 : checkBlockN 7701 100 ws9 = true := by decide +kernel
private lemma block9 {k : ℕ} (hlo : 7701 ≤ k) (hhi : k < 8001) (h3 : 3 ∣ k) :
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2 := by
  obtain ⟨t, ht⟩ := h3
  have hj1 : 7701 + 3 * (t - 2567) ≤ 8000 := by omega
  have hj2 : t - 2567 < 100 := by omega
  have h := checkBlockN_sound 100 ws9 7701 (t - 2567) hj1 ok9 hj2
  have heq : 7701 + 3 * (t - 2567) = k := by omega
  rw [heq] at h; exact h

def H1 : Prop :=
  ∀ k : ℕ, 5000 < k → k ≤ 8000 → ¬ k.Prime → 3 ∣ k →
    (∀ d : ℕ, 0 < d → d ≤ 20 → ¬ 3 ∣ d → (k - d).Prime → ¬ (k + d).Prime) →
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2

def H2 : Prop :=
  ∀ k : ℕ, 8000 < k → ¬ k.Prime → 3 ∣ k →
    (∀ d : ℕ, 0 < d → d ≤ 20 → ¬ 3 ∣ d → (k - d).Prime → ¬ (k + d).Prime) →
    ∃ d : ℕ, 0 < d ∧ d + 2 ≤ k ∧ ¬ 3 ∣ d ∧ cardFactors (k^2 - d^2) ≤ 2

theorem H1_holds : H1 := by
  intro k hlo hhi _ h3 _
  obtain ⟨t, ht⟩ := h3
  let j := t - 1667
  have hj : 5001 + 3 * j = k := by omega
  have h3' : 3 ∣ k := ⟨t, ht⟩
  by_cases h_0_5 : j < 500
  ·
    by_cases h_0_2 : j < 200
    ·
      by_cases h_0_1 : j < 100
      ·
        exact block0 (by omega) (by omega) h3'
      ·
        exact block1 (by omega) (by omega) h3'
    ·
      by_cases h_2_3 : j < 300
      ·
        exact block2 (by omega) (by omega) h3'
      ·
        by_cases h_3_4 : j < 400
        ·
          exact block3 (by omega) (by omega) h3'
        ·
          exact block4 (by omega) (by omega) h3'
  ·
    by_cases h_5_7 : j < 700
    ·
      by_cases h_5_6 : j < 600
      ·
        exact block5 (by omega) (by omega) h3'
      ·
        exact block6 (by omega) (by omega) h3'
    ·
      by_cases h_7_8 : j < 800
      ·
        exact block7 (by omega) (by omega) h3'
      ·
        by_cases h_8_9 : j < 900
        ·
          exact block8 (by omega) (by omega) h3'
        ·
          exact block9 (by omega) (by omega) h3'

theorem main : H1 → H2 → OMA.R_oeis_a104772_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo hp h3 hno
  by_cases hle : k ≤ 8000
  · exact h1 k hlo hle hp h3 hno
  · exact h2 k (by omega) hp h3 hno

end OMA.R_oeis_a104772_R2_H1_R1_H2_R1_H2_R1
