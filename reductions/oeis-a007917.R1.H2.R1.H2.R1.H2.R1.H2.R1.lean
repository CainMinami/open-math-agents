import OMAReductions.R_oeis_a007917_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Splitting the upper Oppermann tail at m = 1601

Source: https://oeis.org/A007917
Credit: @Nocitule
AI-generated with Claude Code (claude-opus-5-5).

Step `oeis-a007917.R1.H2.R1.H2.R1.H2.R1.H2` asks for a prime in `(m ^ 2, m (m + 1))` for `m > 601`.
The range `601 < m ≤ 1601` is a finite kernel computation with the odd-trial-division checker of
`reductions/oeis-a007917.R1.H1.R1.H2.R1.lean` (copied here with its soundness proof, credit to its
authors). It is proved here as `H1_holds`. The tail `m > 1601` is the open part `H2`.
-/

namespace OMA.R_oeis_a007917_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

private def noOddDivUp (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
      if n < d * d then true
      else (n % d != 0) && noOddDivUp n (d + 2) fuel

private def isPrimeFast (n : ℕ) : Bool :=
  (n == 2) || (decide (3 ≤ n) && (n % 2 != 0) && noOddDivUp n 3 (Nat.sqrt n))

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

private lemma isPrimeFast_sound {n : ℕ} (h : isPrimeFast n = true) : n.Prime := by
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
    exact noOddDivUp_sound n (Nat.sqrt n) 3 ⟨1, by ring⟩ (by omega) hno n.minFac hm_odd hm3 hm_sq hm_dvd

private def hasPrimeInIoo (lo hi : ℕ) : Bool :=
  (List.range' (lo + 1) (hi - lo - 1)).any isPrimeFast

private lemma hasPrimeInIoo_sound {lo hi : ℕ} (h : hasPrimeInIoo lo hi = true) :
    ∃ r ∈ Ioo lo hi, r.Prime := by
  rw [hasPrimeInIoo, List.any_eq_true] at h
  obtain ⟨r, hr_mem, hr_p⟩ := h
  obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_range'.mp hr_mem
  exact ⟨r, mem_Ioo.mpr ⟨by omega, by omega⟩, isPrimeFast_sound hr_p⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok0 :
    (List.range' 0 125).all
      (fun i => hasPrimeInIoo ((602 + i) ^ 2) ((602 + i) * (602 + i + 1))) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok1 :
    (List.range' 125 125).all
      (fun i => hasPrimeInIoo ((602 + i) ^ 2) ((602 + i) * (602 + i + 1))) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok2 :
    (List.range' 250 125).all
      (fun i => hasPrimeInIoo ((602 + i) ^ 2) ((602 + i) * (602 + i + 1))) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok3 :
    (List.range' 375 125).all
      (fun i => hasPrimeInIoo ((602 + i) ^ 2) ((602 + i) * (602 + i + 1))) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok4 :
    (List.range' 500 125).all
      (fun i => hasPrimeInIoo ((602 + i) ^ 2) ((602 + i) * (602 + i + 1))) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok5 :
    (List.range' 625 125).all
      (fun i => hasPrimeInIoo ((602 + i) ^ 2) ((602 + i) * (602 + i + 1))) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok6 :
    (List.range' 750 125).all
      (fun i => hasPrimeInIoo ((602 + i) ^ 2) ((602 + i) * (602 + i + 1))) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok7 :
    (List.range' 875 125).all
      (fun i => hasPrimeInIoo ((602 + i) ^ 2) ((602 + i) * (602 + i + 1))) = true := by
  decide +kernel

/-- The finite range `601 < m ≤ 1601`. -/
def H1 : Prop :=
  ∀ m : ℕ, 601 < m → m ≤ 1601 → ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime

/-- The tail `m > 1601`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1601 < m → ∃ r ∈ Finset.Ioo (m ^ 2) (m * (m + 1)), r.Prime

theorem H1_holds : H1 := by
  intro m h1 h2
  have hm : 602 + (m - 602) = m := by omega
  have key0 : hasPrimeInIoo ((602 + (m - 602)) ^ 2)
      ((602 + (m - 602)) * (602 + (m - 602) + 1)) = true := by
    by_cases c0 : m - 602 < 125
    · have hall := range_ok0
      rw [List.all_eq_true] at hall
      exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
    by_cases c1 : m - 602 < 250
    · have hall := range_ok1
      rw [List.all_eq_true] at hall
      exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
    by_cases c2 : m - 602 < 375
    · have hall := range_ok2
      rw [List.all_eq_true] at hall
      exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
    by_cases c3 : m - 602 < 500
    · have hall := range_ok3
      rw [List.all_eq_true] at hall
      exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
    by_cases c4 : m - 602 < 625
    · have hall := range_ok4
      rw [List.all_eq_true] at hall
      exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
    by_cases c5 : m - 602 < 750
    · have hall := range_ok5
      rw [List.all_eq_true] at hall
      exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
    by_cases c6 : m - 602 < 875
    · have hall := range_ok6
      rw [List.all_eq_true] at hall
      exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
    · have hall := range_ok7
      rw [List.all_eq_true] at hall
      exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  rw [hm] at key0
  exact hasPrimeInIoo_sound key0

theorem main : H1 → H2 → OMA.R_oeis_a007917_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 1601
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_oeis_a007917_R1_H2_R1_H2_R1_H2_R1_H2_R1
