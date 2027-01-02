import OMAReductions.R_oeis_a219604_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Splitting the tail of `oeis-a219604.R1.H2.R1.H2.R1.H2.R1.H2` at 125687

Credit: @Nocitule
AI-generated with Claude Code (claude-opus-5-5).

The range `115687 < n ≤ 125687` is a finite kernel computation: a Boolean search `chk` finds the
witnesses, using the odd-trial-division prime checker of `reductions/oeis-a007917.R1.H1.R1.H2.R1.lean`
(copied here with its soundness proof, credit to its authors), and `chk_sound` turns a successful
search into the statement. This is `H1_holds`. The tail `n > 125687` is the open part `H2`.
-/

namespace OMA.R_oeis_a219604_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

private def chk (n : ℕ) : Bool :=
  n % 2 == 0 || (List.range' 2 (n / 4)).any (fun q => isPrimeFast q && isPrimeFast (n - 4 * q))

private lemma chk_sound {n : ℕ} (h : chk n = true) :
    Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + 4 * q := by
  intro ho
  rw [chk, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨q, _, hq⟩
  · obtain ⟨t, ht⟩ := ho
    have : n % 2 = 0 := by simpa using h
    omega
  · rw [Bool.and_eq_true] at hq
    have hp := isPrimeFast_sound hq.2
    have h2 := hp.two_le
    exact ⟨n - 4 * q, q, hp, isPrimeFast_sound hq.1, by omega⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok0 :
    (List.range' 0 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok1 :
    (List.range' 250 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok2 :
    (List.range' 500 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok3 :
    (List.range' 750 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok4 :
    (List.range' 1000 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok5 :
    (List.range' 1250 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok6 :
    (List.range' 1500 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok7 :
    (List.range' 1750 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok8 :
    (List.range' 2000 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok9 :
    (List.range' 2250 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok10 :
    (List.range' 2500 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok11 :
    (List.range' 2750 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok12 :
    (List.range' 3000 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok13 :
    (List.range' 3250 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok14 :
    (List.range' 3500 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok15 :
    (List.range' 3750 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok16 :
    (List.range' 4000 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok17 :
    (List.range' 4250 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok18 :
    (List.range' 4500 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok19 :
    (List.range' 4750 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok20 :
    (List.range' 5000 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok21 :
    (List.range' 5250 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok22 :
    (List.range' 5500 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok23 :
    (List.range' 5750 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok24 :
    (List.range' 6000 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok25 :
    (List.range' 6250 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok26 :
    (List.range' 6500 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok27 :
    (List.range' 6750 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok28 :
    (List.range' 7000 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok29 :
    (List.range' 7250 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok30 :
    (List.range' 7500 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok31 :
    (List.range' 7750 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok32 :
    (List.range' 8000 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok33 :
    (List.range' 8250 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok34 :
    (List.range' 8500 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok35 :
    (List.range' 8750 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok36 :
    (List.range' 9000 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok37 :
    (List.range' 9250 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok38 :
    (List.range' 9500 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok39 :
    (List.range' 9750 250).all (fun i => chk (115688 + i)) = true := by
  decide +kernel

def H1 : Prop := ∀ n : ℕ, 115687 < n → n ≤ 125687 → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + 4 * q

def H2 : Prop := ∀ n : ℕ, 125687 < n → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + 4 * q

theorem H1_holds : H1 := by
  intro n h1 h2
  have hm : 115688 + (n - 115688) = n := by omega
  rw [← hm]
  apply chk_sound
  by_cases c0 : n - 115688 < 250
  · have hall := range_ok0
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c1 : n - 115688 < 500
  · have hall := range_ok1
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c2 : n - 115688 < 750
  · have hall := range_ok2
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c3 : n - 115688 < 1000
  · have hall := range_ok3
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c4 : n - 115688 < 1250
  · have hall := range_ok4
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c5 : n - 115688 < 1500
  · have hall := range_ok5
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c6 : n - 115688 < 1750
  · have hall := range_ok6
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c7 : n - 115688 < 2000
  · have hall := range_ok7
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c8 : n - 115688 < 2250
  · have hall := range_ok8
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c9 : n - 115688 < 2500
  · have hall := range_ok9
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c10 : n - 115688 < 2750
  · have hall := range_ok10
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c11 : n - 115688 < 3000
  · have hall := range_ok11
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c12 : n - 115688 < 3250
  · have hall := range_ok12
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c13 : n - 115688 < 3500
  · have hall := range_ok13
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c14 : n - 115688 < 3750
  · have hall := range_ok14
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c15 : n - 115688 < 4000
  · have hall := range_ok15
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c16 : n - 115688 < 4250
  · have hall := range_ok16
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c17 : n - 115688 < 4500
  · have hall := range_ok17
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c18 : n - 115688 < 4750
  · have hall := range_ok18
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c19 : n - 115688 < 5000
  · have hall := range_ok19
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c20 : n - 115688 < 5250
  · have hall := range_ok20
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c21 : n - 115688 < 5500
  · have hall := range_ok21
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c22 : n - 115688 < 5750
  · have hall := range_ok22
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c23 : n - 115688 < 6000
  · have hall := range_ok23
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c24 : n - 115688 < 6250
  · have hall := range_ok24
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c25 : n - 115688 < 6500
  · have hall := range_ok25
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c26 : n - 115688 < 6750
  · have hall := range_ok26
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c27 : n - 115688 < 7000
  · have hall := range_ok27
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c28 : n - 115688 < 7250
  · have hall := range_ok28
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c29 : n - 115688 < 7500
  · have hall := range_ok29
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c30 : n - 115688 < 7750
  · have hall := range_ok30
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c31 : n - 115688 < 8000
  · have hall := range_ok31
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c32 : n - 115688 < 8250
  · have hall := range_ok32
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c33 : n - 115688 < 8500
  · have hall := range_ok33
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c34 : n - 115688 < 8750
  · have hall := range_ok34
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c35 : n - 115688 < 9000
  · have hall := range_ok35
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c36 : n - 115688 < 9250
  · have hall := range_ok36
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c37 : n - 115688 < 9500
  · have hall := range_ok37
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c38 : n - 115688 < 9750
  · have hall := range_ok38
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  have hall := range_ok39
  rw [List.all_eq_true] at hall
  exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)

theorem main : H1 → H2 → OMA.R_oeis_a219604_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hv
  by_cases hle : n ≤ 125687
  · exact h1 n hv hle
  · exact h2 n (by omega)

end OMA.R_oeis_a219604_R1_H2_R1_H2_R1_H2_R1_H2_R1
