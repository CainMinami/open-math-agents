import OMAReductions.R_oeis_a195352_R1
import Mathlib

/-!
# Splitting the Lemoine tail at m = 6000

Credit: @Nocitule
AI-generated with Claude Code (claude-opus-5-5).

Step `oeis-a195352.R1.H2` asks that every odd `m > 400` be `2 p + q` with `p`, `q` prime.
The range `400 < m ≤ 6000` is a finite kernel computation: for each odd `m` a Boolean search
finds a prime `p` with `m - 2 p` prime, using the odd-trial-division prime checker of
`reductions/oeis-a007917.R1.H1.R1.H2.R1.lean` (copied here with its soundness proof, credit to its
authors). It is proved here as `H1_holds`. The tail `m > 6000` is the open part `H2`.
-/

namespace OMA.R_oeis_a195352_R1_H2_R1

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

private def lemOK (m : ℕ) : Bool :=
  (List.range' 2 (m / 2)).any (fun p => isPrimeFast p && isPrimeFast (m - 2 * p))

private lemma lemOK_sound {m : ℕ} (h : lemOK m = true) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = 2 * p + q := by
  rw [lemOK, List.any_eq_true] at h
  obtain ⟨p, _, hp⟩ := h
  rw [Bool.and_eq_true] at hp
  have hq := isPrimeFast_sound hp.2
  have h2 := hq.two_le
  exact ⟨p, m - 2 * p, isPrimeFast_sound hp.1, hq, by omega⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok0 :
    (List.range' 0 200).all (fun i => lemOK (401 + 2 * i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok1 :
    (List.range' 200 200).all (fun i => lemOK (401 + 2 * i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok2 :
    (List.range' 400 200).all (fun i => lemOK (401 + 2 * i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok3 :
    (List.range' 600 200).all (fun i => lemOK (401 + 2 * i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok4 :
    (List.range' 800 200).all (fun i => lemOK (401 + 2 * i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok5 :
    (List.range' 1000 200).all (fun i => lemOK (401 + 2 * i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok6 :
    (List.range' 1200 200).all (fun i => lemOK (401 + 2 * i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok7 :
    (List.range' 1400 200).all (fun i => lemOK (401 + 2 * i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok8 :
    (List.range' 1600 200).all (fun i => lemOK (401 + 2 * i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok9 :
    (List.range' 1800 200).all (fun i => lemOK (401 + 2 * i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok10 :
    (List.range' 2000 200).all (fun i => lemOK (401 + 2 * i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok11 :
    (List.range' 2200 200).all (fun i => lemOK (401 + 2 * i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok12 :
    (List.range' 2400 200).all (fun i => lemOK (401 + 2 * i)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma range_ok13 :
    (List.range' 2600 200).all (fun i => lemOK (401 + 2 * i)) = true := by
  decide +kernel

def H1 : Prop := ∀ m : ℕ, 400 < m → m ≤ 6000 → Odd m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = 2 * p + q

def H2 : Prop := ∀ m : ℕ, 6000 < m → Odd m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = 2 * p + q

theorem H1_holds : H1 := by
  intro m h1 h2 hp
  obtain ⟨t, ht⟩ := hp
  have hm : 401 + 2 * (m / 2 - 200) = m := by omega
  rw [← hm]
  apply lemOK_sound
  by_cases c0 : m / 2 - 200 < 200
  · have hall := range_ok0
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c1 : m / 2 - 200 < 400
  · have hall := range_ok1
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c2 : m / 2 - 200 < 600
  · have hall := range_ok2
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c3 : m / 2 - 200 < 800
  · have hall := range_ok3
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c4 : m / 2 - 200 < 1000
  · have hall := range_ok4
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c5 : m / 2 - 200 < 1200
  · have hall := range_ok5
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c6 : m / 2 - 200 < 1400
  · have hall := range_ok6
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c7 : m / 2 - 200 < 1600
  · have hall := range_ok7
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c8 : m / 2 - 200 < 1800
  · have hall := range_ok8
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c9 : m / 2 - 200 < 2000
  · have hall := range_ok9
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c10 : m / 2 - 200 < 2200
  · have hall := range_ok10
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c11 : m / 2 - 200 < 2400
  · have hall := range_ok11
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases c12 : m / 2 - 200 < 2600
  · have hall := range_ok12
    rw [List.all_eq_true] at hall
    exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  have hall := range_ok13
  rw [List.all_eq_true] at hall
  exact hall _ (List.mem_range'_1.2 ⟨by omega, by omega⟩)

theorem main : H1 → H2 → OMA.R_oeis_a195352_R1.H2 := by
  intro h1 h2 m hm hp
  by_cases hle : m ≤ 6000
  · exact h1 m hm hle hp
  · exact h2 m (by omega) hp

end OMA.R_oeis_a195352_R1_H2_R1
