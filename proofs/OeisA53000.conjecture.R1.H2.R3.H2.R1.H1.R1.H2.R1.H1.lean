import OMAReductions.R_OeisA53000_conjecture_R1_H2_R3_H2_R1_H1_R1_H2_R1

/-
For `11000 < n ≤ 22000`, every prime `p ≤ n` with `n ^ 2 < p ^ 3` is large
enough that it is coprime to every prime `≤ 103`. Six blocks cover the
interval. On each block the sum of reciprocals is at most a scaled sum of
integers in a fixed range, and that sum is `≤ 5 / 12`.

For `n = 11001` the first such prime is `499`, since `499 ^ 3 = 124251499`
and `11001 ^ 2 = 121022001`.
-/

namespace OMA.Proof_OeisA53000_11000_22000

open Finset

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]

private def isCand (m : ℕ) : Bool :=
  smallPrimes.all (fun q => m % q != 0)

private lemma smallPrimes_bounds : ∀ q ∈ smallPrimes, 2 ≤ q ∧ q < 495 := by
  decide

private lemma isCand_of_prime {p : ℕ} (hp : p.Prime) (hlo : 495 ≤ p) :
    isCand p = true := by
  unfold isCand
  rw [List.all_eq_true]
  intro q hq
  have ⟨hq2, hqlt⟩ := smallPrimes_bounds q hq
  simp only [bne_iff_ne, ne_eq]
  intro hmod
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases (Nat.dvd_prime hp).mp hdvd with hq1 | hqp
  · omega
  · omega

private def upperSumAux : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | m, k + 1, acc =>
    let add := if isCand m then 1000000 / m + 1 else 0
    upperSumAux (m + 1) k (acc + add)

private lemma upperSumAux_spec (m k acc : ℕ) :
    upperSumAux m k acc =
      acc + ∑ i ∈ Finset.range k, (if isCand (m + i) then 1000000 / (m + i) + 1 else 0) := by
  induction k generalizing m acc with
  | zero => simp [upperSumAux]
  | succ k ih =>
    rw [upperSumAux, ih, Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have hshift :
        ∑ i ∈ Finset.range k, (if isCand (m + 1 + i) then 1000000 / (m + 1 + i) + 1 else 0) =
        ∑ i ∈ Finset.range k, (if isCand (m + (i + 1)) then 1000000 / (m + (i + 1)) + 1 else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show m + 1 + i = m + (i + 1) by omega]
    rw [hshift]
    omega

private lemma inv_le_scaled (p : ℕ) (hp : 0 < p) :
    (p : ℝ)⁻¹ ≤ ((1000000 / p + 1 : ℕ) : ℝ) / (1000000 : ℝ) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rw [inv_eq_one_div, div_le_div_iff₀ hpR (by norm_num : (0 : ℝ) < 1000000)]
  have hnat : 1000000 < p * (1000000 / p + 1) := by
    have hdiv := Nat.div_add_mod 1000000 p
    have hmod := Nat.mod_lt 1000000 hp
    nlinarith
  have hreal : (1000000 : ℝ) < (p : ℝ) * ((1000000 / p + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  linarith

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
private lemma bound_12916 : 12 * upperSumAux 495 12422 0 ≤ 5 * 1000000 := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
private lemma bound_14658 : 12 * upperSumAux 551 14108 0 ≤ 5 * 1000000 := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
private lemma bound_16332 : 12 * upperSumAux 599 15734 0 ≤ 5 * 1000000 := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
private lemma bound_18592 : 12 * upperSumAux 644 17949 0 ≤ 5 * 1000000 := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
private lemma bound_21018 : 12 * upperSumAux 702 20317 0 ≤ 5 * 1000000 := by
  decide +kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
private lemma bound_22000 : 12 * upperSumAux 762 21239 0 ≤ 5 * 1000000 := by
  decide +kernel

private lemma window
    (nLo nHi pLo len : ℕ)
    (hlen : len = nHi - pLo + 1)
    (hspan : pLo ≤ nHi)
    (h495 : 495 ≤ pLo)
    (hcmp : (pLo - 1) ^ 3 ≤ (nLo + 1) ^ 2)
    (hbound : 12 * upperSumAux pLo len 0 ≤ 5 * 1000000)
    (n : ℕ) (hlo : nLo < n) (hhi : n ≤ nHi) :
    (∑ p ∈ (Icc 2 n).filter (fun p => p.Prime ∧ n ^ 2 < p ^ 3), (p : ℝ)⁻¹) ≤ 5 / 12 := by
  let S := (Icc 2 n).filter (fun p => p.Prime ∧ n ^ 2 < p ^ 3)
  let T := (Icc pLo nHi).filter (fun m => isCand m = true)
  have hsub : S ⊆ T := by
    intro p hp
    simp only [S, T, mem_filter, mem_Icc] at hp ⊢
    obtain ⟨⟨_, hpn⟩, hprime, hcube⟩ := hp
    have hpLo : pLo ≤ p := by
      by_contra hlt
      have hle : p ≤ pLo - 1 := by omega
      have hpow : p ^ 3 ≤ (pLo - 1) ^ 3 := Nat.pow_le_pow_left hle 3
      have hn2 : (nLo + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hbad : n ^ 2 < n ^ 2 :=
        calc
          n ^ 2 < p ^ 3 := hcube
          _ ≤ (pLo - 1) ^ 3 := hpow
          _ ≤ (nLo + 1) ^ 2 := hcmp
          _ ≤ n ^ 2 := hn2
      exact lt_irrefl _ hbad
    exact ⟨⟨hpLo, by omega⟩, isCand_of_prime hprime (by omega)⟩
  have hle1 : (∑ p ∈ S, (p : ℝ)⁻¹) ≤ ∑ m ∈ T, (m : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
  have hle2 : (∑ m ∈ T, (m : ℝ)⁻¹) ≤
      ∑ m ∈ Icc pLo nHi, (if isCand m then ((1000000 / m + 1 : ℕ) : ℝ) / 1000000 else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_pos : 0 < m := by have := (mem_Icc.mp hm).1; omega
    by_cases hc : isCand m = true
    · simp only [hc, ↓reduceIte]
      exact inv_le_scaled m hm_pos
    · simp [hc]
  have hsum_eq :
      (∑ m ∈ Icc pLo nHi, (if isCand m then ((1000000 / m + 1 : ℕ) : ℝ) / 1000000 else 0)) =
      ((∑ i ∈ Finset.range len, (if isCand (pLo + i) then 1000000 / (pLo + i) + 1 else 0) : ℕ) : ℝ) / 1000000 := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_nbij (fun m => m - pLo) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
    · intro i hi; simp only [Finset.mem_coe, Finset.mem_range] at hi
      have hip : pLo + i ≤ nHi := by
        have hlt : i < nHi - pLo + 1 := by rwa [← hlen]
        have hi' : i ≤ nHi - pLo := Nat.lt_add_one_iff.mp hlt
        calc
          pLo + i ≤ pLo + (nHi - pLo) := Nat.add_le_add_left hi' pLo
          _ = nHi := Nat.add_sub_of_le hspan
      refine ⟨pLo + i, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨by omega, hip⟩
    · intro m hm; simp only [Finset.mem_Icc] at hm
      have hadd : pLo + (m - pLo) = m := by omega
      rw [hadd]
      by_cases hc : isCand m = true
      · simp [hc]
      · simp [hc]
  have hboundR :
      ((∑ i ∈ Finset.range len, (if isCand (pLo + i) then 1000000 / (pLo + i) + 1 else 0) : ℕ) : ℝ) / 1000000 ≤
      (5 : ℝ) / 12 := by
    have hnat : 12 * ∑ i ∈ Finset.range len, (if isCand (pLo + i) then 1000000 / (pLo + i) + 1 else 0) ≤
        5 * 1000000 := by
      have hspec := upperSumAux_spec pLo len 0
      rw [Nat.zero_add] at hspec
      rw [← hspec]
      exact hbound
    have hreal : (12 : ℝ) *
        ((∑ i ∈ Finset.range len, (if isCand (pLo + i) then 1000000 / (pLo + i) + 1 else 0) : ℕ) : ℝ) ≤
        5 * 1000000 := by
      exact_mod_cast hnat
    linarith
  linarith

end OMA.Proof_OeisA53000_11000_22000

open Finset OMA.Proof_OeisA53000_11000_22000 in
theorem OMA.solution : OMA.R_OeisA53000_conjecture_R1_H2_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases h1 : n ≤ 12916
  · exact window 11000 12916 495 12422 (by omega) (by omega) (by omega) (by norm_num) bound_12916 n hlo h1
  · have hlo2 : 12916 < n := by omega
    by_cases h2 : n ≤ 14658
    · exact window 12916 14658 551 14108 (by omega) (by omega) (by omega) (by norm_num) bound_14658 n hlo2 h2
    · have hlo3 : 14658 < n := by omega
      by_cases h3 : n ≤ 16332
      · exact window 14658 16332 599 15734 (by omega) (by omega) (by omega) (by norm_num) bound_16332 n hlo3 h3
      · have hlo4 : 16332 < n := by omega
        by_cases h4 : n ≤ 18592
        · exact window 16332 18592 644 17949 (by omega) (by omega) (by omega) (by norm_num) bound_18592 n hlo4 h4
        · have hlo5 : 18592 < n := by omega
          by_cases h5 : n ≤ 21018
          · exact window 18592 21018 702 20317 (by omega) (by omega) (by omega) (by norm_num) bound_21018 n hlo5 h5
          · have hlo6 : 21018 < n := by omega
            exact window 21018 22000 762 21239 (by omega) (by omega) (by omega) (by norm_num) bound_22000 n hlo6 hhi
