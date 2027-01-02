import OMAReductions.R_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Quarter sums for odd moduli from 1381 to 2759

Maintain numerator and denominator residues with a single pass
through the coprime indices. The only possible zero numerator
occurs at 2651. The divisor 241 is certified separately using
the even Euler recurrence and factorial quotients.
-/

open OMA.S_oeis_a198245 Finset

private def scan (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | k+1 =>
    let r := scan n k
    let a := k+1
    if Nat.gcd a n = 1 then
      ((r.1 * (a*a) + r.2) % n, (r.2 * (a*a)) % n)
    else r

private def check (i : ℕ) : Bool :=
  let n := 1381 + 2*i
  (scan n (n/4)).1 % n != 0 || n == 2651

private lemma scan_spec (n k : ℕ) :
    ((scan n k).1 : ZMod n) = (scan n k).2 *
      ∑ j ∈ (Icc 1 k).filter (fun j => j.Coprime n), ((j : ZMod n)⁻¹)^2 := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    rw [sum_filter, sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    rw [sum_filter] at ih
    by_cases h : (k+1).Coprime n
    · have hu := ZMod.coe_mul_inv_eq_one _ h
      rw [if_pos h, scan]
      simp only [if_pos (show Nat.gcd (k+1) n = 1 from h), ZMod.natCast_mod,
        Nat.cast_add, Nat.cast_mul, Nat.cast_one, ih]
      push_cast at hu
      have hsq : ((k:ZMod n)+1)^2 * ((k:ZMod n)+1)⁻¹ ^ 2 = 1 := by
        rw [← mul_pow,hu,one_pow]
      linear_combination -((scan n k).2 : ZMod n) * hsq
    · rw [if_neg h,add_zero, scan]
      simp only [if_neg (show Nat.gcd (k+1) n ≠ 1 from h)]
      exact ih

private def addTerms (t : List ℤ) (r : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 =>
    addTerms t r j +
      ((r.factorial / ((2*j).factorial * (r-2*j).factorial) : ℕ) : ℤ) * t.getD j 0

private theorem terms_spec (t : List ℤ) (r k : ℕ) (h : 2*k ≤ r) :
    addTerms t r k = ∑ j ∈ range k, (r.choose (2*j) : ℤ) * t.getD j 0 := by
  induction k with
  | zero => simp [addTerms]
  | succ k ih =>
    rw [addTerms,sum_range_succ,ih (by omega),Nat.choose_eq_factorial_div_factorial
      (by omega : 2*k ≤ r)]

private def evalTable : ℕ → List ℤ
  | 0 => [1]
  | k+1 => let t := evalTable k; t ++ [-addTerms t (2*(k+1)) (k+1)]

private theorem fast_eq (k : ℕ) : eulerTable k = evalTable k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [eulerTable, evalTable, ih]
    rw [terms_spec _ _ _ le_rfl]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 3500000 in
private theorem euler241 : (241:ℤ) ∣ eulerE 119 := by
  rw [eulerE,fast_eq]
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private lemma ck0 : ∀ j < 46, check (0+j) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private lemma ck1 : ∀ j < 46, check (46+j) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private lemma ck2 : ∀ j < 46, check (92+j) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private lemma ck3 : ∀ j < 46, check (138+j) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private lemma ck4 : ∀ j < 46, check (184+j) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private lemma ck5 : ∀ j < 46, check (230+j) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private lemma ck6 : ∀ j < 46, check (276+j) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private lemma ck7 : ∀ j < 46, check (322+j) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private lemma ck8 : ∀ j < 46, check (368+j) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private lemma ck9 : ∀ j < 46, check (414+j) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private lemma ck10 : ∀ j < 46, check (460+j) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private lemma ck11 : ∀ j < 46, check (506+j) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private lemma ck12 : ∀ j < 46, check (552+j) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private lemma ck13 : ∀ j < 46, check (598+j) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private lemma ck14 : ∀ j < 46, check (644+j) = true := by decide +kernel

set_option maxHeartbeats 900000 in
private theorem doneAll (i : ℕ) (hi : i < 690) : check i = true := by
  by_cases h : i < 46
  · exact (show 0+(i-0) = i by omega) ▸ ck0 (i-0) (by omega)
  by_cases h : i < 92
  · exact (show 46+(i-46) = i by omega) ▸ ck1 (i-46) (by omega)
  by_cases h : i < 138
  · exact (show 92+(i-92) = i by omega) ▸ ck2 (i-92) (by omega)
  by_cases h : i < 184
  · exact (show 138+(i-138) = i by omega) ▸ ck3 (i-138) (by omega)
  by_cases h : i < 230
  · exact (show 184+(i-184) = i by omega) ▸ ck4 (i-184) (by omega)
  by_cases h : i < 276
  · exact (show 230+(i-230) = i by omega) ▸ ck5 (i-230) (by omega)
  by_cases h : i < 322
  · exact (show 276+(i-276) = i by omega) ▸ ck6 (i-276) (by omega)
  by_cases h : i < 368
  · exact (show 322+(i-322) = i by omega) ▸ ck7 (i-322) (by omega)
  by_cases h : i < 414
  · exact (show 368+(i-368) = i by omega) ▸ ck8 (i-368) (by omega)
  by_cases h : i < 460
  · exact (show 414+(i-414) = i by omega) ▸ ck9 (i-414) (by omega)
  by_cases h : i < 506
  · exact (show 460+(i-460) = i by omega) ▸ ck10 (i-460) (by omega)
  by_cases h : i < 552
  · exact (show 506+(i-506) = i by omega) ▸ ck11 (i-506) (by omega)
  by_cases h : i < 598
  · exact (show 552+(i-552) = i by omega) ▸ ck12 (i-552) (by omega)
  by_cases h : i < 644
  · exact (show 598+(i-598) = i by omega) ▸ ck13 (i-598) (by omega)
  exact (show 644+(i-644) = i by omega) ▸ ck14 (i-644) (by omega)

theorem OMA.solution : OMA.R_oeis_a198245_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hn hsum
  have hz := scan_spec n (n/4)
  rw [hsum, mul_zero, ZMod.natCast_eq_zero_iff] at hz
  let i := (n-1381)/2
  have ni : 1381+2*i = n := by obtain ⟨w,hw⟩ := hn; unfold i; omega
  have hi : i < 690 := by omega
  have ck := doneAll i hi
  unfold check at ck
  rw [ni] at ck
  have e : n = 2651 := by simpa [Nat.mod_eq_zero_of_dvd hz] using ck
  exact ⟨241, by norm_num, by decide, by rw [e]; decide, euler241⟩
