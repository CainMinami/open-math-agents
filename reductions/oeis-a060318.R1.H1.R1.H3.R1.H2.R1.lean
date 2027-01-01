import OMAReductions.R_oeis_a060318_R1_H1_R1_H3_R1

/-!
-- Credit: @djinyus
-- Source: https://oeis.org/A060318

Ternary digit sums above the eleven positions already sieved. The two
sufficient estimates are conjectural. We also bound their separate exceptional
sets among *all* blocks, without assuming the powers sample blocks uniformly.
-/

namespace OMA.R_oeis_a060318_R1_H1_R1_H3_R1_H2_R1

open Finset

private lemma digit_step (q r : ℕ) (hr : r < 3) :
    (Nat.digits 3 (3*q+r)).sum = (Nat.digits 3 q).sum + r := by
  by_cases h : r = 0 ∧ q = 0
  · simp [h.1,h.2]
  rw [Nat.add_comm (3*q), Nat.digits_add 3 (by decide) r q hr (by omega)]
  simp [Nat.add_comm]

private lemma tail_avoids {n : ℕ} (h : 2 ∉ Nat.digits 3 n) (i : ℕ) :
    2 ∉ Nat.digits 3 (n / 3^i) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    by_cases hz : n / 3^i = 0
    · simp [hz]
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) hz] at ih
    exact fun ht => ih (List.mem_cons_of_mem _ ht)

/-- Doubling a ternary word on {0,1} is carry-free. -/
theorem double_sum (n : ℕ) (h : 2 ∉ Nat.digits 3 n) :
    (Nat.digits 3 (2*n)).sum = 2 * (Nat.digits 3 n).sum := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn]
    have hc := Nat.digits_eq_cons_digits_div (by decide : 1 < 3) hn
    rw [hc] at h
    have hr : n%3 ≠ 2 := fun e => h (List.mem_cons.mpr (Or.inl e.symm))
    have step := ih (n/3) (by omega) (fun ht => h (List.mem_cons_of_mem _ ht))
    rw [hc, List.sum_cons, show 2*n = 3*(2*(n/3)) + 2*(n%3) by omega,
      digit_step _ _ (by omega), step]
    omega

private lemma triple_sum (f : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ range (m*3), f i =
      ∑ i ∈ range m, (f (3*i) + f (3*i+1) + f (3*i+2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, show m*3+3 = m*3+2+1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    ring_nf

private lemma digit_bound (l x : ℕ) (hx : x < 3^l) :
    (Nat.digits 3 x).sum ≤ 2*l := by
  induction l generalizing x with
  | zero => simp at hx; simp [show x = 0 by omega]
  | succ l ih =>
    rw [pow_succ] at hx
    have h := ih (x/3) (by omega)
    have e := digit_step (x/3) (x%3) (by omega)
    rw [show 3*(x/3)+x%3 = x by omega] at e
    omega

/-- Two generating-function evaluations, one for each tail. Each digit contributes
a weight chosen from 1, 2, 4 in increasing or decreasing order. -/
theorem moments (l : ℕ) (upper : Bool) :
    (∑ x ∈ range (3^l),
      2 ^ (if upper then (Nat.digits 3 x).sum else 2*l - (Nat.digits 3 x).sum)) =
      (7 : ℕ)^l := by
  induction l with
  | zero => cases upper <;> simp
  | succ l ih =>
    rw [pow_succ 3, triple_sum, pow_succ 7, ← ih, sum_mul]
    apply sum_congr rfl
    intro x hx
    have h := digit_bound l x (mem_range.mp hx)
    have h0 := digit_step x 0 (by decide)
    simp only [Nat.add_zero] at h0
    rw [h0, digit_step x 1 (by decide), digit_step x 2 (by decide)]
    cases upper
    · simp only [Bool.false_eq_true, if_false]
      rw [show 2*(l+1) - (Nat.digits 3 x).sum = (2*l - (Nat.digits 3 x).sum) + 2 by omega,
        show 2*(l+1) - ((Nat.digits 3 x).sum + 1) = (2*l - (Nat.digits 3 x).sum) + 1 by omega,
        show 2*(l+1) - ((Nat.digits 3 x).sum + 2) = 2*l - (Nat.digits 3 x).sum by omega,
        pow_add, pow_add]
      ring
    · simp only [if_true, pow_add]
      ring

/-- Either tail occupies at most (343/432)^k of all 3k-trit words. -/
theorem exceptional_count (k : ℕ) (upper : Bool) :
    16^k * ((range (27^k)).filter (fun x =>
      if upper then 4*k ≤ (Nat.digits 3 x).sum else (Nat.digits 3 x).sum ≤ 2*k)).card ≤
      343^k := by
  let S := (range (27^k)).filter (fun x =>
    if upper then 4*k ≤ (Nat.digits 3 x).sum else (Nat.digits 3 x).sum ≤ 2*k)
  let f := fun x => (2 : ℕ) ^
    (if upper then (Nat.digits 3 x).sum else 2*(3*k) - (Nat.digits 3 x).sum)
  calc
    _ = ∑ _x ∈ S, (2:ℕ)^(4*k) := by
      rw [sum_const, smul_eq_mul, pow_mul, Nat.mul_comm]
      rfl
    _ ≤ ∑ x ∈ S, f x := by
      apply sum_le_sum
      intro x hx
      have hh := (mem_filter.mp hx).2
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      split <;> split at hh <;> first | omega | contradiction
    _ ≤ ∑ x ∈ range (27^k), f x :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      have e := moments (3*k) upper
      rw [pow_mul 3, pow_mul 7] at e
      exact e

/-- Lower-tail exclusion for the prefix after dropping the eleven low trits.
The width is rounded up to a multiple of three to accommodate a doubling. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 157 ≤ n →
    let a := (2^n - 1) / 3^11
    let k := ((Nat.digits 3 (2*a)).length + 2) / 3
    2*k < (Nat.digits 3 a).sum

/-- Upper-tail exclusion for twice the same prefix. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 157 ≤ n →
    let a := (2^n - 1) / 3^11
    let k := ((Nat.digits 3 (2*a)).length + 2) / 3
    (Nat.digits 3 (2*a)).sum < 4*k

theorem main : H1 → H2 → OMA.R_oeis_a060318_R1_H1_R1_H3_R1.H2 := by
  intro low high n hn _ _ hres
  have large : 157 ≤ n := by
    let A : List ℕ := [157,5017,5989,7933,8905,22513,23485,25429,26401,31261,32233,34177,35149,35635,38551,44383,47299,61879,64795,70627,73543,75973,78889,84721,87637,102217,105133,110965,113881,114367,115339,117283,1619,3077,6479,7937,10853,12311,16199,21059,25433,27863,32237,37097,40985,42443,45359,46817,50219,51677,55565,59939,64799,71603,72089,84725,85211,86183,86669,99305,99791,106595,111455,115829,1151,3581,5039,9413,9899,14273,18161,21563,22535,25937,29825,34199,34685,39059,40517,42947,47321,48779,53639,61901,65303,73565,75509,78425,83771,86687,88631,96893,100295,108557,113417,114875,1171,6517,8461,10891,14293,17209,22555,26929,30331,37135,40537,44911,50257,53173,56575,59005,60949,66295,71155,75043,76501,84277,85249,87193,92539,93025,98371,100315,101287,109063,110521,114409,2159,6533,7019,15281,16739,19655,20141,21113,21599,29861,34235,34721,45899,46385,50759,59021,59507,60479,60965,63881,65339,73601,74087,78461,80891,90125,94013,95471,103247,104705,108593,117827,5575,9949,12865,13837,18697,21613,22585,24043,32791,36193,39109,44941,47857,50287,52231,59035,60979,63409,66325,72157,75073,78475,87223,88681,89653,92569,97429,98401,101317,105691,114439,114925,3149,7037,11897,16271,17729,20159,21617,25991,30851,34739,39113,42515,46403,50777,52721,55637,59525,63899,65357,65843,77507,78479,90143,90629,92087,96461,100349,103265,105209,109583,113471,116873,9499,10471,12415,13387,18247,19219,21163,22135,23593,26509,32341,35257,49837,52753,58585,61501,61987,64903,70735,73651,88231,91147,96979,99895,101353,102325,104269,105241,110101,111073,113017,113989]
    have hmin : ∀ i ∈ A, 157 ≤ i := by unfold A; decide +kernel
    exact (hmin _ hres).trans (Nat.mod_le _ _)
  let a := (2^n - 1) / 3^11
  let k := ((Nat.digits 3 (2*a)).length + 2) / 3
  have hl : 2*k < (Nat.digits 3 a).sum := low n hn large
  have hu : (Nat.digits 3 (2*a)).sum < 4*k := high n hn large
  by_contra h
  have e := double_sum a (tail_avoids h 11)
  omega

end OMA.R_oeis_a060318_R1_H1_R1_H3_R1_H2_R1
