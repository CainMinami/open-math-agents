import OMAReductions.R_mo_256498_R3_H1_R1
import Mathlib

-- Step mo-256498.R3.H1.R1.H1
-- Credit: @qwe75983 with OpenAI Codex
/-!
# Polynomiality of the orbit product

For each positive d, count the factors with exponent divisible by d,
taking numerator minus denominator. Sum over the smallest coordinate
i of a sorted triple i ≤ j ≤ k first. The differences telescope,
leaving just the two exponents k+2+2j and k+1+j.

The rows k < d have explicit values, so their prefix sums have a closed
form with floor divisions, which is nonnegative. A shift of k by d
adds a full block, and the full blocks alternate between 1 and -1 for even d
and vanish for odd d. Factoring X^n - 1 into cyclotomic polynomials turns
these inequalities into divisibility.

This addresses the polynomiality step of @minimumnz's reduction.
-/

namespace Tri
open Finset Polynomial

def pulse (d u : ℕ) : ℤ := if d ∣ u then 1 else 0

def stepVal (d k j : ℕ) := pulse d (j+1+j+k+1) - pulse d (0+j+k+1)

def row (d k : ℕ) := ∑ j ∈ range (k+1), stepVal d k j

theorem shift (d k j a b : ℕ) : stepVal d (a*d+k) (b*d+j) = stepVal d k j := by
  have p (u c) : pulse d (u+c*d) = pulse d u := by simp [pulse, Nat.dvd_add_left]
  rw [stepVal, stepVal, ← p (j+1+j+k+1) (a+2*b), ← p (0+j+k+1) (a+b)]
  ring_nf

theorem pulse_under {d u : ℕ} (pos : 0 < u) (small : u < 3*d) :
    pulse d u = if u = d ∨ u = 2*d then 1 else 0 := by
  refine if_congr ⟨?_, by rintro (rfl|rfl) <;> simp⟩ rfl rfl
  rintro ⟨k, rfl⟩
  have : k < 3 := Nat.lt_of_mul_lt_mul_left (a := d) (by omega)
  interval_cases k <;> omega

theorem blockSum {d k l : ℕ} (hk : k < d) (hl : l ≤ d) :
    (∑ j ∈ range l, stepVal d k j) =
     (if d ≤ k+2*l ∧ k%2 = d%2 then 1 else 0) +
     (if 2*d ≤ k+2*l ∧ k%2 = 0 then 1 else 0) -
     (if d ≤ k+l then 1 else 0) := by
  simp only [stepVal, sum_sub_distrib]
  congr 1 <;> induction l <;> simp (disch := omega) only [sum_range_succ, sum_range_zero, pulse_under, *] <;> split_ifs <;> omega

theorem count {P : ℕ → Prop} [DecidablePred P] {x s : ℕ} (h : ∀ k, P k ↔ x ≤ k ∧ (k+s)%2 = 1)
    (m : ℕ) : (∑ k ∈ range m, if P k then (1:ℤ) else 0) = ↑((m+s)/2 - (x+s)/2) := by
  induction m with
  | zero => simp; omega
  | succ n ih => rw [sum_range_succ, ih]; simp only [h]; split <;> omega

theorem prefixCount {d m : ℕ} (le : m ≤ d) : 0 ≤ ∑ k ∈ range m, row d k := by
  rw [sum_congr rfl fun k hk => show row d k = _ from
      blockSum ((mem_range.mp hk).trans_le le) ((mem_range.mp hk).trans_le le),
    sum_sub_distrib, sum_add_distrib,
    count (x := d/3) (s := d+1), count (x := 2*d/3) (s := 1), sum_boole,
    show {k ∈ range m | d ≤ k+(k+1)} = Ico (d/2) m by ext; simp; omega, Nat.card_Ico]
  all_goals intros; omega

theorem allCount {d : ℕ} (hd : 0 < d) (m : ℕ) : 0 ≤ ∑ k ∈ range m, row d k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases le_total m d with le | le
    · exact prefixCount le
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le le
    have add (k) : row d (d+k) = (∑ j ∈ range d, stepVal d k j) + row d k := by
      rw [row, Nat.add_assoc, sum_range_add]
      congr 1 <;> refine sum_congr rfl fun j _ => ?_
      exacts [by simpa using shift d k j 1 0, by simpa using shift d k j 1 1]
    have full (n) : ∑ k ∈ range n, ∑ j ∈ range d, stepVal d k j =
        if d%2 = 0 ∧ n%2 = 1 then 1 else 0 := by
      induction n with
      | zero => simp
      | succ n ih =>
        have e (j) : stepVal d n j = stepVal d (n%d) j := by
          simpa [Nat.div_add_mod'] using shift d (n%d) j (n/d) 0
        have := @Nat.mod_mod_of_dvd 2 d n
        rw [sum_range_succ, ih, sum_congr rfl fun j _ => e j, blockSum (Nat.mod_lt _ hd) le_rfl]
        split_ifs <;> omega
    simp only [sum_range_add, add, sum_add_distrib, full]
    exact add_nonneg (prefixCount le_rfl) (add_nonneg (by positivity) (ih c (by omega)))

theorem factor {ι : Type} {_ : Fintype ι} (n : ι → ℕ) (b : ℕ) (pos : ∀ i, 0 < n i)
    (ub : ∀ i, n i < b) :
    (∏ i, (X ^ n i - 1 : ℤ[X])) = ∏ d ∈ range b, cyclotomic d ℤ ^ #{i | d ∣ n i} := by
  simp_rw [← prod_const, prod_filter]
  rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_filter, ← prod_cyclotomic_eq_X_pow_sub_one (pos i)]
  congr 1
  ext d
  simpa [(pos i).ne'] using fun h => (Nat.le_of_dvd (pos i) h).trans_lt (ub i)

end Tri

open Tri Finset Polynomial OMA.S_mo_256498 in
theorem OMA.solution : OMA.R_mo_256498_R3_H1_R1.H1 :=
  fun m _ => by
  simp only [← neg_sub (X ^ _) (1:ℤ[X]), prod_neg]
  have b (p : Orbit m) : orbitIndex p + 1 < 3*m+3 := by unfold orbitIndex; omega
  rw [factor orbitIndex _ (fun _ => Nat.succ_pos _) (fun p => (Nat.lt_succ_self _).trans (b p)),
    factor (fun p => orbitIndex p + 1) _ (fun _ => Nat.succ_pos _) b]
  refine mul_dvd_mul_left _ (prod_dvd_prod_of_dvd _ _ fun d _ => pow_dvd_pow _ ?_)
  rcases d.eq_zero_or_pos with rfl | hd
  · simp [orbitIndex]
  rw [← Nat.cast_le (α := ℤ), ← sub_nonneg, ← sum_boole, ← sum_boole, ← sum_sub_distrib]
  refine (allCount hd m).trans_eq ?_
  have t (j k) := sum_range_sub (fun i => pulse d (i+j+k+1)) (j+1)
  simp only [row, stepVal, ← t, sum_sigma']
  refine sum_bij' (fun x h => ⟨(⟨x.2.2, ?_⟩, ⟨x.2.1, ?_⟩, ⟨x.1, ?_⟩), ?_⟩)
    (fun p _ => ⟨p.1.2.2, p.1.2.1, p.1.1⟩) (fun _ _ => by simp)
    (fun p _ => by simpa [Nat.lt_succ_iff] using And.symm p.2)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => by
      simp only [pulse, orbitIndex, add_right_comm _ 1]
      congr
  all_goals (simp at h ⊢; omega)
