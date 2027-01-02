import OMAReductions.R_Erdos345_erdos_345_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
For every B in (600, 1200] take k = 1200. The divisors d of 1200 give exactly 16 primes d + 1,
all at most 1201, so the right side is 16. The left side is below exp (2.37) < 16: the rational
bound 2.37 < 4 log 2 = log 16 comes from Mathlib's decimal bounds on log 2, log 3, log 5.
-/

namespace LtsQ68E345

open Real

private def dset : Finset ℕ := {1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 20, 24, 25, 30, 40, 48, 50, 60, 75, 80, 100, 120, 150, 200, 240, 300, 400, 600, 1200}

private lemma b_or {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp_all

private lemma b_not {a : Bool} (h : (!a) = true) : a = false := by
  cases a <;> simp_all

private lemma b_decide {p : Prop} [Decidable p] (h : decide p = true) : p :=
  of_decide_eq_true h

private lemma all_true {α : Type} {p : α → Bool} : ∀ {l : List α},
    l.all p = true → ∀ a ∈ l, p a = true
  | [], _, _, hx => by simp at hx
  | a :: l, h, x, hx => by
    have h1 : p a = true ∧ l.all p = true := by
      cases ha : p a <;> cases hl : l.all p <;> simp_all
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1.1
    · exact all_true h1.2 x hx

set_option maxRecDepth 5000 in
private lemma dvd1200_mem {d : ℕ} (hd : d < 1201) (h : 1200 % d = 0) : d ∈ dset := by
  have key : (List.range 1201).all (fun e => (!(1200 % e == 0)) || decide (e ∈ dset)) = true := by
    decide
  have h1 := all_true key d (List.mem_range.mpr hd)
  rcases b_or h1 with h2 | h2
  · have hf := b_not h2
    rw [show (1200 % d == 0) = true from by simp [h]] at hf
    exact absurd hf (by decide)
  · exact b_decide h2

private lemma card_filter :
    ((Nat.primesLE (1200 + 1)).filter (fun p => p - 1 ∣ 1200)).card = 16 := by
  have hset : (Nat.primesLE (1200 + 1)).filter (fun p => p - 1 ∣ 1200) =
      ({2, 3, 5, 7, 11, 13, 17, 31, 41, 61, 101, 151, 241, 401, 601, 1201} : Finset ℕ) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hp1201, hprime⟩, hdiv⟩
      have hmem : (p - 1) ∈ dset :=
        dvd1200_mem (d := p - 1) (by omega) (Nat.dvd_iff_mod_eq_zero.mp hdiv)
      simp only [dset, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30
      · rw [show p = 2 by omega]; norm_num
      · rw [show p = 3 by omega]; norm_num
      · rw [show p = 4 by omega] at hprime; norm_num at hprime
      · rw [show p = 5 by omega]; norm_num
      · rw [show p = 6 by omega] at hprime; norm_num at hprime
      · rw [show p = 7 by omega]; norm_num
      · rw [show p = 9 by omega] at hprime; norm_num at hprime
      · rw [show p = 11 by omega]; norm_num
      · rw [show p = 13 by omega]; norm_num
      · rw [show p = 16 by omega] at hprime; norm_num at hprime
      · rw [show p = 17 by omega]; norm_num
      · rw [show p = 21 by omega] at hprime; norm_num at hprime
      · rw [show p = 25 by omega] at hprime; norm_num at hprime
      · rw [show p = 26 by omega] at hprime; norm_num at hprime
      · rw [show p = 31 by omega]; norm_num
      · rw [show p = 41 by omega]; norm_num
      · rw [show p = 49 by omega] at hprime; norm_num at hprime
      · rw [show p = 51 by omega] at hprime; norm_num at hprime
      · rw [show p = 61 by omega]; norm_num
      · rw [show p = 76 by omega] at hprime; norm_num at hprime
      · rw [show p = 81 by omega] at hprime; norm_num at hprime
      · rw [show p = 101 by omega]; norm_num
      · rw [show p = 121 by omega] at hprime; norm_num at hprime
      · rw [show p = 151 by omega]; norm_num
      · rw [show p = 201 by omega] at hprime; norm_num at hprime
      · rw [show p = 241 by omega]; norm_num
      · rw [show p = 301 by omega] at hprime; norm_num at hprime
      · rw [show p = 401 by omega]; norm_num
      · rw [show p = 601 by omega]; norm_num
      · rw [show p = 1201 by omega]; norm_num
    · intro hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
  rw [hset]
  decide

private lemma log1200_eq : Real.log 1200 = 4 * Real.log 2 + Real.log 3 + 2 * Real.log 5 := by
  rw [show (1200 : ℝ) = 2 ^ 4 * 3 * 5 ^ 2 by norm_num]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  push_cast
  ring

private lemma exp_bound :
    Real.exp ((23 / 50 : ℝ) * Real.log 1200 / Real.log (Real.log 1200)) < 16 := by
  have hL : (7.09 : ℝ) < Real.log 1200 := by
    rw [log1200_eq]; linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
  have hU : Real.log 1200 < 7.10 := by
    rw [log1200_eq]; linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  have hpos : (0 : ℝ) < Real.log 1200 := by linarith
  have hloglo : Real.log 4 < Real.log (Real.log 1200) :=
    Real.log_lt_log (by norm_num) (by linarith)
  have hl4 : (1.38 : ℝ) < Real.log 4 := by
    rw [Real.log_four_eq]; linarith [Real.log_two_gt_d9]
  have hl16 : (2.37 : ℝ) < Real.log 16 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9]
  have hx : (23 / 50 : ℝ) * Real.log 1200 / Real.log (Real.log 1200) < 2.37 := by
    rw [div_lt_iff₀ (by linarith)]
    have h2 : (3.27 : ℝ) < 2.37 * Real.log (Real.log 1200) := by linarith [hl4, hloglo]
    have h3 : (23 / 50 : ℝ) * Real.log 1200 < 3.266 := by linarith [hU]
    linarith
  calc Real.exp ((23 / 50 : ℝ) * Real.log 1200 / Real.log (Real.log 1200))
      < Real.exp (Real.log 16) := Real.exp_lt_exp.mpr (hx.trans hl16)
    _ = 16 := Real.exp_log (by norm_num)

end LtsQ68E345

open LtsQ68E345 in
theorem OMA.solution :
    OMA.R_Erdos345_erdos_345_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro B hlo hhi
  refine ⟨1200, hhi, ?_⟩
  have hc := card_filter
  rw [hc]
  have h16 : ((16 : ℕ) : ℝ) = 16 := by norm_num
  rw [h16]
  exact exp_bound
