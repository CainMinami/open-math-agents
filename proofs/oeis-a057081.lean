import OMAStatements.S_oeis_a057081
open OMA.S_oeis_a057081

/-!
The even Chebyshev subsequence satisfies a second-order recurrence. Its step-k
recurrence has coefficient c k = 7 * s k + 2. A quadratic invariant determines
the numerator needed to telescope the series.
-/

namespace OMA.P_oeis_a057081
open Polynomial Chebyshev

private lemma a_zero : a 0 = 1 := by simp [a]

private lemma a_one : a 1 = 10 := by
  norm_num [a, U_two, div_pow, Real.sq_sqrt]

private lemma a_rec (n : ℕ) : a (n+2) = 9 * a (n+1) - a n := by
  let u (i : ℤ) := (U ℝ i).eval (Real.sqrt 11 / 2)
  have r (i : ℤ) : u (i+2) = Real.sqrt 11 * u (i+1) - u i := by
    simp [u, U_add_two, mul_div_cancel₀]
  let i := 2 * (n : ℤ)
  have q : u (i+2+2) = 9 * u (i+2) - u i := by
    have h := r (i+1)
    rw [show i+1+2=i+2+1 by omega, show i+1+1=i+2 by omega] at h
    rw [r (i+2), h]
    linear_combination u (i+2) * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)) + r i
  unfold a
  rw [show 2 * (↑(n+2 : ℕ) : ℤ) = i+2+2 by unfold i; omega,
      show 2 * (↑(n+1 : ℕ) : ℤ) = i+2 by unfold i; omega]
  exact q

private noncomputable def c (k : ℕ) := 7 * s k + 2

private lemma cs (k : ℕ) : c (k+1) = c k + 7 * a k := by
  simp only [c, s, Finset.sum_range_succ]
  ring

private lemma step (k : ℕ) : a (k+1) = 8 * a k + c k := by
  induction k with
  | zero => norm_num [a_zero, a_one, c, s]
  | succ k ih => rw [a_rec, cs, ih]; ring

-- Step both endpoints away from their common midpoint.
private lemma spaced (k i : ℕ) : a i + a (i+2*k) = c k * a (i+k) := by
  induction k using Nat.twoStepInduction generalizing i with
  | zero => simp [c, s]; ring
  | one => norm_num [c, s, a_zero, a_rec]
  | more k h g =>
    have cc : c (k+2) = 9*c (k+1) - c k := by rw [cs (k+1), cs, step]; ring
    rw [cc]
    have p := g (i+1)
    have q := h (i+2)
    have t := a_rec (i+2*k+2)
    have r := a_rec i
    ring_nf at p q t r ⊢
    linear_combination 9*p - q + t + r

private lemma stride (k j : ℕ) :
    a (k*j) + a (k*(j+2)) = c k * a (k*(j+1)) := by
  rw [mul_add k j 2, mul_comm k 2, mul_add k j 1, mul_one]
  exact spaced _ _

private lemma invariant (k : ℕ) :
    a k ^ 2 - c k * a k + 1 = (c k+2) * s k := by
  suffices h : 7*a k^2 - 7*c k*a k + 11 - c k^2 = 0 by
    unfold c at *
    linarith
  induction k with
  | zero => norm_num [a_zero, c, s]
  | succ k ih => rw [cs,step]; linear_combination ih

private lemma a_casorati (k j : ℕ) :
    a (k*(j+1))^2 - a (k*j) * a (k*(j+2)) = (c k+2) * s k := by
  induction j with
  | zero =>
    have h := stride k 0
    simp only [mul_zero, zero_add, mul_one, a_zero] at h ⊢
    linear_combination invariant k - h
  | succ j ih =>
    linear_combination ih + a (k*(j+2)) * stride k j - a (k*(j+1)) * stride k (j+1)

private lemma growth (n : ℕ) : (8 : ℝ)^n ≤ a n ∧ 2 ≤ c n := by
  induction n with
  | zero => norm_num [c, s, a_zero]
  | succ n ih =>
    rw [pow_succ, cs, step]
    obtain ⟨h,g⟩ := ih
    constructor <;> linarith [show 0 < (8:ℝ)^n by positivity]

private lemma pos (n : ℕ) : 0 < a n :=
  lt_of_lt_of_le (by positivity) (growth n).1

private lemma term_eq (k j : ℕ) :
    term k (j+1) = (-1 : ℝ)^j *
        (1 / (a (k*j) + a (k*(j+1))) + 1 / (a (k*(j+1)) + a (k*(j+2)))) := by
  have hsum := stride k j
  have hcas := a_casorati k j
  have hx := pos (k*j)
  have hy := pos (k*(j+1))
  have hz := pos (k*(j+2))
  have hs : 0 < a (k*(j+1))^2 - s k := by
    have h : 0 ≤ s k := Finset.sum_nonneg fun i _ => (pos i).le
    nlinarith [(growth k).2, mul_pos hx hz]
  have hfrac :
      1 / ((a (k*(j+1))^2 - s k) / a (k*(j+1))) =
        1 / (a (k*j) + a (k*(j+1))) + 1 / (a (k*(j+1)) + a (k*(j+2))) := by
    field_simp
    linear_combination s k * hsum - a (k*(j+1)) * hcas
  rw [term, pow_succ, pow_succ, mul_neg_one, mul_neg_one, neg_neg, div_eq_mul_one_div, ← hfrac]
  congr 2
  field_simp

private lemma partial_sum_eq (k N : ℕ) :
    (∑ j ∈ Finset.range N, term k (j + 1)) =
      1 / (1 + a k) -
        (-1 : ℝ) ^ N /
          (a (k * N) + a (k * (N + 1))) := by
  induction N with
  | zero =>
    simp [a_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, term_eq k N]
    rw [show (-1 : ℝ) ^ (N + 1) = -(-1 : ℝ) ^ N by rw [pow_succ]; ring]
    ring

end OMA.P_oeis_a057081

open Filter OMA.P_oeis_a057081 in
theorem OMA.solution : type_of% @OMA.S_oeis_a057081.main := by
  intro k hk
  simp only [partial_sum_eq]
  have d : Tendsto (fun n => a (k*n) + a (k*(n+1))) atTop atTop := by
    refine tendsto_atTop_mono ?_ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<8))
    intro n
    have h : (8:ℝ)^n ≤ 8^(k*n) := pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left n hk)
    exact (h.trans (growth _).1).trans (le_add_of_nonneg_right (pos _).le)
  have rem : Tendsto (fun n => (-1:ℝ)^n / (a (k*n) + a (k*(n+1)))) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp [norm_div, norm_pow, Real.norm_eq_abs, abs_of_pos (add_pos (pos _) (pos _))]
    exact d.inv_tendsto_atTop
  simpa using tendsto_const_nhds.sub rem
