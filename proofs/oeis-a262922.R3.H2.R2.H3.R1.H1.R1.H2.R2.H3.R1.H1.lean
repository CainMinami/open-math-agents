import OMAReductions.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H2_R2_H3_R1
import Mathlib

/-! Lower bound on a common multiple in a short arithmetic progression. -/

open Finset OMA.S_oeis_a262922

private lemma progression {Z a t : ℕ} (ha : 0 < a) (n : ℕ)
    (h : ∀ i ≤ n, a+i*t ∣ Z) :
    (∏ i ∈ range (n+1), (a+i*t)) ∣ Z * t^n * n.factorial := by
  induction n generalizing a with
  | zero => simpa using h 0 le_rfl
  | succ n ih =>
    have u := ih ha (fun i hi => h i (by omega))
    have v := ih (show 0 < a+t by omega) (fun i hi => by
      rw [show a+t+i*t = a+(i+1)*t by ring]
      exact h _ (by omega))
    let P := ∏ i ∈ range (n+1+1), (a+i*t)
    have u' : P ∣ Z*t^n*n.factorial * (a+(n+1)*t) := by
      dsimp only [P]
      rw [prod_range_succ]
      exact mul_dvd_mul u (dvd_refl _)
    have v' : P ∣ Z*t^n*n.factorial * a := by
      dsimp only [P]
      rw [prod_range_succ' (fun i => a+i*t)]
      simp only [zero_mul, Nat.add_zero, show ∀ i : ℕ, a+(i+1)*t = a+t+i*t by intro i; ring]
      exact mul_dvd_mul v (dvd_refl _)
    rw [Nat.mul_add] at u'
    have w := (Nat.dvd_add_right v').mp u'
    rw [pow_succ, Nat.factorial_succ,
      show Z*(t^n*t)*((n+1)*n.factorial) = Z*t^n*n.factorial*((n+1)*t) by ring]
    exact w


private lemma lcmBound (n : ℕ) : n.lcmUpto ≤ 1024^n := by
  have hl := Chebyshev.psi_le_const_mul_self (x := (n:ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at hl
  have hp : (0:ℝ) < n.lcmUpto := by exact_mod_cast Nat.lcmUpto_pos n
  have h : (n.lcmUpto:ℝ) ≤ (1024:ℝ)^n := by
    apply (Real.log_le_log_iff hp (by positivity)).mp
    rw [show (1024:ℝ) = 2^10 by norm_num]
    rw [show (4:ℝ) = 2^2 by norm_num] at hl
    rw [Real.log_pow, Real.log_pow]
    rw [Real.log_pow] at hl
    norm_num at hl ⊢
    nlinarith [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) n)]
  exact_mod_cast h

private lemma lcmDiv {n m : ℕ} (hn : 0 < n) (h : n ≤ m) : n ∣ m.lcmUpto :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hn,h⟩)

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H2_R2_H3_R1.H1 := by
  intro t C ht
  let W := 1024^(2*C) * (4*t)^4
  refine ⟨W+2,?_⟩
  intro n hn a ha hu bad hsub hcard
  have hn' : 0 < n := by omega
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  by_contra hhbad
  have hf (i : ℕ) (hi : i < 4*n) (h : i ∉ bad) : ∃ x y : ℕ, x ≤ C*n ∧ y ≤ C*n ∧ a+i*t = x*y := by
    by_contra h'
    exact hhbad ⟨i,hi,h,h'⟩
  let Q := ∏ j ∈ bad, (a+j*t)
  let Z := (C*n).lcmUpto^2 * Q
  have hq : 0 < Q := Finset.prod_pos fun _ _ => by omega
  have hz : 0 < Z := Nat.mul_pos (pow_pos (Nat.lcmUpto_pos _) _) hq
  have all : ∀ i < 4*n, a+i*t ∣ Z := by
    intro i hi
    by_cases h : i ∈ bad
    · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => a+j*t) h) _
    obtain ⟨x,y,hx,hy,he⟩ := hf i hi h
    have hp : 0 < x*y := by omega
    rw [he]
    apply dvd_mul_of_dvd_left
    rw [sq]
    exact mul_dvd_mul (lcmDiv (Nat.pos_of_mul_pos_right hp) hx)
      (lcmDiv (Nat.pos_of_mul_pos_left hp) hy)
  have small : Q ≤ (n^3)^n := by
    refine (Finset.prod_le_pow_card bad _ (n^3) ?_).trans
      (Nat.pow_le_pow_right (by positivity) hcard)
    intro i hi
    have hh := Nat.mul_le_mul_right t (Finset.mem_range.mp (hsub hi)).le
    omega
  have main : (n^2)^(4*n) ≤ Z * t^(4*n) * (4*n)^(4*n) := by
    have h := progression (Z := Z) (t := t) ha' (4*n-1) (fun i hi => all i (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 4*n)] at h
    have hp := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hz (pow_pos ht _)) (Nat.factorial_pos _)) h
    calc
      _ = ∏ _i ∈ range (4*n), n^2 := by simp
      _ ≤ ∏ i ∈ range (4*n), (a+i*t) := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => by omega)
      _ ≤ _ := hp.trans (Nat.mul_le_mul
        (Nat.mul_le_mul_left Z (Nat.pow_le_pow_right ht (by omega)))
        ((Nat.factorial_le_pow _).trans (by gcongr <;> omega)))
  have hup : Z ≤ ((1024^(2*C))^n)*(n^3)^n := by
    refine Nat.mul_le_mul ?_ small
    apply le_trans (Nat.pow_le_pow_left (lcmBound _) 2)
    rw [← pow_mul, ← pow_mul, show C*n*2 = 2*C*n by ring]
  have hx := main.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hup))
  have hr : (n^8)^n ≤ (W*n^7)^n := by
    dsimp [W]
    rw [show (n^8)^n = (n^2)^(4*n) by rw [← pow_mul, ← pow_mul, show 8*n = 2*(4*n) by ring]]
    apply hx.trans
    rw [pow_mul t 4 n, pow_mul (4*n) 4 n, ← mul_pow, ← mul_pow, ← mul_pow]
    exact le_of_eq (congrArg (fun z : ℕ => z^n) (by ring))
  have hh : W*n^7 < n^8 := by
    rw [show n^8 = n*n^7 by ring]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  exact (not_lt_of_ge hr) (Nat.pow_lt_pow_left hh hn'.ne')
