import OMAStatements.S_mo_235369_c2

open Polynomial OMA.S_mo_235369_c2

noncomputable section
namespace ShiftedHermite

/-- Extend a prescribed sequence of monomial values linearly. -/
private def L (w : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  lsum fun j => LinearMap.mul ℝ ℝ (w j)

private lemma L_mono (w : ℕ → ℝ) (j : ℕ) (a : ℝ) :
    L w (monomial j a) = w j * a := by
  rw [L, lsum_apply, sum_monomial_index]
  · rfl
  · exact map_zero _

private lemma L_C (w : ℕ → ℝ) (a : ℝ) (p : ℝ[X]) :
    L w (C a * p) = a * L w p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

private lemma moment_step (j : ℕ) :
    2 * moment (j + 2) = ((j : ℝ) + 1) * moment j := by
  unfold moment
  rw [show (j + 2) % 2 = j % 2 by omega, show (j + 2) / 2 = j / 2 + 1 by omega,
    show j + 2 - 1 = j + 1 by omega, Nat.doubleFactorial_add_one]
  split
  · push_cast
    rw [pow_succ]
    ring
  · ring

/-- Algebraic Gaussian integration by parts. -/
private lemma gaussian (p : ℝ[X]) :
    L moment (derivative p) = 2 * L moment (X * p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, mul_add, map_add, hp, hq, mul_add]
  | monomial j a =>
    rw [X_mul_monomial, L_mono, ← mul_assoc]
    cases j with
    | zero => simp [moment]
    | succ j => rw [derivative_monomial_succ, L_mono, moment_step]; ring

private lemma primitive (x : ℝ) (p : ℝ[X]) :
    L (fun j => coord x (j + 1)) (derivative p) = p.eval x - L moment p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, eval_add, map_add]
    ring
  | monomial j a =>
    rw [eval_monomial, L_mono]
    cases j with
    | zero => simp [moment, Nat.doubleFactorial]
    | succ j =>
      rw [derivative_monomial_succ, L_mono, coord]
      have h : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp

private lemma ladder (k : ℕ) :
    H (k + 1) = C 2 * (X * H k) - derivative (H k) ∧
    derivative (H (k + 1)) = C (2 * ((k : ℝ) + 1)) * H k := by
  induction k with
  | zero => simp [H]
  | succ k ih =>
    constructor
    · rw [H, ih.2]
    · rw [H, map_sub, derivative_C_mul, derivative_mul, derivative_X,
        derivative_C_mul, ih.2]
      simp only [Nat.cast_succ, map_mul, map_add, map_one]
      rw [ih.1]
      ring

private lemma centered (k : ℕ) (x : ℝ) :
    2 * ((k : ℝ) + 1) * L (fun j => coord x (j + 1)) (H k) =
      (H (k + 1)).eval x := by
  have hz : L moment (H (k + 1)) = 0 := by
    rw [(ladder k).1, map_sub, L_C, gaussian, sub_self]
  rw [← L_C, ← (ladder k).2, primitive, hz, sub_zero]

private lemma H_degree (k : ℕ) : (H k).natDegree ≤ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [H]
  | one => rw [H]; exact (natDegree_C_mul_le ..).trans natDegree_X_le
  | more k h₀ h₁ =>
    rw [H]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans ?_)
      rw [natDegree_X]
      omega
    · exact (natDegree_C_mul_le ..).trans (by omega)

variable (n : ℕ) (x y : ℝ)

private lemma shift_pow (j : ℕ) (i : Fin (n + 2)) (hi : 0 < i.val)
    (hj : i.val + j < n + 2) :
    ((T n y ^ j) (fun t => coord x t.val)) i = coord x (i.val + j) := by
  induction j generalizing i with
  | zero => simp only [pow_zero, Module.End.one_apply, Nat.add_zero]
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    have h : i.val + 1 < n + 2 := by omega
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, if_neg (ne_of_gt hi),
      zero_add, dif_pos h]
    rw [show i.val + j.succ = i.val + 1 + j by omega]
    exact ih ⟨i.val + 1, h⟩ (by simp) (by simp; omega)

private lemma scalar_apply (p : ℝ[X]) (a : ℝ) (v : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    aeval (T n y) (C a * p) v i = a * aeval (T n y) p v i := by
  rw [map_mul, aeval_C, ← Algebra.smul_def]
  rfl

/-- The second coordinate evaluates the centered primitive of any polynomial
of degree at most n. Powers of the shift reach at most coordinate n+1. -/
private lemma second (p : ℝ[X]) (hp : p.natDegree ≤ n) :
    aeval (T n y) p (fun t => coord x t.val) 1 =
      L (fun j => coord x (j + 1)) p := by
  rw [p.as_sum_support_C_mul_X_pow, map_sum, LinearMap.sum_apply, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have h := (le_natDegree_of_mem_supp j hj).trans hp
  rw [scalar_apply, map_pow, aeval_X, C_mul_X_pow_eq_monomial, L_mono,
    shift_pow n x y j 1 (by simp) (by simp; omega)]
  simp [add_comm 1 j, mul_comm]

private lemma first (v : Fin (n + 2) → ℝ) : T n y v 0 = y * v 0 + v 1 := by
  simp [T, show (⟨1, by omega⟩ : Fin (n + 2)) = 1 by ext; simp]

private lemma B_step (k : ℕ) (hk : k + 1 ≤ n) :
    B n x y (H (k + 2)) =
      2 * (y * B n x y (H (k + 1)) + L (fun j => coord x (j + 1)) (H (k + 1))) -
        2 * ((k : ℝ) + 1) * B n x y (H k) := by
  unfold B
  rw [H, map_sub, LinearMap.sub_apply, Pi.sub_apply, scalar_apply, scalar_apply,
    map_mul, aeval_X, Module.End.mul_apply, first,
    second n x y _ ((H_degree _).trans hk)]

private lemma B_start : B n x y (H 1) = 2 * x ∧ B n x y (H 0) = 0 := by
  unfold B
  constructor
  · rw [H, scalar_apply, aeval_X, first]
    simp [coord, moment]
  · rw [H, map_one, Module.End.one_apply]
    rfl

/-- Telescope in a fixed ambient dimension, up to any degree m ≤ n. -/
private lemma telescope (m : ℕ) (hm : m ≤ n) :
    ∑ k ∈ Finset.range (m + 1), (H (k + 1)).eval x * (H k).eval y /
      (2 ^ (k + 1) * ((k + 1).factorial : ℝ)) =
    (B n x y (H (m + 1)) * (H m).eval y - B n x y (H m) * (H (m + 1)).eval y) /
      (2 ^ (m + 1) * (m.factorial : ℝ)) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one, (B_start n x y).1, (B_start n x y).2]
    simp [H]
  | succ k ih =>
    have hy : (H (k + 2)).eval y =
        2 * (y * (H (k + 1)).eval y) - 2 * ((k : ℝ) + 1) * (H k).eval y := by
      rw [H, eval_sub, eval_C_mul, eval_mul, eval_X, eval_C_mul]
    rw [Finset.sum_range_succ, ih (by omega), B_step n x y k hm, hy,
      ← centered (k + 1) x, Nat.factorial_succ (k + 1), Nat.factorial_succ k,
      pow_succ 2 (k + 1)]
    push_cast
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

end ShiftedHermite

theorem OMA.solution : type_of% @OMA.S_mo_235369_c2.main := by
  intro n x y
  exact ShiftedHermite.telescope n x y n le_rfl

end
