import OMAStatements.S_mo_509842_c2
open Finset AddChar ZMod
open scoped ComplexConjugate

namespace Bilinear
variable {D : ℕ} [NeZero D]

lemma groupSum (L : ℕ) (f : ℕ → ZMod D) (g : ZMod D → ℂ) :
    ∑ i ∈ range L, g (f i) =
    ∑ r, ((((range L).filter fun i => f i = r).card : ℝ) : ℂ) * g r := by
  simp only [Complex.ofReal_natCast, ← nsmul_eq_mul, ← sum_const, sum_filter]
  rw [sum_comm (s := univ)]
  simp

lemma orth (t : ZMod D) :
    ∑ x : ZMod D, stdAddChar (t * x) = if t = 0 then (D : ℂ) else 0 := by
  split_ifs with h
  · simp [h, map_zero_eq_one, ZMod.card]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar D h)

lemma moment (b : ZMod D → ℝ) :
    ∑ x : ZMod D, ‖∑ y, (b y : ℂ) * stdAddChar (y * x)‖ ^ 2 =
    (D : ℝ) * ∑ y, b y ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow, ← Complex.mul_conj', map_sum, map_mul, Complex.conj_ofReal,
    ← AddChar.map_neg_eq_conj, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  have h (z x : ZMod D) :
      (b y : ℂ) * stdAddChar (y * x) * ((b z : ℂ) * stdAddChar (-(z * x))) =
      (b y : ℂ) * b z * stdAddChar ((y - z) * x) := by
    rw [sub_mul, sub_eq_add_neg, map_add_eq_mul]
    ring
  simp only [h, ← mul_sum, orth, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq,
    mem_univ, if_true]
  ring
end Bilinear

open Bilinear in
theorem OMA.solution : type_of% @OMA.S_mo_509842_c2.main := by
  intro P D M N inst A B
  let f : ℕ → ZMod D := fun n => ((P.eval (n : ℤ) : ℤ) : ZMod D)
  let F : ZMod D → ℂ := fun x => ∑ y, (B y : ℂ) * stdAddChar (y * x)
  have phase (m n : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * ((P.eval (n : ℤ) : ℤ) : ℂ)) /
        (D : ℂ)) = stdAddChar (f n * (m : ZMod D)) := by
    rw [mul_comm (f n)]
    simpa [f] using (ZMod.stdAddChar_coe (N := D) ((m : ℤ) * P.eval (n : ℤ))).symm
  simp only [phase]
  have row (m : ℕ) : ∑ n ∈ range N, stdAddChar (f n * (m : ZMod D)) = F m :=
    groupSum N f (fun y => stdAddChar (y * (m : ZMod D)))
  simp only [row]
  rw [groupSum M (fun m : ℕ => (m : ZMod D)) F]
  change ‖∑ x, (A x : ℂ) * F x‖ ^ 2 ≤ _
  have bound : ‖∑ x, (A x : ℂ) * F x‖ ≤ ∑ x, A x * ‖F x‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ A x by
      dsimp [A]
      positivity)]
  refine (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans ?_
  rw [← moment B]
  exact sum_mul_sq_le_sq_mul_sq univ A (fun x => ‖F x‖)
