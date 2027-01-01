import OMAStatements.S_mo_462200_c2

noncomputable section
open MeasureTheory Real OMA.S_mo_462200_c2
namespace Modulated

/- Multiplication by D couples adjacent frequencies. At h = 1, q = 0,
   the packet supplies the second Gaussian factor in K. -/
def D (x : ℝ) := 4 - 2 * cos (2 * π * x)
def f (x : ℝ) := exp (-π * x^2) / D x

lemma lower (x : ℝ) : 1 ≤ D x := by
  unfold D
  linarith [cos_le_one (2 * π * x)]

lemma smooth : ContDiff ℝ ⊤ f := by
  unfold f
  apply ContDiff.div
  · fun_prop
  · unfold D
    fun_prop
  · intro x
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (lower x))

lemma decays : decay f := by
  refine ⟨exp π, π, exp_pos _, pi_pos, fun x => ?_⟩
  have hd : 0 < D x := lt_of_lt_of_le zero_lt_one (lower x)
  unfold f
  rw [abs_of_pos (by positivity), ← exp_add]
  refine (div_le_self (exp_pos _).le (lower x)).trans (exp_le_exp.mpr ?_)
  have hx : |x| ≤ 1 + x^2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  nlinarith [mul_le_mul_of_nonneg_left hx pi_pos.le]

def W (p x : ℝ) := Complex.exp (↑(-2 * π * p * x : ℝ) * Complex.I)
def K (p x : ℝ) := W p x * (↑(exp (-(2 * π) * x^2) / D x) : ℂ)
def A (p : ℝ) := (∫ x : ℝ, K p x).re

lemma intK (p : ℝ) : Integrable (K p) := by
  apply (integrable_exp_neg_mul_sq (show 0 < 2 * π by positivity)).mono'
  · have hd : ∀ x, D x ≠ 0 := fun x => ne_of_gt (lt_of_lt_of_le zero_lt_one (lower x))
    unfold K W
    have : Continuous D := by unfold D; fun_prop
    exact (by fun_prop : Continuous (fun x : ℝ =>
      Complex.exp (↑(-2 * π * p * x : ℝ) * Complex.I) *
      (↑(exp (-(2 * π) * x^2) / D x) : ℂ))).aestronglyMeasurable
  · filter_upwards with x
    have hd : 0 < D x := lt_of_lt_of_le zero_lt_one (lower x)
    rw [K, W, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact div_le_self (exp_pos _).le (lower x)

lemma gauss (t : ℝ) :
    0 < (∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * x) *
      Complex.exp (-(↑(2 * π : ℝ) : ℂ) * x^2)).re := by
  have hb : 0 < 2 * π := by positivity
  rw [fourierIntegral_gaussian (by simpa using hb : 0 < (↑(2 * π : ℝ) : ℂ).re)]
  have e : (↑((π / (2 * π)) ^ (1 / 2 : ℝ) * exp (-t^2 / (4 * (2 * π)))) : ℂ) =
      ((π : ℂ) / ↑(2 * π : ℝ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(t : ℂ)^2 / (4 * ↑(2 * π : ℝ))) := by
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
    push_cast
    rfl
  rw [← e, Complex.ofReal_re]
  positivity

lemma shift (p x : ℝ) :
    4 * K p x - K (p-1) x - K (p+1) x =
    Complex.exp (Complex.I * (↑(-2 * π * p : ℝ) : ℂ) * x) *
      Complex.exp (-(↑(2 * π : ℝ) : ℂ) * x^2) := by
  have s : W (p-1) x + W (p+1) x = W p x * ↑(2 * cos (2 * π * x)) := by
    unfold W
    rw [show -2 * π * (p-1) * x = -2 * π * p * x + 2 * π * x by ring,
        show -2 * π * (p+1) * x = -2 * π * p * x - 2 * π * x by ring,
        Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul, sub_eq_add_neg,
        Complex.exp_add, Complex.exp_add, ← mul_add, Complex.ofReal_mul 2,
        Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    ring
  have hd : (D x : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le zero_lt_one (lower x)))
  have e : Complex.I * (↑(-2 * π * p : ℝ) : ℂ) * x =
      ↑(-2 * π * p * x : ℝ) * Complex.I := by push_cast; ring
  rw [e, show -(↑(2 * π : ℝ) : ℂ) * x^2 = ↑(-(2 * π) * x^2 : ℝ) by push_cast; rfl,
      ← Complex.ofReal_exp]
  change _ = W p x * _
  unfold K
  rw [sub_sub, ← add_mul, s, Complex.ofReal_div]
  field_simp
  unfold D
  push_cast
  ring

lemma recurrence (p : ℝ) : 0 < 4 * A p - A (p-1) - A (p+1) := by
  have h := gauss (-2 * π * p)
  simp_rw [← shift p] at h
  rw [integral_sub (f := fun x => 4 * K p x - K (p-1) x)
      (by exact ((intK p).const_mul 4).sub (intK (p-1))) (intK (p+1)),
      integral_sub ((intK p).const_mul 4) (intK _), integral_const_mul] at h
  simpa [A, Complex.mul_re] using h

lemma identify (p : ℝ) :
    overlap f 0 0 p 1 = (coeff 1 : ℂ) * ∫ x : ℝ, K p x := by
  rw [overlap, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [packet, state, Polynomial.eval_zero, sub_zero, div_one, Complex.ofReal_zero, mul_zero,
    Complex.star_def, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, K, W, f, Complex.ofReal_div, Complex.ofReal_exp]
  rw [show -(2 * π) * x^2 = -π * x^2 + -π * x^2 by ring,
    Complex.ofReal_add, Complex.exp_add]
  push_cast
  ring_nf
  have htwo : (starRingEnd ℂ) 2 = 2 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
  simp [map_mul, htwo] <;> ring

lemma distance (p : ℝ) : dsq 0 0 p = p^2 := by
  simp only [dsq, Polynomial.derivative_zero, Polynomial.eval_zero, sub_zero, zero_sub, neg_sq]
  apply le_antisymm
  · have hb : BddBelow (Set.range fun x : ℝ => x^2 + p^2) :=
      ⟨0, by rintro _ ⟨x,rfl⟩; positivity⟩
    simpa using csInf_le hb (Set.mem_range_self (f := fun x : ℝ => x^2 + p^2) 0)
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    exact le_add_of_nonneg_left (sq_nonneg _)

/- Taking the infimum in the recurrence gives m ≥ m/2.
   The strict inequality then forces every coefficient to be positive. -/
lemma posA (hb : BddBelow (Set.range A)) (p : ℝ) : 0 < A p := by
  let m := sInf (Set.range A)
  have lo (t : ℝ) : m ≤ A t := csInf_le hb (Set.mem_range_self t)
  have hm : m / 2 ≤ m := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨t,rfl⟩
    linarith [lo (t-1), lo (t+1), recurrence t]
  linarith [lo (p-1), lo (p+1), recurrence p]

lemma growth (hb : BddBelow (Set.range A)) (n : ℕ) :
    A 0 ≤ 4^n * A n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, Nat.cast_succ]
    refine ih.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h := recurrence (n+1)
    rw [add_sub_cancel_right] at h
    linarith [posA hb (n+1+1)]

end Modulated

open Modulated

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462200_c2.main) := by
  intro claim
  obtain ⟨F, _, c, _, _, hc, est⟩ := claim f 0 smooth decays
  have hk : 0 < coeff 1 := by unfold coeff; positivity
  let B := (|F 0| + 1) / coeff 1
  have hB : 0 < B := by unfold B; positivity
  have bound (p : ℝ) : |A p| ≤ B * exp (-c * p^2) := by
    have h := est 0 p 1 zero_lt_one le_rfl
    rw [identify, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk,
        distance, Real.one_rpow, div_one, div_one] at h
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold B
    rw [div_mul_eq_mul_div, le_div_iff₀ hk, mul_comm _ (coeff 1)]
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self (F 0)]) (exp_pos _).le)
  have hb : BddBelow (Set.range A) := by
    refine ⟨-B, ?_⟩
    rintro _ ⟨p,rfl⟩
    have he : exp (-c * p^2) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    exact (abs_le.mp ((bound p).trans (mul_le_of_le_one_right hB.le he))).1
  have h0 := posA hb 0
  obtain ⟨n, hn⟩ := exists_nat_gt (max ((log 4 + 1) / c) (log B - log (A 0)))
  obtain ⟨hn₁, hn₂⟩ := max_lt_iff.mp hn
  have h := (growth hb n).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bound n)) (by positivity))
  have hl := Real.log_le_log h0 h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul hB.ne' (by positivity), Real.log_exp] at hl
  have hn₃ := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hc).mp hn₁).le
    (Nat.cast_nonneg (α := ℝ) n)
  nlinarith
