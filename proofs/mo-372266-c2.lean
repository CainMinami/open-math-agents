import OMAStatements.S_mo_372266_c2

open OMA.S_mo_372266_c2

private theorem expandHorner (z : ℂ) (c : ℕ → ℂ) (n : ℕ) :
    horner z c n = ∑ k ∈ Finset.range n, z ^ (k+1) * c k := by
  induction n generalizing c with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner, ih, Finset.sum_range_succ', mul_add, Finset.mul_sum, add_comm]
    simp only [zero_add, pow_one, pow_succ' z (_ + 1), mul_assoc]

private theorem evaluateTerm (P t : ℝ) (A φ : ℕ → ℝ) (k : ℕ) :
    (phase (2 * Real.pi / P * t) ^ (k+1) * coeff P A φ k).re =
      A k * omega P k * Real.cos (omega P k * t + φ k) := by
  have h : phase (2 * Real.pi / P * t) ^ (k+1) * phase (φ k) =
      phase (omega P k * t + φ k) := by
    unfold phase omega
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold coeff
  rw [mul_left_comm, h, Complex.re_ofReal_mul, phase, Complex.exp_ofReal_mul_I_re]

theorem OMA.solution : type_of% @OMA.S_mo_372266_c2.main := by
  intro N m P _ A φ
  dsimp only
  apply intervalIntegral.integral_congr
  intro t _
  have hd (k : ℕ) : HasDerivAt (fun x => A k * Real.sin (omega P k * x + φ k))
      (A k * omega P k * Real.cos (omega P k * t + φ k)) t := by
    simpa only [one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm] using (((((hasDerivAt_id' t).const_mul (omega P k)).add_const (φ k)).sin).const_mul
      (A k))
  have hs := (HasDerivAt.sum (u := Finset.range N) (fun k _ => hd k)).const_add m
  simp only [Finset.sum_apply] at hs
  dsimp only
  unfold light
  rw [hs.deriv, expandHorner, Complex.re_sum]
  simp_rw [evaluateTerm]
