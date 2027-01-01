import OMAStatements.S_mo_203851_c2

open OMA.S_mo_203851_c2 Complex

theorem OMA.solution : type_of% @OMA.S_mo_203851_c2.main := by
  have reflReg (s : ℂ) (h : Regular s) : Regular (1 - s) := by
    constructor
    · intro n e
      apply h.2 n
      linear_combination -e
    · intro n e
      apply h.1 n
      linear_combination -e
  have splitPsi (s : ℂ) (h : Regular s) : Psi s = productForm weighted s := by
    have hz := riemannZeta_one_sub (reflReg s h).1 (by
      intro e
      apply h.1 0
      push_cast
      linear_combination -e)
    rw [sub_sub_cancel] at hz
    unfold Psi productForm weighted wave
    rw [sq, ← mul_assoc]
    conv_lhs => rhs; rw [hz]
    ring
  have cancel (a : ℂ → ℂ) (s : ℂ) (h : productForm a (1 - s) ≠ 0) :
      productForm a s / productForm a (1 - s) = wave (1 - s) / wave s := by
    unfold productForm at *
    rw [sub_sub_cancel, mul_right_comm (2 : ℂ) (a (1 - s))] at h ⊢
    exact mul_div_mul_left _ _ (left_ne_zero_of_mul h)
  have flip (s : ℂ) : wave (s + 2) = -wave s := by
    unfold wave
    rw [show (Real.pi : ℂ) * (s + 2) / 2 = Real.pi * s / 2 + Real.pi by ring,
      Complex.cos_add_pi]
  have per : Function.Periodic (fun s : ℂ => wave (1 - s) / wave s) 2 := by
    intro s
    dsimp
    have e := flip (1 - (s + 2))
    rw [show 1 - (s + 2) + 2 = 1 - s by ring] at e
    rw [flip, e, neg_div, div_neg]
  have ratio (s : ℂ) (h : Regular s) (d : Psi (1 - s) ≠ 0) :
      Psi s / Psi (1 - s) = wave (1 - s) / wave s := by
    rw [splitPsi _ (reflReg s h)] at d ⊢
    rw [splitPsi s h, cancel weighted s d]
  refine ⟨splitPsi, cancel, flip, per, ?_, ?_⟩
  · intro s h d
    rw [ratio s h d, Complex.tan_eq_sin_div_cos]
    unfold wave
    rw [show (Real.pi : ℂ) * (1 - s) / 2 = Real.pi / 2 - Real.pi * s / 2 by ring,
      Complex.cos_pi_div_two_sub]
  · intro s h k d e
    rw [ratio _ k e, ratio _ h d]
    exact per s
