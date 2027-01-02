import OMAStatements.S_mo_315215_c2

open OMA.S_mo_315215_c2
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private noncomputable def A : Mat := !![0, 1; 0, 0]
private noncomputable def B : Mat := !![1, 1; 0, 0]
private noncomputable def D (t : ℂ) : Mat := !![t, 0; 0, 1]

private lemma scale (t : ℝ) (ht : 0 < t) :
    cost A B (D t) (D (↑t)⁻¹) = t + t := by
  simp [cost, offNorm, Fin.sum_univ_two, Matrix.mul_apply, A, B, D,
    Real.sqrt_sq ht.le, abs_of_pos ht]

private lemma inverse (t : ℂ) (ht : t ≠ 0) : D t * D t⁻¹ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D, Matrix.mul_apply, Fin.sum_univ_two, ht]

private lemma zeroEntries (M : Mat) (h : offNorm M = 0) :
    M 0 1 = 0 ∧ M 1 0 = 0 := by
  simp [offNorm, Fin.sum_univ_two, Real.sqrt_eq_zero'] at h
  constructor
  · apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖M 1 0‖]
  · apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖M 0 1‖]

private lemma diagonalComm (X Y : Mat) (a : X 0 1 = 0) (b : X 1 0 = 0)
    (c : Y 0 1 = 0) (d : Y 1 0 = 0) : X * Y = Y * X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, mul_comm]

private lemma positiveCost (V W : Mat) (h : W * V = 1) (hne : A * B ≠ B * A) :
    0 < cost A B V W := by
  unfold cost
  have ha : 0 ≤ offNorm (V * A * W) := Real.sqrt_nonneg _
  have hb : 0 ≤ offNorm (V * B * W) := Real.sqrt_nonneg _
  by_contra! hz
  obtain ⟨a,b⟩ := zeroEntries (V * A * W) (by linarith)
  obtain ⟨c,d⟩ := zeroEntries (V * B * W) (by linarith)
  have hc : (V * A * W) * (V * B * W) = (V * B * W) * (V * A * W) := by
    exact diagonalComm _ _ a b c d
  apply hne
  have cancel (X : Mat) : W * (V * X) = X := by rw [← mul_assoc, h, one_mul]
  have eq := congrArg (fun X : Mat => W * X * V) hc
  simpa only [mul_assoc, h, mul_one, cancel] using eq

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315215_c2.main) := by
  intro claim
  have ne : A * B ≠ B * A := by
    intro e
    have := congrArg (fun M : Mat => M 0 1) e
    norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two] at this
  obtain ⟨V,W,_,hw,hmin⟩ := claim 2 A B
    (by intro e; have := congrArg (fun M : Mat => M 0 0) e
        norm_num [A, Matrix.mul_apply, Fin.sum_univ_two] at this)
    (by intro e; have := congrArg (fun M : Mat => M 0 0) e
        norm_num [B, Matrix.mul_apply, Fin.sum_univ_two] at this)
    (by intro e; have := congrArg (fun M : Mat => M 0 1) e
        norm_num [A] at this)
    (by intro e; have := congrArg (fun M : Mat => M 0 1) e
        norm_num [B] at this) ne
  have hp := positiveCost V W hw ne
  let t := cost A B V W / 4
  have ht : 0 < t := by unfold t; positivity
  have hn : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have bound := hmin (D t) (D (↑t)⁻¹) (inverse _ hn)
    (by simpa using inverse _ (inv_ne_zero hn))
  rw [scale t ht] at bound
  unfold t at bound
  linarith
