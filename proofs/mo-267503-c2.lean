import OMAStatements.S_mo_267503_c2

open OMA.S_mo_267503_c2 Set

private def potential (n : ℕ) : ℝ := 4 ^ n

private theorem unbounded (C : ℝ) :
    ∃ x w : H, MultGraph potential x w ∧ C * ‖x‖ < ‖w‖ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < 4 by norm_num)
  refine ⟨lp.single 2 n 1, lp.single 2 n ((potential n : ℝ) : ℂ), ?_, ?_⟩
  · intro i
    by_cases h : i = n
    · subst i
      simp
    · simp [lp.single_apply, h]
  · rw [lp.norm_single (by norm_num), lp.norm_single (by norm_num)]
    simpa [potential, Complex.norm_real, Real.norm_eq_abs] using hn

private theorem initial_mem :
    Memℓp (fun n : ℕ => ((1 / 2 : ℂ) ^ n)) 2 := by
  apply memℓp_gen
  have h := summable_geometric_of_lt_one (show (0 : ℝ) ≤ (1 / 2) ^ 2 by norm_num)
    (by norm_num)
  simpa [norm_pow, norm_div, Real.rpow_two, ← pow_mul, Nat.mul_comm] using h

private theorem orthogonal (z d : ℂ) (a : ℝ) (h : Complex.I * d = a * z) :
    inner ℝ z d = 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp at hr hi
  change (d * star z).re = 0
  simp
  rw [hi, show d.im = -(a * z.re) by linarith]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267503_c2.main) := by
  intro all
  let A := (0 : H →L[ℂ] H).toPMap ⊤
  have ha : IsSelfAdjoint A := by
    rw [LinearPMap.isSelfAdjoint_def]
    unfold A
    rw [ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense _ (by simp), map_zero]
  let x : H := ⟨_, initial_mem⟩
  obtain ⟨y, yc, y0, _, eqn⟩ := all A ha potential unbounded 2 (by norm_num)
    (fun t => t + 1) (by fun_prop) x (Submodule.mem_top)
  have conserved (n : ℕ) : ‖y 1 n‖ = ‖x n‖ := by
    let e := lp.evalCLM ℝ (fun _ : ℕ => ℂ) 2 n
    let f : ℝ → ℝ := fun t => ‖y t n‖ ^ 2
    have fc : ContinuousOn f (Icc 0 1) :=
      ((e.continuous.comp_continuousOn (yc.mono (Icc_subset_Icc_right (by norm_num)))).norm.pow 2)
    have df (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt f 0 t := by
      obtain ⟨h, w, d, hw, hd, he⟩ := eqn t ⟨ht.1, ht.2.trans (by norm_num)⟩
      change Complex.I • d = (0 : H) + _ at he
      rw [zero_add] at he
      have hn := congrArg (fun v : H => v n) he
      change Complex.I * d n = (↑(t + 1 : ℝ) : ℂ) * w n at hn
      rw [hw n, ← mul_assoc, ← Complex.ofReal_mul] at hn
      have de : HasDerivAt (fun s => y s n) (d n) t :=
        e.hasFDerivAt.comp_hasDerivAt t hd
      have hh := de.norm_sq
      rw [orthogonal _ _ _ hn, mul_zero] at hh
      exact hh
    obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) zero_lt_one fc df
    simp [f, y0] at he
    nlinarith [norm_nonneg (y 1 n), norm_nonneg (x n)]
  obtain ⟨_, w, _, hw, _, _⟩ := eqn 1 (by constructor <;> norm_num)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖w‖ (show (1 : ℝ) < 2 by norm_num)
  apply hn.not_ge
  calc
    (2 : ℝ) ^ n = ‖w n‖ := by
      rw [hw n, norm_mul, conserved]
      change _ = ‖(↑((4 : ℝ) ^ n) : ℂ)‖ * ‖(1 / 2 : ℂ) ^ n‖
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        norm_pow, norm_div, norm_one, Complex.norm_ofNat, ← mul_pow]
      norm_num
    _ ≤ ‖w‖ := lp.norm_apply_le_norm (by norm_num) w n

