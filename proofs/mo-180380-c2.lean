import OMAStatements.S_mo_180380_c2
open OMA.S_mo_180380_c2 Filter Topology
open scoped Matrix Matrix.Norms.Operator
open scoped ComplexOrder

variable {n : ℕ}

private lemma score_smul (O X : Mat n) (r : ℝ) :
    score O (r • X) = r * score O X := by
  simp [score, Matrix.conjTranspose_smul, Matrix.trace_smul]

private lemma score_zero (O : Mat n) (h : score O O = 0) : O = 0 := by
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  have e : star (Oᴴ * O).trace = (Oᴴ * O).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  apply Complex.ext h
  have hi := congrArg Complex.im e
  simp only [Complex.star_def, Complex.conj_im] at hi
  rw [Complex.zero_im]
  linarith

private lemma first (O X : Mat n) (Y D : ℝ → Mat n)
    (hc : Continuous D) (hy : ∀ r, Y r = X + r • D r) :
    HasDerivAt (fun r => score O (Y r)) (score O (D 0)) 0 := by
  have hd : Continuous (fun r => score O (D r)) :=
    Complex.continuous_re.comp (hc.matrix_conjTranspose.mul (continuous_const (y := O))).matrix_trace
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (hd.continuousAt.continuousWithinAt (s := {0}ᶜ) (x := 0) |>.tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hn : r ≠ 0 := hr
  rw [slope_def_field]
  simp only [hy, zero_smul, add_zero, sub_zero]
  have hadd (Z : Mat n) : score O (X + Z) = score O X + score O Z := by
    simp [score, add_mul]
  rw [hadd, score_smul, add_sub_cancel_left, mul_div_cancel_left₀ _ hn]

private lemma transport {E : Type} [NormedRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] [IsDedekindFiniteMonoid E]
    (T : ℝ) (A U V B : ℝ → E) (W : ℝ → ℝ → E)
    (hU : U 0 = 1) (hV : V 0 = 1)
    (dU : ∀ t, HasDerivAt U (A t * U t) t)
    (dV : ∀ t, HasDerivAt V (-(V t * A t)) t)
    (hb : Continuous B) (cw : Continuous (Function.uncurry W))
    (dw : ∀ r : ℝ, W r 0 = 1 ∧ ∀ t, HasDerivAt (W r) ((A t + r • B t) * W r t) t) :
    (∀ t, V t * U t = 1) ∧
    Continuous (fun r => U T * ∫ t in (0 : ℝ)..T, V t * B t * W r t) ∧
    ∀ r, W r T = U T + r • (U T * ∫ t in (0 : ℝ)..T, V t * B t * W r t) := by
  have cu : Continuous U := continuous_iff_continuousAt.mpr fun t => (dU t).continuousAt
  have cv : Continuous V := continuous_iff_continuousAt.mpr fun t => (dV t).continuousAt
  have iv (s : ℝ) : V s * U s = 1 := by
    have hd (t : ℝ) : HasDerivAt (fun x => V x * U x) (0 : E) t := by
      simpa only [Pi.mul_def, neg_mul, mul_assoc, neg_add_cancel] using (dV t).mul (dU t)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := s) (f' := fun _ => (0 : E))
      (fun t _ => hd t) (continuous_const.intervalIntegrable _ _)
    simpa [hU, hV, sub_eq_zero] using h.symm
  have vi : U T * V T = 1 := mul_eq_one_comm.mp (iv T)
  let F := fun r t => V t * B t * W r t
  have cf : Continuous (Function.uncurry F) :=
    ((cv.comp continuous_snd).mul (hb.comp continuous_snd)).mul cw
  let D := fun r => U T * ∫ t in (0 : ℝ)..T, F r t
  have cd : Continuous D := continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cf 0 T)
  have eq (r : ℝ) : W r T = U T + r • D r := by
    have hd (t : ℝ) : HasDerivAt (fun x => V x * W r x) (r • F r t) t := by
      simpa only [Pi.mul_def, F, neg_mul, add_mul, mul_add, smul_mul_assoc,
        mul_smul_comm, mul_assoc, neg_add_cancel_left] using (dV t).mul ((dw r).2 t)
    have cr : Continuous (F r) := cf.comp ((continuous_const (y := r)).prodMk continuous_id)
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := T) (f' := fun t => r • F r t)
      (fun t _ => hd t) ((continuous_const.smul cr).intervalIntegrable _ _)
    rw [intervalIntegral.integral_smul, hV, (dw r).1, one_mul] at e
    unfold D
    rw [← mul_smul_comm, e, mul_sub, ← mul_assoc, vi, one_mul, mul_one,
      add_sub_cancel]
  exact ⟨iv, cd, eq⟩

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_180380_c2.main := by
  intro n T hT O A U V W _hA hU hV dU dV hw
  have cu : Continuous U := continuous_iff_continuousAt.mpr fun t => (dU t).continuousAt
  have cv : Continuous V := continuous_iff_continuousAt.mpr fun t => (dV t).continuousAt
  have tr (B : ℝ → Mat n) (hb : admissible T B) :=
    transport T A U V B (W B) hU hV dU dV hb.1 (hw B hb).1 (hw B hb).2.2
  have iv := (tr 0 ⟨continuous_const, rfl, rfl⟩).1
  have vi : U T * V T = 1 := mul_eq_one_comm.mp (iv T)
  have variation (B : ℝ → Mat n) (hb : admissible T B) :
      HasDerivAt (fun ε => score O (W B ε T))
        (score O (U T * ∫ t in (0 : ℝ)..T, V t * B t * U t)) 0 := by
    obtain ⟨cw, w0, dw⟩ := hw B hb
    obtain ⟨_, cd, eq⟩ := tr B hb
    simpa only [w0] using first O (U T) (fun r => W B r T) _ cd eq
  refine ⟨variation, ?_, ?_⟩
  · intro hs
    let f := fun t : ℝ => t * (T - t)
    have cf : Continuous f := by unfold f; fun_prop
    have pos : 0 < ∫ t in (0 : ℝ)..T, f t := by
      apply intervalIntegral.integral_pos hT cf.continuousOn
      · exact fun t ht => mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)
      · exact ⟨T/2, ⟨by linarith, by linarith⟩, mul_pos (by linarith) (by linarith)⟩
    let C := V T * O
    let B := fun t => f t • (U t * C * V t)
    have hb : admissible T B :=
      ⟨cf.smul ((cu.mul continuous_const).mul cv), by simp [B, f], by simp [B, f]⟩
    have reduce (t : ℝ) : V t * B t * U t = f t • C := by
      unfold B
      rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← mul_assoc, iv, one_mul,
        mul_assoc, iv, mul_one]
    have h := (variation B hb).unique (hs B hb)
    simp only [reduce, intervalIntegral.integral_smul_const, mul_smul_comm, C,
      ← mul_assoc, vi, one_mul, score_smul] at h
    exact score_zero O ((mul_eq_zero.mp h).resolve_left pos.ne')
  · rintro rfl B hb
    simpa [score] using variation B hb
