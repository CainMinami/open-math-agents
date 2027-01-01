import OMAStatements.S_mo_389304_c2

open NormedSpace Module.End Filter OMA.S_mo_389304_c2

namespace OrbitComputation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [Nontrivial E]

omit [Nontrivial E] in
private theorem exp_on_vector (B : E →L[ℂ] E) (v : E) (z : ℂ) (h : B v = z • v) :
    exp B v = Complex.exp z • v := by
  have hp (k : ℕ) : (B ^ k) v = z ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ]
  rw [Complex.exp_eq_exp_ℂ]
  let ev := ContinuousLinearMap.apply ℂ E v
  have he := (exp_series_hasSum_exp' (𝕂 := ℂ) B).map ev ev.continuous
  apply he.unique
  simpa only [Function.comp_def, ev, ContinuousLinearMap.apply_apply, smul_apply,
    hp, smul_smul, smul_eq_mul] using (exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const v

-- The eigenspace of exp(-B) is invariant under B. Restrict B to it
-- to obtain a common eigenvector, without assuming diagonalizability.
private theorem decay (B : E →L[ℂ] E) (hs : ∀ z ∈ spectrum ℂ B, 0 < z.re) :
    ∃ m : ℕ, 0 < m ∧ ‖exp (-B) ^ m‖ < 1 := by
  have hr : spectralRadius ℂ (exp (-B)) < 1 := by
    refine spectrum.spectralRadius_lt_of_forall_lt (exp (-B)) (r := 1) ?_
    intro w hw
    rw [ContinuousLinearMap.spectrum_eq, ← hasEigenvalue_iff_mem_spectrum] at hw
    let V := eigenspace (exp (-B)).toLinearMap w
    let : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hw
    have hi : ∀ v ∈ V, B v ∈ V := by
      intro v hv
      have hv' : exp (-B) v = w • v := mem_eigenspace_iff.mp hv
      apply mem_eigenspace_iff.mpr
      change exp (-B) (B v) = w • B v
      rw [← mul_apply_eq_comp, (Commute.refl B).neg_right.exp_right.symm.eq,
        mul_apply_eq_comp, hv', map_smul]
    obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (B.toLinearMap.restrict hi)
    obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
    have hne : (v : E) ≠ 0 := fun e => hv.2 (Subtype.ext e)
    have he : B v = z • (v : E) := congrArg Subtype.val hv.apply_eq_smul
    have hpos := hs z (by
      rw [ContinuousLinearMap.spectrum_eq, ← hasEigenvalue_iff_mem_spectrum]
      intro hbot
      change eigenspace B.toLinearMap z = ⊥ at hbot
      have hvz : (v : E) ∈ eigenspace B.toLinearMap z := mem_eigenspace_iff.mpr he
      rw [hbot] at hvz
      exact hne hvz)
    have hwv : exp (-B) v = w • (v : E) := mem_eigenspace_iff.mp v.property
    have eq : w = Complex.exp (-z) := smul_left_injective ℂ hne
      (hwv.symm.trans (exp_on_vector (-B) v (-z) (by simp [he])))
    rw [eq]
    change ‖Complex.exp (-z)‖ < (1 : ℝ)
    rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.neg_re]
    exact neg_lt_zero.mpr hpos
  obtain ⟨m, hm, ht⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (exp (-B))).eventually
      (gt_mem_nhds hr))).exists
  refine ⟨m, hm, ?_⟩
  by_contra! h
  exact (ENNReal.ofReal_lt_one.mp ht).not_ge (Real.one_le_rpow h (by positivity))

private theorem exp_bound (B : E →L[ℂ] E) : ‖exp B‖ ≤ Real.exp ‖B‖ := by
  rw [Real.exp_eq_exp_ℝ]
  refine (exp_series_hasSum_exp' (𝕂 := ℝ) B).norm_le_of_bounded (exp_series_hasSum_exp' (𝕂 := ℝ) ‖B‖) ?_
  intro k
  rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le B k) (by positivity)

private theorem split_time (t d : ℝ) (ht : 0 ≤ t) (hd : 0 < d) :
    ∃ k : ℕ, ∃ r : ℝ, 0 ≤ r ∧ r < d ∧ t = k * d + r := by
  refine ⟨⌊t / d⌋₊, t - ⌊t / d⌋₊ * d, sub_nonneg.mpr
    ((le_div_iff₀ hd).mp (Nat.floor_le (by positivity))), ?_, by ring⟩
  linarith [(div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (t / d))]

variable {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)

omit [NeZero n] in
private theorem flow_add (s t : ℝ) : flow A (s + t) = flow A s * flow A t := by
  let _ : NormedAlgebra ℚ (Vec n →L[ℂ] Vec n) := .restrictScalars ℚ ℂ _
  unfold flow
  rw [neg_add, _root_.add_smul (-s) (-t) (op A), exp_add_of_commute (((Commute.refl (op A)).smul_left _).smul_right _)]

omit [NeZero n] in
private theorem flow_mul (k : ℕ) (t : ℝ) : flow A (k * t) = flow A t ^ k := by
  let _ : NormedAlgebra ℚ (Vec n →L[ℂ] Vec n) := .restrictScalars ℚ ℂ _
  unfold flow
  rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_neg]

private theorem estimate (m : ℕ) (hm : 0 < m) (hc : ‖flow A m‖ < 1)
    (x : Fin n → ℝ) (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t) :
    amplitude A x t ≤ Real.exp ((m : ℝ) / N * ‖op A‖) * gridMax A x m N := by
  let d := (m : ℝ) / N
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨k, u, hu, hum, et⟩ := split_time t m ht (by positivity)
  obtain ⟨j, r, hr, hrd, eu⟩ := split_time u d hu hd
  have hj : j ∈ Finset.range (N + 1) := by
    have hNd : N * d = (m : ℝ) := mul_div_cancel₀ _ (by positivity : (N : ℝ) ≠ 0)
    have hlt : (j : ℝ) < N := lt_of_mul_lt_mul_right (by linarith : (j : ℝ) * d < N * d) hd.le
    exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (by exact_mod_cast hlt))
  have hg : amplitude A x (j * d) ≤ gridMax A x m N :=
    Finset.le_sup' (fun i : ℕ => amplitude A x (i * d)) hj
  have hk : ‖flow A m ^ k‖ ≤ 1 :=
    (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hc.le)
  have hb : ‖flow A r‖ ≤ Real.exp (d * ‖op A‖) := by
    refine (exp_bound ((-r) • op A)).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hr]
    exact mul_le_mul_of_nonneg_right hrd.le (norm_nonneg _)
  unfold amplitude at hg ⊢
  rw [et, eu, add_comm ((j : ℝ) * d) r, flow_add, flow_mul, flow_add,
    mul_apply_eq_comp, mul_apply_eq_comp]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) hk).trans ?_
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul hb hg (norm_nonneg _) (Real.exp_pos _).le)

end OrbitComputation

open OrbitComputation

theorem OMA.solution : type_of% @OMA.S_mo_389304_c2.main := by
  intro n hn A hs
  constructor
  · obtain ⟨m, hm, hc⟩ := decay (op A) hs
    refine ⟨m, hm, ?_⟩
    have eq : flow A 1 = exp (-(op A)) := by
      unfold flow
      rw [neg_smul (1 : ℝ) (op A), one_smul ℝ]
    rw [← eq, ← flow_mul, mul_one] at hc
    exact hc
  intro m hm hc x N hN
  have hub : ∀ y ∈ amplitude A x '' Set.Ici 0,
      y ≤ Real.exp ((m : ℝ) / N * ‖op A‖) * gridMax A x m N := by
    rintro _ ⟨t, ht, rfl⟩
    exact estimate A m hm hc x N hN t ht
  constructor
  · apply Finset.sup'_le
    intro j _
    exact le_csSup ⟨_, hub⟩ (Set.mem_image_of_mem _ (Set.mem_Ici.mpr (by positivity)))
  · exact csSup_le (Set.nonempty_Ici.image _) hub
