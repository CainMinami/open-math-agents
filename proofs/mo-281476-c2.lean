import OMAStatements.S_mo_281476_c2
open MeasureTheory Module
open scoped RealInnerProductSpace
namespace SphereBound
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma ci (μ : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure μ] {f : (Metric.sphere (0 : E) 1) → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma moment (μ : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure μ] (hu : ∀ (T : E ≃ₗᵢ[ℝ] E) (f : E → ℝ), Continuous f →
    (∫ x : (Metric.sphere (0 : E) 1), f (T x.val) ∂μ) = ∫ x : (Metric.sphere (0 : E) 1), f x.val ∂μ)
    (u : (Metric.sphere (0 : E) 1)) (n : ℕ) :
    ∃ c : ℝ, ∀ v : E, (∫ x : (Metric.sphere (0 : E) 1), ⟪v, x.val⟫ ^ n ∂μ) = ‖v‖ ^ n * c := by
  refine ⟨∫ x : (Metric.sphere (0 : E) 1), ⟪u.val, x.val⟫ ^ n ∂μ, fun v => ?_⟩
  have he : ‖‖v‖ • u.val‖ = ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      show ‖u.val‖ = 1 by simpa [Metric.mem_sphere] using u.property, mul_one]
  let T := (ℝ ∙ (‖v‖ • u.val - v))ᗮ.reflection
  have ht : T (‖v‖ • u.val) = v := Submodule.reflection_sub he
  rw [← hu T (fun y => ⟪v, y⟫ ^ n) (by fun_prop)]
  change (∫ x : (Metric.sphere (0 : E) 1), ⟪v, T x.val⟫ ^ n ∂μ) = _
  have hh (x : (Metric.sphere (0 : E) 1)) : ⟪v, T x.val⟫ = ‖v‖ * ⟪u.val, x.val⟫ := by
    conv_lhs => lhs; rw [← ht]
    rw [T.inner_map_map, real_inner_smul_left]
  simp_rw [hh, mul_pow, integral_const_mul]

private lemma mixed (μ : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure μ] (c : ℝ)
    (hc : ∀ v : E, (∫ x : (Metric.sphere (0 : E) 1), ⟪v, x.val⟫ ^ 4 ∂μ) = ‖v‖ ^ 4 * c)
    (v w : E) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪v,w⟫ = 0) :
    (∫ x : (Metric.sphere (0 : E) 1), ⟪v,x.val⟫^2 * ⟪w,x.val⟫^2 ∂μ) = c / 3 := by
  have hp : ‖v+w‖^4 = 4 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, norm_add_sq_real, hv, hw, ho]
    norm_num
  have hm : ‖v-w‖^4 = 4 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, norm_sub_sq_real, hv, hw, ho]
    norm_num
  have id (x : (Metric.sphere (0 : E) 1)) : ⟪v,x.val⟫^2 * ⟪w,x.val⟫^2 =
      (⟪v+w,x.val⟫^4 + ⟪v-w,x.val⟫^4 -
        2 * (⟪v,x.val⟫^4 + ⟪w,x.val⟫^4)) / 12 := by
    rw [inner_add_left, inner_sub_left]
    ring
  simp_rw [id]
  rw [integral_div, integral_sub (ci μ (by fun_prop)) (ci μ (by fun_prop)),
    integral_const_mul, integral_add (ci μ (by fun_prop)) (ci μ (by fun_prop)),
    integral_add (ci μ (by fun_prop)) (ci μ (by fun_prop)), hc, hc, hc, hc, hp, hm, hv, hw]
  ring

private lemma moments (μ : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure μ] (a c : ℝ)
    (ha : ∀ v : E, (∫ x : (Metric.sphere (0 : E) 1), ⟪v, x.val⟫ ^ 2 ∂μ) = ‖v‖ ^ 2 * a)
    (hc : ∀ v : E, (∫ x : (Metric.sphere (0 : E) 1), ⟪v, x.val⟫ ^ 4 ∂μ) = ‖v‖ ^ 4 * c)
    {n : ℕ} (b : Fin n → E) (hb : Orthonormal ℝ b)
    (f : (Metric.sphere (0 : E) 1) → ℝ) (hf : ∀ x : (Metric.sphere (0 : E) 1), f x = ∑ i, ⟪b i,x.val⟫^2) :
    (∫ x, f x ∂μ) = n * a ∧ (∫ x, f x ^ 2 ∂μ) = n * (n + 2 : ℝ) * c / 3 := by
  have hij (i j : Fin n) :
      (∫ x : (Metric.sphere (0 : E) 1), ⟪b i,x.val⟫^2 * ⟪b j,x.val⟫^2 ∂μ) =
        c / 3 + if i = j then 2 * c / 3 else 0 := by
    split
    · next h =>
        subst j
        simp_rw [← pow_add, show 2+2 = 4 by rfl, hc, hb.1 i]
        ring
    · next h =>
        rw [add_zero]
        exact mixed μ c hc _ _ (hb.1 i) (hb.1 j) (hb.2 h)
  constructor
  · simp_rw [hf]
    rw [integral_finsetSum _ (fun i _ => ci μ (by fun_prop))]
    simp [ha, hb.1]
  · simp_rw [hf, show ∀ t : Fin n → ℝ, (∑ i, t i)^2 = (∑ i, t i) * ∑ i, t i from fun t => pow_two _, Finset.sum_mul, Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ => ci μ (by fun_prop))]
    have row (i : Fin n) :
        (∫ x : Metric.sphere (0 : E) 1, ∑ j, ⟪b i,x.val⟫^2 * ⟪b j,x.val⟫^2 ∂μ) =
        ∑ j : Fin n, (c / 3 + if i = j then 2 * c / 3 else 0) := by
      rw [integral_finsetSum _ (fun j _ => ci μ (by fun_prop))]
      simp_rw [hij]
    simp_rw [row, Finset.sum_add_distrib]
    simp
    <;> ring

private lemma interval {r p ε : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (he : 0 < ε)
    (h : (r^2 - p)^2 < (ε * p)^2) :
    (1 - ε) * Real.sqrt p ≤ r ∧ r ≤ (1 + ε) * Real.sqrt p := by
  have hs := Real.sq_sqrt hp.le
  have ht := Real.sqrt_pos.mpr hp
  have hh : |r^2 - p| < ε * p := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (by positivity), sq_abs]
    exact h
  obtain ⟨hl,hu⟩ := abs_lt.mp hh
  constructor
  · by_contra! hn
    have hmul := mul_lt_mul_of_pos_right hn (show 0 < r + Real.sqrt p by positivity)
    have hsq := congrArg (ε * ·) hs
    nlinarith [mul_nonneg (mul_nonneg he.le ht.le) hr]
  · by_contra! hn
    have hmul := mul_lt_mul_of_pos_right hn (show 0 < r + Real.sqrt p by positivity)
    have hsq := congrArg (ε * ·) hs
    nlinarith [mul_nonneg (mul_nonneg he.le ht.le) hr]

end SphereBound
open SphereBound

theorem OMA.solution : type_of% @OMA.S_mo_281476_c2.main := by
  intro E _ _ _ _ _ μ _ hu V ε he
  dsimp only
  by_cases hz : finrank ℝ V = 0
  · subst_vars
    rw [Submodule.finrank_eq_zero.mp hz]
    simp
  obtain ⟨u, _⟩ := (ae_of_all μ (fun _ => True.intro)).exists
  let B := stdOrthonormalBasis ℝ E
  obtain ⟨a,ha⟩ := moment μ hu u 2
  obtain ⟨c,hc⟩ := moment μ hu u 4
  obtain ⟨hA,hC⟩ := moments μ a c ha hc B B.orthonormal (fun _ => 1) (by
    intro x
    have hx : ‖x.val‖ = 1 := by simpa [Metric.mem_sphere] using x.property
    simpa [Real.norm_eq_abs, sq_abs, hx] using (B.sum_sq_norm_inner_right x.val).symm)
  simp only [one_pow, integral_const, probReal_univ, one_smul] at hA hC
  let b := stdOrthonormalBasis ℝ V
  let f := fun x : Metric.sphere (0 : E) 1 => ‖V.starProjection x.val‖^2
  obtain ⟨h1,h2⟩ := moments μ a c ha hc (fun i => (b i : E))
    (by exact ⟨b.orthonormal.1, fun i j hij => b.orthonormal.2 hij⟩) f (by
      intro x
      change ‖V.orthogonalProjectionOnto x.val‖^2 = _
      simpa only [Real.norm_eq_abs, sq_abs,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using
        (b.sum_sq_norm_inner_right (V.orthogonalProjectionOnto x.val)).symm)
  let D : ℝ := finrank ℝ E
  let m : ℝ := finrank ℝ V
  have hd : 0 < D := by
    have hn : D ≠ 0 := by
      intro h
      change 1 = D * a at hA
      rw [h, zero_mul] at hA
      exact one_ne_zero hA
    exact lt_of_le_of_ne (Nat.cast_nonneg _) hn.symm
  have hm : 0 < m := by unfold m; exact_mod_cast Nat.pos_of_ne_zero hz
  have ea : a = 1 / D := (eq_div_iff hd.ne').mpr (by rw [mul_comm]; exact hA.symm)
  have ec : c = 3 / (D * (D+2)) := by
    apply (eq_div_iff (by positivity : D * (D+2) ≠ 0)).mpr
    rw [mul_comm]
    change 1 = D * (D+2) * c / 3 at hC
    linarith
  let p := m / D
  have hp : 0 < p := div_pos hm hd
  let g := fun x => (f x - p)^2
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have hvar : (∫ x, g x ∂μ) =
      (ε * p)^2 * (2 * (D-m) / (m * (D+2) * ε^2)) := by
    have eg : ∀ x, g x = f x ^ 2 - (2*p) * f x + p^2 := by
      intro x
      unfold g
      ring
    simp_rw [eg]
    rw [integral_add (ci μ (by fun_prop)) (ci μ (by fun_prop)),
        integral_sub (ci μ (by fun_prop)) (ci μ (by fun_prop)),
        integral_const_mul, integral_const, probReal_univ, one_smul, h1, h2, ea, ec]
    change m * (m+2) * (3 / (D * (D+2))) / 3 - 2*p * (m * (1/D)) + p^2 = _
    unfold p
    field_simp
    <;> ring
  let A := {x | (ε*p)^2 ≤ g x}
  have hle := mul_meas_ge_le_integral_of_nonneg
    (f := g) (Filter.Eventually.of_forall fun x => sq_nonneg _) (ci μ cg) ((ε*p)^2)
  rw [hvar] at hle
  have hb : μ.real A ≤ 2 * (D-m) / (m * (D+2) * ε^2) :=
    le_of_mul_le_mul_left hle (by positivity)
  have hmeas : MeasurableSet A := isClosed_le continuous_const cg |>.measurableSet
  refine le_trans (sub_le_sub_left hb 1) ?_
  rw [← probReal_compl_eq_one_sub hmeas]
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro x hx
  exact interval (norm_nonneg _) hp he (lt_of_not_ge hx)
