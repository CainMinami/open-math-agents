import OMAStatements.S_mo_236562_c2
open MeasureTheory Filter Topology OMA.S_mo_236562_c2
noncomputable section

private theorem total (d : ℕ) [NeZero d] (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    graphVol g Set.univ = ⊤ := by
  unfold graphVol
  rw [Measure.restrict_univ]
  apply top_unique
  calc
    ⊤ = ∫⁻ _ : EuclideanSpace ℝ (Fin d), (1 : ENNReal) := by
      rw [lintegral_const, one_mul, measure_univ_of_isAddLeftInvariant]
    _ ≤ _ := lintegral_mono fun x => by
      apply ENNReal.one_le_ofReal.mpr
      exact Real.one_le_sqrt.mpr (by simp)

private def G (a : ℝ) (x : Plane) : Plane := !₂[x 0, a * x 1]
private def U (a : ℝ) (x : Plane) := 1 + (1/2 : ℝ) * (x 0 ^ 2 + a * x 1 ^ 2)
private def Φ (a t : ℝ) (x : Plane) := Real.exp (-t) • G a x + (x - G a x)

private theorem exampleModel (a : ℝ) (ha : a = 0 ∨ a = 1) :
    model (U a) (G a) (Φ a) := by
  have h (t : ℝ) (x : Plane) : G a (Φ a t x) = Real.exp (-t) • G a x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rcases ha with rfl | rfl <;> simp [G, Φ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold U
    fun_prop
  · intro x
    have : 0 ≤ a := by rcases ha with rfl | rfl <;> norm_num
    constructor
    · unfold U
      positivity
    · simp only [U, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, le_add_iff_nonneg_right]
      positivity
  · intro x
    let p : Fin 2 → Plane →L[ℝ] ℝ := EuclideanSpace.proj
    have D := ((((p 0).hasFDerivAt (x := x)).pow 2).add
      (((p 1).hasFDerivAt (x := x)).pow 2 |>.const_mul a)).const_mul (1/2) |>.const_add 1
    rw [hasGradientAt_iff_hasFDerivAt]
    have eq : InnerProductSpace.toDual ℝ Plane (G a x) =
        (1/2 : ℝ) • ((2 • (p 0) x ^ (2 - 1 : ℕ)) • p 0 +
          a • (2 • (p 1) x ^ (2 - 1 : ℕ)) • p 1) := by
      apply ContinuousLinearMap.ext
      intro y
      simp [p, G, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two]
      <;> ring
    rw [eq]
    exact D
  · apply PiLp.ext
    intro i
    fin_cases i <;> simp [G]
  · intro x
    simp [Φ]
  · intro s t x
    unfold Φ at *
    rw [h, neg_add, Real.exp_add, mul_smul]
    abel
  · intro t x
    rw [h]
    simpa [Φ] using (((hasDerivAt_id' t).neg.exp.smul_const (G a x)).add_const (x - G a x))

private theorem limit (a : ℝ) : basin (Φ a) {0} = {x | x - G a x = 0} := by
  ext x
  have H : Tendsto (fun t => Φ a t x) atTop (𝓝 (x - G a x)) := by
    simpa [Φ] using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).smul
      (tendsto_const_nhds (x := G a x))).add (tendsto_const_nhds (x := x - G a x))
  simp only [basin, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun h => tendsto_nhds_unique H h, fun e => e ▸ H⟩

theorem OMA.solution : type_of% @OMA.S_mo_236562_c2.main := by
  refine ⟨total, ⟨_, _, _, exampleModel 0 (.inl rfl), ?_⟩, ⟨_, _, _, exampleModel 1 (.inr rfl), ?_⟩⟩
  · have B : basin (Φ 0) {0} = {x | x 1 = 0} := by
      rw [limit]
      ext x
      simp only [Set.mem_ofPred_eq, sub_eq_zero]
      constructor
      · intro e
        simpa [G] using congrArg (fun y : Plane => y 1) e
      · intro e
        apply PiLp.ext
        intro i
        fin_cases i <;> simp [G, e]
    refine ⟨B, ?_⟩
    rw [B]
    let S := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
    have hs : S ≠ ⊤ := by
      intro e
      have h : (!₂[0,1] : Plane) ∈ S := e.symm ▸ Submodule.mem_top
      change (1 : ℝ) = 0 at h
      exact one_ne_zero h
    have z : volume {x : Plane | x 1 = 0} = 0 := Measure.addHaar_submodule volume S hs
    simp [graphVol, Measure.restrict_eq_zero.mpr z]
  · have B : basin (Φ 1) {0} = Set.univ := by
      rw [limit]
      apply Set.eq_univ_of_forall
      intro x
      apply sub_eq_zero.mpr
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [G]
    exact ⟨B, B.symm ▸ total 2 (G 1)⟩
