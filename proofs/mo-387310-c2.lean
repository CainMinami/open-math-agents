import OMAStatements.S_mo_387310_c2

open MeasureTheory Filter Topology OMA.S_mo_387310_c2

private theorem partial_harmonic {d : ℕ} {s c : ℝ} {u : Space d → ℝ} {x : Space d}
    (hu : ContDiff ℝ 1 u) (hh : ∀ᶠ y in 𝓝 x, HasFracLap s c u y 0)
    (i : Fin d) (B : Space d → ℝ) (hb : Integrable B)
    (hm : ∀ᶠ y in 𝓝 x, ∀ h, ‖pvKernel s c (partialD u i) y h‖ ≤ B h) :
    HasFracLap s c (partialD u i) x 0 := by
  let e : Space d := EuclideanSpace.single i 1
  let z : ℝ → Space d := fun t => x + t • e
  have hz : z 0 = x := by simp [z]
  have ht : Tendsto z (𝓝 0) (𝓝 x) := hz ▸ (show Continuous z by unfold z; fun_prop).continuousAt
  let F := fun t => pvKernel s c u (z t)
  let G := fun t => pvKernel s c (partialD u i) (z t)
  have hd (t : ℝ) : HasDerivAt z e t := by
    simpa [z] using (((hasDerivAt_id' t).smul_const e).const_add x)
  have du (w : ℝ → Space d) (t : ℝ) (hw : HasDerivAt w e t) :
      HasDerivAt (fun r => u (w r)) (partialD u i (w t)) t :=
    ((hu.differentiable one_ne_zero) (w t)).hasFDerivAt.comp_hasDerivAt t hw
  have diff (h : Space d) (t : ℝ) : HasDerivAt (fun r => F r h) (G t h) t := by
    unfold F G pvKernel
    exact ((((du z t (hd t)).const_mul 2).sub
      (du _ t ((hd t).add_const h))).sub (du _ t ((hd t).sub_const h))).mul_const _
  have cg : Continuous (partialD u i) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have mg : AEStronglyMeasurable (G 0) volume := by
    apply Measurable.aestronglyMeasurable
    unfold G pvKernel
    fun_prop
  have hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasFracLap s c u (z t) 0 := ht.eventually hh
  obtain ⟨hi, he⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (μ := volume)
    (s := {t | ∀ h, ‖G t h‖ ≤ B h}) (ht.eventually hm)
    (hf.mono fun _ h => h.1.aestronglyMeasurable) hf.self_of_nhds.1 mg
    (Eventually.of_forall fun h t ht' => ht' h) hb
    (Eventually.of_forall fun h t _ => diff h t)
  have heq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 0] fun t => ∫ h, F t h :=
    hf.mono fun _ h => h.2.symm
  have hz' := (he.congr_of_eventuallyEq heq).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  exact ⟨by simpa only [G, hz] using hi, by simpa only [G, hz] using hz'⟩

theorem OMA.solution : type_of% @OMA.S_mo_387310_c2.main := by
  intro d _ s c _ _ _ u x hu hh hm hen
  let v := partialD u
  have hp (i : Fin d) : HasFracLap s c (v i) x 0 := by
    obtain ⟨B, hb, h⟩ := hm i
    exact partial_harmonic hu hh i B hb h
  let T := fun i h => 2 * v i x * pvKernel s c (v i) x h - energy s c (v i) x h
  have hT (i : Fin d) : Integrable (T i) :=
    ((hp i).1.const_mul (2 * v i x)).sub (hen i)
  have hsplit : pvKernel s c (fun y => ∑ i, (partialD u i y)^2) x =
      fun h => ∑ i, T i h := by
    funext h
    unfold T v pvKernel energy
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold HasFracLap
  rw [hsplit]
  refine ⟨integrable_finsetSum _ (fun i _ => hT i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hT i), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold T
  rw [integral_sub ((hp i).1.const_mul (2 * v i x)) (hen i),
    integral_const_mul, (hp i).2, mul_zero, zero_sub]
