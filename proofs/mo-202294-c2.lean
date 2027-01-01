import OMAStatements.S_mo_202294_c2

open MeasureTheory Filter Set OMA.S_mo_202294_c2
open scoped Topology UpperHalfPlane ENNReal

private lemma infinite_area (hne : (volume : Measure ℍ) ≠ 0) :
    volume (univ : Set ℍ) = ∞ := by
  let S : ℤ → Set ℍ := fun n => {z | z.re < (n : ℝ)}
  have mono : Monotone S := by
    intro m n h z hz
    exact lt_of_lt_of_le (show z.re < (m : ℝ) from hz) (Int.cast_le.mpr h)
  have tr (n : ℤ) : volume (S n) = volume (S 0) := by
    let g : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ (-n))
    have eq : S n = (fun z : ℍ => g • z) ⁻¹' S 0 := by
      ext z
      change z.re < (n : ℝ) ↔ ((ModularGroup.T ^ (-n)) • z).re < ((0 : ℤ) : ℝ)
      rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.vadd_re, Int.cast_neg, Int.cast_zero]
      constructor <;> intro h <;> linarith
    rw [eq, measure_preimage_smul]
  have union : (⋃ n, S n) = univ := by
    exact eq_univ_of_forall fun z => mem_iUnion.mpr (exists_int_gt z.re)
  have inter : (⋂ n, S n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨n, hn⟩ := exists_int_lt z.re
    exact hn.not_ge (le_of_lt (mem_iInter.mp hz n))
  by_contra hf
  have hm (n : ℤ) : NullMeasurableSet (S n) volume :=
    (measurableSet_lt UpperHalfPlane.continuous_re.measurable measurable_const).nullMeasurableSet
  have hi := mono.measure_iInter hm ⟨0, ne_top_of_le_ne_top hf (measure_mono (subset_univ _))⟩
  have hu := mono.measure_iUnion (μ := volume)
  simp only [inter, measure_empty, tr, iInf_const] at hi
  simp only [union, tr, iSup_const] at hu
  exact hne (Measure.measure_univ_eq_zero.mp (hu.trans hi.symm))

private lemma halfPlane_meanValue_zero {u : ℍ → ℂ} (hu : MemLp u 2 volume)
    (hm : ∀ z : ℍ, ∀ r : ℝ, 0 < r → u z = ⨍ w in Metric.ball z r, u w ∂volume)
    (hne : (volume : Measure ℍ) ≠ 0) (z : ℍ) : u z = 0 := by
  by_contra hz
  have hp : 0 < ‖u z‖ ^ 2 := by positivity
  have hi : Integrable (fun w => ‖u w‖ ^ 2) volume :=
    MemLp.integrable_norm_pow (p := 2) (by simpa using hu) (by decide)
  let E := ∫ w, ‖u w‖ ^ 2 ∂volume
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  let B : ℕ → Set ℍ := fun n => Metric.ball z (n + 1 : ℝ)
  have mono : Monotone B := by
    intro m n h
    exact Metric.ball_subset_ball (by gcongr)
  have cover : (⋃ n, B n) = univ := by
    apply eq_univ_of_forall
    intro w
    obtain ⟨n, hn⟩ := exists_nat_gt (dist w z)
    exact mem_iUnion.mpr ⟨n, Metric.mem_ball.mpr (by linarith)⟩
  have big : ENNReal.ofReal (E / ‖u z‖ ^ 2) < ⨆ n, volume (B n) := by
    rw [← mono.measure_iUnion, cover, infinite_area hne]
    exact ENNReal.ofReal_lt_top
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp big
  have hfin : volume (B n) ≠ ∞ := measure_ball_lt_top.ne
  have hb : E / ‖u z‖ ^ 2 < volume.real (B n) :=
    (ENNReal.ofReal_lt_iff_lt_toReal (div_nonneg hE hp.le) hfin).mp hn
  have hbpos := lt_of_le_of_lt (div_nonneg hE hp.le) hb
  let : IsFiniteMeasure (volume.restrict (B n)) := isFiniteMeasure_restrict.mpr hfin
  let : NeZero (volume.restrict (B n)) := ⟨by
    intro he
    have h0 : volume (B n) = 0 := by
      rw [← Measure.restrict_apply_univ, he, Measure.coe_zero, Pi.zero_apply]
    simp [measureReal_def, h0] at hbpos⟩
  have cv : ConvexOn ℝ univ (fun a : ℂ => ‖a‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  have hloc : Integrable u (volume.restrict (B n)) :=
    (hu.mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have hj := cv.map_average_le (by fun_prop) isClosed_univ (by simp) hloc hi.integrableOn
  change ‖⨍ w in B n, u w ∂volume‖ ^ 2 ≤ ⨍ w in B n, ‖u w‖ ^ 2 ∂volume at hj
  have hmean : u z = ⨍ w in B n, u w ∂volume := hm z (n + 1) (by positivity)
  rw [← hmean, setAverage_eq, smul_eq_mul, ← div_eq_inv_mul] at hj
  have he : (∫ w in B n, ‖u w‖ ^ 2 ∂volume) ≤ E :=
    setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)
  exact (div_lt_iff₀ hp |>.mp hb).not_ge (by
    rw [mul_comm]
    exact ((le_div_iff₀ hbpos).mp hj).trans he)

theorem OMA.solution : type_of% @OMA.S_mo_202294_c2.main := by
  rintro ⟨T, hinj, hT⟩
  let v : induced := ⟨ContinuousMap.const G (1 : ℂ), by intro b hb g; rfl⟩
  obtain ⟨f, u, hd, hu⟩ := hT v
  have hv : T v = 0 := by
    apply Lp.ext
    by_cases h : (volume : Measure ℍ) = 0
    · simp [h, Filter.EventuallyEq]
    filter_upwards [hu, Lp.coeFn_zero ℂ 2 (volume : Measure ℍ)] with z hz hzero
    rw [hz, hzero]
    exact halfPlane_meanValue_zero ((Lp.memLp (T v)).ae_eq hu) hd.2.1 h z
  have he := congrArg (fun w : induced => w.val 1) (hinj (hv.trans (map_zero T).symm))
  exact one_ne_zero (show (1 : ℂ) = 0 from he)
