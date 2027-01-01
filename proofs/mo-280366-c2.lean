import OMAStatements.S_mo_280366_c2

open OMA.S_mo_280366_c2 MeasureTheory Set Filter Function
open scoped Topology symmDiff

private lemma shift_coord (n : ℕ) (x : X) (i : ℤ) :
    shift^[n] x i = x (i + n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', shift, ih]
    congr 1
    omega

private lemma full_ergodic (ν : Measure X) [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν] :
    Ergodic shift ν := by
  let F : X →+ X := ⟨⟨shift, rfl⟩, fun _ _ => rfl⟩
  have hp : MeasurePreserving shift ν ν := by
    apply AddMonoidHom.measurePreserving (f := F) _ _ rfl
    · change Continuous shift
      unfold shift
      fun_prop
    · intro x
      exact ⟨fun i => x (i - 1), by funext i; change x (i + 1 - 1) = x i; simp⟩
  refine ⟨hp, ⟨fun s hs hi => ?_⟩⟩
  apply aeconst_of_dense_setOfPred_preimage_vadd_ae (M := X) hs.nullMeasurableSet
  -- Right-truncated sequences are dense and their forward shifts tend to zero.
  intro x
  let cut : ℕ → X := fun k i => if i ≤ (k : ℤ) then x i else 0
  have hc : Tendsto cut atTop (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop i.natAbs] with n hn
    exact (if_pos (show i ≤ (n : ℤ) by omega)).symm
  refine mem_closure_of_tendsto hc (Eventually.of_forall fun k => ?_)
  change (fun z => cut k + z) ⁻¹' s =ᵐ[ν] s
  have ht : Tendsto (fun n : ℕ => shift^[n] (cut k)) atTop (𝓝 (0 : X)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (k + i.natAbs + 1)] with n hn
    simp only [shift_coord, cut, Pi.zero_apply, if_neg (show ¬ i + (n : ℤ) ≤ k by omega)]
  -- The translation discrepancy is constant along the orbit, hence zero.
  let a : C(X × X, X) := ⟨fun p => p.1 + p.2, continuous_add⟩
  have hl := tendsto_measure_symmDiff_preimage_nhds_zero
    (a.curry.continuous.continuousAt.tendsto.comp ht)
    (μ := ν) (ν := ν) (Eventually.of_forall fun n => measurePreserving_add_left ν _)
    (measurePreserving_add_left ν _) hs.nullMeasurableSet (measure_ne_top ν s)
  change Tendsto (fun n : ℕ => ν (((fun z => shift^[n] (cut k) + z) ⁻¹' s) ∆
    ((fun z : X => 0 + z) ⁻¹' s))) atTop (𝓝 0) at hl
  simp only [zero_add, show (fun z : X => z) ⁻¹' s = s from rfl] at hl
  apply measure_symmDiff_eq_zero_iff.mp
  refine tendsto_nhds_unique tendsto_const_nhds (hl.congr' (Eventually.of_forall fun n => ?_))
  have hn : shift^[n] ⁻¹' s = s := by rw [preimage_iterate_eq, iterate_fixed hi]
  have he : (fun z => shift^[n] (cut k) + z) ∘ shift^[n] =
      shift^[n] ∘ (fun z => cut k + z) := by
    funext z i
    simp [shift_coord]
  have hm : MeasurableSet (((fun z => shift^[n] (cut k) + z) ⁻¹' s) ∆ s) :=
    (hs.preimage (measurable_const.add measurable_id)).symmDiff hs
  rw [← (hp.iterate n).measure_preimage hm.nullMeasurableSet, preimage_symmDiff,
    ← preimage_comp, he, preimage_comp, hn]

private lemma fibres (x : X) : code ⁻¹' {code x} = {x, -x} := by
  ext y
  change code y = code x ↔ y = x ∨ y = -x
  constructor
  · intro h
    have e (i j : ℤ) : y i * y j = x i * x j :=
      congrArg (fun u : Ω => u.val i j) h
    by_cases hz : ∀ i, x i = 0
    · left
      funext i
      exact (show ∀ a b : Fin 3, b = 0 → a * a = b * b → a = b by decide)
        _ _ (hz i) (e i i)
    push Not at hz
    obtain ⟨i, hi⟩ := hz
    have hd : ∀ a b : Fin 3, b ≠ 0 → a * a = b * b → a = b ∨ a = -b := by decide
    rcases hd _ _ hi (e i i) with hp | hp
    · left
      funext j
      exact (show ∀ a b c d : Fin 3, b ≠ 0 → a = b → a*c = b*d → c = d by decide)
        _ _ _ _ hi hp (e i j)
    · right
      funext j
      exact (show ∀ a b c d : Fin 3, b ≠ 0 → a = -b → a*c = b*d → c = -d by decide)
        _ _ _ _ hi hp (e i j)
  · rintro (rfl | rfl)
    · rfl
    · apply Subtype.ext
      funext i j
      exact (show ∀ a b : Fin 3, (-a) * (-b) = a * b by decide) (x i) (x j)

private def matrixTranslate (n : ℤ) (y : Ω) : Ω :=
  ⟨fun i j => y.val (i+n) (j+n), by
    obtain ⟨x, hx⟩ := y.property
    exact ⟨fun i => x (i+n), by rw [← hx]; rfl⟩⟩

private def diagShift : Ω ≃ₜ Ω where
  toFun := matrixTranslate 1
  invFun := matrixTranslate (-1)
  left_inv y := by apply Subtype.ext; funext i j; simp [matrixTranslate, add_assoc]
  right_inv y := by apply Subtype.ext; funext i j; simp [matrixTranslate, add_assoc]
  continuous_toFun := by
    unfold matrixTranslate
    apply Continuous.subtype_mk
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
  continuous_invFun := by
    unfold matrixTranslate
    apply Continuous.subtype_mk
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)

theorem OMA.solution : type_of% @OMA.S_mo_280366_c2.main := by
  have ho : Continuous outer := by unfold outer; fun_prop
  have hc : Continuous code := ho.subtype_mk _
  have hsur : Surjective code := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  let K : TopologicalSpace.PositiveCompacts X :=
    ⟨⟨univ, isCompact_univ⟩, by change (interior (univ : Set X)).Nonempty; simp⟩
  let ν := Measure.addHaarMeasure K
  have : IsProbabilityMeasure ν := ⟨Measure.addHaarMeasure_self (K₀ := K)⟩
  have hν := full_ergodic ν
  have hmp : MeasurePreserving code ν (ν.map code) := ⟨hc.measurable, rfl⟩
  have hcomm : Semiconj code shift diagShift := fun _ => rfl
  refine ⟨isCompact_iff_compactSpace.mp (isCompact_range ho), ν, ν.map code, diagShift,
    inferInstance, inferInstance, hν, Measure.isProbabilityMeasure_map hc.measurable.aemeasurable,
    hmp.ergodic_of_ergodic_semiconj hν diagShift.continuous.measurable hcomm,
    fun _ _ _ => rfl, hc, hsur, ?_, fibres, hcomm, rfl⟩
  intro y
  obtain ⟨x, rfl⟩ := hsur y
  rw [fibres]
  exact (finite_singleton _).insert _
