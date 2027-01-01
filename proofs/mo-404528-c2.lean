import OMAStatements.S_mo_404528_c2

open MeasureTheory Filter Topology Set
open scoped unitInterval ENNReal
open OMA.S_mo_404528_c2

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B]

private lemma mass (a : A) :
    (uniformLaw A).toMeasure {a} = (Fintype.card A : ℝ≥0∞)⁻¹ := by
  unfold uniformLaw
  exact (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)).trans
    (PMF.uniformOfFintype_apply a)

private lemma uniform_equiv (e : A ≃ B) :
    (uniformLaw A).toMeasure.map e = (uniformLaw B).toMeasure := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _),
    show e ⁻¹' {b} = {e.symm b} from Set.ext fun _ => e.eq_symm_apply.symm, mass, mass, Fintype.card_congr e]

private lemma uniform_prod :
    (uniformLaw (A × B)).toMeasure =
    (uniformLaw A).toMeasure.prod (uniformLaw B).toMeasure := by
  apply Measure.ext_of_singleton
  rintro ⟨a,b⟩
  rw [mass, ← singleton_prod_singleton, Measure.prod_prod, mass, mass,
    Fintype.card_prod, Nat.cast_mul]
  exact ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _))

private lemma uniform_pi (k : ℕ) :
    (uniformLaw (Fin k → A)).toMeasure =
    Measure.pi (fun _ : Fin k => (uniformLaw A).toMeasure) := by
  apply Measure.ext_of_singleton
  intro x
  rw [mass, Measure.pi_singleton]
  simp [mass, ENNReal.inv_pow]

private def grid (T : Table) : ProbabilityMeasure I :=
  letI := T.law
  (uniformLaw (Fin T.size)).map (measurable_of_finite (scale T.size)).aemeasurable

private lemma gen_eq (T : Table) (k : ℕ) :
    (profile T k).toMeasure.map (generators k) =
    Measure.pi (fun _ : Fin k => (grid T).toMeasure) := by
  let _ := T.law
  have hc : Continuous (generators k) := by unfold generators; fun_prop
  unfold profile grid
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hc.measurable (measurable_of_finite _), uniform_pi]
  have h : generators k ∘ observation T k =
      (fun (x : Fin k → Fin T.size) i => scale T.size (x i)) := by
    funext a i
    simp [generators, observation]
  rw [h]
  exact Measure.pi_map_pi (X := fun _ : Fin k => Fin T.size) (Y := fun _ => I)
    (μ := fun _ => (uniformLaw (Fin T.size)).toMeasure) (f := fun _ => scale T.size)
    (fun _ => (measurable_of_finite _).aemeasurable)

private def substitute {k : ℕ} {G : Type} [Group G] (e : Words k ≃* Words k)
    (a : Fin k → G) (i : Fin k) := FreeGroup.lift a (e (FreeGroup.of i))

private lemma eval_sub {k : ℕ} {G : Type} [Group G] (e : Words k ≃* Words k)
    (a : Fin k → G) (w : Words k) :
    FreeGroup.lift a (e w) = FreeGroup.lift (substitute e a) w :=
  FreeGroup.lift_unique ((FreeGroup.lift a).comp e.toMonoidHom) (fun _ => rfl)

private lemma undo_sub {k : ℕ} {G : Type} [Group G] (e : Words k ≃* Words k)
    (a : Fin k → G) : substitute e.symm (substitute e a) = a := by
  funext i
  change FreeGroup.lift (substitute e a) (e.symm (FreeGroup.of i)) = _
  rw [← eval_sub, e.apply_symm_apply, FreeGroup.lift_apply_of]

private lemma basis_eq (T : Table) (k : ℕ) (e : Words k ≃* Words k) :
    (profile T k).toMeasure.map (changeBasis k e) = (profile T k).toMeasure := by
  let _ := T.law
  let p : Equiv.Perm (Fin k → Fin T.size) :=
    ⟨substitute e, substitute e.symm, undo_sub e, undo_sub e.symm⟩
  have h : changeBasis k e ∘ observation T k = observation T k ∘ p := by
    funext x w
    exact congrArg (scale T.size) (eval_sub e x w)
  have hc : Continuous (changeBasis k e) := by unfold changeBasis; fun_prop
  unfold profile
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hc.measurable (measurable_of_finite _), h,
    ← Measure.map_map (measurable_of_finite _) (measurable_of_finite p), uniform_equiv]

private lemma eval_block {k l : ℕ} {G : Type} [Group G] (j : Fin k → Fin l)
    (a : Fin l → G) (w : Words k) :
    FreeGroup.lift a (FreeGroup.map j w) = FreeGroup.lift (a ∘ j) w :=
  FreeGroup.lift_unique ((FreeGroup.lift a).comp (FreeGroup.map j))
    (fun i => by simp [FreeGroup.map.of])

private lemma blocks_eq (T : Table) (k l : ℕ) :
    (profile T (k+l)).toMeasure.map (blocks k l) =
    (profile T k).toMeasure.prod (profile T l).toMeasure := by
  let _ := T.law
  let p : (Fin (k+l) → Fin T.size) ≃ (Fin k → Fin T.size) × (Fin l → Fin T.size) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  have h : blocks k l ∘ observation T (k+l) =
      Prod.map (observation T k) (observation T l) ∘ p := by
    funext a
    apply Prod.ext
    · funext w
      exact congrArg (scale T.size) (eval_block (Fin.castAdd l) a w)
    · funext w
      exact congrArg (scale T.size) (eval_block (Fin.natAdd k) a w)
  have hc : Continuous (blocks k l) := by unfold blocks; fun_prop
  unfold profile
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hc.measurable (measurable_of_finite _), h,
    ← Measure.map_map (measurable_of_finite _) (measurable_of_finite p),
    uniform_equiv, uniform_prod,
    Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _)]

private lemma riemann (g : ℝ → ℝ) (hg : Continuous g) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (n : ℝ)⁻¹ * g (i / (n : ℝ)))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, g x)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hg.continuousOn : ContinuousOn g (Icc 0 1))) (ε/2) (half_pos hε)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)]
    with n hn hsmall
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hstep : (n : ℝ)⁻¹ < δ := by simpa using hsmall
  let a : ℕ → ℝ := fun i => (i : ℝ) / n
  have ha (i : ℕ) : a (i+1) - a i = (n : ℝ)⁻¹ := by
    simp [a, div_eq_mul_inv, add_mul]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := n) (a := a)
    (fun i _ => hg.intervalIntegrable (a i) (a (i+1)) (μ := volume))
  rw [show a 0 = 0 by simp [a], show a n = 1 by exact div_self hn'.ne'] at hsum
  rw [Real.dist_eq, ← hsum, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (ε/2) * (n : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hleft : 0 ≤ a i := div_nonneg (Nat.cast_nonneg _) hn'.le
      have hright : a (i+1) ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast (Nat.succ_le_of_lt hi'))
      have hle : a i ≤ a (i+1) := sub_nonneg.mp (by rw [ha]; positivity)
      have hcell : ‖∫ x in a i..a (i+1), (g (a i) - g x)‖ ≤
          (ε/2) * |a (i+1) - a i| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro x hx
        rw [uIoc_of_le hle] at hx
        have hdist : dist (a i) x < δ := by
          rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
          exact lt_of_le_of_lt (sub_le_sub hx.2 (le_refl (a i))) (by rw [ha]; exact hstep)
        rw [← dist_eq_norm]
        exact (hmod _ ⟨hleft, hle.trans hright⟩ _
          ⟨hleft.trans hx.1.le, hx.2.trans hright⟩ hdist).le
      rw [intervalIntegral.integral_sub intervalIntegrable_const
          (hg.intervalIntegrable _ _), intervalIntegral.integral_const, ha,
          abs_of_pos (inv_pos.mpr hn'), smul_eq_mul, Real.norm_eq_abs] at hcell
      exact hcell
    _ = ε/2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    _ < ε := half_lt_self hε

private def lebesgue : ProbabilityMeasure I := ⟨volume, inferInstance⟩

private lemma grid_converges (u : ℕ → Table) (hu : Tendsto (fun n => (u n).size) atTop atTop) :
    Tendsto (fun n => grid (u n)) atTop (𝓝 lebesgue) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let g : ℝ → ℝ := fun x => f (projIcc 0 1 zero_le_one x)
  have hg : Continuous g := f.continuous.comp continuous_projIcc
  have eint : (∫ x, f x ∂lebesgue.toMeasure) = ∫ x in (0 : ℝ)..1, g x := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    have h := unitInterval.measurePreserving_coe.integral_comp
      unitInterval.measurableEmbedding_coe g
    simp only [g, projIcc_val] at h
    exact h
  rw [eint]
  refine ((riemann g hg).comp hu).congr' (Eventually.of_forall fun n => ?_)
  let T := u n
  let _ := T.law
  change (∑ i ∈ Finset.range T.size, (T.size : ℝ)⁻¹ * g (i / (T.size : ℝ))) =
    ∫ x, f x ∂(grid T).toMeasure
  unfold grid
  rw [ProbabilityMeasure.toMeasure_map, integral_map (measurable_of_finite _).aemeasurable
    f.continuous.aestronglyMeasurable, integral_fintype Integrable.of_finite,
    ← Fin.sum_univ_eq_sum_range (fun i : ℕ => (T.size : ℝ)⁻¹ * g (i / (T.size : ℝ)))]
  apply Finset.sum_congr rfl
  intro i _
  have he : g (i.val / (T.size : ℝ)) = f (scale T.size i) :=
    congrArg f (projIcc_val zero_le_one (scale T.size i))
  simp [he, Measure.real, mass]

private lemma eval_mul {G : Type} [Group G] (a : Fin 2 → G) :
    FreeGroup.lift a (FreeGroup.of 0 * FreeGroup.of 1) = a 0 * a 1 := by
  rw [map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]

private lemma continuous_pair {p : I × I × I → I × I} (h : PairProjection p) :
    Continuous p := by
  rcases h with rfl | rfl | rfl <;> fun_prop

/- 每对坐标都是原始两个抽样点经过一个双射再缩放得到的。
   后两种双射的逆分别使用左除和右除。 -/
private lemma pair_eq (T : Table) {p : I × I × I → I × I} (h : PairProjection p) :
    (multiplication (profile T)).toMeasure.map p =
    (grid T).toMeasure.prod (grid T).toMeasure := by
  let _ := T.law
  have he : ∃ e : (Fin 2 → Fin T.size) ≃ Fin T.size × Fin T.size,
      (p ∘ triple) ∘ observation T 2 = Prod.map (scale T.size) (scale T.size) ∘ e := by
    rcases h with rfl | rfl | rfl
    · refine ⟨finTwoArrowEquiv _, ?_⟩
      funext a
      simp only [Function.comp_apply, triple, observation, FreeGroup.lift_apply_of]
      rfl
    · refine ⟨(finTwoArrowEquiv _).trans
        (Equiv.prodShear (Equiv.refl _) Equiv.mulLeft), ?_⟩
      funext a
      simp only [Function.comp_apply, triple, observation, eval_mul, FreeGroup.lift_apply_of]
      rfl
    · refine ⟨(finTwoArrowEquiv _).trans ((Equiv.prodComm _ _).trans
        (Equiv.prodShear (Equiv.refl _) Equiv.mulRight)), ?_⟩
      funext a
      simp only [Function.comp_apply, triple, observation, eval_mul, FreeGroup.lift_apply_of]
      rfl
  obtain ⟨e, he⟩ := he
  have ht : Continuous triple := by unfold triple; fun_prop
  unfold multiplication profile grid
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_pair h).measurable ht.measurable,
    Measure.map_map ((continuous_pair h).comp ht).measurable (measurable_of_finite _),
    he, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite e),
    uniform_equiv, uniform_prod,
    Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _)]

private lemma coherent_limit (u : ℕ → Table) (P : Profile)
    (hu : Tendsto (fun n => (u n).size) atTop atTop)
    (hp : Tendsto (fun n => profile (u n)) atTop (𝓝 P)) : Coherent P := by
  have h := tendsto_pi_nhds.mp hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have hc : Continuous (generators k) := by unfold generators; fun_prop
    have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (h k) hc
    have hg : Tendsto (fun n (_ : Fin k) => grid (u n)) atTop
        (𝓝 (fun _ : Fin k => lebesgue)) :=
      tendsto_pi_nhds.mpr fun _ => grid_converges u hu
    have hpi := (ProbabilityMeasure.continuous_pi (α := fun _ : Fin k => I)).continuousAt.tendsto.comp hg
    exact congrArg ProbabilityMeasure.toMeasure
      (tendsto_nhds_unique_of_eventuallyEq hm hpi (Eventually.of_forall fun n =>
        ProbabilityMeasure.toMeasure_injective (gen_eq (u n) k)))
  · intro k e
    have hc : Continuous (changeBasis k e) := by unfold changeBasis; fun_prop
    have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (h k) hc
    exact congrArg ProbabilityMeasure.toMeasure
      (tendsto_nhds_unique_of_eventuallyEq hm (h k) (Eventually.of_forall fun n =>
        ProbabilityMeasure.toMeasure_injective (basis_eq (u n) k e)))
  · intro k l
    have hc : Continuous (blocks k l) := by unfold blocks; fun_prop
    have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (h (k+l)) hc
    have hprod := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      ((h k).prodMk_nhds (h l))
    exact congrArg ProbabilityMeasure.toMeasure
      (tendsto_nhds_unique_of_eventuallyEq hm hprod (Eventually.of_forall fun n =>
        ProbabilityMeasure.toMeasure_injective (blocks_eq (u n) k l)))
  · intro p hproj
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (h 2)
      (show Continuous triple by unfold triple; fun_prop)
    have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht
      (continuous_pair hproj)
    have hg := grid_converges u hu
    have hprod := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (hg.prodMk_nhds hg)
    exact congrArg ProbabilityMeasure.toMeasure
      (tendsto_nhds_unique_of_eventuallyEq hm hprod (Eventually.of_forall fun n =>
        ProbabilityMeasure.toMeasure_injective (pair_eq (u n) hproj)))

theorem OMA.solution : type_of% @OMA.S_mo_404528_c2.main := by
  let F := Filter.comap Table.size atTop
  let K := {P : Profile | MapClusterPt P F profile}
  have mem (P : Profile) : P ∈ K ↔ ∃ u : ℕ → Table,
      Tendsto (fun n => (u n).size) atTop atTop ∧
      Tendsto (fun n => profile (u n)) atTop (𝓝 P) := by
    change MapClusterPt P (Filter.comap Table.size atTop) profile ↔ _
    constructor
    · intro h
      obtain ⟨u, hp, hu⟩ := h.exists_seq_tendsto
      exact ⟨u, tendsto_comap_iff.mp hu, hp⟩
    · rintro ⟨u, hu, hp⟩
      have h : MapClusterPt P atTop (profile ∘ u) := hp.mapClusterPt
      exact (mapClusterPt_comp.mp h).mono (tendsto_comap_iff.mpr hu)
  refine ⟨K, ?_, ?_, mem, ?_, ?_⟩
  · let u : ℕ → Table := fun n =>
      ⟨n+1, Nat.succ_pos _, (Multiplicative.ofAdd (α := Fin (n+1))).group⟩
    have hu : Tendsto (fun n => (u n).size) atTop atTop := tendsto_add_atTop_nat 1
    obtain ⟨P, s, hs, hp⟩ := CompactSpace.tendsto_subseq (fun n => profile (u n))
    exact ⟨P, (mem P).mpr ⟨u ∘ s, hu.comp hs.tendsto_atTop, hp⟩⟩
  · exact (isClosed_setOfPred_clusterPt (f := Filter.map profile F)).isCompact
  · intro P hP
    obtain ⟨u, hu, hp⟩ := (mem P).mp hP
    exact coherent_limit u P hu hp
  · intro u hu
    obtain ⟨P, s, hs, hp⟩ := CompactSpace.tendsto_subseq (fun n => profile (u n))
    refine ⟨P, (mem P).mpr ⟨u ∘ s, hu.comp hs.tendsto_atTop, hp⟩, s, hs, hp, ?_⟩
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (tendsto_pi_nhds.mp hp 2) (show Continuous triple by unfold triple; fun_prop)

end
