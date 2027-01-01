import OMAStatements.S_mo_404528_c2

noncomputable section

open MeasureTheory Filter Topology Set
open scoped unitInterval ENNReal
open OMA.S_mo_404528_c2

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B]

lemma mass (a : A) : (uniformLaw A).toMeasure {a} = (Fintype.card A : ℝ≥0∞)⁻¹ :=
  (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)).trans
    (PMF.uniformOfFintype_apply a)

lemma uniform_equiv (e : A ≃ B) : (uniformLaw A).toMeasure.map e = (uniformLaw B).toMeasure :=
  Measure.ext_of_singleton fun b => by
    simp [Measure.map_apply (measurable_of_finite e), ← e.image_symm_eq_preimage, mass,
      Fintype.card_congr e]

lemma uniform_prod : (uniformLaw (A × B)).toMeasure =
    (uniformLaw A).toMeasure.prod (uniformLaw B).toMeasure :=
  Measure.ext_of_singleton fun (a, b) => by
    rw [mass, ← singleton_prod_singleton, Measure.prod_prod, mass, mass, Fintype.card_prod,
      Nat.cast_mul, ENNReal.mul_inv] <;> simp

lemma push {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z] {o : A → Y} {f : Y → Z}
    {g : B → Z} (hf : Measurable f) (e : A ≃ B) (h : ∀ a, f (o a) = g (e a)) :
    ((uniformLaw A).toMeasure.map o).map f = (uniformLaw B).toMeasure.map g := by
  rw [← uniform_equiv e, Measure.map_map hf (measurable_of_finite _),
    Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
  exact congrArg (Measure.map · _) (funext h)

def grid (T : Table) : ProbabilityMeasure I :=
  letI := T.law
  (uniformLaw (Fin T.size)).map (measurable_of_finite (scale T.size)).aemeasurable

lemma gen_eq (T : Table) (k : ℕ) : (profile T k).toMeasure.map (generators k) =
    Measure.pi (fun _ : Fin k => (grid T).toMeasure) := by
  let _ := T.law
  refine (push (g := fun x i => scale T.size (x i)) (by unfold generators; fun_prop)
    (Equiv.refl _) fun a => funext fun i => by simp [generators, observation]).trans ?_
  rw [show (uniformLaw (Fin k → Fin T.size)).toMeasure =
      Measure.pi fun _ => (uniformLaw (Fin T.size)).toMeasure from
    Measure.ext_of_singleton fun x => by simp [mass, ENNReal.inv_pow]]
  exact Measure.pi_map_pi fun _ => (measurable_of_finite _).aemeasurable

lemma basis_eq (T : Table) (k : ℕ) (e : Words k ≃* Words k) :
    (profile T k).toMeasure.map (changeBasis k e) = (profile T k).toMeasure := by
  let _ := T.law
  let p : Equiv.Perm (Fin k → Fin T.size) :=
    FreeGroup.lift.trans ((MulEquiv.monoidHomCongrLeftEquiv e.symm).trans FreeGroup.lift.symm)
  exact push (by unfold changeBasis; fun_prop) p fun a => funext fun w => by
    simp [p, changeBasis, observation]

lemma eval_block {k l : ℕ} {G : Type} [Group G] (j : Fin k → Fin l) (a : Fin l → G)
    (w : Words k) : FreeGroup.lift a (FreeGroup.map j w) = FreeGroup.lift (a ∘ j) w :=
  FreeGroup.lift_unique ((FreeGroup.lift a).comp (FreeGroup.map j)) (by simp)

lemma blocks_eq (T : Table) (k l : ℕ) : (profile T (k+l)).toMeasure.map (blocks k l) =
    (profile T k).toMeasure.prod (profile T l).toMeasure := by
  let _ := T.law
  refine (push (g := Prod.map (observation T k) (observation T l))
    (by unfold blocks; fun_prop) (Fin.appendEquiv k l).symm fun a => Prod.ext
      (funext fun w => congrArg (scale _) (eval_block _ a w))
      (funext fun w => congrArg (scale _) (eval_block _ a w))).trans ?_
  rw [uniform_prod, ← Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _)]
  rfl

lemma ct : Continuous triple := by unfold triple; fun_prop

lemma continuous_pair {p : I × I × I → I × I} (h : PairProjection p) : Continuous p := by
  rcases h with rfl | rfl | rfl <;> fun_prop

/- 每对坐标都是原始两个抽样点经过一个双射再缩放得到的。
   后两种双射的逆分别使用左除和右除。 -/
lemma pair_eq (T : Table) {p : I × I × I → I × I} (h : PairProjection p) :
    (multiplication (profile T)).toMeasure.map p =
    (grid T).toMeasure.prod (grid T).toMeasure := by
  let _ := T.law
  have ⟨e, he⟩ : ∃ e : (Fin 2 → Fin T.size) ≃ Fin T.size × Fin T.size,
      ∀ a, p (triple (observation T 2 a)) = Prod.map (scale T.size) (scale T.size) (e a) := by
    rcases h with rfl | rfl | rfl
    exacts [⟨finTwoArrowEquiv _, fun a => by simp [triple, observation, MonoidHom.map_mul]⟩,
      ⟨(finTwoArrowEquiv _).trans (Equiv.prodShear (.refl _) Equiv.mulLeft),
        fun a => by simp [triple, observation, MonoidHom.map_mul]⟩,
      ⟨(finTwoArrowEquiv _).trans ((Equiv.prodComm _ _).trans
        (Equiv.prodShear (.refl _) Equiv.mulRight)),
        fun a => by simp [triple, observation, MonoidHom.map_mul]⟩]
  refine (Measure.map_map (continuous_pair h).measurable ct.measurable).trans
    ((push ((continuous_pair h).comp ct).measurable e he).trans ?_)
  rw [uniform_prod, ← Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _)]
  rfl

lemma grid_converges (u : ℕ → Table) (hu : Tendsto (fun n => (u n).size) atTop atTop) :
    Tendsto (fun n => grid (u n)) atTop (𝓝 ⟨volume, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
  let g : ℝ → ℝ := fun x => f (projIcc 0 1 zero_le_one x)
  have hg : Continuous g := f.continuous.comp continuous_projIcc
  have hm (n : ℕ) : Measurable fun x : ℝ => g (⌊x * n⌋₊ / n) := hg.measurable.comp (by fun_prop)
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := 0) (b := 1) (l := atTop) (F := fun (n : ℕ) x => g (⌊x * n⌋₊ / n)) (f := g) (fun _ => ‖f‖)
    (.of_forall fun n => (hm n).aestronglyMeasurable)
    (.of_forall fun n => .of_forall fun x _ => f.norm_coe_le_norm _) intervalIntegrable_const
    (.of_forall fun x hx => (hg.tendsto x).comp ((tendsto_nat_floor_mul_div_atTop (by
      rw [uIoc_of_le zero_le_one] at hx; exact hx.1.le)).comp tendsto_natCast_atTop_atTop))
  rw [show ∫ x in (0 : ℝ)..1, g x = ∫ x : I, f x by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_subtype measurableSet_Icc]
    simp [g]] at h
  refine (h.comp hu).congr fun k => ?_
  let T := u k
  let _ := T.law
  have hn : (0 : ℝ) < T.size := Nat.cast_pos.mpr T.pos
  have hc (i : Fin T.size) : ∫ x in (i : ℕ) / (T.size : ℝ)..(i+1 : ℕ) / (T.size : ℝ),
      g (⌊x * T.size⌋₊ / T.size) = (T.size : ℝ)⁻¹ * f (scale T.size i) := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => f (scale T.size i))]
    · simp [add_div]
    filter_upwards [volume.ae_ne (((i+1 : ℕ) : ℝ) / T.size)] with x hx hx'
    rw [uIoc_of_le (by gcongr; omega), mem_Ioc, div_lt_iff₀ hn, le_div_iff₀ hn] at hx'
    rw [(Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hx'.1.le)).2 ⟨hx'.1.le,
      mod_cast hx'.2.lt_of_ne fun h => hx (by rw [← h]; field_simp)⟩]
    exact congrArg f (projIcc_val zero_le_one (scale T.size i))
  change _ = ∫ x, f x ∂(uniformLaw (Fin T.size)).toMeasure.map (scale T.size)
  rw [integral_map (measurable_of_finite _).aemeasurable f.continuous.aestronglyMeasurable,
    integral_fintype .of_finite]
  simp only [Measure.real, mass, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, ← hc]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∫ x in (i : ℕ) / (T.size : ℝ)..(i+1 : ℕ) / (T.size : ℝ),
      g (⌊x * T.size⌋₊ / T.size)),
    intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => (i : ℝ) / T.size)
      fun i _ => (intervalIntegrable_const (c := ‖f‖)).mono_fun' (hm _).aestronglyMeasurable
        (.of_forall fun _ => f.norm_coe_le_norm _),
    Nat.cast_zero, zero_div, div_self hn.ne']
  rfl

lemma limit_eq {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} {f : X → Y}
    {m : ℕ → ProbabilityMeasure Y} {l : ProbabilityMeasure Y} (h : Tendsto μ atTop (𝓝 ν))
    (hf : Continuous f) (hm : Tendsto m atTop (𝓝 l))
    (e : ∀ n, (μ n).toMeasure.map f = (m n).toMeasure) : ν.toMeasure.map f = l.toMeasure :=
  congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique_of_eventuallyEq
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hf) hm
    (.of_forall fun n => ProbabilityMeasure.toMeasure_injective (e n)))

lemma coherent_limit (u : ℕ → Table) (P : Profile)
    (hu : Tendsto (fun n => (u n).size) atTop atTop)
    (hp : Tendsto (fun n => profile (u n)) atTop (𝓝 P)) : Coherent P := by
  have h := tendsto_pi_nhds.mp hp
  have hg := grid_converges u hu
  have hprod := fun {k l} {a : ℕ → ProbabilityMeasure (Labels k)} {b : ℕ → ProbabilityMeasure (Labels l)} {x y}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y)) =>
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (ha.prodMk_nhds hb)
  refine ⟨fun k => ?_, fun k e => ?_, fun k l => ?_, fun p hp => ?_⟩
  · exact limit_eq (h k) (by unfold generators; fun_prop)
      ((ProbabilityMeasure.continuous_pi (α := fun _ : Fin k => I)).continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr fun _ => hg)) fun n => gen_eq (u n) k
  · exact limit_eq (h k) (by unfold changeBasis; fun_prop) (h k) fun n => basis_eq (u n) k e
  · exact limit_eq (h (k+l)) (by unfold blocks; fun_prop)
      (hprod (h k) (h l)) fun n => blocks_eq (u n) k l
  · refine (Measure.map_map (continuous_pair hp).measurable ct.measurable).trans
      (limit_eq (h 2) ((continuous_pair hp).comp ct)
        (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hg.prodMk_nhds hg))
        fun n => ?_)
    exact (Measure.map_map (continuous_pair hp).measurable ct.measurable).symm.trans (pair_eq (u n) hp)

theorem OMA.solution : type_of% @OMA.S_mo_404528_c2.main := by
  have mem (P : Profile) : MapClusterPt P (comap Table.size atTop) profile ↔ ∃ u : ℕ → Table,
      Tendsto (fun n => (u n).size) atTop atTop ∧
      Tendsto (fun n => profile (u n)) atTop (𝓝 P) := by
    refine ⟨fun h => ?_, fun ⟨u, hu, hp⟩ =>
      (mapClusterPt_comp.mp hp.mapClusterPt).mono (tendsto_comap_iff.mpr hu)⟩
    obtain ⟨u, hp, hu⟩ := h.exists_seq_tendsto
    exact ⟨u, tendsto_comap_iff.mp hu, hp⟩
  refine ⟨{P | MapClusterPt P (comap Table.size atTop) profile}, ?_,
    isClosed_setOfPred_clusterPt.isCompact, mem, fun P hP =>
      let ⟨u, hu, hp⟩ := (mem P).mp hP; coherent_limit u P hu hp, fun u hu => ?_⟩
  · obtain ⟨P, s, hs, hp⟩ := CompactSpace.tendsto_subseq fun n =>
      profile ⟨n+1, n.succ_pos, Multiplicative.ofAdd.group⟩
    exact ⟨P, (mem P).mpr ⟨_, (tendsto_add_atTop_nat 1).comp hs.tendsto_atTop, hp⟩⟩
  · obtain ⟨P, s, hs, hp⟩ := CompactSpace.tendsto_subseq fun n => profile (u n)
    exact ⟨P, (mem P).mpr ⟨u ∘ s, hu.comp hs.tendsto_atTop, hp⟩, s, hs, hp,
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (tendsto_pi_nhds.mp hp 2) ct⟩

end
