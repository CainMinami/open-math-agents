import OMAStatements.S_mo_177223_c2

open OMA.S_mo_177223_c2 Set Topology

noncomputable section
namespace MO177223

variable {K 𝕜 : Type} [TopologicalSpace K] [CompactSpace K] [RCLike 𝕜]

abbrev Test (𝕜 : Type) [RCLike 𝕜] (F : Set K) :=
  {g : C(K, 𝕜) // ‖g‖ ≤ 1 ∧ tsupport g ⊆ Fᶜ}

instance (F : Set K) : Nonempty (Test 𝕜 F) :=
  ⟨⟨0, by simp, by simp⟩⟩

def outside (F : Set K) (L : Ball K 𝕜) := ⨆ g : Test 𝕜 F, ‖L.val g.val‖

lemma bounded (F : Set K) (L : Ball K 𝕜) :
    BddAbove (range fun g : Test 𝕜 F => ‖L.val g.val‖) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨g, rfl⟩
  exact (L.val.toStrongDual.le_opNorm g.val).trans
    (mul_le_one₀ L.property (norm_nonneg _) g.property.1)

lemma upper (F : Set K) (ε : ℝ) : SigmaTwo (B 𝕜 F ε) := by
  let C := fun q : ℚ => {L : Ball K 𝕜 | ‖L.val.toStrongDual‖ ≤ (q : ℝ)}
  let U := fun q : ℚ => {L : Ball K 𝕜 | (q : ℝ) - ε < outside F L}
  refine ⟨C, U, ?_, ?_, ?_⟩
  · intro q
    simpa [C, Metric.closedBall, dist_zero_right, preimage, Function.comp_def] using
      (WeakDual.isClosed_closedBall (0 : StrongDual 𝕜 C(K, 𝕜)) (q : ℝ)).preimage
        (continuous_subtype_val (p := fun L : WeakDual 𝕜 C(K, 𝕜) => ‖L.toStrongDual‖ ≤ 1))
  · intro q
    have e : U q = ⋃ g : Test 𝕜 F, {L : Ball K 𝕜 | (q : ℝ) - ε < ‖L.val g.val‖} := by
      ext L
      rw [mem_iUnion]
      exact lt_ciSup_iff (bounded F L)
    rw [e]
    exact isOpen_iUnion fun g => isOpen_lt continuous_const
      ((WeakDual.eval_continuous g.val).comp continuous_subtype_val).norm
  · ext L
    rw [mem_iUnion]
    change ‖L.val.toStrongDual‖ - outside F L < ε ↔
      ∃ q : ℚ, ‖L.val.toStrongDual‖ ≤ (q : ℝ) ∧ (q : ℝ) - ε < outside F L
    constructor
    · intro h
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show ‖L.val.toStrongDual‖ < outside F L + ε by linarith)
      exact ⟨q, hq.le, by linarith⟩
    · rintro ⟨q, h, h'⟩
      linarith

lemma measurable {X : Type} [TopologicalSpace X] {s : Set X} (hs : SigmaTwo s) :
    @MeasurableSet X (borel _) s := by
  let := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨C, U, hc, hu, rfl⟩ := hs
  exact MeasurableSet.iUnion fun q => (hc q).measurableSet.inter (hu q).measurableSet

lemma residualSubset {X : Type} [TopologicalSpace X] [BaireSpace X] {s : Set X}
    (hs : SigmaTwo s) (hd : Dense sᶜ) : ∃ t ⊆ sᶜ, IsGδ t ∧ Dense t := by
  obtain ⟨C, U, hc, hu, e⟩ := hs
  let V := fun q => (closure (C q ∩ U q))ᶜ
  have ho : ∀ q, IsOpen (V q) := fun _ => isClosed_closure.isOpen_compl
  refine ⟨⋂ q, V q, ?_, IsGδ.iInter_of_isOpen ho, dense_iInter_of_isOpen ho ?_⟩
  · intro x hx h
    rw [e, mem_iUnion] at h
    obtain ⟨q, hq⟩ := h
    exact mem_iInter.mp hx q (subset_closure hq)
  · intro q
    rw [dense_iff_inter_open]
    intro W hw hne
    by_contra hem
    have sub : W ⊆ closure (C q ∩ U q) := by
      intro x hx
      by_contra h
      exact hem ⟨x, hx, h⟩
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, _, hyu⟩ := mem_closure_iff.mp (sub hx) W hw hx
    obtain ⟨z, ⟨hz, hzu⟩, hzs⟩ := dense_iff_inter_open.mp hd _ (hw.inter (hu q)) ⟨y, hy, hyu⟩
    apply hzs
    rw [e]
    exact mem_iUnion.mpr ⟨q, closure_minimal inter_subset_left (hc q) (sub hz), hzu⟩

def dirac (x : K) : Ball K ℝ :=
  ⟨StrongDual.toWeakDual (ContinuousMap.evalCLM ℝ x : StrongDual ℝ C(K, ℝ)),
    (ContinuousMap.evalCLM ℝ x : StrongDual ℝ C(K, ℝ)).opNorm_le_bound zero_le_one
      (fun g => by simpa using g.norm_coe_le_norm x)⟩

lemma contDirac : Continuous (dirac (K := K)) :=
  Continuous.subtype_mk (WeakDual.continuous_of_continuous_eval fun g => g.continuous) _

lemma vanish {F : Set K} (g : Test ℝ F) {x : K} (hx : x ∈ F) : g.val x = 0 := by
  by_contra h
  exact g.property.2 (subset_closure (show x ∈ Function.support g.val from h)) hx

lemma zeroOutside (F : Set K) (L : Ball K ℝ) (h : ∀ g : Test ℝ F, L.val g.val = 0) :
    outside F L = 0 := by simp [outside, h]

lemma diracNorm (x : K) : ‖(dirac x).val.toStrongDual‖ = 1 := by
  apply le_antisymm (dirac x).property
  have h := (dirac x).val.toStrongDual.le_opNorm (1 : C(K, ℝ))
  change ‖(1 : ℝ)‖ ≤ _ at h
  let : Nonempty K := ⟨x⟩
  simpa using h

variable {D : Type} [TopologicalSpace D] [DiscreteTopology D]
open scoped OnePoint

lemma peak (x : D) : ∃ g : Test ℝ ({∞} : Set (OnePoint D)), g.val x = 1 := by
  let s : Set (OnePoint D) := {↑x}
  have hs : IsClopen s := by
    refine ⟨isClosed_singleton, ?_⟩
    exact (OnePoint.isOpen_iff_of_notMem (show ∞ ∉ s from OnePoint.infty_ne_coe x)).mpr
      (isOpen_discrete _)
  let g : C(OnePoint D, ℝ) := ⟨s.indicator (fun _ => 1), hs.continuous_indicator continuous_const⟩
  have hg : ‖g‖ ≤ 1 := by
    apply (g.norm_le zero_le_one).mpr
    intro y
    by_cases h : y ∈ s <;> simp [g, h]
  have ht : tsupport g ⊆ s := by
    apply closure_minimal _ hs.isClosed
    intro y hy
    by_contra h
    exact hy (indicator_of_notMem h (fun _ => (1 : ℝ)))
  refine ⟨⟨g, hg, ht.trans ?_⟩, by simp [g,s]⟩
  exact singleton_subset_iff.mpr (OnePoint.coe_ne_infty x)

lemma peakMem (x : D) : dirac (x : OnePoint D) ∈ B ℝ {∞} 1 := by
  let L := dirac (x : OnePoint D)
  change ‖L.val.toStrongDual‖ - outside {∞} L < 1
  obtain ⟨g, hg⟩ := peak x
  have h : ‖L.val g.val‖ ≤ outside {∞} L :=
    le_ciSup (bounded {∞} L) g
  change ‖g.val x‖ ≤ outside {∞} L at h
  rw [hg, norm_one] at h
  exact sub_lt_iff_lt_add.mpr (L.property.trans_lt (lt_add_of_pos_right _ (zero_lt_one.trans_le h)))

lemma notFSigma [Uncountable D] :
    ¬ ∃ C : ℕ → Set (Ball (OnePoint D) ℝ), (∀ n, IsClosed (C n)) ∧
      B ℝ {∞} 1 = ⋃ n, C n := by
  rintro ⟨C, hc, e⟩
  have hinf : dirac (∞ : OnePoint D) ∉ B ℝ {∞} 1 := by
    change ¬ ‖(dirac (∞ : OnePoint D)).val.toStrongDual‖ - outside {∞} (dirac ∞) < 1
    rw [diracNorm, zeroOutside {∞} (dirac (∞ : OnePoint D)) (fun g => vanish g (mem_singleton _))]
    norm_num
  let S := fun n => OnePoint.some ⁻¹' (dirac ⁻¹' C n)
  have hS : ∀ n, (S n).Countable := by
    intro n
    have hn : ∞ ∉ dirac ⁻¹' C n := by
      intro h
      apply hinf
      rw [e]
      exact mem_iUnion_of_mem n h
    exact ((OnePoint.isClosed_iff_of_notMem hn).mp
      ((hc n).preimage contDirac)).2.finite_of_discrete.countable
  apply (not_countable_univ (α := D))
  apply (countable_iUnion hS).mono
  intro x _
  have hx := peakMem x
  rw [e, mem_iUnion] at hx
  exact mem_iUnion.mpr hx

lemma ballCompact : CompactSpace (Ball K ℝ) := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact {x : WeakDual ℝ C(K, ℝ) | ‖x.toStrongDual‖ ≤ 1}
  simpa [Metric.closedBall, preimage, dist_zero_right] using
    WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(K, ℝ)) 1

lemma full (L : Ball K ℝ) : L ∈ B ℝ univ 1 ↔ ‖L.val.toStrongDual‖ < 1 := by
  change ‖L.val.toStrongDual‖ - outside univ L < 1 ↔ _
  have hz : outside univ L = 0 := by
    apply zeroOutside
    intro g
    have h : g.val = 0 := ContinuousMap.ext fun _ => vanish g (mem_univ _)
    rw [h, map_zero]
  rw [hz, sub_zero]

lemma smallDense : Dense (B ℝ (univ : Set K) 1) := by
  intro L
  rw [mem_closure_iff]
  intro W hw hl
  obtain ⟨V, hv, rfl⟩ := isOpen_induced_iff.mp hw
  have h1 : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact right_mem_Icc.mpr zero_le_one
  obtain ⟨t, ht, ht0, ht1⟩ := mem_closure_iff.mp h1 _
    (hv.preimage (show Continuous (fun t : ℝ => t • L.val) from
      continuous_id.smul continuous_const)) (by simpa using (show L.val ∈ V from hl))
  have hn : ‖(t • L.val).toStrongDual‖ < 1 := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact lt_of_le_of_lt (mul_le_of_le_one_right ht0 L.property) ht1
  exact ⟨⟨_, hn.le⟩, ht, (full _).mpr hn⟩

lemma largeDiff (x : D) :
    1 ≤ ‖((dirac (x : OnePoint D)).val - (dirac ∞).val).toStrongDual‖ := by
  obtain ⟨g, hg⟩ := peak x
  let d := ((dirac (x : OnePoint D)).val - (dirac ∞).val).toStrongDual
  have h := d.le_opNorm g.val
  change ‖g.val x - g.val ∞‖ ≤ ‖d‖ * ‖g.val‖ at h
  rw [hg, vanish g rfl, sub_zero, norm_one] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) g.property.1)

-- Every weak-star neighbourhood admits a whole short line segment of
-- perturbations. Its endpoint has norm at least one, so it meets the sphere.
lemma sphereDense [Infinite D] : Dense (B ℝ (univ : Set (OnePoint D)) 1)ᶜ := by
  intro L
  rw [mem_closure_iff]
  intro W hw hl
  obtain ⟨V, hv, rfl⟩ := isOpen_induced_iff.mp hw
  let d := fun x : OnePoint D => (dirac x).val - (dirac ∞).val
  have hd : Continuous d := (continuous_subtype_val.comp contDirac).sub continuous_const
  let f := fun p : OnePoint D × ℝ => L.val + p.2 • d p.1
  have hf : Continuous f := continuous_const.add (continuous_snd.smul (hd.comp continuous_fst))
  have hsub : ({∞} : Set (OnePoint D)) ×ˢ Icc (0 : ℝ) 2 ⊆ f ⁻¹' V := by
    rintro ⟨x,t⟩ ⟨hx,_⟩
    obtain rfl : x = ∞ := hx
    simpa [f,d] using (show L.val ∈ V from hl)
  obtain ⟨U,T,hu,_,hi,ht,hs⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (hv.preimage hf) hsub
  have hex : ∃ x : D, (x : OnePoint D) ∈ U := by
    by_contra! h
    exact (infinite_univ (α := D))
      (((OnePoint.isOpen_iff_of_mem (hi rfl)).mp hu).2.finite_of_discrete.subset
        (fun x _ => h x))
  obtain ⟨x,hx⟩ := hex
  let a := L.val.toStrongDual
  let b := (d x).toStrongDual
  have ha : ‖a‖ ≤ 1 := L.property
  have hb : 1 ≤ ‖b‖ := largeDiff x
  have hend : 1 ≤ ‖a + (2 : ℝ) • b‖ := by
    have h := norm_le_norm_add_norm_sub (a + (2 : ℝ) • b) ((2 : ℝ) • b)
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    linarith
  have hc : Continuous (fun t : ℝ => ‖a + t • b‖) :=
    (continuous_const.add (continuous_id.smul continuous_const)).norm
  obtain ⟨t,ht',he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2)
    hc.continuousOn (show (1 : ℝ) ∈ Icc ‖a + (0 : ℝ) • b‖ ‖a + (2 : ℝ) • b‖ from
      ⟨by simpa using ha, hend⟩)
  have he' : ‖(f (x,t)).toStrongDual‖ = 1 := by
    simp only [f,map_add,map_smul]
    exact he
  refine ⟨⟨f (x,t), he'.le⟩, hs (show ((x : OnePoint D),t) ∈ U ×ˢ T from ⟨hx,ht ht'⟩), ?_⟩
  intro h
  exact (ne_of_lt ((full _).mp h)) he'

lemma sharp [Infinite D] : ¬ SigmaTwo (B ℝ (univ : Set (OnePoint D)) 1)ᶜ := by
  have : CompactSpace (Ball (OnePoint D) ℝ) := ballCompact
  have : Nonempty (Ball (OnePoint D) ℝ) := ⟨dirac ∞⟩
  intro h
  obtain ⟨s,hs,gs,ds⟩ := residualSubset (upper (𝕜 := ℝ) (univ : Set (OnePoint D)) 1) sphereDense
  obtain ⟨t,ht,gt,dt⟩ := residualSubset h (by rw [compl_compl]; exact smallDense)
  obtain ⟨x,hx,hy⟩ := (Dense.inter_of_Gδ gs gt ds dt).nonempty
  exact ht hy (hs hx)

end MO177223

open MO177223
theorem OMA.solution : type_of% @OMA.S_mo_177223_c2.main := by
  let D := WithDiscreteTopology ℝ
  have : Uncountable D := (WithTopology.equiv ℝ ⊥).symm.injective.uncountable
  refine ⟨?_, ⟨OnePoint D, inferInstance, inferInstance, inferInstance, univ, isCompact_univ,
    sharp⟩, ⟨OnePoint D, inferInstance, inferInstance, inferInstance, {OnePoint.infty},
    isCompact_singleton, notFSigma⟩⟩
  intro K 𝕜 _ _ _ _ F _ ε _
  exact ⟨upper F ε, measurable (upper F ε)⟩
