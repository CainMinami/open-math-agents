import OMAStatements.S_arxiv_1905_09516_c2
import Mathlib

namespace EntAux
open OMA.S_arxiv_1905_09516_c2 Filter MeasureTheory Topology Set

lemma limsup_le_of_diff (u v : ℕ → ℝ) (h : Tendsto (fun n => u n - v n) atTop (𝓝 0)) :
    limsup (fun n => (u n : EReal)) atTop ≤ limsup (fun n => (v n : EReal)) atTop := by
  have h0 : limsup (fun n => ((u n - v n : ℝ) : EReal)) atTop = 0 :=
    (continuous_coe_real_ereal.continuousAt.tendsto.comp h).limsup_eq
  have h1 : (fun n => (u n : EReal)) =
      (fun n => (v n : EReal)) + (fun n => ((u n - v n : ℝ) : EReal)) := by
    ext n; simp only [Pi.add_apply]; rw [← EReal.coe_add]; congr 1; ring
  rw [h1]
  refine (EReal.limsup_add_le (Or.inr (by rw [h0]; simp)) (Or.inr (by rw [h0]; simp))).trans ?_
  rw [h0, add_zero]

lemma limsup_eq_of_diff (u v : ℕ → ℝ) (h : Tendsto (fun n => u n - v n) atTop (𝓝 0)) :
    limsup (fun n => (u n : EReal)) atTop = limsup (fun n => (v n : EReal)) atTop :=
  le_antisymm (limsup_le_of_diff u v h) (limsup_le_of_diff v u (by simpa using h.neg))

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

lemma cotraj_sub (φ : G → G) (U : Set G) (n : ℕ) : cotrajectory φ U n ⊆ U := by
  intro x hx
  simp only [cotrajectory, mem_iInter] at hx
  exact hx 0 (by simp)

lemma cotraj_mono (φ : G → G) {U V : Set G} (h : U ⊆ V) (n : ℕ) :
    cotrajectory φ U n ⊆ cotrajectory φ V n := by
  intro x hx
  simp only [cotrajectory, mem_iInter] at hx ⊢
  exact fun i hi => h (hx i hi)

lemma cotraj_compact (φ : G → G) (hφ : Continuous φ) {U : Set G} (hU : IsCompact U) (n : ℕ) :
    IsCompact (cotrajectory φ U n) := by
  refine hU.of_isClosed_subset ?_ (cotraj_sub φ U n)
  exact isClosed_biInter fun i _ => hU.isClosed.preimage (hφ.iterate i)

lemma cotraj_nhds (φ : G →* G) (hφ : Continuous φ) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) (n : ℕ) :
    cotrajectory φ U n ∈ 𝓝 (1 : G) := by
  rw [cotrajectory, biInter_finset_mem]
  intro i hi
  clear hi
  refine (hφ.iterate i).continuousAt.preimage_mem_nhds ?_
  have : (φ^[i]) 1 = 1 := by
    induction i with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, map_one, ih]
  rwa [this]

lemma cotraj_pos [MeasurableSpace G] (μ : Measure G) [μ.IsHaarMeasure] (φ : G →* G)
    (hφ : Continuous φ) {U : Set G} (hc : IsCompact U) (hU : U ∈ 𝓝 (1 : G)) (n : ℕ) :
    0 < μ.real (cotrajectory φ U n) :=
  ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds μ (cotraj_nhds φ hφ hU n)).ne'
    (cotraj_compact φ hφ hc n).measure_lt_top.ne

lemma local_anti [MeasurableSpace G] (μ : Measure G) [μ.IsHaarMeasure] (φ : G →* G)
    (hφ : Continuous φ) {U V : Set G} (hU : U ∈ 𝓝 (1 : G)) (hc : IsCompact U) (hV : IsCompact V)
    (h : U ⊆ V) : localEntropy μ φ V ≤ localEntropy μ φ U := by
  refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
  refine EReal.coe_le_coe_iff.2 ?_
  have h1 : μ.real (cotrajectory φ U n) ≤ μ.real (cotrajectory φ V n) :=
    measureReal_mono (cotraj_mono φ h n) (cotraj_compact φ hφ hV n).measure_lt_top.ne
  have h2 := Real.log_le_log (cotraj_pos μ φ hφ hc hU n) h1
  gcongr

end

section
variable {A G : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
  [LocallyCompactSpace A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]

lemma cotraj_image (j : A →* G) (hj : Function.Injective j) (ψ : A →* A) (φ : G →* G)
    (hc : ∀ a, j (ψ a) = φ (j a)) (U : Set A) (n : ℕ) :
    cotrajectory φ (j '' U) n = j '' cotrajectory ψ U n := by
  have hit : ∀ i a, (φ^[i]) (j a) = j ((ψ^[i]) a) := by
    intro i
    induction i with
    | zero => intro a; rfl
    | succ k ih => intro a; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← hc, ih]
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := cotraj_sub φ _ n hx
    refine ⟨a, ?_, rfl⟩
    simp only [cotrajectory, mem_iInter, mem_preimage] at hx ⊢
    intro i hi
    have := hx i hi
    rw [hit] at this
    exact (hj.mem_set_image).1 this
  · rintro ⟨a, ha, rfl⟩
    simp only [cotrajectory, mem_iInter, mem_preimage] at ha ⊢
    intro i hi
    rw [hit]
    exact mem_image_of_mem _ (ha i hi)

lemma local_eq [MeasurableSpace A] [BorelSpace A] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure A) [μ.IsHaarMeasure] (ν : Measure G) [ν.IsHaarMeasure]
    (j : A →* G) (hj : IsOpenEmbedding j) (ψ : A →* A) (φ : G →* G) (hψ : Continuous ψ)
    (hc : ∀ a, j (ψ a) = φ (j a)) {U : Set A} (hU : U ∈ 𝓝 (1 : A)) (hUc : IsCompact U) :
    localEntropy ν φ (j '' U) = localEntropy μ ψ U := by
  have : (ν.comap j).IsHaarMeasure := MeasureTheory.Measure.IsHaarMeasure.comap (mH := inferInstance) ν hj
  set c := Measure.haarScalarFactor (ν.comap j) μ with hcdef
  have hcpos : 0 < (c : ℝ) := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have hm : ∀ n, ν.real (cotrajectory φ (j '' U) n) = c * μ.real (cotrajectory ψ U n) := by
    intro n
    have h1 : ν (cotrajectory φ (j '' U) n) = (ν.comap j) (cotrajectory ψ U n) := by
      rw [cotraj_image j hj.injective ψ φ hc, hj.measurableEmbedding.comap_apply]
    have h2 := Measure.measure_isMulInvariant_eq_smul_of_isCompact_closure (ν.comap j) μ
      (s := cotrajectory ψ U n) (cotraj_compact ψ hψ hUc n).closure
    rw [Measure.real, h1, h2, Measure.real, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul]
    rfl
  unfold localEntropy
  refine limsup_eq_of_diff _ _ ?_
  have h3 : ∀ n : ℕ, -Real.log (ν.real (cotrajectory φ (j '' U) n)) / ((n : ℝ) + 1) -
      -Real.log (μ.real (cotrajectory ψ U n)) / ((n : ℝ) + 1) = -Real.log c / ((n : ℝ) + 1) := by
    intro n
    rw [hm, Real.log_mul hcpos.ne' (cotraj_pos μ ψ hψ hUc hU n).ne']
    ring
  simp_rw [h3]
  exact tendsto_const_div_atTop_nhds_zero_nat (-Real.log c) |>.comp (tendsto_add_atTop_nat 1) |>.congr
    (fun n => by simp)

/-- Entropy is not changed by passing to (a group isomorphic to) an open invariant subgroup. -/
lemma ent_eq (j : A →* G) (hj : IsOpenEmbedding j) (ψ : A →* A) (φ : G →* G) (hψ : Continuous ψ)
    (hφ : Continuous φ) (hc : ∀ a, j (ψ a) = φ (j a)) : topEntropy ψ = topEntropy φ := by
  unfold topEntropy
  let _ : MeasurableSpace A := borel A
  let _ : MeasurableSpace G := borel G
  have : BorelSpace A := ⟨rfl⟩
  have : BorelSpace G := ⟨rfl⟩
  apply le_antisymm
  · refine iSup_le fun μ => iSup_le fun hμ => iSup_le fun U => iSup_le fun hU => ?_
    rw [← local_eq μ (Measure.haar : Measure G) j hj ψ φ hψ hc hU.2 hU.1]
    refine le_iSup_of_le Measure.haar (le_iSup_of_le inferInstance (le_iSup_of_le (j '' U)
      (le_iSup_of_le ⟨hU.1.image hj.continuous, ?_⟩ le_rfl)))
    have := hj.isOpenMap.image_mem_nhds hU.2
    rwa [map_one] at this
  · refine iSup_le fun ν => iSup_le fun hν => iSup_le fun V => iSup_le fun hV => ?_
    have hcl : IsClosed (range j) := by
      have h1 : (j.range : Set G) = range j := MonoidHom.coe_range j
      rw [← h1]
      exact Subgroup.isClosed_of_isOpen _ (by rw [h1]; exact hj.isOpen_range)
    have hce : IsClosedEmbedding j := ⟨hj.isEmbedding, hcl⟩
    have hUc : IsCompact (j ⁻¹' V) := hce.isCompact_preimage hV.1
    have hU : j ⁻¹' V ∈ 𝓝 (1 : A) :=
      hj.continuous.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hV.2)
    have hU' : j '' (j ⁻¹' V) ∈ 𝓝 (1 : G) := by
      have := hj.isOpenMap.image_mem_nhds hU
      rwa [map_one] at this
    refine (local_anti ν φ hφ hU' (hUc.image hj.continuous) hV.1 (image_preimage_subset _ _)).trans ?_
    rw [local_eq (Measure.haar : Measure A) ν j hj ψ φ hψ hc hU hUc]
    exact le_iSup_of_le Measure.haar (le_iSup_of_le inferInstance (le_iSup_of_le (j ⁻¹' V)
      (le_iSup_of_le ⟨hUc, hU⟩ le_rfl)))

end

lemma ent_discrete {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [DiscreteTopology G] (φ : G →* G) : topEntropy φ = 0 := by
  have hφ : Continuous φ := continuous_of_discreteTopology
  unfold topEntropy
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have key : ∀ (μ : Measure G), μ.IsHaarMeasure → ∀ U : Set G, IsCompact U ∧ U ∈ 𝓝 (1 : G) →
      localEntropy μ φ U = 0 := by
    intro μ hμ U hU
    have h1n : ({1} : Set G) ∈ 𝓝 (1 : G) := (isOpen_discrete _).mem_nhds rfl
    have h1pos : 0 < μ.real {1} := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds μ h1n).ne'
      isCompact_singleton.measure_lt_top.ne
    have hlow : ∀ n, μ.real {1} ≤ μ.real (cotrajectory φ U n) := fun n =>
      measureReal_mono (singleton_subset_iff.2 (mem_of_mem_nhds (cotraj_nhds φ hφ hU.2 n)))
        (cotraj_compact φ hφ hU.1 n).measure_lt_top.ne
    have hup : ∀ n, μ.real (cotrajectory φ U n) ≤ μ.real U := fun n =>
      measureReal_mono (cotraj_sub φ U n) hU.1.measure_lt_top.ne
    have ht : ∀ c : ℝ, Tendsto (fun n : ℕ => c / ((n : ℝ) + 1)) atTop (𝓝 0) := fun c =>
      tendsto_const_div_atTop_nhds_zero_nat c |>.comp (tendsto_add_atTop_nat 1) |>.congr
        (fun n => by simp)
    have : Tendsto (fun n : ℕ => -Real.log (μ.real (cotrajectory φ U n)) / ((n : ℝ) + 1)) atTop
        (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (ht (-Real.log (μ.real U)))
        (ht (-Real.log (μ.real {1}))) (fun n => ?_) (fun n => ?_)
      · have := Real.log_le_log (h1pos.trans_le (hlow n)) (hup n)
        dsimp only; gcongr
      · have := Real.log_le_log h1pos (hlow n)
        dsimp only; gcongr
    exact (continuous_coe_real_ereal.continuousAt.tendsto.comp this).limsup_eq
  apply le_antisymm
  · exact iSup_le fun μ => iSup_le fun hμ => iSup_le fun U => iSup_le fun hU => (key μ hμ U hU).le
  · refine le_iSup_of_le Measure.haar (le_iSup_of_le inferInstance (le_iSup_of_le {1}
      (le_iSup_of_le ⟨isCompact_singleton, (isOpen_discrete _).mem_nhds rfl⟩ ?_)))
    exact (key _ inferInstance _ ⟨isCompact_singleton, (isOpen_discrete _).mem_nhds rfl⟩).ge

section
variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

lemma restr_cont (φ : G →* G) (hφ : Continuous φ) (H : Subgroup G) (h : H ≤ H.comap φ) :
    Continuous (restr φ H h) :=
  (hφ.comp continuous_subtype_val).subtype_mk _

lemma quot_cont (φ : G →* G) (hφ : Continuous φ) (H : Subgroup G) (h : H ≤ H.comap φ) :
    Continuous (QuotientGroup.map H H φ h) :=
  continuous_quot_lift _ (QuotientGroup.continuous_mk.comp hφ)

lemma AT_iff (φ : G →* G) (H : Subgroup G) (hH : H ≤ H.comap φ) (hφ : Continuous φ)
    (hcl : IsClosed (H : Set G)) (N : Subgroup G) (hN : N ≤ N.comap φ) (ho : IsOpen (N : Set G)) :
    AT φ H hH ↔ AT (restr φ N hN) (H.subgroupOf N) (fun x hx => hH hx) := by
  have hNcl : IsClosed (N : Set G) := Subgroup.isClosed_of_isOpen _ ho
  have : LocallyCompactSpace N := hNcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : LocallyCompactSpace H := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hcl' : IsClosed (H.subgroupOf N : Set N) := hcl.preimage continuous_subtype_val
  have : LocallyCompactSpace (H.subgroupOf N) := hcl'.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : IsClosed (H : Set G) := hcl
  have : IsClosed (H.subgroupOf N : Set N) := hcl'
  have hNc := restr_cont φ hφ N hN
  have hoN : IsOpenEmbedding (N.subtype) := ho.isOpenEmbedding_subtypeVal
  have e1 : topEntropy (restr φ N hN) = topEntropy φ :=
    ent_eq N.subtype hoN _ _ hNc hφ (fun a => rfl)
  let j2 : H.subgroupOf N →* H :=
    (N.subtype.comp (H.subgroupOf N).subtype).codRestrict H (fun x => x.2)
  have hj2 : IsOpenEmbedding j2 := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    · intro a b h
      exact Subtype.ext (Subtype.ext (congrArg (fun x : H => (x : G)) h))
    · rintro _ ⟨_, ⟨U, hU, rfl⟩, rfl⟩
      refine ⟨U ∩ N, hU.inter ho, ?_⟩
      ext x
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨⟨x, h2⟩, x.2⟩, h1, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨ha, a.1.2⟩
  have e2 : topEntropy (restr (restr φ N hN) (H.subgroupOf N) (fun x hx => hH hx)) =
      topEntropy (restr φ H hH) :=
    ent_eq j2 hj2 _ _ (restr_cont _ hNc _ _) (restr_cont _ hφ _ _) (fun a => rfl)
  let j3 : N ⧸ H.subgroupOf N →* G ⧸ H := QuotientGroup.map _ _ N.subtype (fun x hx => hx)
  have hj3 : IsOpenEmbedding j3 := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact continuous_quot_lift _ (QuotientGroup.continuous_mk.comp continuous_subtype_val)
    · rw [injective_iff_map_eq_one]
      intro a
      induction a using QuotientGroup.induction_on with
      | H z =>
        intro h
        have h' : ((z : G) : G ⧸ H) = 1 := h
        rw [QuotientGroup.eq_one_iff] at h' ⊢
        exact h'
    · intro U hU
      have h1 : j3 '' U = (QuotientGroup.mk : G → G ⧸ H) ''
          (N.subtype '' ((QuotientGroup.mk : N → N ⧸ H.subgroupOf N) ⁻¹' U)) := by
        rw [image_image]
        ext x
        constructor
        · rintro ⟨a, ha, rfl⟩
          induction a using QuotientGroup.induction_on with
          | H z => exact ⟨z, ha, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨_, hz, rfl⟩
      rw [h1]
      exact QuotientGroup.isOpenMap_coe _ (hoN.isOpenMap _ (hU.preimage QuotientGroup.continuous_mk))
  have e3 : topEntropy (QuotientGroup.map (H.subgroupOf N) (H.subgroupOf N) (restr φ N hN)
      (fun x hx => hH hx)) = topEntropy (QuotientGroup.map H H φ hH) := by
    refine ent_eq j3 hj3 _ _ (quot_cont _ hNc _ _) (quot_cont _ hφ _ _) (fun a => ?_)
    induction a using QuotientGroup.induction_on with
    | H z => rfl
  unfold AT
  rw [e1, e2, e3]

lemma AT_open (φ : G →* G) (H : Subgroup G) (hH : H ≤ H.comap φ) (hφ : Continuous φ)
    (ho : IsOpen (H : Set G)) : AT φ H hH := by
  have hcl : IsClosed (H : Set G) := Subgroup.isClosed_of_isOpen _ ho
  have : LocallyCompactSpace H := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology ho
  unfold AT
  rw [ent_discrete (QuotientGroup.map H H φ hH), add_zero]
  exact (ent_eq H.subtype ho.isOpenEmbedding_subtypeVal _ _ (restr_cont _ hφ _ _) hφ (fun a => rfl)).symm

lemma AT_bot (φ : G →* G) (H : Subgroup G) (hH : H ≤ H.comap φ) (hφ : Continuous φ) (hb : H = ⊥) :
    AT φ H hH := by
  subst hb
  have : IsClosed ((⊥ : Subgroup G) : Set G) := by simp
  have : DiscreteTopology (⊥ : Subgroup G) := inferInstance
  unfold AT
  rw [ent_discrete (restr φ ⊥ hH), zero_add]
  refine ent_eq (QuotientGroup.mk' ⊥) ?_ _ _ hφ (quot_cont _ hφ _ _) (fun a => rfl)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap QuotientGroup.continuous_mk ?_
    QuotientGroup.isOpenMap_coe
  rw [injective_iff_map_eq_one]
  intro a ha
  simpa using (QuotientGroup.eq_one_iff a).1 ha

end

end EntAux

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_09516_c2.main := by
  intro G _ _ _ _ _ φ H hH hφ hcl
  refine ⟨fun N hN ho => EntAux.AT_iff φ H hH hφ hcl N hN ho, EntAux.AT_open φ H hH hφ, ?_⟩
  rintro ⟨N, hN, ho, hb⟩
  have hNcl : IsClosed (N : Set G) := Subgroup.isClosed_of_isOpen _ ho
  have : LocallyCompactSpace N := hNcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  rw [EntAux.AT_iff φ H hH hφ hcl N hN ho]
  refine EntAux.AT_bot _ _ _ (EntAux.restr_cont φ hφ N hN) ?_
  rw [Subgroup.subgroupOf_eq_bot]
  exact disjoint_iff.2 hb
