import OMAStatements.S_mo_410723_c2

open OMA.S_mo_410723_c2 MeasureTheory Set
open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_410723_c2.main := by
  classical
  intro E F M _ _ _ _ _ _ _ _ _ _ _ _ _ C ho hc
  let _ : MeasurableSpace (submanifolds E F M) :=
    MeasurableSpace.generateFrom (hitGenerators E F M)
  suffices h : ∃ s : M → submanifolds E F M, Measurable s ∧
      ∀ x, x ∈ (s x).val ∧ ∃ V ∈ C, (s x).val ⊆ V by
    obtain ⟨s, hs, hp⟩ := h
    refine ⟨s, hs, hp, fun μ _ => ⟨μ.map s, Measure.isProbabilityMeasure_map hs.aemeasurable,
      rfl, fun U hU => ?_⟩⟩
    have hm : MeasurableSet (hit E F M U) :=
      MeasurableSpace.measurableSet_generateFrom (s := hitGenerators E F M) ⟨U, hU, rfl⟩
    rw [Measure.map_apply hs hm]
    refine ⟨measure_mono fun x hx => ⟨x, (hp x).1, hx⟩, measure_mono ?_⟩
    rintro x ⟨y, hy, hyU⟩
    obtain ⟨V, hV, hsub⟩ := (hp x).2
    exact ⟨V, hV, hsub (hp x).1, y, hsub hy, hyU⟩
  rcases isEmpty_or_nonempty M with h | h
  · exact ⟨isEmptyElim, measurable_of_empty _, fun x => isEmptyElim x⟩
  choose V hV hxV using hc
  let e := chartAt (E × F) (M := M)
  let D := fun a => (e a).source ∩ V a
  have hd : ∀ a, IsOpen (D a) := fun a => (e a).open_source.inter (ho _ (hV a))
  obtain ⟨a, ha⟩ := isLindelof_univ.indexed_countable_subcover D hd
    (fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source (E × F) x, hxV x⟩)
  have hex : ∀ x, ∃ n, x ∈ D (a n) := fun x => mem_iUnion.mp (ha (mem_univ x))
  let k := fun x => Nat.find (hex x)
  have hk : Measurable k :=
    measurable_find (p := fun x n => x ∈ D (a n)) hex (fun n => (hd _).measurableSet)
  have hD : ∀ x, x ∈ D (a (k x)) := fun x => Nat.find_spec (hex x)
  let L := fun b x => {y | y ∈ D b ∧ (e b y).2 = (e b x).2}
  have hL : ∀ x, L (a (k x)) x ∈ submanifolds E F M := by
    intro x
    let b := a (k x)
    refine ⟨⟨x, hD x, rfl⟩, ?_⟩
    rintro y ⟨hy, he⟩
    refine ⟨e b, IsManifold.chart_mem_maximalAtlas b, D b, hd b, hy, inter_subset_left, ?_⟩
    intro z hz
    exact ⟨fun h => h.2.trans he.symm, fun h => ⟨hz, h.trans he⟩⟩
  let s : M → submanifolds E F M := fun x => ⟨_, hL x⟩
  refine ⟨s, ?_, fun x => ⟨⟨hD x, rfl⟩, V _, hV (a (k x)), fun _ h => h.1.2⟩⟩
  apply measurable_generateFrom
  rintro _ ⟨U, hU, rfl⟩
  let B := fun b => (e b).source ∩ (e b) ⁻¹' (Prod.snd ⁻¹' (Prod.snd '' (e b '' (D b ∩ U))))
  have hB : ∀ b, IsOpen (B b) := by
    intro b
    apply (e b).isOpen_inter_preimage
    apply continuous_snd.isOpen_preimage
    apply isOpenMap_snd
    exact (e b).isOpen_image_of_subset_source ((hd b).inter hU) (fun _ h => h.1.1)
  have eq : s ⁻¹' hit E F M U = ⋃ n, (k ⁻¹' {n}) ∩ B (a n) := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy, he⟩, hyU⟩
      exact mem_iUnion.mpr ⟨k x, rfl, (hD x).1, _, ⟨y, ⟨hy, hyU⟩, rfl⟩, he⟩
    · intro hx
      obtain ⟨n, hn, hb⟩ := mem_iUnion.mp hx
      change k x = n at hn
      subst n
      obtain ⟨_, _, ⟨y, ⟨hy, hyU⟩, rfl⟩, he⟩ := hb
      exact ⟨y, ⟨hy, he⟩, hyU⟩
  rw [eq]
  exact MeasurableSet.iUnion fun n => (hk (measurableSet_singleton n)).inter (hB _).measurableSet
