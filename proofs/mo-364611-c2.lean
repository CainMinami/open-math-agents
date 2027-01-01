import OMAStatements.S_mo_364611_c2
open Topology Filter Set

/-- Compact images that are neighborhoods give countable local bases. -/
private theorem compactImageBasis {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology X] [T2Space Y] {q : X → Y} {K : Set X} {z : Y}
    (hq : Continuous q) (hk : IsCompact K) (hn : q '' K ∈ 𝓝 z) :
    (𝓝 z).IsCountablyGenerated := by
  classical
  let B := TopologicalSpace.countableBasis X
  have b := TopologicalSpace.isBasis_countableBasis X
  have : Countable ↥B := (TopologicalSpace.countable_countableBasis X).to_subtype
  let F := K ∩ q ⁻¹' {z}
  let A := fun t : Finset ↥B => ⋃ i ∈ t, (i : Set X)
  have base : (𝓝 z).HasBasis (fun t => F ⊆ A t)
      (fun t => (q '' K) ∩ (q '' (K \ A t))ᶜ) := by
    rw [hasBasis_iff]
    intro s
    constructor
    · intro hs
      obtain ⟨W, hw, ws⟩ := (nhds_basis_opens z).mem_iff.mp hs
      let I := {i : ↥B // (i : Set X) ⊆ q ⁻¹' W}
      have cov : F ⊆ ⋃ i : I, (i.val : Set X) := by
        intro x hx
        have hxz : q x = z := hx.2
        obtain ⟨D, hd, xd, ds⟩ := b.mem_nhds_iff.mp
          ((hw.2.preimage hq).mem_nhds (show x ∈ q ⁻¹' W from by change q x ∈ W; rw [hxz]; exact hw.1))
        exact mem_iUnion.mpr ⟨⟨⟨D, hd⟩, ds⟩, xd⟩
      obtain ⟨t, ht⟩ := (hk.inter_right (isClosed_singleton.preimage hq)).elim_finite_subcover
        (fun i : I => (i.val : Set X)) (fun i => b.isOpen i.val.property) cov
      refine ⟨t.image Subtype.val, ?_, ?_⟩
      · intro x hx
        obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp (ht hx)
        exact mem_iUnion₂.mpr ⟨i.val, Finset.mem_image_of_mem _ hi, hi'⟩
      · rintro _ ⟨⟨x, hx, rfl⟩, h⟩
        have xa : x ∈ A (t.image Subtype.val) := by
          by_contra he
          exact h ⟨x, ⟨hx, he⟩, rfl⟩
        obtain ⟨i, hi, xi⟩ := mem_iUnion₂.mp xa
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        exact ws (j.property xi)
    · rintro ⟨t, ht, ts⟩
      have op : IsOpen (A t) := isOpen_iUnion fun i => isOpen_iUnion fun _ => b.isOpen i.property
      have hz : z ∈ (q '' (K \ A t))ᶜ := by
        rintro ⟨x, ⟨hx, ha⟩, he⟩
        exact ha (ht ⟨hx, he⟩)
      exact mem_of_superset (inter_mem hn (((hk.diff op).image hq).isClosed.isOpen_compl.mem_nhds hz)) ts
  exact base.isCountablyGenerated

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364611_c2.main) := by
  rintro ⟨X, Y, tX, tY, q, hY, hX, hl, ht, hq, hf, hr, bad⟩
  let K := CompactExhaustion.choice X
  let C := fun n => q '' K n
  have cm : Monotone C := by
    intro i j hij
    exact image_mono (K.subset hij)
  have small : ∀ (z : Y) (n : ℕ), C n ∉ 𝓝 z := by
    intro z n hn
    apply bad z
    exact compactImageBasis hq.continuous (K.isCompact n) hn
  obtain ⟨y⟩ := hY
  have hy : y ∈ closure ({y}ᶜ : Set Y) := by
    rw [mem_closure_iff]
    intro U ho hu
    by_contra hem
    obtain ⟨x, hx⟩ := hq.surjective y
    obtain ⟨n, hn⟩ := K.exists_mem_nhds x
    apply small y n
    apply mem_of_superset (ho.mem_nhds hu)
    intro a ha
    have e : a = y := by
      by_contra h
      exact hem ⟨a, ha, h⟩
    exact ⟨x, mem_of_mem_nhds hn, hx.trans e.symm⟩
  obtain ⟨u, hu, tu⟩ := mem_closure_iff_seq_limit.mp hy
  choose U V ou ov inu inv dis using fun n => t2_separation (show u n ≠ y from hu n)
  -- Each row approaches u n while avoiding the nth compact image.
  let S := ⋃ n, U n \ C n
  have hs : y ∈ closure S := by
    apply isClosed_closure.mem_of_tendsto tu
    apply Eventually.of_forall
    intro n
    apply closure_mono (subset_iUnion (fun i => U i \ C i) n)
    rw [mem_closure_iff]
    intro W hw ha
    by_contra hem
    apply small (u n) n
    apply mem_of_superset (inter_mem (hw.mem_nhds ha) ((ou n).mem_nhds (inu n)))
    rintro a ⟨aw, au⟩
    by_contra h
    exact hem ⟨a, aw, au, h⟩
  obtain ⟨v, hv, tv⟩ := mem_closure_iff_seq_limit.mp hs
  have avoid (i : ℕ) : ∀ᶠ j in atTop, v j ∉ U i :=
    (tv.eventually ((ov i).mem_nhds (inv i))).mono fun _ h h' =>
      Set.disjoint_left.mp (dis i) h' h
  have fin (n : ℕ) : (range v ∩ C n).Finite := by
    have ev : ∀ᶠ j in atTop, ∀ i : Fin n, v j ∉ U i.val :=
      eventually_all.mpr fun i => avoid i.val
    obtain ⟨N, hN⟩ := eventually_atTop.1 ev
    apply ((finite_lt_nat N).image v).subset
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    refine ⟨j, ?_, rfl⟩
    by_contra! h
    obtain ⟨i, hi, hc⟩ := mem_iUnion.mp (hv j)
    rcases lt_or_ge i n with l | l
    · exact hN j (le_of_not_gt h) ⟨i, l⟩ hi
    · exact hc (cm l hj)
  -- The range pulls back to a locally closed condition on each compact neighborhood.
  have closed : IsClosed (range v) := by
    rw [← isOpen_compl_iff, ← hq.isCoinducing.isOpen_preimage]
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨n, hn⟩ := K.exists_mem_nhds x
    have ha : q x ∈ (range v ∩ C n)ᶜ := fun h => hx h.1
    filter_upwards [hn, hq.continuous.continuousAt.preimage_mem_nhds
      ((fin n).isClosed.isOpen_compl.mem_nhds ha)] with a ha' hb
    exact fun h => hb ⟨h, a, ha', rfl⟩
  obtain ⟨j, hj⟩ := closed.mem_of_tendsto tv (Eventually.of_forall (mem_range_self (f := v)))
  obtain ⟨i, hi, _⟩ := mem_iUnion.mp (hv j)
  exact Set.disjoint_left.mp (dis i) (hj ▸ hi) (inv i)
