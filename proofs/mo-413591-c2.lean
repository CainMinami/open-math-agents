import OMAStatements.S_mo_413591_c2

open OMA.S_mo_413591_c2 Set

private theorem fibers {E S : Type} [TopologicalSpace E] {q : E → S}
    (h : Universal q) (x : E) : {y | q y = q x} = connectedComponent x := by
  have hc := h.1.isClopen_fiber (q x)
  refine Set.Subset.antisymm (IsPreconnected.subset_connectedComponent ?_ (show x ∈ {y | q y = q x} from rfl))
    (hc.connectedComponent_subset rfl)
  apply hc.isPreconnected_iff.mpr
  rintro a b ha _ ⟨y, hy⟩ ⟨z, hz⟩ hd he
  obtain ⟨u, hu, _⟩ := h.2 Bool a.boolIndicator
    ((IsLocallyConstant.iff_continuous _).mpr ((continuous_boolIndicator_iff_isClopen a).mpr ha))
  have hq : q y = q z := by
    have hy' : y ∈ {w | q w = q x} := he.symm ▸ (show y ∈ a ∪ b from Or.inl hy)
    have hz' : z ∈ {w | q w = q x} := he.symm ▸ (show z ∈ a ∪ b from Or.inr hz)
    exact Eq.trans hy' (Eq.symm hz')
  apply Set.disjoint_left.mp hd _ hz
  rw [a.mem_iff_boolIndicator, ← hu, Function.comp_apply, ← hq]
  exact (congrFun hu y).trans ((a.mem_iff_boolIndicator y).mp hy)

private theorem onto {E S : Type} [TopologicalSpace E] {q : E → S}
    (h : Universal q) : Function.Surjective q := by
  obtain ⟨u, _, hu⟩ := h.2 Prop (fun _ => True) (IsLocallyConstant.const True)
  have eq := (hu (fun s => s ∈ range q) (by
    funext x
    exact propext (iff_true_intro ⟨x, rfl⟩))).trans (hu (fun _ => True) rfl).symm
  intro s
  exact Eq.mpr (congrFun eq s) trivial

private theorem buildSharp {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X] :
    HasSharp X := by
  intro E t p hp
  have : LocallyConnectedSpace E := by
    apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
    intro x U hU
    obtain ⟨e, hx, _⟩ := hp x
    have : LocallyConnectedSpace e.target := e.open_target.locallyConnectedSpace
    have : LocallyConnectedSpace e.source :=
      e.toHomeomorphSourceTarget.isOpenEmbedding.locallyConnectedSpace
    obtain ⟨V, hV, ho, hv, hc⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
        (inferInstance : LocallyConnectedSpace e.source) ⟨x, hx⟩ _
        (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
    exact ⟨Subtype.val '' V, image_subset_iff.mpr hV,
      e.open_source.isOpenEmbedding_subtypeVal.isOpenMap _ ho,
      ⟨⟨x, hx⟩, hv, rfl⟩, hc.image _ continuous_subtype_val.continuousOn⟩
  let q : E → range (@connectedComponent E t) := fun x => ⟨_, x, rfl⟩
  have hs : Function.Surjective q := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  refine ⟨_, q, IsLocallyConstant.of_constant_on_connected_components
    (fun _ _ hy => Subtype.ext (connectedComponent_eq hy).symm), ?_⟩
  intro A g hg
  choose r hr using hs
  have he : (g ∘ r) ∘ q = g := by
    funext x
    have hh : connectedComponent (r (q x)) = connectedComponent x :=
      congrArg Subtype.val (hr (q x))
    exact hg.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (show r (q x) ∈ connectedComponent x by rw [← hh]; exact mem_connectedComponent)
      mem_connectedComponent
  refine ⟨_, he, ?_⟩
  intro u hu
  funext s
  rw [← hr s]
  exact congrFun (hu.trans he.symm) (r s)

theorem OMA.solution : type_of% @OMA.S_mo_413591_c2.main := by
  intro X t
  refine ⟨⟨?_, fun _ => buildSharp⟩, fun _ _ _ _ _ _ h => ⟨onto h, fibers h⟩⟩
  intro h
  apply locallyConnectedSpace_iff_connectedComponentIn_open.mpr
  intro U ho x hx
  obtain ⟨S, q, hq⟩ := h U Subtype.val ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  rw [connectedComponentIn_eq_image hx, ← fibers hq]
  exact ho.isOpenEmbedding_subtypeVal.isOpenMap _ (hq.1.isOpen_fiber _)
