import OMAStatements.S_mo_460020_c2

open Set TopologicalSpace OMA.S_mo_460020_c2

namespace PartialComparison

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private theorem total (D : Set X) (f : D → Y) :
    let _ : TopologicalSpace (Option Y) := partialTarget Y
    Continuous (totalize D f) ↔ IsOpen D ∧ Continuous f := by
  classical
  let : TopologicalSpace (Option Y) := partialTarget Y
  have ho (U : Set Y) (h : IsOpen U) : IsOpen (some '' U) := by
    change IsOpen (some ⁻¹' (some '' U)) ∧ _
    exact ⟨by rwa [Set.preimage_image_eq U (Option.some_injective Y)], by simp⟩
  constructor
  · intro hc
    constructor
    · have e : D = totalize D f ⁻¹' (some '' univ) := by
        ext x
        by_cases h : x ∈ D <;> simp [totalize, h]
      rw [e]
      exact (ho _ isOpen_univ).preimage hc
    · apply continuous_def.mpr
      intro U hU
      have e : f ⁻¹' U = Subtype.val ⁻¹' (totalize D f ⁻¹' (some '' U)) := by
        ext x
        simp [totalize, x.property]
      rw [e]
      exact ((ho U hU).preimage hc).preimage continuous_subtype_val
  · rintro ⟨hd, hf⟩
    apply continuous_def.mpr
    intro U hu
    change IsOpen (some ⁻¹' U) ∧ (none ∈ U → U = univ) at hu
    by_cases hn : none ∈ U
    · rw [hu.2 hn, preimage_univ]
      exact isOpen_univ
    have e : totalize D f ⁻¹' U = Subtype.val '' (f ⁻¹' (some ⁻¹' U)) := by
      ext x
      by_cases h : x ∈ D
      · constructor
        · intro hx
          exact ⟨⟨x,h⟩, by simpa [totalize, h] using hx, rfl⟩
        · rintro ⟨⟨x,hx⟩, hu', rfl⟩
          simpa [totalize, hx] using hu'
      · simp [totalize, h, hn]
    rw [e]
    exact hd.isOpenMap_subtype_val _ (hu.1.preimage hf)

private theorem finer : restriction X Y ≤ proposed X Y := by
  apply le_generateFrom_iff_subset_isOpen.mpr
  rintro _ ⟨K,U,hK,hU,rfl⟩
  constructor
  · intro D hd
    by_cases h : K ⊆ D
    · have hc : IsCompact ((Subtype.val : D → X) ⁻¹' K) :=
        Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
          (by rw [Subtype.range_coe]; exact h)
      have e : {u : C(D,Y) | (⟨D,hd,u⟩ : PartialMap X Y) ∈ patch K U} =
          {u : C(D,Y) | MapsTo u (Subtype.val ⁻¹' K) U} := by
        ext u
        constructor
        · intro hu x hx
          exact (hu x.val hx).choose_spec
        · intro hu x hx
          exact ⟨h hx, hu (x := ⟨x,h hx⟩) hx⟩
      rw [e]
      exact ContinuousMap.isOpen_setOfPred_mapsTo hc hU
    · have e : {u : C(D,Y) | (⟨D,hd,u⟩ : PartialMap X Y) ∈ patch K U} = ∅ :=
        eq_empty_of_forall_notMem fun _ hu => h fun x hx => (hu x hx).choose
      rw [e]
      exact isOpen_empty
  · intro f hf g e x hx
    obtain ⟨h,hu⟩ := hf x hx
    obtain ⟨k,hk⟩ := e ⟨x,h⟩
    exact ⟨k, hk.symm ▸ hu⟩

private theorem hit (W : Set (X × Y)) (hw : IsOpen W) :
    (proposed X Y).IsOpen {f | (graph f ∩ W).Nonempty} := by
  let := proposed X Y
  apply isOpen_iff_forall_mem_open.mpr
  rintro f ⟨_, ⟨x,rfl⟩, hx⟩
  let U := (fun y : Y => (x.val,y)) ⁻¹' W
  refine ⟨patch {x.val} U, ?_, GenerateOpen.basic _ ⟨_,_,isCompact_singleton,
    hw.preimage (continuous_const.prodMk continuous_id),rfl⟩, ?_⟩
  · intro g hg
    obtain ⟨h,hu⟩ := hg x.val rfl
    exact ⟨_, ⟨⟨x.val,h⟩,rfl⟩, hu⟩
  · rintro z (rfl : z = x.val)
    exact ⟨x.property,hx⟩

private theorem miss [Nonempty X] [Nonempty Y] : ¬ restriction X Y ≤ vietoris X Y := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  have ho : (restriction X Y).IsOpen {f | graph f ⊆ ∅} :=
    le_generateFrom_iff_subset_isOpen.mp h ⟨∅,isOpen_empty,Or.inr rfl⟩
  let a : PartialMap X Y := ⟨∅,isOpen_empty,ContinuousMap.const _ y⟩
  let b : PartialMap X Y := ⟨univ,isOpen_univ,ContinuousMap.const _ y⟩
  have ha : graph a ⊆ ∅ := by
    rintro _ ⟨z,rfl⟩
    exact z.property.elim
  have hb : graph b ⊆ ∅ := ho.2 a ha b (fun z => z.property.elim)
  exact hb (mem_range_self (f := fun z : b.dom => (z.val,b.val z)) ⟨x,trivial⟩)

private def constant (y : Y) (D : Set X) (h : IsOpen D) : PartialMap X Y :=
  ⟨D,h,ContinuousMap.const _ y⟩

private theorem support (y : Y) (D : Set X) (hd : IsOpen D)
    (s : Set (PartialMap X Y)) (hs : (proposed X Y).IsOpen s) :
    constant y D hd ∈ s → ∃ K : Set X, IsCompact K ∧ K ⊆ D ∧
      ∀ E (he : IsOpen E), K ⊆ E → constant y E he ∈ s := by
  unfold proposed generateFrom at hs
  induction hs with
  | basic s h =>
    obtain ⟨K,U,hk,_,rfl⟩ := h
    intro h
    exact ⟨K,hk,fun x hx => (h x hx).choose,
      fun _ _ he x hx => ⟨he hx,(h x hx).choose_spec⟩⟩
  | univ => exact fun _ => ⟨∅,isCompact_empty,empty_subset _,fun _ _ _ => trivial⟩
  | inter s t _ _ is it =>
    intro h
    obtain ⟨K,hk,kd,ks⟩ := is h.1
    obtain ⟨L,hl,ld,lt⟩ := it h.2
    exact ⟨K ∪ L,hk.union hl,union_subset kd ld,fun E he sub =>
      ⟨ks E he (subset_union_left.trans sub),lt E he (subset_union_right.trans sub)⟩⟩
  | sUnion S _ ih =>
    intro h
    obtain ⟨s,hs,hf⟩ := mem_sUnion.mp h
    obtain ⟨K,hk,kd,ks⟩ := ih s hs hf
    exact ⟨K,hk,kd,fun E he sub => mem_sUnion.mpr ⟨s,hs,ks E he sub⟩⟩

private theorem necessary [T1Space X] [Nonempty Y] (e : restriction X Y = proposed X Y)
    (D : Set X) (hd : IsOpen D) : IsCompact D := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  let s : Set (PartialMap X Y) := {g | D ⊆ g.dom}
  have hs : (proposed X Y).IsOpen s := by
    rw [← e]
    constructor
    · intro E he
      change IsOpen { _u : C(E,Y) | D ⊆ E }
      by_cases h : D ⊆ E <;> simp [h]
    · intro f hf g extn x hx
      exact (extn ⟨x,hf hx⟩).choose
  obtain ⟨K,hk,kd,ks⟩ := support y D hd s hs (Subset.rfl)
  have dk : D ⊆ K := by
    intro x hx
    by_contra hn
    have sub : K ⊆ ({x} : Set X)ᶜ := by
      rintro z hz (rfl : z = x)
      exact hn hz
    exact ks _ isClosed_singleton.isOpen_compl sub hx rfl
  rwa [← Subset.antisymm kd dk]

private def cut (D : Set X) (g : PartialMap X Y) (h : D ⊆ g.dom) : C(D,Y) :=
  ⟨fun x => g.val ⟨x.val,h x.property⟩,
    g.val.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

private theorem localLift (f : PartialMap X Y) (hc : IsCompact f.dom)
    (s : Set C(f.dom,Y)) (hs : IsOpen s) :
    f.val ∈ s → ∃ t : Set (PartialMap X Y), (proposed X Y).IsOpen t ∧ f ∈ t ∧
      ∀ g ∈ t, ∃ h : f.dom ⊆ g.dom, cut f.dom g h ∈ s := by
  let B := patch f.dom (univ : Set Y)
  have bo : (proposed X Y).IsOpen B := GenerateOpen.basic _ ⟨_,_,hc,isOpen_univ,rfl⟩
  have bf : f ∈ B := fun _ hx => ⟨hx,trivial⟩
  have sub (g : PartialMap X Y) (hg : g ∈ B) : f.dom ⊆ g.dom :=
    fun x hx => (hg x hx).choose
  let _ := proposed X Y
  rw [ContinuousMap.compactOpen_eq] at hs
  unfold generateFrom at hs
  induction hs with
  | basic s h =>
    obtain ⟨K,hk,U,hu,rfl⟩ := h
    intro h
    have ho : IsOpen (patch (Subtype.val '' K) U : Set (PartialMap X Y)) :=
      GenerateOpen.basic _ ⟨_,_,(show IsCompact K from hk).image continuous_subtype_val,hu,rfl⟩
    refine ⟨_,IsOpen.inter bo ho,⟨bf,?_⟩,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x.property,h hx⟩
    · intro g hg
      refine ⟨sub g hg.1,?_⟩
      intro x hx
      exact (hg.2 x.val ⟨x,hx,rfl⟩).choose_spec
  | univ => exact fun _ => ⟨B,bo,bf,fun g hg => ⟨sub g hg,trivial⟩⟩
  | inter s t _ _ is it =>
    intro h
    obtain ⟨A,ao,af,ha⟩ := is h.1
    obtain ⟨C,co,cf,hc'⟩ := it h.2
    refine ⟨A ∩ C,IsOpen.inter ao co,⟨af,cf⟩,?_⟩
    intro g hg
    obtain ⟨k,hk⟩ := ha g hg.1
    exact ⟨k,hk,(hc' g hg.2).choose_spec⟩
  | sUnion S _ ih =>
    intro h
    obtain ⟨s,hs,hf⟩ := mem_sUnion.mp h
    obtain ⟨A,ao,af,ha⟩ := ih s hs hf
    refine ⟨A,ao,af,?_⟩
    intro g hg
    obtain ⟨k,hk⟩ := ha g hg
    exact ⟨k,mem_sUnion.mpr ⟨s,hs,hk⟩⟩

private theorem sufficient (hc : ∀ D : Set X, IsOpen D → IsCompact D) :
    proposed X Y ≤ restriction X Y := by
  intro s hs
  let _ := proposed X Y
  apply isOpen_iff_forall_mem_open.mpr
  intro f hf
  obtain ⟨t,ho,ht,h⟩ := localLift f (hc _ f.op) _ (hs.1 f.dom f.op) hf
  refine ⟨t,?_,ho,ht⟩
  intro g hg
  obtain ⟨k,hk⟩ := h g hg
  exact hs.2 ⟨f.dom,f.op,cut f.dom g k⟩ hk g (fun x => ⟨k x.property,rfl⟩)

end PartialComparison

open PartialComparison in
theorem OMA.solution : type_of% @OMA.S_mo_460020_c2.main := by
  refine ⟨fun _ _ _ _ => total, ?_, ?_⟩
  · intro X Y _ _
    exact ⟨finer,hit,fun _ _ => miss⟩
  · intro X Y _ _ _ _
    exact ⟨necessary,fun h => le_antisymm finer (sufficient h)⟩
