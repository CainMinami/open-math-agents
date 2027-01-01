import OMAStatements.S_mo_509018_c2

open Set Filter Topology

namespace Plaques

variable {A Z : Type} [TopologicalSpace A] [TopologicalSpace Z]

private theorem openViaSections (R : Set A) (f : A → Z)
    (hs : ∀ r : R, ∃ g : Z → A, ContinuousAt g (f r) ∧ g (f r) = r ∧
      ∀ᶠ z in 𝓝 (f r), g z ∈ R ∧ f (g z) = z) :
    IsOpenMap (fun r : R => f r) := by
  intro V hV
  obtain ⟨O, ho, rfl⟩ := isOpen_induced_iff.mp hV
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨g, hg, he, hR⟩ := hs r
  have hm : g (f r) ∈ O := he.symm ▸ (show r.val ∈ O from hr)
  apply mem_of_superset (inter_mem hR (hg.preimage_mem_nhds (ho.mem_nhds hm)))
  rintro z ⟨hz, hzo⟩
  exact ⟨⟨g z, hz.1⟩, hzo, hz.2⟩

private theorem restrictHomeo {f : A → Z} {W : Set A} {V : Set Z}
    (hc : Continuous f) (ho : IsOpenMap f) (hw : IsOpen W)
    (hi : InjOn f W) (he : f '' W = V) :
    ∃ h : W ≃ₜ V, ∀ w, (h w).val = f w.val := by
  have hm : MapsTo f W V := fun a ha => he ▸ mem_image_of_mem f ha
  have hb : Function.Bijective hm.restrict := by
    constructor
    · intro a b hab
      exact Subtype.ext (hi a.property b.property (congrArg Subtype.val hab))
    · intro v
      obtain ⟨a, ha, hav⟩ := (show v.val ∈ f '' W by rw [he]; exact v.property)
      exact ⟨⟨a, ha⟩, Subtype.ext hav⟩
  exact ⟨(Equiv.ofBijective _ hb).toHomeomorphOfContinuousOpen
    ((hc.comp continuous_subtype_val).subtype_mk _) (ho.mapsToRestrict hw hm), fun _ => rfl⟩

end Plaques

open Plaques

private theorem tube {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {p : A → B} (hp : IsClosedMap p) (b : B) {V : Set A} (hv : IsOpen V)
    (h : ∀ a, p a = b → a ∈ V) :
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ p ⁻¹' U ⊆ V := by
  refine ⟨(p '' Vᶜ)ᶜ, (hp _ hv.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rintro ⟨a, ha, hab⟩
    exact ha (h a hab)
  · intro a ha
    by_contra hn
    exact ha ⟨a, hn, rfl⟩

private def splitBase {B F : Type} [TopologicalSpace B] [TopologicalSpace F]
    (U : Set B) : ↥((Prod.fst : B × F → B) ⁻¹' U) ≃ₜ ↥U × F where
  toFun z := (⟨z.val.1, z.property⟩, z.val.2)
  invFun z := ⟨(z.1.val, z.2), z.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem glue {X B A : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace B] [T2Space B] [TopologicalSpace A]
    (p : X → B) (hp : IsProperMap p) (b : B)
    (l : A → X) (r : A → B × ↥(p ⁻¹' {b}))
    (cl : Continuous l) (cr : Continuous r) (ol : IsOpenMap l) (orr : IsOpenMap r)
    (comm : ∀ a, (r a).1 = p (l a))
    (d : ↥(p ⁻¹' {b}) → A) (cd : Continuous d)
    (ld : ∀ x, l (d x) = x.val) (rd : ∀ x, r (d x) = (b, x))
    (loc : ∀ x, ∃ W ∈ 𝓝 (d x), InjOn l W ∧ InjOn r W) :
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ h : ↥(p ⁻¹' U) ≃ₜ ↥U × ↥(p ⁻¹' {b}),
        ∀ x, ∃ a, l a = x.val ∧ r a = ((h x).1.val, (h x).2) := by
  let F := ↥(p ⁻¹' {b})
  let : CompactSpace F := isCompact_iff_compactSpace.mp (hp.isCompact_preimage isCompact_singleton)
  have ck : IsCompact (range d) := isCompact_range cd
  have il : InjOn l (range d) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    rw [ld, ld] at h
    exact congrArg d (Subtype.ext h)
  have ir : InjOn r (range d) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    rw [rd, rd] at h
    exact congrArg d (congrArg Prod.snd h)
  obtain ⟨L, oL, dl, iL⟩ := il.exists_isOpen_superset ck (fun _ _ => cl.continuousAt)
    (by rintro _ ⟨x, rfl⟩; obtain ⟨W, hw, hl, _⟩ := loc x; exact ⟨W, hw, hl⟩)
  obtain ⟨T, oT, dt, iT⟩ := ir.exists_isOpen_superset ck (fun _ _ => cr.continuousAt)
    (by rintro _ ⟨x, rfl⟩; obtain ⟨W, hw, _, hr⟩ := loc x; exact ⟨W, hw, hr⟩)
  have dm : ∀ x, d x ∈ L ∩ T := fun x => ⟨dl (mem_range_self x), dt (mem_range_self x)⟩
  obtain ⟨V, ov, bv, sv⟩ := tube hp.isClosedMap b (ol _ (oL.inter oT))
    (fun x hx => ⟨d ⟨x, hx⟩, dm _, ld _⟩)
  obtain ⟨D, od, bd, sd⟩ := tube (isClosedMap_fst_of_compactSpace (X := B) (Y := F))
    b (orr _ (oL.inter oT)) (by rintro ⟨t, x⟩ (ht : t = b); subst t; exact ⟨d x, dm x, rd x⟩)
  let U := V ∩ D
  have ou : IsOpen U := ov.inter od
  let W := (L ∩ T) ∩ (p ∘ l) ⁻¹' U
  have ow : IsOpen W := (oL.inter oT).inter (ou.preimage (hp.continuous.comp cl))
  have leq : l '' W = p ⁻¹' U := by
    apply Subset.antisymm
    · rintro _ ⟨a, ha, rfl⟩; exact ha.2
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := sv (show x ∈ p ⁻¹' V from hx.1)
      exact ⟨a, ⟨ha, hx⟩, rfl⟩
  have req : r '' W = Prod.fst ⁻¹' U := by
    apply Subset.antisymm
    · rintro _ ⟨a, ha, rfl⟩
      change (r a).1 ∈ U
      rw [comm]; exact ha.2
    · intro z hz
      obtain ⟨a, ha, rfl⟩ := sd (show z ∈ Prod.fst ⁻¹' D from hz.2)
      change (r a).1 ∈ U at hz
      rw [comm] at hz
      exact ⟨a, ⟨ha, hz⟩, rfl⟩
  obtain ⟨g, hg⟩ := restrictHomeo cl ol ow (iL.mono fun _ h => h.1.1) leq
  obtain ⟨k, hk⟩ := restrictHomeo cr orr ow (iT.mono fun _ h => h.1.2) req
  refine ⟨U, ou, ⟨bv, bd⟩, g.symm.trans (k.trans (splitBase U)), fun x =>
    ⟨(g.symm x).val, ?_, (hk (g.symm x)).symm⟩⟩
  rw [← hg, g.apply_symm_apply]

theorem OMA.solution : type_of% @OMA.S_mo_509018_c2.main := by
  classical
  intro X B I S _ _ _ _ p s Y _ e hp cover base compat labels b
  let F := ↥(p ⁻¹' {b})
  -- A point and a point of the central fiber in a common horizontal plaque.
  let R : Set (X × F) := {z | ∃ i, z.1 ∈ (e i).source ∧ z.2.val ∈ (e i).source ∧
    (e i z.1).2 = (e i z.2.val).2}
  let l : R → X := fun a => a.val.1
  let r : R → B × F := fun a => (p a.val.1, a.val.2)
  have cl : Continuous l := continuous_subtype_val.fst
  have ca : Continuous (fun a : R => a.val.2) := continuous_subtype_val.snd
  have cr : Continuous r := (hp.continuous.comp cl).prodMk ca
  -- Move the second endpoint to the central slice of a chart.
  have ol : IsOpenMap l := by
    apply openViaSections R Prod.fst
    rintro ⟨⟨x, a⟩, i, hx, ha, he⟩
    change (e i x).2 = (e i a.val).2 at he
    let u : X → B × Y i := fun z => (b, (e i z).2)
    have ux : u x = e i a.val := Prod.ext ((base i _ ha).trans a.property).symm he
    have cu : ContinuousAt u x := continuousAt_const.prodMk ((e i).continuousAt hx).snd
    have tx : u x ∈ (e i).target := ux.symm ▸ (e i).map_source ha
    let v : X → F := fun z => if h : u z ∈ (e i).target then
      ⟨(e i).symm (u z), (base i _ ((e i).map_target h)).symm.trans
        (congrArg Prod.fst ((e i).right_inv h))⟩ else a
    have ve : ∀ z, u z ∈ (e i).target → (v z).val = (e i).symm (u z) := by
      intro z hz
      simp only [v, dif_pos hz]
    have ev := cu.preimage_mem_nhds ((e i).open_target.mem_nhds tx)
    have cv : ContinuousAt v x := by
      apply IsInducing.subtypeVal.continuousAt_iff.mpr
      apply (((e i).continuousAt_symm tx).comp cu).congr
      filter_upwards [ev] with z hz using (ve z hz).symm
    refine ⟨fun z => (z, v z), continuousAt_id.prodMk cv, Prod.ext rfl ?_, ?_⟩
    · apply Subtype.ext
      change (v x).val = a.val
      rw [ve x tx, ux, (e i).left_inv ha]
    · filter_upwards [ev, (e i).open_source.mem_nhds hx] with z hz hzs
      refine ⟨⟨i, hzs, ?_, ?_⟩, rfl⟩
      · change (v z).val ∈ (e i).source
        rw [ve z hz]; exact (e i).map_target hz
      · change (e i z).2 = (e i (v z).val).2
        rw [ve z hz, (e i).right_inv hz]
  -- Conversely, move the first endpoint to a prescribed nearby slice.
  have orr : IsOpenMap r := by
    apply openViaSections R (fun z => (p z.1, z.2))
    rintro ⟨⟨x, a⟩, i, hx, ha, he⟩
    change (e i x).2 = (e i a.val).2 at he
    let u : B × F → B × Y i := fun z => (z.1, (e i z.2.val).2)
    have ux : u (p x, a) = e i x := Prod.ext (base i _ hx).symm he.symm
    have cu : ContinuousAt u (p x, a) := continuousAt_fst.prodMk
      (((e i).continuousAt ha).comp (f := fun z : B × F => z.2.val) (x := (p x, a))
        (continuous_subtype_val.comp continuous_snd).continuousAt).snd
    have tx : u (p x, a) ∈ (e i).target := ux.symm ▸ (e i).map_source hx
    refine ⟨fun z => ((e i).symm (u z), z.2),
      (((e i).continuousAt_symm tx).comp cu).prodMk continuousAt_snd, Prod.ext ?_ rfl, ?_⟩
    · change (e i).symm (u (p x, a)) = x
      rw [ux, (e i).left_inv hx]
    · have cs : ContinuousAt (fun z : B × F => z.2.val) (p x, a) :=
        (continuous_subtype_val.comp continuous_snd).continuousAt
      filter_upwards [cu.preimage_mem_nhds ((e i).open_target.mem_nhds tx),
        cs.preimage_mem_nhds ((e i).open_source.mem_nhds ha)] with z hz hzs
      exact ⟨⟨i, (e i).map_target hz, hzs, by have ht := congrArg Prod.snd ((e i).right_inv hz); exact ht⟩,
        Prod.ext ((base i _ ((e i).map_target hz)).symm.trans
          (congrArg Prod.fst ((e i).right_inv hz))) rfl⟩
  let d : F → R := fun a => ⟨(a.val, a), by
    obtain ⟨i, hi⟩ := cover a.val
    exact ⟨i, hi, hi, rfl⟩⟩
  have cd : Continuous d := (continuous_subtype_val.prodMk continuous_id).subtype_mk _
  have loc : ∀ a, ∃ W ∈ 𝓝 (d a), InjOn l W ∧ InjOn r W := by
    intro a
    obtain ⟨i, hi⟩ := cover a.val
    let W : Set R := {z | l z ∈ (e i).source ∧ z.val.2.val ∈ (e i).source}
    have eq : ∀ z ∈ W, (e i (l z)).2 = (e i z.val.2.val).2 := by
      intro z hz
      obtain ⟨j, hj, hk, he⟩ := z.property
      exact compat j i _ _ hj hk hz.1 hz.2 he
    refine ⟨W, inter_mem (cl.continuousAt.preimage_mem_nhds ((e i).open_source.mem_nhds hi))
      ((continuous_subtype_val.comp ca).continuousAt.preimage_mem_nhds
        ((e i).open_source.mem_nhds hi)), ?_, ?_⟩
    · intro z hz w hw h
      refine Subtype.ext (Prod.ext h (Subtype.ext ((e i).injOn hz.2 hw.2 (Prod.ext ?_ ?_))))
      · exact ((base i _ hz.2).trans z.val.2.property).trans
          ((base i _ hw.2).trans w.val.2.property).symm
      · rw [← eq z hz, ← eq w hw, h]
    · intro z hz w hw h
      have h₂ : z.val.2 = w.val.2 := Prod.mk.inj h |>.2
      refine Subtype.ext (Prod.ext ((e i).injOn hz.1 hw.1 (Prod.ext ?_ ?_)) h₂)
      · exact (base i _ hz.1).trans ((congrArg Prod.fst h).trans (base i _ hw.1).symm)
      · rw [eq z hz, eq w hw, h₂]
  obtain ⟨U, ou, bu, h, hh⟩ := glue p hp b l r cl cr ol orr (fun _ => rfl)
    d cd (fun _ => rfl) (fun a => Prod.ext a.property rfl) loc
  refine ⟨U, ou, bu, h, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨a, ha, he⟩ := hh x
    exact (congrArg Prod.fst he).symm.trans (congrArg p ha)
  · intro x
    obtain ⟨a, ha, he⟩ := hh x
    obtain ⟨i, hi, hj, eq⟩ := a.property
    have hs : a.val.2 = (h x).2 := congrArg Prod.snd he
    rw [← hs, ← ha]
    exact (labels i _ _ hi hj eq).symm
  · intro x hx
    obtain ⟨a, ha, he⟩ := hh x
    obtain ⟨i, hi, hj, eq⟩ := a.property
    have hs : a.val.2 = (h x).2 := congrArg Prod.snd he
    rw [← hs, ← ha]
    exact (e i).injOn hj hi (Prod.ext (((base i _ hj).trans a.val.2.property).trans
      ((base i _ hi).trans ((congrArg p ha).trans hx)).symm) eq.symm)
