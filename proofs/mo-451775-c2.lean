import OMAStatements.S_mo_451775_c2

open CategoryTheory AlgebraicGeometry TopologicalSpace
open OMA.S_mo_451775_c2
namespace Closure451775

variable {k : Type} [Field k] (M : Moduli k) {S : Test k}

lemma chart_eq {b : Fam M.F S} (C : Chart M.a b) (v : C.V.left) :
    M.pt b (C.t.left v) = M.pt M.a (C.r.left v) := by
  exact (M.change C.t b _ ⟨Iso.refl _⟩ v).symm.trans
    (M.change C.r M.a _ C.compare v)

lemma continuous_family (b : Fam M.F S) : Continuous (M.pt b) := by
  let C := M.chart b
  have := C.smooth
  have := C.surj
  apply (C.t.left.isOpenMap.isQuotientMap C.t.left.continuous C.t.left.surjective).continuous_iff.mpr
  have e : M.pt b ∘ C.t.left = M.pt M.a ∘ C.r.left := funext (chart_eq M C)
  rw [e]
  exact M.quotient.continuous.comp C.r.left.continuous

lemma open_atlas : IsOpenMap (M.pt M.a) := by
  intro W hW
  let C := M.chart M.a
  have := C.smooth
  have e : M.pt M.a ⁻¹' (M.pt M.a '' W) = C.t.left '' (C.r.left ⁻¹' W) := by
    ext u
    constructor
    · rintro ⟨w, hw, he⟩
      obtain ⟨v, hv, hv'⟩ := C.covers u w ((M.eq_iff ..).mp he.symm)
      exact ⟨v, show C.r.left v ∈ W by rwa [hv'], hv⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨C.r.left v, hv, (chart_eq M C v).symm⟩
  apply M.quotient.isCoinducing.isOpen_preimage.mp
  rw [e]
  exact C.t.left.isOpenMap _ (hW.preimage C.r.left.continuous)

lemma lift_point (P : Fam M.F (base k)) :
    ∃ v : M.U.left, M.pt M.a v = M.pt P (origin k) ∧ IsClosed ({v} : Set M.U.left) := by
  let C := M.chart P
  have := C.smooth
  have := C.surj
  have : JacobsonSpace (base k).left := inferInstanceAs (JacobsonSpace (B k))
  have : Subsingleton (base k).left := inferInstanceAs (Subsingleton (B k))
  have : JacobsonSpace C.V.left := LocallyOfFiniteType.jacobsonSpace C.t.left
  obtain ⟨x, -⟩ := C.t.left.surjective (origin k)
  obtain ⟨w, -, hw⟩ := nonempty_inter_closedPoints
    (show (Set.univ : Set C.V.left).Nonempty from ⟨x, trivial⟩) isClosed_univ.isLocallyClosed
  have : JacobsonSpace M.U.left := by
    have := M.ft
    exact LocallyOfFiniteType.jacobsonSpace M.U.hom
  have ht : C.t.left = C.V.hom := by simpa [base] using Over.w C.t
  have : LocallyOfFiniteType C.V.hom := ht ▸ (inferInstance : LocallyOfFiniteType C.t.left)
  have : LocallyOfFiniteType (C.r.left ≫ M.U.hom) := by rw [Over.w]; assumption
  have := locallyOfFiniteType_of_comp C.r.left M.U.hom
  refine ⟨C.r.left w, ?_, C.r.left.closePoints_subset_preimage_closedPoints hw⟩
  rw [← chart_eq M C w, Subsingleton.elim (C.t.left w) (origin k)]

open Scheme.IdealSheafData in
lemma integral_subscheme {U : Scheme.{0}} (Z : Closeds U) (h : IsIrreducible (Z : Set U)) :
    AlgebraicGeometry.IsIntegral (vanishingIdeal Z).subscheme := by
  let I := vanishingIdeal Z
  have : IrreducibleSpace I.subscheme := Subtype.irreducibleSpace h
  have : AlgebraicGeometry.IsReduced I.subscheme := by
    apply (AlgebraicGeometry.IsReduced.iff_of_openCover _ I.subschemeCover.openCover).mpr
    intro i
    change AlgebraicGeometry.IsReduced (Spec (.of (Γ(U, i.1) ⧸ I.ideal i)))
    rw [affine_isReduced_iff]
    apply (Ideal.isRadical_iff_quotient_reduced (I.ideal i)).mp
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  exact isIntegral_of_irreducibleSpace_of_isReduced I.subscheme

lemma find_piece {Y : Type} [TopologicalSpace Y] [NoetherianSpace Y]
    {D : Set Y} {x : Y} (hx : x ∈ closure D) :
    ∃ Z : Closeds Y, IsIrreducible (Z : Set Y) ∧ x ∈ Z ∧
      (Z : Set Y) ⊆ closure (D ∩ Z) := by
  suffices ∀ Z : Closeds Y, x ∈ closure (D ∩ Z) →
      ∃ W : Closeds Y, IsIrreducible (W : Set Y) ∧ x ∈ W ∧
        (W : Set Y) ⊆ closure (D ∩ W) from this ⊤ (by simpa)
  intro Z
  apply wellFounded_lt.induction Z
  clear Z
  · intro Z ih hxZ
    have sub := closure_minimal (Set.inter_subset_right (s := D) (t := (Z : Set Y))) Z.isClosed
    have hZ : x ∈ Z := sub hxZ
    by_cases he : (Z : Set Y) ⊆ closure (D ∩ Z)
    · by_cases hi : IsPreirreducible (Z : Set Y)
      · exact ⟨Z, ⟨⟨x, hZ⟩, hi⟩, hZ, he⟩
      simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at hi
      obtain ⟨A, B, hA, hB, hab, ha, hb⟩ := hi
      lift A to Closeds Y using hA
      lift B to Closeds Y using hB
      have e : D ∩ (Z : Set Y) = D ∩ ↑(Z ⊓ A) ∪ D ∩ ↑(Z ⊓ B) := by
        change D ∩ (Z : Set Y) = D ∩ ((Z : Set Y) ∩ A) ∪ D ∩ ((Z : Set Y) ∩ B)
        grind
      rw [e, closure_union] at hxZ
      exact hxZ.elim (ih _ (inf_lt_left.mpr (show ¬ Z ≤ A from ha))) (ih _ (inf_lt_left.mpr (show ¬ Z ≤ B from hb)))
    · let W : Closeds Y := ⟨closure (D ∩ Z), isClosed_closure⟩
      apply ih W (lt_of_le_not_ge (show W ≤ Z from sub) he)
      exact closure_mono (show D ∩ (Z : Set Y) ⊆ D ∩ (W : Set Y) from
        fun y hy => ⟨hy.1, subset_closure hy⟩) hxZ

variable (P Q : Fam M.F (base k))

open Scheme.IdealSheafData in
lemma from_piece [IsAlgClosed k] (g : Bool) (Z : Closeds M.U.left)
    (hi : IsIrreducible (Z : Set M.U.left)) (v : M.U.left)
    (hp : M.pt M.a v = M.pt P (origin k)) (hc : IsClosed ({v} : Set M.U.left)) (hv : v ∈ Z)
    (h : if g then ∃ u, IsGenericPoint u (Z : Set M.U.left) ∧ M.pt M.a u = M.pt Q (origin k)
         else (Z : Set M.U.left) ⊆ closure (M.pt M.a ⁻¹' {M.pt Q (origin k)} ∩ Z)) :
    Family M P Q g := by
  let I := vanishingIdeal Z
  let T : Test k := Over.mk (I.subschemeι ≫ M.U.hom)
  let j : T ⟶ M.U := Over.homMk I.subschemeι rfl
  have hft := M.ft
  have hqc := M.qc
  have hj : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have ht : LocallyOfFiniteType T.hom :=
    inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ M.U.hom))
  have htc : QuasiCompact T.hom := inferInstanceAs (QuasiCompact (I.subschemeι ≫ M.U.hom))
  have hti : AlgebraicGeometry.IsIntegral T.left := integral_subscheme Z hi
  have hr : Set.range j.left = (Z : Set M.U.left) :=
    I.range_subschemeι.trans (coe_support_vanishingIdeal Z)
  obtain ⟨w, hw⟩ := (show v ∈ Set.range j.left by rwa [hr])
  have hwc : IsClosed ({w} : Set T.left) := by
    rw [j.left.isClosedEmbedding.isClosed_iff_image_isClosed, Set.image_singleton, hw]
    exact hc
  let i : base k ⟶ T := Over.homMk (pointOfClosedPoint T.hom w hwc)
    (pointOfClosedPoint_comp T.hom w hwc)
  have e (y : T.left) := M.change j M.a _ ⟨Iso.refl _⟩ y
  refine ⟨T, ht, htc, hti, pull j M.a, i, (M.eq_iff ..).mp ?_, ?_⟩
  · rw [e, show i.left (origin k) = w from pointOfClosedPoint_apply _ _ _ _, hw]
    exact hp
  · split at h
    · rename_i hg
      rw [if_pos hg]
      obtain ⟨u, hu, hq⟩ := h
      have he := (genericPoint_spec T.left).image j.left.continuous
      rw [Set.image_univ, hr, Z.isClosed.closure_eq] at he
      exact ⟨genericPoint T.left, genericPoint_spec _, (M.eq_iff ..).mp
        ((e _).trans ((congrArg (M.pt M.a) (he.eq hu)).trans hq))⟩
    · rename_i hg
      rw [if_neg hg]
      apply j.left.isClosedEmbedding.isInducing.dense_iff.mpr
      intro y
      apply closure_mono _ (h (show j.left y ∈ (Z : Set M.U.left) by rw [← hr]; exact Set.mem_range_self y))
      rintro u ⟨hu, hz⟩
      obtain ⟨z, rfl⟩ := (show u ∈ Set.range j.left by rwa [hr])
      exact ⟨z, (M.eq_iff ..).mp ((e z).trans hu), rfl⟩

lemma family_closure {g : Bool} (H : Family M P Q g) :
    M.pt P (origin k) ∈ closure ({M.pt Q (origin k)} : Set M.X) := by
  obtain ⟨T, _, _, _, b, i, hp, hq⟩ := H
  rw [← (M.eq_iff ..).mpr hp]
  apply (continuous_family M b).closure_preimage_subset
  split at hq
  · obtain ⟨η, he, hη⟩ := hq
    apply closure_mono (Set.singleton_subset_iff.mpr (show
        η ∈ M.pt b ⁻¹' {M.pt Q (origin k)} from (M.eq_iff ..).mpr hη))
    rw [he.def]
    trivial
  · exact closure_mono (fun _ h => (M.eq_iff ..).mpr h) (hq _)

lemma lift_generic (H : Family M P Q true) (v : M.U.left)
    (hp : M.pt M.a v = M.pt P (origin k)) :
    ∃ u : M.U.left, M.pt M.a u = M.pt Q (origin k) ∧ u ⤳ v := by
  obtain ⟨T, _, _, _, b, i, hi, hq⟩ := H
  rw [if_pos rfl] at hq
  obtain ⟨η, he, hη⟩ := hq
  let C := M.chart b
  have := C.smooth
  obtain ⟨w, -, hw'⟩ := C.covers (i.left (origin k)) v
    ((M.eq_iff ..).mp (((M.eq_iff ..).mpr hi).trans hp.symm))
  obtain ⟨z, hz, hz'⟩ := Flat.generalizingMap C.t.left
    (he.specializes (Set.mem_univ (C.t.left w)))
  refine ⟨C.r.left z, ?_, ?_⟩
  · rw [← chart_eq M C z, hz']
    exact (M.eq_iff ..).mpr hη
  · rw [← hw']
    exact hz.map C.r.left.continuous

lemma image_specialization {V U : Scheme.{0}} [NoetherianSpace V]
    (r : V ⟶ U) {v : U} (hv : v ∈ closure (Set.range r)) :
    ∃ z : V, r z ⤳ v := by
  have e : Set.range r = ⋃ Z ∈ irreducibleComponents V, r '' Z := by
    ext u
    simp only [Set.mem_range, Set.mem_iUnion, Set.mem_image]
    exact ⟨fun ⟨x, hx⟩ => ⟨_, irreducibleComponent_mem_irreducibleComponents x,
      x, mem_irreducibleComponent, hx⟩, fun ⟨_, _, x, _, hx⟩ => ⟨x, hx⟩⟩
  rw [e, NoetherianSpace.finite_irreducibleComponents.closure_biUnion] at hv
  obtain ⟨Z, hz⟩ := Set.mem_iUnion.mp hv
  obtain ⟨hZ, hz⟩ := Set.mem_iUnion.mp hz
  have hi : IsIrreducible Z := hZ.1
  exact ⟨hi.genericPoint, ((hi.isGenericPoint_genericPoint
    (isClosed_of_mem_irreducibleComponents Z hZ)).image r.continuous).specializes hz⟩

lemma qc_lift (C : Chart M.a Q) (hc : QuasiCompact C.t.left)
    (v : M.U.left) (h : M.pt M.a v ∈ closure ({M.pt Q (origin k)} : Set M.X)) :
    ∃ u : M.U.left, M.pt M.a u = M.pt Q (origin k) ∧ u ⤳ v := by
  have := C.smooth
  have : Subsingleton (base k).left := inferInstanceAs (Subsingleton (B k))
  have : CompactSpace (base k).left := inferInstanceAs (CompactSpace (B k))
  have : IsLocallyNoetherian (base k).left := inferInstanceAs (IsLocallyNoetherian (B k))
  have : CompactSpace C.V.left := QuasiCompact.compactSpace_of_compactSpace C.t.left
  have : AlgebraicGeometry.IsNoetherian C.V.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian C.t.left }
  have sub : M.pt M.a ⁻¹' {M.pt Q (origin k)} ⊆ Set.range C.r.left := by
    intro x hx
    obtain ⟨z, -, hz⟩ := C.covers (origin k) x
      ((M.eq_iff ..).mp (Eq.symm hx))
    exact ⟨z, hz⟩
  obtain ⟨z, hz⟩ := image_specialization C.r.left (v := v) (closure_mono sub
    ((open_atlas M).preimage_closure_subset_closure_preimage h))
  refine ⟨C.r.left z, ?_, hz⟩
  rw [← chart_eq M C z, Subsingleton.elim (C.t.left z) (origin k)]

lemma generic_of_lift [IsAlgClosed k] (u v : M.U.left)
    (hq : M.pt M.a u = M.pt Q (origin k)) (hp : M.pt M.a v = M.pt P (origin k))
    (hc : IsClosed ({v} : Set M.U.left)) (hu : u ⤳ v) : Family M P Q true := by
  exact from_piece M P Q true ⟨closure {u}, isClosed_closure⟩
    isIrreducible_singleton.closure v hp hc (specializes_iff_mem_closure.mp hu)
    (by rw [if_pos rfl]; exact ⟨u, isGenericPoint_closure, hq⟩)

/-- 闭子空间的不可约分支泛点在其中没有严格的泛化。 -/
lemma maximal_point {Y : Type} [TopologicalSpace Y] [QuasiSober Y] [T0Space Y]
    {D : Set Y} (hd : IsClosed D) (hne : D.Nonempty) :
    ∃ w ∈ D, ∀ u ∈ D, u ⤳ w → u = w := by
  have : QuasiSober D := hd.isClosedEmbedding_subtypeVal.quasiSober
  let x : D := ⟨hne.choose, hne.choose_spec⟩
  let w := genericPoints.ofComponent
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  refine ⟨w.val.val, w.val.property, ?_⟩
  intro u hu h
  let z : D := ⟨u, hu⟩
  have hzw : z ⤳ w.val := hd.isClosedEmbedding_subtypeVal.isInducing.specializes_iff.mp h
  have sub := specializes_iff_closure_subset.mp hzw
  have eq : closure {z} = closure {w.val} :=
    Set.Subset.antisymm (w.property.2 isIrreducible_singleton.closure sub) sub
  have he : IsGenericPoint z (closure {w.val}) := eq
  exact congrArg Subtype.val (he.eq isGenericPoint_closure)

lemma no_reverse (C : Chart M.a P) (hc : QuasiCompact C.t.left)
    (H : Family M P Q true) (hne : M.pt P (origin k) ≠ M.pt Q (origin k))
    (hr : M.pt Q (origin k) ∈ closure ({M.pt P (origin k)} : Set M.X)) : False := by
  let D := M.pt M.a ⁻¹' closure ({M.pt P (origin k)} : Set M.X)
  obtain ⟨v, hp, -⟩ := lift_point M P
  have hv : D.Nonempty := ⟨v, subset_closure (Set.mem_singleton_iff.mpr hp)⟩
  obtain ⟨w, hw, hmax⟩ := maximal_point
    (isClosed_closure.preimage M.quotient.continuous) hv
  obtain ⟨z, hz, hzw⟩ := qc_lift M P C hc w hw
  obtain ⟨u, hu, huz⟩ := lift_generic M P Q H z hz
  have ez := hmax z (subset_closure (Set.mem_singleton_iff.mpr hz)) hzw
  have eu := hmax u (show M.pt M.a u ∈ closure {M.pt P (origin k)} by rwa [hu]) (huz.trans hzw)
  exact hne (hz.symm.trans ((congrArg (M.pt M.a) (ez.trans eu.symm)).trans hu))

end Closure451775

open Closure451775 in
theorem OMA.solution : type_of% @OMA.S_mo_451775_c2.main := by
  intro k _ _ M P Q
  obtain ⟨v, hp, hc⟩ := lift_point M P
  refine ⟨⟨?_, family_closure M P Q⟩, ⟨?_, ?_⟩, family_closure M P Q, ?_, ?_⟩
  · intro h
    have := M.ft
    have := M.qc
    have : CompactSpace M.U.left := QuasiCompact.compactSpace_of_compactSpace M.U.hom
    have : AlgebraicGeometry.IsNoetherian M.U.left :=
      { __ := LocallyOfFiniteType.isLocallyNoetherian M.U.hom }
    have hv : v ∈ closure (M.pt M.a ⁻¹' {M.pt Q (origin k)}) := by
      apply (open_atlas M).preimage_closure_subset_closure_preimage
      change M.pt M.a v ∈ closure {M.pt Q (origin k)}
      rwa [hp]
    obtain ⟨Z, hi, hvZ, hd⟩ := find_piece hv
    exact from_piece M P Q false Z hi v hp hc hvZ (by simpa using hd)
  · intro h
    obtain ⟨u, hq, hu⟩ := lift_generic M P Q h v hp
    exact ⟨u, v, hq, hp, hc, hu⟩
  · rintro ⟨u, w, hq, hw, hcw, hu⟩
    exact generic_of_lift M P Q u w hq hw hcw hu
  · rintro ⟨C, hC⟩
    refine ⟨fun h => ?_, family_closure M P Q⟩
    obtain ⟨u, hq, hu⟩ := qc_lift M Q C hC v (by rwa [hp])
    exact generic_of_lift M P Q u v hq hp hc hu
  · rintro ⟨C, hC⟩
    exact no_reverse M P Q C hC
