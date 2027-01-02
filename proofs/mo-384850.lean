import OMAStatements.S_mo_384850

/-!
# Proof of mo-384850 (assembled from closed PR-lane reduction tree R1 -> H1 + H2.R1.{H1,H2,H3})

Credits:
- Statement: @chenyangsu (PR #329086)
- Reduction R1: @PythonProgrammer77 (PR #386773)
- Step R1.H1: @Qwert-ly (PR #412943)
- Reduction R1.H2.R1: @Qwert-ly (PR #412785)
- Step R1.H2.R1.H1: @Qwert-ly (PR #417831)
- Step R1.H2.R1.H2: @Qwert-ly (PR #416176)
- Step R1.H2.R1.H3: @Qwert-ly (PR #414121)

Assembly notes:
- Each source file is wrapped in `section OMAWrap*` to isolate `open`, `variable`,
  and `local instance` commands without renaming any public namespace.
- Zero cross-file FQ collisions outside `OMA.solution`.
-/

section OMAWrapR1

/-!
# Finite maps from products of curves by interpolation at closed points

Credit: @PythonProgrammer77. An earlier note by @alecdibble proposed
inductively avoiding translates by degree bounds on complete intersections.
Here we use open projection and quasi-compactness to reduce avoidance to
a finite set of closed points. The curve can be any map hitting those points.

The two inputs below are projectivity of abelian varieties and the curve case
of Poonen, Bertini theorems over finite fields, Corollary 3.4. All geometric
fibers of a projection from a product with a curve have dimension one.
We use the actual fibers over residue fields to show finiteness at every step.

The affine dimension arguments in Curves.Ruling adapt my earlier work
on mo-370312.R2.H2 (pull request 386625).
-/

namespace OMA.R_mo_384850_R1
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry CategoryTheory MonoidalCategory MonObj
open OMA.S_mo_384850

/-- Projectivity of abelian varieties over finite fields. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (X : Over (Spec (.of k)))
    [IsProper X.hom] [GeometricallyIntegral X.hom] [GrpObj X], ProjectiveOver X

/-- Interpolation by a curve. Poonen's Corollary 3.4 for y = 1 even allows
one to take i to be a closed immersion. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (X : Over (Spec (.of k)))
    [Smooth X.hom] [GeometricallyIntegral X.hom], ProjectiveOver X →
    ∀ n : ℕ, 0 < n → topologicalKrullDim X.left = n →
    ∀ s : Set X.left, s.Finite → s ⊆ closedPoints X.left →
      ∃ (C : Over (Spec (.of k))), IsSmoothProjectiveCurve C ∧
        ∃ i : C ⟶ X, s ⊆ Set.range i.left

namespace Curves
noncomputable section

variable {S : Scheme.{0}} {A B X : Over S}

lemma pb_right (f : A ⟶ X) (B : Over S) :
    IsPullback (fst A B).left (f ▷ B).left f.left (fst X B).left := by
  have hb : IsPullback (fst X B).left (snd X B).left X.hom B.hom :=
    IsPullback.of_hasPullback _ _
  apply IsPullback.of_bot _ _ hb
  · rw [Over.snd_left, Over.whiskerRight_left_snd,Over.w]
    exact IsPullback.of_hasPullback _ _
  · rw [Over.fst_left, Over.fst_left, Over.whiskerRight_left_fst]

lemma pb_left (A : Over S) (f : B ⟶ X) :
    IsPullback (snd A B).left (A ◁ f).left f.left (snd A X).left := by
  have hb : IsPullback (snd A X).left (fst A X).left X.hom A.hom :=
    (IsPullback.of_hasPullback _ _).flip
  apply IsPullback.of_bot _ _ hb
  · rw [Over.fst_left, Over.whiskerLeft_left_fst,Over.w]
    exact (IsPullback.of_hasPullback _ _).flip
  · rw [Over.snd_left, Over.snd_left, Over.whiskerLeft_left_snd]

lemma finite_left (A : Over S) (f : B ⟶ X) [IsFinite f.left] :
    IsFinite (A ◁ f).left :=
  MorphismProperty.of_isPullback (P := @IsFinite) (pb_left A f) inferInstance

lemma range_right (f : A ⟶ X) (B : Over S) (p : (X ⊗ B).left)
    (hp : (fst X B).left p ∈ Set.range f.left) :
    p ∈ Set.range (f ▷ B).left := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨q,_,hq⟩ := Scheme.exists_preimage_of_isPullback (pb_right f B) x p hx
  exact ⟨q,hq⟩

lemma shear [GrpObj X] (i : A ⟶ X) :
    ∃ e : A ⊗ X ≅ A ⊗ X,
      e.hom ≫ fst _ _ = fst _ _ ∧
      e.inv ≫ snd _ _ = (fst _ _ ≫ i)⁻¹ * snd _ _ := by
  let a := fst A X ≫ i
  let l := lift (fst A X) (a * snd A X)
  let r := lift (fst A X) (a⁻¹ * snd A X)
  have lr : l ≫ r = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [l,r]
    · simp [l,r,a,GrpObj.comp_inv,MonObj.comp_mul]
  have rl : r ≫ l = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [l,r]
    · simp [l,r,a,MonObj.comp_mul]
  exact ⟨⟨l,r,lr,rl⟩,lift_fst _ _,lift_snd _ _⟩

end
end Curves

namespace Curves
noncomputable section

variable {k : Type} [Field k]
variable (X : Over (Spec (.of k)))

lemma open_sample (W : Set (X ⊗ X).left) (hW : IsOpen W)
    (v : X.left) (hv : IsClosed {v}) :
    IsOpen ((snd X X).left '' (W ∩ (fst X X).left ⁻¹' {v})) := by
  let g := X.left.fromSpecResidueField v
  have hg : IsClosedImmersion g := isClosed_singleton_iff_isClosedImmersion.mp hv
  let V := Over.mk (g ≫ X.hom)
  let i : V ⟶ X := Over.homMk g rfl
  have hi : Set.range i.left = {v} := Scheme.range_fromSpecResidueField ..
  have hu : UniversallyOpen (snd V X).left := by
    change UniversallyOpen (pullback.snd (g ≫ X.hom) X.hom)
    infer_instance
  have hr : Set.range (i ▷ X).left = (fst X X).left ⁻¹' {v} := by
    rw [← hi]
    refine Set.Subset.antisymm ?_ (fun p hp => range_right i X p hp)
    rintro _ ⟨p,rfl⟩
    refine ⟨(fst V X).left p,?_⟩
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,Over.fst_left,
      Over.fst_left,Over.whiskerRight_left_fst]
  rw [← hr,← Set.image_preimage_eq_inter_range,← Set.image_comp]
  have he : (i ▷ X).left ≫ (snd X X).left = (snd V X).left :=
    Over.whiskerRight_left_snd _
  change IsOpen (((i ▷ X).left ≫ (snd X X).left) '' _)
  rw [he]
  exact (snd V X).left.isOpenMap _ (hW.preimage (i ▷ X).left.continuous)

variable [IsProper X.hom]

lemma sample (W : Set (X ⊗ X).left) (hW : IsOpen W)
    (hw : ∀ x : X.left, ∃ p ∈ W, (snd X X).left p = x) :
    ∃ s : Set X.left, s.Finite ∧ s ⊆ closedPoints X.left ∧
      ∀ x : X.left, ∃ p ∈ W, (fst X X).left p ∈ s ∧ (snd X X).left p = x := by
  let U := fun v : closedPoints X.left =>
    (snd X X).left '' (W ∩ (fst X X).left ⁻¹' {v.val})
  have hU : ∀ v, IsOpen (U v) := fun v => open_sample X W hW v.val v.property
  have hJ : JacobsonSpace X.left :=
    LocallyOfFiniteType.jacobsonSpace (Y:=Spec _) X.hom
  have ht : LocallyOfFiniteType (fst X X).left := by
    rw [Over.fst_left]
    infer_instance
  have hJ' : JacobsonSpace (X ⊗ X).left :=
    LocallyOfFiniteType.jacobsonSpace (fst X X).left
  have hc : Set.univ ⊆ ⋃ v, U v := by
    by_contra h
    obtain ⟨x,_,hx⟩ := Set.not_subset.mp h
    obtain ⟨y,hy,hy'⟩ := nonempty_inter_closedPoints
      (show ((⋃ v, U v)ᶜ).Nonempty from ⟨x,hx⟩) (isOpen_iUnion hU).isClosed_compl.isLocallyClosed
    obtain ⟨p,hp,he⟩ := hw y
    have has : (W ∩ (snd X X).left ⁻¹' {y}).Nonempty := ⟨p,hp,he⟩
    obtain ⟨z,⟨hz,hzy⟩,hzc⟩ := nonempty_inter_closedPoints has
      (hW.isLocallyClosed.inter (IsClosed.isLocallyClosed
        ((show IsClosed {y} from hy').preimage (snd X X).left.continuous)))
    exact hy (Set.mem_iUnion.mpr ⟨⟨_,(fst X X).left.closePoints_subset_preimage_closedPoints hzc⟩,
      z,⟨hz,rfl⟩,hzy⟩)
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU hc
  refine ⟨Subtype.val '' (s:Set (closedPoints X.left)),s.finite_toSet.image _,
    ?_,?_⟩
  · rintro _ ⟨v,_,rfl⟩
    exact v.property
  · intro x
    obtain ⟨v,hv,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    obtain ⟨p,⟨hp,hv'⟩,he⟩ := hx
    exact ⟨p,hp,⟨v,hv,(show (fst X X).left p = v.val from hv').symm⟩,he⟩

end
end Curves

namespace Curves
noncomputable section

variable {k : Type} [Field k]
variable {X : Over (Spec (.of k))} [IsProper X.hom] [GrpObj X]

/-- Any proper closed subset admits a finite sample of closed points
that meets the complement of every translate, over every residue field. -/
lemma escape {Z : Set X.left} (hz : IsClosed Z) (hn : Z ≠ Set.univ) :
    ∃ s : Set X.left, s.Finite ∧ s ⊆ closedPoints X.left ∧
      ∀ (C : Over (Spec (.of k))) (i : C ⟶ X), s ⊆ Set.range i.left →
        ∀ x : X.left, ∃ p : (C ⊗ X).left, (snd C X).left p = x ∧
          ((fst C X ≫ i)⁻¹ * snd C X).left p ∉ Z := by
  let D : X ⊗ X ⟶ X := (fst X X)⁻¹ * snd X X
  let W := D.left ⁻¹' Zᶜ
  have ho : IsOpen W := hz.isOpen_compl.preimage D.left.continuous
  have hb (x : X.left) : ∃ p ∈ W, (snd X X).left p = x := by
    obtain ⟨y,hy⟩ := Set.nonempty_compl.mpr hn
    obtain ⟨p,hp,hq⟩ := Scheme.Pullback.exists_preimage_pullback
      (f:=X.hom) (g:=X.hom) y x (Subsingleton.elim _ _)
    let u : X ⊗ X ⟶ X ⊗ X := lift (snd X X * (fst X X)⁻¹) (snd X X)
    have h1 : u ≫ D = fst X X := by
      simp [u,D,MonObj.comp_mul,GrpObj.comp_inv]
    have h2 : u ≫ snd X X = snd X X := lift_snd _ _
    refine ⟨u.left p,?_,?_⟩
    · change D.left (u.left p) ∉ Z
      change (u ≫ D).left p ∉ Z
      rw [h1,Over.fst_left,hp]
      exact hy
    · change (u ≫ snd X X).left p = x
      rw [h2]
      exact hq
  obtain ⟨s,hf,hc,hs⟩ := sample X W ho hb
  refine ⟨s,hf,hc,?_⟩
  intro C i hi x
  obtain ⟨p,hp,hv,he⟩ := hs x
  obtain ⟨q,hq⟩ := range_right i X p (hi hv)
  have h1 : i ▷ X ≫ D = (fst C X ≫ i)⁻¹ * snd C X := by
    simp [D,MonObj.comp_mul,GrpObj.comp_inv]
  refine ⟨q,?_,?_⟩
  · rw [← whiskerRight_snd i X]
    change (snd X X).left ((i ▷ X).left q) = x
    rw [hq,he]
  · rw [← h1]
    change D.left ((i ▷ X).left q) ∉ Z
    rw [hq]
    exact hp

end
end Curves

namespace Curves
noncomputable section

section
variable {U V : Type} [TopologicalSpace U] [T0Space U] [QuasiSober U]
variable [TopologicalSpace V] [T0Space V] [QuasiSober V]

omit [T0Space V] in
lemma miss_generic [IrreducibleSpace V] {s : Set V} (hc : IsClosed s) (hn : s ≠ Set.univ) :
    genericPoint V ∉ s := by
  intro h
  apply hn
  exact Set.eq_univ_of_forall fun x =>
    closure_minimal (Set.singleton_subset_iff.mpr h) hc
      (specializes_iff_mem_closure.mp (genericPoint_specializes x))

lemma dim_cmp {f : U → V} (hf : Continuous f) (hc : IsClosedMap f)
    (hd : ∀ y, IsDiscrete (f ⁻¹' {y})) (hs : Function.Surjective f) :
    topologicalKrullDim V ≤ topologicalKrullDim U := by
  let := specializationOrder U
  let := specializationOrder V
  have hm : StrictMono f := by
    intro a b h
    refine lt_of_le_of_ne ?_ ?_
    · exact Specializes.map h.le hf
    intro e
    exact h.ne ((hd (f b)).eq_of_specializes h.le rfl e).symm
  have lift' (a : U) (b : V) (h : b < f a) : ∃ a', a' < a ∧ f a' = b := by
    have hb : b ∈ closure (f '' {a}) := by
      rw [Set.image_singleton]
      exact specializes_iff_mem_closure.mp h.le
    rw [hc.closure_image_eq_of_continuous hf] at hb
    obtain ⟨x,hx,rfl⟩ := hb
    exact ⟨x,lt_of_le_of_ne (specializes_iff_mem_closure.mpr hx)
      (fun h' => h.ne (congrArg f h')),rfl⟩
  rw [topologicalKrullDim,topologicalKrullDim,
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α:=V)),
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α:=U)),
    Order.krullDim_eq_iSup_height]
  refine iSup_le fun y => ?_
  obtain ⟨x,rfl⟩ := hs y
  rw [← Order.height_eq_of_strictMono f hm lift']
  exact Order.height_le_krullDim x

lemma dim_drop [IrreducibleSpace V] {f : U → V} (hf : Continuous f)
    (hc : IsClosed (Set.range f)) (hd : ∀ y, IsDiscrete (f ⁻¹' {y}))
    (hn : Set.range f ≠ Set.univ) (n : ℕ) (h : topologicalKrullDim V = n) :
    topologicalKrullDim U < n := by
  let := specializationOrder U
  let := specializationOrder V
  have hm : StrictMono f := by
    intro a b ha
    refine lt_of_le_of_ne ?_ ?_
    · exact Specializes.map ha.le hf
    intro e
    exact ha.ne ((hd (f b)).eq_of_specializes ha.le rfl e).symm
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α:=V))] at h
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α:=U))]
  apply Order.krullDim_lt_coe_iff.mpr
  intro l
  have hlt : f l.last < genericPoint V :=
    lt_of_le_of_ne (genericPoint_specializes _) (fun e => miss_generic hc hn ⟨_,e⟩)
  let p : LTSeries V := (l.map f hm).snoc (genericPoint V) hlt
  have hh := (Order.LTSeries.length_le_krullDim p).trans_eq h
  change (↑(l.length + 1) : WithBot ℕ∞) ≤ ↑n at hh
  exact_mod_cast hh

lemma curve_finite [IrreducibleSpace V] [TopologicalSpace.NoetherianSpace V] (h : topologicalKrullDim V = 1)
    {s : Set V} (hc : IsClosed s) (hn : s ≠ Set.univ) : s.Finite := by
  let := specializationOrder V
  rw [topologicalKrullDim,Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α:=V))] at h
  have hmiss := miss_generic hc hn
  obtain ⟨T,hT,hcT,hiT,rfl⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  apply hT.sUnion
  intro t ht
  let y := (hiT t ht).genericPoint
  have hy : IsGenericPoint y t := (hiT t ht).isGenericPoint_genericPoint (hcT t ht)
  have hlt : y < genericPoint V := by
    refine lt_of_le_of_ne ?_ ?_
    · exact genericPoint_specializes _
    intro e
    exact hmiss (Set.mem_sUnion_of_mem (e ▸ hy.mem : genericPoint V ∈ t) ht)
  apply (Set.finite_singleton y).subset
  intro x hx
  change x = y
  by_contra hxy
  have h1 : x < y := lt_of_le_of_ne (hy.specializes hx) hxy
  let p : LTSeries V := ((RelSeries.singleton _ x).snoc y h1).snoc (genericPoint V)
    (by exact lt_of_eq_of_lt (RelSeries.last_snoc _ _ _) hlt)
  have hh := (Order.LTSeries.length_le_krullDim p).trans_eq h
  change (↑(2 : ℕ) : WithBot ℕ∞) ≤ 1 at hh
  norm_num at hh

end

lemma finite_step {A B X : Scheme.{0}} (h : A ⟶ B) (g : B ⟶ X)
    [IsFinite h] [IsProper g] [GeometricallyIntegral g]
    (d : ∀ x, topologicalKrullDim (g.fiber x) = 1)
    (avoid : ∀ x : X, ∃ p : B, g p = x ∧ p ∉ Set.range h) :
    IsFinite (h ≫ g) := by
  have hq : LocallyQuasiFinite (h ≫ g) := by
    apply locallyQuasiFinite_iff_finite_preimage_singleton.mpr
    intro x
    let j := g.fiberι x
    have ht : (j ⁻¹' Set.range h).Finite := by
      have : IsProper (g.fiberToSpecResidueField x) :=
        inferInstanceAs (IsProper (pullback.snd g (X.fromSpecResidueField x)))
      have : IsLocallyNoetherian (g.fiber x) :=
        LocallyOfFiniteType.isLocallyNoetherian (g.fiberToSpecResidueField x)
      have : CompactSpace (g.fiber x) :=
        QuasiCompact.compactSpace_of_compactSpace (g.fiberToSpecResidueField x)
      have : AlgebraicGeometry.IsNoetherian (g.fiber x) := {}
      apply curve_finite (d x) ((h.isClosedMap.isClosed_range).preimage j.continuous)
      obtain ⟨p,hp,hn⟩ := avoid x
      obtain ⟨q,rfl⟩ : p ∈ Set.range j := (g.range_fiberι x).ge hp
      intro e
      exact hn (show q ∈ j ⁻¹' Set.range h from e.symm ▸ Set.mem_univ q)
    apply (h.finite_preimage (ht.image j)).subset
    intro a ha
    obtain ⟨q,hq⟩ : h a ∈ Set.range j := (g.range_fiberι x).ge ha
    exact ⟨q,⟨a,hq.symm⟩,hq⟩
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

end
end Curves

namespace Curves
noncomputable section
open scoped TensorProduct
namespace Ruling
open Algebra
variable {K A B : Type} [CommRing A] [CommRing B]

lemma integral_dim [Algebra A B] [Algebra.IsIntegral A B]
    (h : Function.Injective (algebraMap A B)) : ringKrullDim B = ringKrullDim A := by
  apply le_antisymm
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A B))
    intro p q hp
    exact Ideal.IsIntegral.comap_lt_comap (R := A) (show p.asIdeal < q.asIdeal from hp)
  · apply sSup_le
    rintro _ ⟨l,rfl⟩
    have le : Ideal.comap (algebraMap A B) ⊥ ≤ l.head.asIdeal := by
      intro x hx
      rw [show x = 0 from h ((show algebraMap A B x = 0 from hx).trans (map_zero _).symm)]
      exact Ideal.zero_mem _
    obtain ⟨P,_,hp,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal ⊥ le
    have : P.LiesOver l.head.asIdeal := ⟨he.symm⟩
    obtain ⟨L,hL,_⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    change (l.length : WithBot ℕ∞) ≤ ringKrullDim B
    rw [← hL]
    exact Order.LTSeries.length_le_krullDim L

lemma affine_dim (K A : Type) [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] :
    ∃ d : ℕ, ringKrullDim A = d ∧ trdeg K A = d := by
  obtain ⟨d,f,hf,hi⟩ := exists_integral_inj_algHom_of_fg K A
  let P := MvPolynomial (Fin d) K
  let : Algebra P A := f.toRingHom.toAlgebra
  have : Algebra.IsIntegral P A := ⟨fun x => hi x⟩
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hf
  have : IsScalarTower K P A := IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
  refine ⟨d,?_,?_⟩
  · rw [integral_dim (A := P) (B := A) hf]
    simp [P,MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field]
  · rw [← trdeg_add_eq K P,(show trdeg P A = 0 from trdeg_eq_zero),add_zero]
    simp [P,MvPolynomial.trdeg_of_isDomain]
end Ruling
namespace Ruling
open TopologicalSpace Topology Order

lemma local_bound {X : Type} [TopologicalSpace X] (d : WithBot ℕ∞)
    (h : ∀ x : X, ∃ (Y : Type) (_ : TopologicalSpace Y) (g : Y → X),
      IsOpenEmbedding g ∧ x ∈ Set.range g ∧ topologicalKrullDim Y ≤ d) :
    topologicalKrullDim X ≤ d := by
  unfold topologicalKrullDim
  rw [krullDim_eq_iSup_coheight]
  apply iSup_le
  intro A
  rw [coheight_eq_krullDim_Ici]
  obtain ⟨x,hx⟩ := A.isIrreducible'.nonempty
  obtain ⟨Y,t,g,hg,⟨y,rfl⟩,hd⟩ := h x
  have hy (U : Set.Ici A) : g y ∈ U.val := (show A ≤ U.val from U.property) hx
  let f : Set.Ici A → IrreducibleCloseds Y := fun U =>
    ⟨g ⁻¹' (U.val : Set X), U.val.isIrreducible'.preimage hg ⟨g y,hy U,y,rfl⟩,
      U.val.isClosed'.preimage hg.continuous⟩
  have he (U : Set.Ici A) : closure (g '' (f U : Set Y)) = (U.val : Set X) :=
    closure_image_preimage_of_isPreirreducible g hg.isOpenMap _ ⟨y,hy U⟩
      U.val.isIrreducible'.isPreirreducible U.val.isClosed'
  refine (krullDim_le_of_strictMono f ?_).trans hd
  intro U V huv
  apply lt_of_le_not_ge
  · exact fun _ hu => (show (U.val : Set X) ⊆ V.val from huv.le) hu
  intro hv
  apply huv.not_ge
  change (V.val : Set X) ⊆ U.val
  rw [← he V,← he U]
  exact closure_mono (Set.image_mono hv)
end Ruling

namespace Ruling
open AlgebraicGeometry CategoryTheory PrimeSpectrum Topology Algebra

lemma dim_away (K : Type) [Field K] {B : Type} [CommRing B] [IsDomain B]
    [Algebra K B] [Algebra.FiniteType K B] (t : B) (ht : t ≠ 0) :
    ringKrullDim (Localization.Away t) = ringKrullDim B := by
  let A := Localization.Away t
  have : IsDomain A := Localization.Away.isDomain ht
  have : Algebra.FiniteType K A := Algebra.FiniteType.trans (R := K) (S := B) (A := A)
    inferInstance inferInstance
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr
    (IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors ht))
  have : Algebra.IsAlgebraic B A := IsLocalization.isAlgebraic A (Submonoid.powers t)
  obtain ⟨d,hd,h⟩ := affine_dim K B
  obtain ⟨e,he,u⟩ := affine_dim K A
  rw [← trdeg_add_eq K B,show Algebra.trdeg B A = 0 from trdeg_eq_zero,
    add_zero,h] at u
  exact he.trans ((congrArg (Nat.cast : ℕ → WithBot ℕ∞) (show e = d by exact_mod_cast u.symm)).trans hd.symm)

set_option maxHeartbeats 900000 in
lemma chart_dim {K : Type} [Field K] {Z : Scheme.{0}} [IsIntegral Z] (p : Z ⟶ Spec (.of K))
    [LocallyOfFiniteType p] {R : Type} [CommRing R] [IsDomain R] (a : Spec (.of R) ⟶ Z)
    [IsOpenImmersion a] : topologicalKrullDim Z = ringKrullDim R := by
  rw [← topologicalKrullDim_eq_ringKrullDim]
  refine le_antisymm (local_bound _ ?_) a.isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le
  intro x
  obtain ⟨B,i,hi,b,hb⟩ : ∃ (B : CommRingCat.{0}) (i : Spec B ⟶ Z),
      IsOpenImmersion i ∧ ∃ b, i b = x := ⟨_, Z.affineCover.f (Z.affineCover.idx x),
        inferInstanceAs (IsOpenImmersion (Z.affineCover.f (Z.affineCover.idx x))),
        Z.affineCover.covers x⟩
  refine ⟨Spec B,inferInstance,i,i.isOpenEmbedding,⟨b,hb⟩,?_⟩
  have : Nonempty (Spec B) := ⟨b⟩
  have : IsDomain B := (affine_isIntegral_iff B).mp (isIntegral_of_isOpenImmersion i)
  let g := Spec.preimage (i ≫ p)
  let := g.hom.toAlgebra
  have hft : LocallyOfFiniteType (Spec.map g) := by
    rw [Spec.map_preimage]
    infer_instance
  have : Algebra.FiniteType K B := RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.Spec_iff.mp hft)
  obtain ⟨_,⟨c,rfl⟩,hc⟩ := nonempty_preirreducible_inter i.isOpenEmbedding.isOpen_range
    a.isOpenEmbedding.isOpen_range (Set.range_nonempty i) (Set.range_nonempty a)
  have hn : i ⁻¹' Set.range a ∈ 𝓝 c := (a.isOpenEmbedding.isOpen_range.preimage i.continuous).mem_nhds hc
  obtain ⟨_,⟨t,rfl⟩,ht,he⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.mp hn
  have ht' : t ≠ 0 := fun h => ht (h.symm ▸ c.asIdeal.zero_mem)
  let A := Localization.Away t
  let l := Spec.map (CommRingCat.ofHom (algebraMap B A))
  have hl : Set.range (l ≫ i) ⊆ Set.range a := by
    rintro _ ⟨d,rfl⟩
    apply he
    change l d ∈ (basicOpen t : Set (PrimeSpectrum B))
    rw [← localization_away_comap_range A t]
    exact ⟨d,rfl⟩
  let u := IsOpenImmersion.lift a (l ≫ i) hl
  have hu : IsInducing u := by
    apply IsInducing.of_comp u.continuous a.continuous
    change IsInducing (u ≫ a)
    rw [IsOpenImmersion.lift_fac]
    exact (l ≫ i).isOpenEmbedding.isEmbedding.isInducing
  change topologicalKrullDim (PrimeSpectrum B) ≤ _
  rw [topologicalKrullDim_eq_ringKrullDim,← dim_away K t ht',
    ← topologicalKrullDim_eq_ringKrullDim]
  exact hu.topologicalKrullDim_le
end Ruling

namespace Ruling
open Algebra

set_option maxHeartbeats 900000 in
lemma tensor_dim (K A B : Type) [Field K] [CommRing A] [CommRing B] [IsDomain A]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K A] [IsNoetherianRing B]
    (hd : ringKrullDim A = 1) :
    ringKrullDim (A ⊗[K] B) = ringKrullDim B + 1 := by
  obtain ⟨d,f,hf,hi⟩ := exists_integral_inj_algHom_of_fg K A
  let P := MvPolynomial (Fin d) K
  let : Algebra P A := f.toRingHom.toAlgebra
  have : IsScalarTower K P A := IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
  have : Algebra.IsIntegral P A := ⟨fun x => hi x⟩
  have hfin : f.toRingHom.Finite :=
    RingHom.finite_algebraMap.mpr (Algebra.finite_iff_isIntegral_and_finiteType.mpr
      ⟨inferInstance,Algebra.FiniteType.of_restrictScalars_finiteType K P A⟩)
  have h1 : (↑d : WithBot ℕ∞) = 1 := by
    rw [integral_dim (A := P) (B := A) hf] at hd
    simpa [P,MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field] using hd
  let g := Algebra.TensorProduct.map f (AlgHom.id K B)
  have hinj : Function.Injective g :=
    TensorProduct.map_injective_of_flat_flat f.toLinearMap (LinearMap.id (R:=K) (M:=B))
      hf Function.injective_id
  have hg : g.toRingHom.Finite :=
    RingHom.Finite.tensorProductMap (f:=f) hfin (g:=AlgHom.id K B) (RingHom.Finite.id _)
  let : Algebra (P ⊗[K] B) (A ⊗[K] B) := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (P ⊗[K] B) (A ⊗[K] B) := ⟨hg.to_isIntegral⟩
  let e : B ⊗[K] P ≃ₐ[B] MvPolynomial (Fin d) B := MvPolynomial.scalarRTensorAlgEquiv
  rw [integral_dim (A := P ⊗[K] B) (B := A ⊗[K] B) hinj,
    ringKrullDim_eq_of_ringEquiv (Algebra.TensorProduct.comm K P B).toRingEquiv,
    ringKrullDim_eq_of_ringEquiv e.toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing,Nat.card_fin,h1]

end Ruling

end
end Curves

namespace Curves
noncomputable section

open scoped TensorProduct
open Ruling
variable {K : Type} [Field K]

lemma chart (C : Over (Spec (.of K))) [IsIntegral C.left] [LocallyOfFiniteType C.hom] :
    ∃ (A : CommRingCat.{0}) (_ : IsDomain A) (_ : Algebra K A)
       (_ : Algebra.FiniteType K A) (i : Spec A ⟶ C.left),
      IsOpenImmersion i ∧ Spec.map (CommRingCat.ofHom (algebraMap K A)) = i ≫ C.hom ∧
      topologicalKrullDim C.left = ringKrullDim A := by
  obtain ⟨x⟩ : Nonempty C.left := inferInstance
  obtain ⟨A,i,hi,b,hb⟩ : ∃ (A : CommRingCat.{0}) (i : Spec A ⟶ C.left),
      IsOpenImmersion i ∧ ∃ b, i b = x :=
    ⟨_,C.left.affineCover.f (C.left.affineCover.idx x),inferInstanceAs
      (IsOpenImmersion (C.left.affineCover.f (C.left.affineCover.idx x))),C.left.affineCover.covers x⟩
  have : Nonempty (Spec A) := ⟨b⟩
  have : IsDomain A := (affine_isIntegral_iff A).mp (isIntegral_of_isOpenImmersion i)
  let g := Spec.preimage (i ≫ C.hom)
  let := g.hom.toAlgebra
  have hft : LocallyOfFiniteType (Spec.map g) := by
    rw [Spec.map_preimage]
    infer_instance
  have : Algebra.FiniteType K A := RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.Spec_iff.mp hft)
  exact ⟨A,inferInstance,inferInstance,inferInstance,i,hi,Spec.map_preimage _,chart_dim C.hom i⟩

set_option maxHeartbeats 900000 in
lemma prod_chart (C Y : Over (Spec (.of K))) [IsIntegral (C ⊗ Y).left]
    {F : Type} [Field F] (p : (C ⊗ Y).left ⟶ Spec (.of F)) [LocallyOfFiniteType p]
    {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra K A] [Algebra K B]
    (i : Spec (.of A) ⟶ C.left) (j : Spec (.of B) ⟶ Y.left)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (hi : Spec.map (CommRingCat.ofHom (algebraMap K A)) = i ≫ C.hom)
    (hj : Spec.map (CommRingCat.ofHom (algebraMap K B)) = j ≫ Y.hom) :
    topologicalKrullDim (C ⊗ Y).left = ringKrullDim (A ⊗[K] B) := by
  let U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K A)))
  let V := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K B)))
  let a : U ⟶ C := Over.homMk i hi.symm
  let b : V ⟶ Y := Over.homMk j hj.symm
  let e : (U ⊗ V).left ≅ Spec (.of (A ⊗[K] B)) := pullbackSpecIso K A B
  let l := e.inv ≫ (a ▷ V).left ≫ (C ◁ b).left
  have : IsOpenImmersion (a ▷ V).left :=
    MorphismProperty.of_isPullback (P:=@IsOpenImmersion) (pb_right a V)
      (show IsOpenImmersion a.left from ‹IsOpenImmersion i›)
  have : IsOpenImmersion (C ◁ b).left :=
    MorphismProperty.of_isPullback (P:=@IsOpenImmersion) (pb_left C b)
      (show IsOpenImmersion b.left from ‹IsOpenImmersion j›)
  have : IsOpenImmersion l := by unfold l; infer_instance
  obtain ⟨x⟩ : Nonempty (Spec (.of A)) := inferInstance
  obtain ⟨y⟩ : Nonempty (Spec (.of B)) := inferInstance
  obtain ⟨q,_⟩ := Scheme.Pullback.exists_preimage_pullback
    (f:=U.hom) (g:=V.hom) x y (Subsingleton.elim _ _)
  have : Nonempty (Spec (.of (A ⊗[K] B))) := ⟨e.hom q⟩
  have : IsDomain (A ⊗[K] B) :=
    (affine_isIntegral_iff (.of (A ⊗[K] B))).mp (isIntegral_of_isOpenImmersion l)
  exact chart_dim p l

end
end Curves

namespace Curves
noncomputable section

open Ruling
variable {K : Type} [Field K]

lemma product_integral (C Y : Over (Spec (.of K))) [Smooth C.hom] [GeometricallyIntegral C.hom]
    [IsIntegral Y.left] [LocallyOfFiniteType Y.hom] : IsIntegral (C ⊗ Y).left := by
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  exact inferInstanceAs (IsIntegral (pullback C.hom Y.hom))

lemma product_dim (C Y : Over (Spec (.of K))) [Smooth C.hom] [GeometricallyIntegral C.hom]
    [IsIntegral Y.left] [LocallyOfFiniteType Y.hom] (hd : topologicalKrullDim C.left = 1) :
    topologicalKrullDim (C ⊗ Y).left = topologicalKrullDim Y.left + 1 := by
  have := product_integral C Y
  have : IsIntegral C.left := GeometricallyIntegral.isIntegral_of_subsingleton C.hom
  have : LocallyOfFiniteType (C ⊗ Y).hom := by dsimp; infer_instance
  obtain ⟨A,ha,ka,ta,i,oi,ei,di⟩ := chart C
  obtain ⟨B,hb,kb,tb,j,oj,ej,dj⟩ := chart Y
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  rw [prod_chart C Y (C ⊗ Y).hom i j ei ej,tensor_dim K A B (di.symm.trans hd),dj]

lemma extension_dim (C : Over (Spec (.of K))) [Smooth C.hom] [GeometricallyIntegral C.hom]
    (hd : topologicalKrullDim C.left = 1) {F : Type} [Field F]
    (q : Spec (.of F) ⟶ Spec (.of K)) :
    topologicalKrullDim (C ⊗ Over.mk q).left = 1 := by
  let Y := Over.mk q
  have : IsIntegral (C ⊗ Y).left := inferInstanceAs (IsIntegral (pullback C.hom q))
  have : IsIntegral C.left := GeometricallyIntegral.isIntegral_of_subsingleton C.hom
  have : LocallyOfFiniteType (snd C Y).left :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd C.hom q))
  obtain ⟨A,ha,ka,ta,i,oi,ei,di⟩ := chart C
  let g := Spec.preimage q
  let : Algebra K F := g.hom.toAlgebra
  have ej : Spec.map (CommRingCat.ofHom (algebraMap K F)) = 𝟙 (Spec (.of F)) ≫ Y.hom := by
    rw [Category.id_comp]
    exact Spec.map_preimage q
  change topologicalKrullDim (C ⊗ Y).left = 1
  rw [prod_chart C Y (F:=F) (snd C Y).left i (𝟙 (Spec (.of F))) ei ej,
    tensor_dim K A F (di.symm.trans hd),ringKrullDim_eq_zero_of_field,zero_add]

lemma fiber_dim (C X : Over (Spec (.of K))) [Smooth C.hom] [GeometricallyIntegral C.hom]
    (hd : topologicalKrullDim C.left = 1) (x : X.left) :
    topologicalKrullDim ((snd C X).left.fiber x) = 1 := by
  let g := (snd C X).left
  let j := X.left.fromSpecResidueField x
  have pb : IsPullback (g.fiberToSpecResidueField x) (g.fiberι x) j g :=
    (IsPullback.of_hasPullback g j).flip
  have p : IsPullback g (fst C X).left X.hom C.hom :=
    (IsPullback.of_hasPullback C.hom X.hom).flip
  let e : g.fiber x ≅ (C ⊗ Over.mk (j ≫ X.hom)).left := (pb.paste_vert p).flip.isoPullback
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).trans
    (extension_dim C hd (j ≫ X.hom))

end
end Curves

namespace Curves
noncomputable section

variable {K : Type} [Field K]
variable {B X : Over (Spec (.of K))} [IsProper X.hom] [GrpObj X]

lemma grow (f : B ⟶ X) [IsFinite f.left] (hn : Set.range f.left ≠ Set.univ) :
    ∃ s : Set X.left, s.Finite ∧ s ⊆ closedPoints X.left ∧
      ∀ (C : Over (Spec (.of K))) [IsProper C.hom] [Smooth C.hom] [GeometricallyIntegral C.hom],
        topologicalKrullDim C.left = 1 → ∀ (i : C ⟶ X), s ⊆ Set.range i.left →
          ∃ g : C ⊗ B ⟶ X, IsFinite g.left := by
  obtain ⟨s,hs,hc,H⟩ := escape (X:=X) f.left.isClosedMap.isClosed_range hn
  refine ⟨s,hs,hc,?_⟩
  intro C hC hsm hgi hd i hi
  obtain ⟨e,_,he⟩ := shear i
  let a := (C ◁ f) ≫ e.hom
  let b := e.inv ≫ snd C X
  have hf : a ≫ b = snd C B ≫ f := by simp [a,b]
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have := finite_left C f
  have : IsFinite a.left := by
    change IsFinite ((C ◁ f).left ≫ e.hom.left)
    infer_instance
  have : IsProper (snd C X).left := inferInstanceAs (IsProper (pullback.snd C.hom X.hom))
  have : GeometricallyIntegral (snd C X).left :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd C.hom X.hom))
  refine ⟨a ≫ snd C X,finite_step a.left (snd C X).left (fiber_dim C X hd) ?_⟩
  intro x
  obtain ⟨p,hp,hq⟩ := H C i hi x
  refine ⟨p,hp,?_⟩
  rintro ⟨q,rfl⟩
  apply hq
  rw [← he]
  change (a ≫ b).left q ∈ Set.range f.left
  rw [hf]
  exact ⟨(snd C B).left q,rfl⟩

end
end Curves

namespace Curves
noncomputable section

variable {K : Type} [Field K]

lemma proper_proj (N : ℕ) : IsProper (projectiveSpaceMap K N) := by
  let := MvPolynomial.gradedAlgebra (σ := Fin (N+1)) (R := K)
  let : Algebra K (projectiveGrading K N 0) := (constantPolynomial K N).toAlgebra
  have :=
    IsScalarTower.of_algebraMap_eq (R:=K) (S:=projectiveGrading K N 0)
      (A:=MvPolynomial (Fin (N+1)) K) (fun _ => rfl)
  have hfin : Algebra.FiniteType (projectiveGrading K N 0) (MvPolynomial (Fin (N+1)) K) :=
    Algebra.FiniteType.of_restrictScalars_finiteType K _ _
  have hs : Function.Surjective (constantPolynomial K N) := by
    intro f
    have hc : f.val ∈ (1 : Submodule K (MvPolynomial (Fin (N+1)) K)) := by
      rw [← MvPolynomial.homogeneousSubmodule_zero]
      exact f.property
    obtain ⟨x,hx⟩ := Submodule.mem_one.mp hc
    exact ⟨x,Subtype.ext hx⟩
  have hcl : IsClosedImmersion (Spec.map (CommRingCat.ofHom (constantPolynomial K N))) :=
    IsClosedImmersion.spec_of_surjective _ hs
  unfold projectiveSpaceMap projectiveSpace
  infer_instance

lemma proper {C : Over (Spec (.of K))} (hc : ProjectiveOver C) : IsProper C.hom := by
  obtain ⟨N,j,hj,e⟩ := hc
  have := proper_proj (K:=K) N
  rw [← e]
  infer_instance

lemma smooth (X : Over (Spec (.of K))) [IsProper X.hom] [GeometricallyIntegral X.hom]
    [GrpObj X] : Smooth X.hom := by
  have : GrpObj (Over.mk X.hom) := ‹GrpObj X›
  exact smooth_of_grpObj X.hom

end
end Curves

open Curves

theorem main : H1 → H2 → type_of% @OMA.S_mo_384850.main := by
  intro h1 h2 k _ _ n X _ _ _ hx
  have hxI : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have hxS : Smooth X.hom := smooth X
  have build (m : ℕ) (hm : m ≤ n) :
      ∃ C : Fin m → Over (Spec (.of k)), (∀ i, IsSmoothProjectiveCurve (C i)) ∧
        IsIntegral (prodOver C).left ∧ LocallyOfFiniteType (prodOver C).hom ∧
        topologicalKrullDim (prodOver C).left = m ∧
        ∃ f : prodOver C ⟶ X, IsFinite f.left := by
    induction m with
    | zero =>
      refine ⟨Fin.elim0,fun i => i.elim0,?_,?_,?_,η[X],?_⟩
      · exact inferInstanceAs (IsIntegral (Spec (.of k)))
      · exact inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of k))))
      · change topologicalKrullDim (PrimeSpectrum k) = ↑(0 : ℕ)
        rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,ringKrullDim_eq_zero_of_field,
          Nat.cast_zero]
      · exact inferInstanceAs (IsFinite η[X].left)
    | succ m ih =>
      obtain ⟨C,hC,hI,hT,hd,f,hf⟩ := ih (by omega)
      have hn : Set.range f.left ≠ Set.univ := by
        intro e
        have h := dim_cmp f.left.continuous f.left.isClosedMap f.left.isDiscrete_preimage_singleton
          (Set.range_eq_univ.mp e)
        rw [hx,hd] at h
        have : n ≤ m := by exact_mod_cast h
        omega
      obtain ⟨s,hs,ht,H⟩ := grow f hn
      obtain ⟨D,hD,i,hi⟩ := h2 k X (h1 k X) n (by omega) hx s hs ht
      obtain ⟨hsm,hproj,hgi,hdd⟩ := hD
      have := proper hproj
      obtain ⟨g,hg⟩ := H D hdd i hi
      let E : Fin (m+1) → Over (Spec (.of k)) := Fin.cons D C
      have hE (i : Fin (m+1)) : IsSmoothProjectiveCurve (E i) := by
        cases i using Fin.cases with
        | zero => exact ⟨hsm,hproj,hgi,hdd⟩
        | succ j => exact hC j
      have eq : prodOver E = D ⊗ prodOver C := by simp [E,prodOver]
      refine ⟨E,hE,?_⟩
      rw [eq]
      refine ⟨product_integral D _,?_,?_,g,hg⟩
      · dsimp; infer_instance
      · rw [product_dim D _ hdd,hd,Nat.cast_succ]
  obtain ⟨C,hC,_,_,hd,f,hf⟩ := build n le_rfl
  refine ⟨C,hC,f,hf,⟨Set.range_eq_univ.mp ?_⟩⟩
  by_contra hn
  have h := dim_drop f.left.continuous f.left.isClosedMap.isClosed_range
    f.left.isDiscrete_preimage_singleton hn n hx
  exact h.ne hd

end OMA.R_mo_384850_R1
end OMAWrapR1

section OMAWrapH1

-- Credit: @Qwert-ly

/-!
# Projectivity of proper geometrically integral group schemes

The construction works over any field. We use an affine family of translates
to produce homogeneous coordinates over the ground field. The proof of
`Moving.projective` at the end assembles the following steps.

* Choose an affine open T of X and a finite surjection T → 𝔸ⁿ by Noether
  normalization. Write f for its base change T × X → 𝔸ⁿ_X. In T × X the open
  W defined by a⁻¹x ∈ T is affine by a change of coordinates. Each fiber
  over X has its generic point in W. Every open that meets the complement
  of W also meets it over the generic point of X. For this last assertion
  use the open immersion (a, x) ↦ (a⁻¹x, x) into X × X and fix the first
  coordinate. These are the two moving arguments in `Moving.family`.

* Let D be the complement of the image under f of the complement of W.
  It is open since f is finite. It meets every fiber over X since points
  in a fiber of f cannot specialize to one another. Over the function
  field K of X, the open D is cut out by the nonvanishing of a single
  polynomial g. The key to `Denominators.cut_scheme` is that the elements
  whose powers clear all denominators up to integrality are closed under
  gcd. Here we use the polynomial ring over K and the affine open W_K.

* At any x, choose a principal open inside D over the local ring at x
  meeting its closed fiber. Its polynomial has a unit coefficient and
  is divisible by g over K. Normality and the valuation argument in
  `Content.ratios` give a coefficient of g by which we can divide all
  coefficients locally. The loci U where a specified coefficient works
  are open and carry the corresponding normalized polynomial p.

* Each U is quasi-affine. Over Spec Γ(U) the nonvanishing of p pulls
  back to an affine open in T × Spec Γ(U), faithfully flat over Spec Γ(U)
  since p has a coefficient equal to one. Its pullback to T × U lies in W
  by the generic calculation and the second moving argument. It is thus
  quasi-affine. Flat base change for global sections and descent of open
  immersions show that U → Spec Γ(U) is an open immersion.

* `Embedding.of_quasi_affine` refines this finite cover by affine opens.
  Clearing denominators of their algebra generators with a common power
  gives enough coordinates for a closed immersion into the required Proj.
-/

namespace OMA.WeilProjectivity

open CategoryTheory Limits AlgebraicGeometry
open OMA.S_mo_384850
open OMA.R_mo_384850_R1.Curves
open HomogeneousLocalization
noncomputable section

namespace Coordinates

section
open MvPolynomial
variable {k R L σ : Type} [Field k] [CommRing R] [Field L]

lemma eval_scaled (g : k →+* L) (v : σ → L) (c : L)
    {a : MvPolynomial σ k} {n : ℕ} (ha : a.IsHomogeneous n) :
    eval₂Hom g (fun j => v j * c) a = eval₂Hom g v a * c ^ n := by
  change eval₂ g _ _ = eval₂ g _ _ * _
  rw [eval₂_eq, eval₂_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he : ∑ i ∈ d.support, d i = n := by
    rw [← ha (mem_support_iff.mp hd), Finsupp.weight_apply]
    simp [Finsupp.sum]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, he, mul_assoc]

lemma eval_trans (g : k →+* R) (v : σ → R) (p : R →+* L) (a : MvPolynomial σ k) :
    p (eval₂Hom g v a) = eval₂Hom (p.comp g) (fun i => p (v i)) a := by
  change p (eval₂ _ _ _) = eval₂ _ _ _
  simp only [eval₂_eq, map_sum, map_prod, map_pow, map_mul, RingHom.comp_apply]

end

section
variable {A B : Type} [CommRing A] [CommRing B] {σ : Type}
  [SetLike σ A] [AddSubgroupClass σ A] (G : ℕ → σ) [GradedRing G]
  {t u : A} {d e : ℕ}

lemma lift_frac (f : A →+* B) (c : B) (hc : f t * c = 1) (ht : t ∈ G d)
    (n : ℕ) (a : A) (ha : a ∈ G (n • d)) :
    ((Localization.awayLift f t (isUnit_iff_exists_inv.mpr ⟨c, hc⟩)).comp
      (algebraMap (Away G t) (Localization.Away t))) (Away.mk G ht n a ha) =
        f a * c ^ n := by
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
  exact Localization.awayLift_mk f t a c hc n

lemma lift_zero (f : A →+* B) (h : IsUnit (f t)) (r : G 0) :
    ((Localization.awayLift f t h).comp (algebraMap (Away G t) (Localization.Away t)))
      (fromZeroRingHom G _ r) = f r.val := by
  change Localization.awayLift f t h (algebraMap A (Localization.Away t) r.val) = _
  exact IsLocalization.Away.lift_eq t h _

lemma lift_away_map (f : A →+* B) (ht : IsUnit (f t)) (hu : u ∈ G e)
    {x : A} (hx : x = t * u) (h : IsUnit (f x)) :
    (((Localization.awayLift f x h).comp (algebraMap (Away G x) (Localization.Away x))).comp
      (awayMap G hu hx)) =
    (Localization.awayLift f t ht).comp (algebraMap (Away G t) (Localization.Away t)) := by
  apply RingHom.ext
  intro z
  simp only [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, val_awayMap]
  rw [← RingHom.comp_apply]
  congr 1
  apply IsLocalization.ringHom_ext (M := Submonoid.powers t)
  ext b
  simp only [RingHom.comp_apply, Localization.awayLift, IsLocalization.Away.lift_eq]

/-- A graded ring map sending two homogeneous denominators to units gives
the same morphism to Proj through either of the two standard charts. -/
lemma agree (f : A →+* B) (ht : t ∈ G d) (hd : 0 < d) (hu : u ∈ G e)
    (he : 0 < e) (h : IsUnit (f t)) (h' : IsUnit (f u)) :
    Spec.map (CommRingCat.ofHom ((Localization.awayLift f t h).comp
      (algebraMap (Away G t) (Localization.Away t)))) ≫ Proj.awayι G t ht hd =
    Spec.map (CommRingCat.ofHom ((Localization.awayLift f u h').comp
      (algebraMap (Away G u) (Localization.Away u)))) ≫ Proj.awayι G u hu he := by
  have htu : IsUnit (f (t * u)) := by rw [map_mul]; exact h.mul h'
  rw [← lift_away_map G f h hu rfl htu, ← lift_away_map G f h' ht (mul_comm t u) htu]
  simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Proj.SpecMap_awayMap_awayι]
  congr 3
  exact add_comm d e

end

section
open MvPolynomial
variable {k R L : Type} [Field k] [CommRing R] [Field L] {N : ℕ}

lemma X_mem (k : Type) [Field k] {N : ℕ} (i : Fin (N+1)) :
    X i ∈ projectiveGrading k N 1 := isHomogeneous_X k i

lemma evaluate (g : k →+* R) (v : Fin (N+1) → R) (i : Fin (N+1))
    (hi : v i = 1) (hs : Function.Surjective (eval₂Hom g v)) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin (N+1)) (R := k)
    ∃ e : Away (projectiveGrading k N) (X i) →+* R,
      Function.Surjective e ∧
      (∀ a, e (fromZeroRingHom (projectiveGrading k N) _ (constantPolynomial k N a)) = g a) ∧
      (∀ j, e (Away.isLocalizationElem (X_mem k i) (X_mem k j)) = v j) ∧
      ∀ n a (ha : a ∈ projectiveGrading k N (n • (1 : ℕ))),
        e (Away.mk (projectiveGrading k N) (X_mem k i) n a ha) = eval₂Hom g v a := by
  let := MvPolynomial.gradedAlgebra (σ := Fin (N+1)) (R := k)
  let G := projectiveGrading k N
  let f := eval₂Hom g v
  have h : f (X i) * 1 = 1 := by simp [f, hi]
  let e := (Localization.awayLift f (X i) (isUnit_iff_exists_inv.mpr ⟨1, h⟩)).comp
    (algebraMap (Away (projectiveGrading k N) (X i)) (Localization.Away (X i)))
  have he (n : ℕ) (a : MvPolynomial (Fin (N+1)) k) (ha : a ∈ G (n • (1 : ℕ))) :
      e (Away.mk (projectiveGrading k N) (X_mem k i) n a ha) = f a := by
    rw [show e _ = _ from lift_frac _ f 1 h (X_mem k i) n a ha, one_pow, mul_one]
  let r := (fromZeroRingHom (projectiveGrading k N) (Submonoid.powers (X i))).comp
    (constantPolynomial k N)
  let w := fun j => Away.isLocalizationElem (𝒜 := projectiveGrading k N)
    (X_mem k i) (X_mem k j)
  have hr (a) : e (r a) = g a := by
    change e (fromZeroRingHom (projectiveGrading k N) _ (constantPolynomial k N a)) = _
    rw [lift_zero]
    exact eval₂Hom_C _ _ _
  have hw (j) : e (w j) = v j := by
    dsimp only [w, Away.isLocalizationElem]
    rw [he, pow_one]
    exact eval₂Hom_X' _ _ _
  refine ⟨e, ?_, hr, hw, he⟩
  have hcomp : e.comp (eval₂Hom r w) = f := by
    ext a
    · simp only [RingHom.comp_apply, eval₂Hom_C, f, hr]
    · simp only [RingHom.comp_apply, eval₂Hom_X', f, hw]
  intro x
  obtain ⟨a, rfl⟩ := hs x
  exact ⟨eval₂Hom r w a, DFunLike.congr_fun hcomp a⟩

lemma generic_eval (g : k →+* R) (v : Fin (N+1) → R) (i : Fin (N+1))
    (p : R →+* L) (b : k →+* L) (w : Fin (N+1) → L)
    (hb : p.comp g = b) (hw : ∀ j, p (v j) = w j / w i) (hn : w i ≠ 0) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin (N+1)) (R := k)
    ∀ (e : Away (projectiveGrading k N) (X i) →+* R),
      (∀ n a (ha : a ∈ projectiveGrading k N (n • (1 : ℕ))),
        e (Away.mk (projectiveGrading k N) (X_mem k i) n a ha) = eval₂Hom g v a) →
      p.comp e =
        (Localization.awayLift (eval₂Hom b w) (X i) (by simp [hn])).comp
          (algebraMap (Away (projectiveGrading k N) (X i)) (Localization.Away (X i))) := by
  let := MvPolynomial.gradedAlgebra (σ := Fin (N+1)) (R := k)
  intro e he
  apply RingHom.ext
  intro z
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (projectiveGrading k N)
    (X_mem k i) z
  have hh : a.IsHomogeneous n := by
    rw [smul_eq_mul, mul_one] at ha
    exact ha
  have hi : eval₂Hom b w (X i) * (w i)⁻¹ = 1 := by simp [hn]
  rw [lift_frac (projectiveGrading k N) (eval₂Hom b w) _ hi (X_mem k i) n a ha,
    RingHom.comp_apply, he, eval_trans, hb]
  simp_rw [hw, div_eq_mul_inv]
  exact eval_scaled _ _ _ hh

/-- Evaluate on the affine chart with distinguished coordinate equal to one.
Surjectivity on its coordinate ring gives a closed immersion into the chart.
The last equality records its value after passage to a field. -/
lemma local_map (g : k →+* R) (v : Fin (N+1) → R) (i : Fin (N+1))
    (hi : v i = 1) (hs : Function.Surjective (eval₂Hom g v))
    (p : R →+* L) (b : k →+* L) (w : Fin (N+1) → L)
    (hb : p.comp g = b) (hw : ∀ j, p (v j) = w j / w i) (hn : w i ≠ 0) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin (N+1)) (R := k)
    ∃ F : Spec (.of R) ⟶ projectiveSpace k N, IsPreimmersion F ∧
      F ≫ projectiveSpaceMap k N = Spec.map (CommRingCat.ofHom g) ∧
      (∀ j, F ⁻¹ᵁ Proj.basicOpen (projectiveGrading k N) (X j) =
        PrimeSpectrum.basicOpen (v j)) ∧
      Spec.map (CommRingCat.ofHom p) ≫ F =
        Spec.map (CommRingCat.ofHom ((Localization.awayLift (eval₂Hom b w) (X i)
          (by simp [hn])).comp (algebraMap (Away (projectiveGrading k N) (X i))
            (Localization.Away (X i))))) ≫
          Proj.awayι (projectiveGrading k N) (X i) (X_mem k i) zero_lt_one := by
  let := MvPolynomial.gradedAlgebra (σ := Fin (N+1)) (R := k)
  unfold projectiveSpaceMap projectiveSpace
  obtain ⟨e, hes, hec, hex, he⟩ := evaluate g v i hi hs
  let E := CommRingCat.ofHom e
  let I := Proj.awayι (projectiveGrading k N) (X i) (X_mem k i) zero_lt_one
  have : IsClosedImmersion (Spec.map E) := IsClosedImmersion.spec_of_surjective _ hes
  refine ⟨Spec.map E ≫ I, inferInstanceAs (IsPreimmersion (Spec.map E ≫ I)), ?_, ?_, ?_⟩
  · dsimp only [I, E]
    rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a
    exact hec a
  · intro j
    dsimp only [I]
    rw [Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen (projectiveGrading k N)
      (X_mem k i) zero_lt_one (X_mem k j) zero_lt_one]
    change PrimeSpectrum.basicOpen (e (Away.isLocalizationElem
      (X_mem k i) (X_mem k j))) = _
    rw [hex]
  · rw [← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (p.comp e)) ≫ I = _
    rw [generic_eval g v i p b w hb hw hn e he]

end

end Coordinates

namespace Embedding

section

variable {B S X Y : Scheme.{0}} {ι : Type}

/-- Morphisms into a separated scheme agree on overlaps if they agree
after restriction along the same dominant morphism. -/
lemma on_overlap [IsReduced X] (s : Y ⟶ S) [IsSeparated s] (g : B ⟶ X)
    [IsDominant g] {U V : Scheme.{0}} (u : U ⟶ X) (v : V ⟶ X)
    [IsOpenImmersion u] [IsOpenImmersion v] (a : B ⟶ U) (b : B ⟶ V)
    (ha : a ≫ u = g) (hb : b ≫ v = g) (t : X ⟶ S)
    (p : U ⟶ Y) (q : V ⟶ Y) (hp : p ≫ s = u ≫ t) (hq : q ≫ s = v ≫ t)
    (h : a ≫ p = b ≫ q) : pullback.fst u v ≫ p = pullback.snd u v ≫ q := by
  let l := pullback.lift a b (ha.trans hb.symm)
  let w := pullback.fst u v ≫ u
  have : IsDominant (l ≫ w) := by
    rw [show l ≫ w = g by unfold l w; rw [← Category.assoc, pullback.lift_fst, ha]]
    infer_instance
  have := IsDominant.of_comp_of_isOpenImmersion l w
  have := isReduced_of_isOpenImmersion w
  exact ext_of_isDominant_of_isSeparated s (by
    rw [Category.assoc, Category.assoc, hp, hq, pullback.condition_assoc]) l (by
      unfold l
      rw [← Category.assoc, ← Category.assoc, pullback.lift_fst, pullback.lift_snd, h])

/-- Glue compatible chart embeddings. The opens on the target need only
cover the image. Properness closes up the resulting immersion. -/
lemma assemble [IsReduced X] (s : Y ⟶ S) [IsSeparated s] (t : X ⟶ S) [IsProper t]
    (g : B ⟶ X) [IsDominant g] (V : ι → Scheme.{0})
    (u : ∀ i, V i ⟶ X) [∀ i, IsOpenImmersion (u i)]
    (hc : ∀ x, ∃ i z, u i z = x)
    (a : ∀ i, B ⟶ V i) (ha : ∀ i, a i ≫ u i = g)
    (D : ι → Y.Opens) (f : ∀ i, V i ⟶ Y) (hf : ∀ i, IsPreimmersion (f i))
    (hs : ∀ i, f i ≫ s = u i ≫ t)
    (hd : ∀ i j x, f i x ∈ D j ↔ u i x ∈ Set.range (u j))
    (he : ∀ i j, a i ≫ f i = a j ≫ f j) :
    ∃ j : X ⟶ Y, IsClosedImmersion j ∧ j ≫ s = t := by
  let C : X.OpenCover := .mkOfCovers ι V u hc (fun i => inferInstanceAs (IsOpenImmersion (u i)))
  have h (i j : ι) : pullback.fst (u i) (u j) ≫ f i = pullback.snd _ _ ≫ f j :=
    on_overlap s g _ _ _ _ (ha i) (ha j) t _ _ (hs i) (hs j) (he i j)
  let j := C.glueMorphisms f h
  have hj (i : ι) : u i ≫ j = f i := C.ι_glueMorphisms f h i
  have hjs : j ≫ s = t := by
    apply C.hom_ext
    change ∀ i : ι, u i ≫ j ≫ s = u i ≫ t
    intro i
    rw [← Category.assoc, hj, hs]
  have hproper : IsProper (j ≫ s) := hjs.symm ▸ ‹IsProper t›
  have := IsProper.of_comp j s
  have hsurj : SurjectiveOnStalks j := by
    apply (IsZariskiLocalAtSource.iff_of_openCover C).mpr
    change ∀ i : ι, SurjectiveOnStalks (u i ≫ j)
    intro i
    rw [hj]
    exact (hf i).toSurjectiveOnStalks
  refine ⟨j, ⟨?_⟩, hjs⟩
  apply Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
  refine ⟨j.continuous, ?_, j.isClosedMap⟩
  intro x y hxy
  obtain ⟨i, z, rfl⟩ := hc x
  obtain ⟨l, w, rfl⟩ := hc y
  have heq : f i z = f l w := by
    rw [← hj, ← hj]
    exact hxy
  have hw : u l w ∈ Set.range (u i) := (hd l i w).mp
    (heq ▸ (hd i i z).mpr (Set.mem_range_self _))
  obtain ⟨z', hz'⟩ := hw
  rw [← hz'] at hxy ⊢
  have hh : f i z = f i z' := by rw [← hj]; exact hxy
  have := hf i
  exact congrArg (u i) ((f i).isEmbedding.injective hh)

end
end Embedding

namespace Embedding

variable {X : Scheme.{0}} [IsIntegral X] {ι : Type} {k : Type} [Field k]

lemma dominant_generic (X : Scheme.{0}) [IsIntegral X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) := by
  refine ⟨fun x => closure_mono ?_ (specializes_iff_mem_closure.mp
    (genericPoint_specializes x))⟩
  exact Set.singleton_subset_iff.mpr ⟨_, X.fromSpecStalk_closedPoint⟩

lemma generic_chart {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    Spec.map (X.germToFunctionField U) ≫ hU.fromSpec = X.fromSpecStalk (genericPoint X) :=
  hU.fromSpecStalk_eq_fromSpecStalk _

lemma compatible_scalars (t : X ⟶ Spec (.of k)) {U : X.Opens}
    [Nonempty U] (hU : IsAffineOpen U) :
    (X.germToFunctionField U).hom.comp (Spec.preimage (hU.fromSpec ≫ t)).hom =
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ t)).hom := by
  suffices Spec.preimage (hU.fromSpec ≫ t) ≫ X.germToFunctionField U =
      Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ t) from
    congrArg CommRingCat.Hom.hom this
  apply Spec.map_injective
  rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← Category.assoc, generic_chart]

open MvPolynomial hiding X in
/-- Build the projective embedding from rational homogeneous coordinates.
On each chart their ratios must generate the ring of regular functions. -/
lemma of_coordinates {N : ℕ} (t : X ⟶ Spec (.of k)) [IsProper t] (U : ι → X.Opens)
    [∀ i, Nonempty (U i)] (hU : ∀ i, IsAffineOpen (U i)) (hc : ∀ x : X, ∃ i, x ∈ U i)
    (d : ι → Fin (N+1)) (w : Fin (N+1) → X.functionField) (hn : ∀ i, w (d i) ≠ 0)
    (v : ∀ i, Fin (N+1) → Γ(X, U i))
    (hv : ∀ i j, X.germToFunctionField (U i) (v i j) = w j / w (d i))
    (ho : ∀ i j, X.basicOpen (v i (d j)) = U i ⊓ U j)
    (hs : ∀ i, Function.Surjective (eval₂Hom
      (Spec.preimage ((hU i).fromSpec ≫ t)).hom (v i))) :
    ProjectiveOver (Over.mk t) := by
  let b := (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ t)).hom
  let g := fun i => (Spec.preimage ((hU i).fromSpec ≫ t)).hom
  have hi (i) : v i (d i) = 1 := by
    apply X.germToFunctionField_injective (U i)
    rw [hv, div_self (hn i), map_one]
  let := MvPolynomial.gradedAlgebra (σ := Fin (N+1)) (R := k)
  choose F hf hbase hD hgen using fun i => Coordinates.local_map (g i) (v i) (d i)
    (hi i) (hs i) (X.germToFunctionField (U i)).hom b w (compatible_scalars t (hU i))
    (hv i) (hn i)
  have hb (i) : F i ≫ projectiveSpaceMap k N = (hU i).fromSpec ≫ t :=
    (hbase i).trans (Spec.map_preimage _)
  have hagree (i j) :
      Spec.map (X.germToFunctionField (U i)) ≫ F i =
      Spec.map (X.germToFunctionField (U j)) ≫ F j := by
    refine (hgen i).trans (Eq.trans ?_ (hgen j).symm)
    exact Coordinates.agree (projectiveGrading k N) (eval₂Hom b w)
      (Coordinates.X_mem k (d i)) zero_lt_one (Coordinates.X_mem k (d j)) zero_lt_one
      (by simp [hn]) (by simp [hn])
  let D : ι → (projectiveSpace k N).Opens := fun i =>
    Proj.basicOpen (projectiveGrading k N) (MvPolynomial.X (d i))
  have hd (i j) (x : Spec Γ(X, U i)) :
      F i x ∈ D j ↔ (hU i).fromSpec x ∈ Set.range (hU j).fromSpec := by
    change x ∈ F i ⁻¹ᵁ D j ↔ _
    rw [show F i ⁻¹ᵁ D j = _ from hD i (d j), ← (hU i).fromSpec_preimage_basicOpen,
      ho, (hU j).range_fromSpec]
    have hx : (hU i).fromSpec x ∈ U i :=
      (hU i).range_fromSpec.le (Set.mem_range_self _)
    exact and_iff_right hx
  have cov (x : X) : ∃ i z, (hU i).fromSpec z = x := by
    obtain ⟨i, hi⟩ := hc x
    exact ⟨i, (hU i).range_fromSpec.ge hi⟩
  have := dominant_generic X
  have := proper_proj (K := k) N
  exact ⟨N, assemble (projectiveSpaceMap k N) t (X.fromSpecStalk (genericPoint X))
    (fun i => Spec Γ(X, U i)) (fun i => (hU i).fromSpec) cov
    (fun i => Spec.map (X.germToFunctionField (U i))) (fun i => generic_chart (hU i))
    D F hf hb hd hagree⟩

end Embedding

namespace Embedding

variable {X : Scheme.{0}} [IsIntegral X] {U V : X.Opens} [Nonempty U] [Nonempty V]

lemma germ_res (h : U ≤ V) (f : Γ(X, V)) :
    X.germToFunctionField U (X.presheaf.map (homOfLE h).op f) =
      X.germToFunctionField V f :=
  X.presheaf.germ_res_apply (homOfLE h) _ _ _

lemma germ_ne_zero {f : Γ(X, U)} {x : X} (hx : x ∈ X.basicOpen f) :
    X.germToFunctionField U f ≠ 0 := by
  intro e
  have h : f = 0 := X.germToFunctionField_injective U (e.trans (map_zero _).symm)
  rw [h, X.basicOpen_zero] at hx
  exact hx

variable [TopologicalSpace.NoetherianSpace X]

/-- Extending by a sufficiently large power, with one extra factor
to keep track of the exact nonvanishing open. -/
lemma extend_section (f : Γ(X, U)) (g : Γ(X, V)) (h : X.basicOpen f ≤ V)
    [Nonempty (X.basicOpen f)] :
    ∃ n : ℕ, ∀ m ≥ n, ∃ c : Γ(X, U),
      X.germToFunctionField U c =
        X.germToFunctionField U f ^ m * X.germToFunctionField V g ∧
      X.basicOpen c = X.basicOpen f ⊓ X.basicOpen g := by
  let a := X.presheaf.map (homOfLE (X.basicOpen_le f)).op
  let b := X.presheaf.map (homOfLE h).op
  have hq : IsQuasiSeparated (U : Set X) := by
    intro _ _ _ _ _ _ _ _
    exact TopologicalSpace.NoetherianSpace.isCompact _
  obtain ⟨n, y, hy⟩ := exists_eq_pow_mul_of_isCompact_of_isQuasiSeparated
    X U (TopologicalSpace.NoetherianSpace.isCompact _) hq f (b g)
  change a y = (a f) ^ n * b g at hy
  have eg : X.germToFunctionField U y =
      X.germToFunctionField U f ^ n * X.germToFunctionField V g := by
    rw [← germ_res (X.basicOpen_le f) y, hy, map_mul, map_pow, germ_res, germ_res]
  have eb : X.basicOpen f ⊓ X.basicOpen y = X.basicOpen f ⊓ X.basicOpen g := by
    rw [← X.basicOpen_res y (homOfLE (X.basicOpen_le f)).op, hy, X.basicOpen_mul]
    have hf : IsUnit (a f) := X.toRingedSpace.isUnit_res_basicOpen f
    rw [X.basicOpen_of_isUnit (hf.pow n), X.basicOpen_res, ← inf_assoc, inf_idem]
  refine ⟨n+1, fun m hm => ⟨f ^ (m-n) * y, ?_, ?_⟩⟩
  · rw [map_mul, map_pow, eg, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : n ≤ m)]
  · rw [X.basicOpen_mul, X.basicOpen_pow f (by omega), eb]

variable {ι J : Type} [Finite ι] [Finite J]

lemma common_power (U : ι → X.Opens) [∀ i, Nonempty (U i)]
    (v : ∀ i, ι → Γ(X, U i))
    (ho : ∀ i j, X.basicOpen (v i j) = U i ⊓ U j)
    (d : J → ι) (b : ∀ j, Γ(X, U (d j))) :
    ∃ (m : ℕ) (c : ∀ i, J → Γ(X, U i)), ∀ i j,
      X.germToFunctionField (U i) (c i j) =
        X.germToFunctionField (U i) (v i (d j)) ^ m *
          X.germToFunctionField (U (d j)) (b j) ∧
      X.basicOpen (c i j) = U i ⊓ X.basicOpen (b j) := by
  have hn (i j : ι) : Nonempty (X.basicOpen (v i j)) := by
    rw [ho]
    have ht (a : ι) : genericPoint X ∈ U a := by
      obtain ⟨x⟩ : Nonempty (U a) := inferInstance
      exact (genericPoint_specializes x.val).mem_open (U a).2 x.property
    exact ⟨⟨genericPoint X, ht i, ht j⟩⟩
  choose n h using fun i j => extend_section (v i (d j)) (b j)
    (by rw [ho]; exact inf_le_right)
  obtain ⟨m, hm⟩ := (Set.finite_range (fun ij : ι × J => n ij.1 ij.2)).bddAbove
  choose c hc he using fun i j => h i j m (hm (Set.mem_range_self (i, j)))
  refine ⟨m, c, fun i j => ⟨hc i j, ?_⟩⟩
  rw [he, ho, inf_assoc, inf_eq_right.mpr (X.basicOpen_le _)]

end Embedding

namespace Embedding
open MvPolynomial hiding X
variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k]
    {ι J : Type}

lemma generators {R : Type} [CommRing R] (g : k →+* R) (h : g.FiniteType) :
    ∃ s : Finset R, ∀ (I : Type) (v : I → R), ↑s ⊆ Set.range v →
      Function.Surjective (eval₂Hom g v) := by
  let := g.toAlgebra
  obtain ⟨s, hs⟩ : Algebra.FiniteType k R := RingHom.finiteType_algebraMap.mp h
  refine ⟨s, ?_⟩
  intro I v hv x
  have had : Algebra.adjoin k (Set.range v) = ⊤ := by
    apply top_unique
    rw [← hs]
    exact Algebra.adjoin_mono hv
  rw [Algebra.adjoin_range_eq_range_aeval] at had
  exact show x ∈ (MvPolynomial.aeval v).range from had.symm ▸ Algebra.mem_top

omit [IsIntegral X] in
lemma gen_chart (t : X ⟶ Spec (.of k)) [LocallyOfFiniteType t]
    {U : X.Opens} (hu : IsAffineOpen U) :
    ∃ s : Finset Γ(X, U), ∀ (I : Type) (v : I → Γ(X, U)), ↑s ⊆ Set.range v →
      Function.Surjective (eval₂Hom (Spec.preimage (hu.fromSpec ≫ t)).hom v) := by
  apply generators
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
  rw [Spec.map_preimage]
  infer_instance

lemma reindex (J : Type) [Finite J] [Nonempty J] :
    ∃ N : ℕ, Nonempty (Fin (N+1) ≃ J) := by
  let := Fintype.ofFinite J
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := J))
  exact ⟨N, ⟨(Fintype.equivFinOfCardEq hN).symm⟩⟩

end Embedding

namespace Embedding
open MvPolynomial hiding X
variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] {ι : Type} [Finite ι]
  [TopologicalSpace.NoetherianSpace X]

/-- A finite cover by affine nonvanishing opens of a single system of ratios
suffices. Clear all denominators of the affine generators simultaneously. -/
lemma of_affine (t : X ⟶ Spec (.of k)) [IsProper t] (U : ι → X.Opens)
    [∀ i, Nonempty (U i)] (hU : ∀ i, IsAffineOpen (U i)) (hc : ∀ x : X, ∃ i, x ∈ U i)
    (r : ι → X.functionField) (hn : ∀ i, r i ≠ 0)
    (v : ∀ i, ι → Γ(X, U i))
    (hv : ∀ i j, X.germToFunctionField (U i) (v i j) = r j / r i)
    (ho : ∀ i j, X.basicOpen (v i j) = U i ⊓ U j) :
    ProjectiveOver (Over.mk t) := by
  choose s hs using fun i => gen_chart t (hU i)
  let J := Σ i, Option ↥(s i)
  let d : J → ι := Sigma.fst
  let b : ∀ j : J, Γ(X, U (d j)) := fun j => (j.2.map Subtype.val).getD 1
  let z : ι → J := fun i => ⟨i, none⟩
  obtain ⟨i₀, _⟩ := hc (genericPoint X)
  have : Nonempty J := ⟨z i₀⟩
  obtain ⟨N, ⟨e⟩⟩ := reindex J
  obtain ⟨m, c, hc'⟩ := common_power U v ho d b
  let w : J → X.functionField :=
    fun j => r (d j) ^ m * X.germToFunctionField (U (d j)) (b j)
  have hz (i) : w (z i) = r i ^ m := by
    change r i ^ m * X.germToFunctionField (U i) 1 = _
    rw [map_one, mul_one]
  refine of_coordinates t U hU hc (fun i => e.symm (z i)) (w ∘ e) ?_
    (fun i => c i ∘ e) ?_ ?_ ?_
  · intro i
    rw [Function.comp_apply, Equiv.apply_symm_apply, hz]
    exact pow_ne_zero _ (hn i)
  · intro i j
    simp only [Function.comp_apply, Equiv.apply_symm_apply, hz, (hc' i (e j)).1,
      hv, div_pow]
    dsimp only [w]
    ring
  · intro i j
    rw [Function.comp_apply, Equiv.apply_symm_apply, (hc' i (z j)).2]
    change U i ⊓ X.basicOpen (1 : Γ(X, U j)) = _
    rw [X.basicOpen_one]
  · intro i
    apply hs
    intro a ha
    let j : J := ⟨i, some ⟨a, ha⟩⟩
    refine ⟨e.symm j, ?_⟩
    rw [Function.comp_apply, Equiv.apply_symm_apply]
    apply X.germToFunctionField_injective (U i)
    rw [(hc' i j).1, hv]
    change (r i / r i) ^ m * X.germToFunctionField (U i) a = _
    rw [div_self (hn i), one_pow, one_mul]

end Embedding

namespace Embedding

variable {X : Scheme.{0}} {U : X.Opens}

lemma affine_piece [U.toScheme.IsQuasiAffine] (x : X) (hx : x ∈ U) :
    ∃ f : Γ(X, U), IsAffineOpen (X.basicOpen f) ∧ x ∈ X.basicOpen f := by
  let y : U := ⟨x, hx⟩
  obtain ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, hyr, -⟩ :=
    (Scheme.IsQuasiAffine.isBasis_basicOpen U.toScheme).exists_subset_of_mem_open
      (Set.mem_univ y) isOpen_univ
  refine ⟨X.presheaf.map (eqToHom U.ι_image_top.symm).op r, ?_⟩
  rw [← U.ι_image_basicOpen', U.ι.isAffineOpen_iff_of_isOpenImmersion]
  exact ⟨hr, y, hyr, rfl⟩

variable [IsIntegral X]

lemma divide [Nonempty U] (b c : Γ(X, U)) [Nonempty (X.basicOpen b)] :
    ∃ d : Γ(X, X.basicOpen b), X.germToFunctionField (X.basicOpen b) d =
        X.germToFunctionField U c / X.germToFunctionField U b ∧
      X.basicOpen d = X.basicOpen b ⊓ X.basicOpen c := by
  let V := X.basicOpen b
  let a := X.presheaf.map (homOfLE (X.basicOpen_le b)).op
  have h : IsUnit (a b) := X.toRingedSpace.isUnit_res_basicOpen b
  let d := a c * ↑h.unit⁻¹
  have hmul : d * a b = a c := by
    change a c * ↑h.unit⁻¹ * ↑h.unit = _
    rw [mul_assoc, Units.inv_mul, mul_one]
  refine ⟨d, ?_, ?_⟩
  · obtain ⟨x⟩ : Nonempty V := inferInstance
    apply (eq_div_iff (germ_ne_zero x.2)).mpr
    rw [← germ_res (X.basicOpen_le b) b, ← map_mul, hmul, germ_res]
  · dsimp only [d]
    rw [X.basicOpen_mul, X.basicOpen_of_isUnit (Units.isUnit _), X.basicOpen_res]
    exact inf_eq_left.mpr inf_le_left

end Embedding

namespace Embedding
variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] {ι : Type} [Finite ι]
  [TopologicalSpace.NoetherianSpace X]

/-- On each quasi-affine chart, principal affine opens form a basis.
Use finitely many of them and absorb their defining functions into the
coordinates after raising all the old coordinates to a common power. -/
lemma of_quasi_affine (t : X ⟶ Spec (.of k)) [IsProper t] (U : ι → X.Opens)
    [∀ i, Nonempty (U i)] (hU : ∀ i, (U i).toScheme.IsQuasiAffine)
    (hc : ∀ x : X, ∃ i, x ∈ U i)
    (r : ι → X.functionField) (hn : ∀ i, r i ≠ 0)
    (v : ∀ i, ι → Γ(X, U i))
    (hv : ∀ i j, X.germToFunctionField (U i) (v i j) = r j / r i)
    (ho : ∀ i j, X.basicOpen (v i j) = U i ⊓ U j) :
    ProjectiveOver (Over.mk t) := by
  choose i hi using hc
  choose a ha hx using fun x => affine_piece x (hi x)
  let W := fun x => X.basicOpen (a x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (W x : Set X))
    (fun x => (W x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let d : ↥s → ι := fun x => i x.val
  let b : ∀ x : ↥s, Γ(X, U (d x)) := fun x => a x.val
  let V : ↥s → X.Opens := fun x => X.basicOpen (b x)
  have hV (x) : Nonempty (V x) := ⟨⟨x.val, hx x.val⟩⟩
  have cov (x : X) : ∃ j, x ∈ V j := by
    obtain ⟨y, hy, hyx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨y, hy⟩, hyx⟩
  obtain ⟨m, c, hc'⟩ := common_power U v ho d b
  let w (j : ↥s) := r (d j) ^ m * X.germToFunctionField (U (d j)) (b j)
  have hw (j : ↥s) : w j ≠ 0 := mul_ne_zero (pow_ne_zero _ (hn _)) (germ_ne_zero (hx j.val))
  choose z hz hz' using fun (i j : ↥s) => divide (b i) (c (d i) j)
  refine of_affine t V (fun j => ha j.val) cov w hw z ?_ ?_
  · intro l j
    rw [hz, (hc' (d l) j).1, hv, div_pow]
    dsimp only [w]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · intro l j
    rw [hz', (hc' (d l) j).2, ← inf_assoc, inf_eq_left.mpr (X.basicOpen_le _)]
end Embedding

namespace Normality

open scoped nonZeroDivisors TensorProduct

lemma generic_fraction (R S : Type) [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Algebra R S] [FaithfulSMul R S] [Algebra.QuasiFinite R S] :
    IsFractionRing S (S ⊗[R] FractionRing R) := by
  let M := Algebra.algebraMapSubmonoid S R⁰
  have hle : M ≤ S⁰ := map_le_nonZeroDivisors_of_injective _
    (FaithfulSMul.algebraMap_injective R S) le_rfl
  refine IsLocalization.of_le_of_exists_dvd M _ hle fun x hx => ?_
  by_contra hn
  have hd : Disjoint (Ideal.span {x} : Set S) M := by
    refine Set.disjoint_left.mpr fun y hy hy' => hn ⟨y, hy', Ideal.mem_span_singleton.mp hy⟩
  obtain ⟨p, hp, hxp, hdp⟩ := Ideal.exists_le_prime_disjoint _ _ hd
  have he : p.under R = ⊥ := by
    refine eq_bot_iff.mpr fun a ha => ?_
    by_contra he
    have ha' : a ∈ R⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr he
    exact Set.disjoint_left.mp hdp ha ⟨a, ha', rfl⟩
  have h0 : p = ⊥ := (Algebra.QuasiFinite.eq_of_le_of_under_eq (⊥ : Ideal S) p bot_le
    ((Ideal.under_bot R S).trans he.symm)).symm
  exact (mem_nonZeroDivisors_iff_ne_zero.mp hx) (h0.le (hxp (Ideal.mem_span_singleton_self _)))

/-- For an étale extension of domains the generic fiber is the fraction field
of the larger domain. Integral closure commutes with this smooth base change. -/
lemma normal_etale (R S : Type) [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Algebra R S] [IsIntegrallyClosed R] [Algebra.Etale R S] : IsIntegrallyClosed S := by
  have : FaithfulSMul R S := inferInstance
  have := generic_fraction R S
  apply (isIntegrallyClosed_iff (S ⊗[R] FractionRing R)).mpr
  intro x hx
  obtain ⟨z, hz⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth
    (R := R) (S := S) (B := FractionRing R)).2 ⟨x, hx⟩
  suffices ∀ z : S ⊗[R] integralClosure R (FractionRing R),
      ∃ y : S, algebraMap S (S ⊗[R] FractionRing R) y =
        (TensorProduct.toIntegralClosure R S (FractionRing R) z).val by
    obtain ⟨y, hy⟩ := this z
    exact ⟨y, hy.trans (congrArg Subtype.val hz)⟩
  intro t
  induction t with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u+v, by rw [map_add, hu, hv, map_add]; rfl⟩
  | tmul a b =>
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp b.property
    refine ⟨r • a, ?_⟩
    change (r • a) ⊗ₜ[R] (1 : FractionRing R) = _
    rw [TensorProduct.smul_tmul]
    simp only [TensorProduct.toIntegralClosure, AlgHom.coe_codRestrict,
      Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, Subalgebra.val_apply,
      Algebra.smul_def, mul_one, hr]

lemma normal_smooth (k R : Type) [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.Smooth k R] : IsIntegrallyClosed R := by
  refine IsIntegrallyClosed.of_localization_maximal fun p _ hp => ?_
  obtain ⟨f, hf, n, a, _, he⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := p)
  let S := Localization.Away f
  let T := Localization.AtPrime p
  have hl : Submonoid.powers f ≤ p.primeCompl := (Submonoid.powers_le.mpr hf)
  have hle := hl.trans p.primeCompl_le_nonZeroDivisors
  have : IsDomain S := Localization.Away.isDomain (fun h => hf (h.symm ▸ p.zero_mem))
  have : IsIntegrallyClosed S := normal_etale (MvPolynomial (Fin n) k) S
  let := IsLocalization.localizationAlgebraOfSubmonoidLe S T _ _ hl
  have := IsLocalization.localization_isScalarTower_of_submonoid_le S T _ _ hl
  have := IsLocalization.isLocalization_of_submonoid_le S T _ _ hl
  exact isIntegrallyClosed_of_isLocalization T _
    (map_le_nonZeroDivisors_of_injective _ (IsLocalization.injective S hle)
      p.primeCompl_le_nonZeroDivisors)

lemma normal_stalk {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (.of k)) [Smooth t] (x : X) :
    IsIntegrallyClosed (X.presheaf.stalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  let u := (Scheme.ΓSpecIso (.of k)).inv
  let g := (t.appLE ⊤ U (by simp)).hom.comp u.hom
  let := g.toAlgebra
  have hu : u.hom.Smooth := RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso u)
  have hg : g.Smooth := hu.comp (t.smooth_appLE (isAffineOpen_top _) hU _)
  have : Algebra.Smooth k Γ(X, U) := hg
  have := normal_smooth k Γ(X, U)
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U)
  have := hU.isLocalization_stalk ⟨x, hx⟩
  exact isIntegrallyClosed_of_isLocalization (X.presheaf.stalk (⟨x, hx⟩ : U).val) _
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl_le_nonZeroDivisors

end Normality

namespace Content

open MvPolynomial

variable {K σ R : Type} [Field K] [CommRing R]

lemma primitive (A : ValuationSubring K) (p : MvPolynomial σ K) (hp : p ≠ 0) :
    ∃ (c : K) (q : MvPolynomial σ A), p = C c * MvPolynomial.map A.subtype q ∧
      ∃ i, coeff i q = 1 := by
  classical
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image p.support
    (fun i => A.valuation (coeff i p)) (support_nonempty.mpr hp)
  let c := coeff i p
  have hc : c ≠ 0 := mem_support_iff.mp hi
  have h : C c⁻¹ * p ∈ Set.range (MvPolynomial.map A.subtype) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro x hx
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
    rw [coeff_C_mul]
    have hle : A.valuation (coeff d p) ≤ A.valuation c := by
      by_cases hd : d ∈ p.support
      · exact hmax d hd
      rw [notMem_support_iff.mp hd, map_zero]
      exact zero_le
    obtain ⟨b, hb⟩ := (A.valuation_le_iff _ _).mp hle
    exact ⟨b, by rw [← hb, mul_comm, mul_assoc, mul_inv_cancel₀ hc, mul_one]; rfl⟩
  obtain ⟨q, hq⟩ := h
  refine ⟨c, q, ?_, i, ?_⟩
  · rw [hq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  · apply Subtype.ext
    change A.subtype (coeff i q) = (1 : K)
    rw [← coeff_map, hq, coeff_C_mul]
    exact inv_mul_cancel₀ hc

lemma primitive_mul [IsLocalRing R] (p q : MvPolynomial σ R)
    (hp : ∃ i, coeff i p = 1) (hq : ∃ i, coeff i q = 1) :
    ∃ i, IsUnit (coeff i (p*q)) := by
  let f := IsLocalRing.residue R
  have aux (r : MvPolynomial σ R) (hr : ∃ i, coeff i r = 1) : MvPolynomial.map f r ≠ 0 := by
    obtain ⟨i, hi⟩ := hr
    intro e
    have h := congrArg (coeff i) e
    rw [coeff_map, hi, map_one, coeff_zero] at h
    exact one_ne_zero h
  have hn : MvPolynomial.map f (p*q) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (aux _ hp) (aux _ hq)
  obtain ⟨i, hi⟩ := support_nonempty.mpr hn
  rw [mem_support_iff, coeff_map] at hi
  exact ⟨i, (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hi⟩

lemma val_mul (A : ValuationSubring K) (p q : MvPolynomial σ K)
    (h : ∀ i, coeff i (p*q) ∈ A) (i j : σ →₀ ℕ) :
    coeff i p * coeff j q ∈ A := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  obtain ⟨a, u, rfl, hu⟩ := primitive A p hp
  obtain ⟨b, v, rfl, hv⟩ := primitive A q hq
  obtain ⟨l, hl⟩ := primitive_mul u v hu hv
  specialize h l
  rw [mul_mul_mul_comm, ← map_mul, ← map_mul, coeff_C_mul, coeff_map] at h
  have hm : a*b ∈ A := by
    have ht := A.mul_mem _ _ h ((↑hl.unit⁻¹ : A).property)
    rw [mul_assoc] at ht
    have he : A.subtype (coeff l (u*v)) * (↑hl.unit⁻¹ : A).val = 1 :=
      congrArg Subtype.val hl.unit.mul_inv
    rwa [he, mul_one] at ht
  rw [coeff_C_mul, coeff_C_mul, coeff_map, coeff_map, mul_mul_mul_comm]
  exact A.mul_mem _ _ hm (A.mul_mem _ _ (coeff i u).property (coeff j v).property)

/-- If the product has integral coefficients, each product of two
coefficients, one from each factor, is integral. Test this in every
valuation overring by scaling both polynomials to be primitive. -/
lemma integral_mul [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R]
    (p q : MvPolynomial σ K)
    (h : ∀ i, coeff i (p*q) ∈ (algebraMap R K).range) (i j : σ →₀ ℕ) :
    coeff i p * coeff j q ∈ (algebraMap R K).range := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  change _ ∈ (integralClosure R K).toSubring
  rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := (integralClosure R K).toSubring),
    Subring.mem_iInf]
  intro A
  apply val_mul A.val p q _ i j
  intro l
  obtain ⟨a, ha⟩ := h l
  rw [← ha]
  exact A.property ((integralClosure R K).algebraMap_mem a)

end Content

namespace Content
open MvPolynomial
variable {K σ R : Type} [Field K] [CommRing R]

/-- A factor over the fraction field of a polynomial having a unit
coefficient has a local normalization by one of its own coefficients. -/
lemma ratios [IsLocalRing R] [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R]
    (p : MvPolynomial σ K) (r : MvPolynomial σ R)
    (h : p ∣ MvPolynomial.map (algebraMap R K) r) (hu : ∃ l, IsUnit (coeff l r)) :
    ∃ i ∈ p.support, ∀ j, coeff j p / coeff i p ∈ (algebraMap R K).range := by
  classical
  obtain ⟨q, hq⟩ := h
  have hr (i) : coeff i (p*q) ∈ (algebraMap R K).range := by
    rw [← hq, coeff_map]
    exact ⟨_, rfl⟩
  have ht (i j) : ∃ x : R, algebraMap R K x = coeff i p * coeff j q :=
    integral_mul p q hr i j
  choose a ha using ht
  obtain ⟨l, hl⟩ := hu
  have he : coeff l r = ∑ d ∈ Finset.HasAntidiagonal.antidiagonal l, a d.1 d.2 := by
    apply IsFractionRing.injective R K
    rw [← coeff_map, hq, coeff_mul, map_sum]
    exact Finset.sum_congr rfl fun d _ => (ha d.1 d.2).symm
  rw [he] at hl
  obtain ⟨⟨i, j⟩, _, hij⟩ := IsLocalRing.exists_of_isUnit_sum hl
  have hne := (hij.map (algebraMap R K)).ne_zero
  rw [ha] at hne
  refine ⟨i, mem_support_iff.mpr (left_ne_zero_of_mul hne), fun d =>
    ⟨a d j * ↑hij.unit⁻¹, ?_⟩⟩
  have hinv : algebraMap R K (↑hij.unit⁻¹ : R) = (coeff i p * coeff j q)⁻¹ := by
    rw [← ha]
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul]
    exact (congrArg (algebraMap R K) hij.unit.inv_mul).trans (map_one _)
  rw [map_mul, ha, hinv, ← div_eq_mul_inv, mul_div_mul_right _ _ (right_ne_zero_of_mul hne)]

end Content

namespace Denominators

open Polynomial

variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S]

lemma unscale {p : R[X]} (hp : p.Monic) {a : R} (ha : a ≠ 0)
    (h : ∀ i, a ^ (p.natDegree-i) ∣ p.coeff i) :
    ∃ q : R[X], q.Monic ∧ q.scaleRoots a = p := by
  choose b hb using h
  have hzero (i) (hi : b i ≠ 0) : i ∈ p.support :=
    mem_support_iff.mpr (by rw [hb]; exact mul_ne_zero (pow_ne_zero _ ha) hi)
  let q : R[X] := Polynomial.ofFinsupp (.ofCoeff <| Finsupp.onFinset p.support b hzero)
  have hc (i) : q.coeff i = b i := rfl
  have hd : q.coeff p.natDegree = 1 := by
    rw [hc]
    simpa [hp.coeff_natDegree] using (hb p.natDegree).symm
  have he : q.natDegree = p.natDegree := by
    refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_)
      (hd.trans_ne one_ne_zero)
    intro i hi
    rw [hc]
    exact of_not_not fun hn => hi.not_ge (le_natDegree_of_mem_supp _ (hzero i hn))
  refine ⟨q, by rw [Monic, leadingCoeff, he, hd], ?_⟩
  ext i
  rw [coeff_scaleRoots, he, hc, mul_comm, hb]

variable [Algebra R S] [IsDomain S] [Module.IsTorsionFree R S] [GCDMonoid R]

/-- Compare the two minimal polynomials after scaling their roots to the
same element. Relative primality lets us divide out the scale coefficient
by coefficient while preserving monicity. -/
lemma cancel_coprime {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (h : IsRelPrime a b)
    {z : S} (ha' : _root_.IsIntegral R (a • z)) (hb' : _root_.IsIntegral R (b • z)) :
    _root_.IsIntegral R z := by
  let p := minpoly R (a • z)
  let q := minpoly R (b • z)
  have he : p.scaleRoots b = q.scaleRoots a := by
    rw [← IsIntegrallyClosed.minpoly_smul hb ha', ← IsIntegrallyClosed.minpoly_smul ha hb',
      smul_comm b a z]
  have hd : p.natDegree = q.natDegree :=
    (natDegree_scaleRoots p b).symm.trans
      ((congrArg natDegree he).trans (natDegree_scaleRoots q a))
  have hv (i : ℕ) : a ^ (p.natDegree-i) ∣ p.coeff i := by
    apply (h.pow (n := p.natDegree-i)).dvd_of_dvd_mul_right
    have hi := congrArg (fun t : R[X] => t.coeff i) he
    rw [coeff_scaleRoots, coeff_scaleRoots, ← hd] at hi
    rw [hi]
    exact dvd_mul_left _ _
  obtain ⟨r, hr, hrp⟩ := unscale (minpoly.monic ha') ha hv
  refine ⟨r, hr, ?_⟩
  have h0 : aeval (a • z) (r.scaleRoots a) = 0 := by rw [hrp]; exact minpoly.aeval _ _
  rw [Algebra.smul_def, aeval_def, scaleRoots_eval₂_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _
    ((FaithfulSMul.algebraMap_eq_zero_iff R S).not.mpr ha))

lemma gcd_power {a b : R} (ha : a ≠ 0) (hb : b ≠ 0)
    {z : S} {m n : ℕ} (ha' : _root_.IsIntegral R (a^m • z))
    (hb' : _root_.IsIntegral R (b^n • z)) :
    _root_.IsIntegral R (gcd a b ^ (m+n) • z) := by
  obtain ⟨u, v, hu, hv, h⟩ := extract_gcd a b
  have un : u ≠ 0 := fun e => ha (by rw [hu, e, mul_zero])
  have vn : v ≠ 0 := fun e => hb (by rw [hv, e, mul_zero])
  refine cancel_coprime (pow_ne_zero m un) (pow_ne_zero n vn)
    (gcd_isUnit_iff_isRelPrime.mp h).pow ?_ ?_
  · rw [← mul_smul, pow_add, mul_comm, mul_right_comm, ← mul_pow, ← hu, mul_comm, mul_smul]
    exact ha'.smul _
  · rw [← mul_smul, pow_add, mul_comm, mul_assoc, ← mul_pow, ← hv, mul_smul]
    exact hb'.smul _

end Denominators

namespace Denominators

lemma lift_prime {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (p : Ideal R) [p.IsPrime]
    (a : R) (ha : a ∉ p)
    (h : ∀ y : S, ∃ n : ℕ, ∃ z : R, f z = f a ^ n * y) :
    ∃ q : Ideal S, q.IsPrime ∧ q.comap f = p := by
  apply (Ideal.comap_map_eq_self_iff_of_isPrime p).mp
  refine le_antisymm ?_ Ideal.le_comap_map
  intro x hx
  have aux (y : S) (hy : y ∈ p.map f) : ∃ n : ℕ, ∃ z ∈ p, f z = f a ^ n * y := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨0, z, hz, by simp⟩
    | zero => exact ⟨0, 0, p.zero_mem, by simp⟩
    | add x y _ _ h₁ h₂ =>
      obtain ⟨m, u, hu, eu⟩ := h₁
      obtain ⟨n, v, hv, ev⟩ := h₂
      refine ⟨m+n, a^n*u + a^m*v, p.add_mem (p.mul_mem_left _ hu) (p.mul_mem_left _ hv), ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, eu, ev, pow_add]
      ring
    | smul c y _ hy =>
      obtain ⟨m, u, hu⟩ := h c
      obtain ⟨n, v, hv, ev⟩ := hy
      refine ⟨m+n, u*v, p.mul_mem_left _ hv, ?_⟩
      rw [map_mul, hu, ev, pow_add, smul_eq_mul]
      ring
  obtain ⟨n, z, hz, he⟩ := aux (f x) hx
  rw [show z = a^n * x from hf (by rw [map_mul, map_pow, he])] at hz
  exact (‹p.IsPrime›.mem_or_mem hz).resolve_left fun h' => ha (‹p.IsPrime›.mem_of_pow_mem _ h')

end Denominators

namespace Denominators

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

/-- Lift a prime avoiding a through the integral closure and then through
an extension in which every denominator is a power of a. -/
lemma over_prime [Algebra B C] [FaithfulSMul B C] (a : B) (p : PrimeSpectrum B)
    (ha : a ∉ p.asIdeal) (h : ∀ y : C, ∃ n : ℕ, _root_.IsIntegral B (a^n • y)) :
    p ∈ Set.range (PrimeSpectrum.comap (algebraMap B C)) := by
  let D := integralClosure B C
  obtain ⟨P, _, hP, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal (⊥ : Ideal D)
    (by
      rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp
        (show Function.Injective (algebraMap B D) from
          fun _ _ h => (FaithfulSMul.algebraMap_injective B C) (congrArg Subtype.val h))]
      exact bot_le)
  have hP' : algebraMap B D a ∉ P := fun hh => ha (he.le hh)
  let i : D →+* C := D.val.toRingHom
  have hi (y : C) : ∃ n : ℕ, ∃ z : D, i z = i (algebraMap B D a) ^ n * y := by
    obtain ⟨n, hn⟩ := h y
    refine ⟨n, ⟨a^n • y, hn⟩, ?_⟩
    change a^n • y = algebraMap B C a ^ n * y
    rw [Algebra.smul_def, map_pow]
  obtain ⟨q, hq, eq⟩ := lift_prime i Subtype.val_injective P _ hP' hi
  refine ⟨⟨q, hq⟩, PrimeSpectrum.ext ?_⟩
  change (q.comap i).comap (algebraMap B D) = _
  rw [eq, he]

/-- Choose a minimal nonzero denominator under strict divisibility.
Closure under taking gcd makes it divide every denominator. -/
lemma least [IsDomain A] [IsDomain C] [GCDMonoid A] [WfDvdMonoid A]
    [Algebra A C] [Module.IsTorsionFree A C]
    (h : ∃ a : A, a ≠ 0 ∧ ∀ z : C, ∃ m : ℕ, _root_.IsIntegral A (a^m • z)) :
    ∃ g : A, g ≠ 0 ∧ (∀ z : C, ∃ m : ℕ, _root_.IsIntegral A (g^m • z)) ∧
      ∀ a : A, (∀ z : C, ∃ m : ℕ, _root_.IsIntegral A (a^m • z)) → g ∣ a := by
  let T : Set A := {a | a ≠ 0 ∧ ∀ z : C, ∃ m : ℕ, _root_.IsIntegral A (a^m • z)}
  obtain ⟨g, ⟨hg, hg'⟩, hmin⟩ := wellFounded_dvdNotUnit.has_min T h
  refine ⟨g, hg, hg', fun a ha => ?_⟩
  by_cases ha0 : a = 0
  · rw [ha0]; exact dvd_zero _
  have hm : gcd g a ∈ T := by
    refine ⟨fun e => hg ((gcd_eq_zero_iff _ _).mp e).1, fun z => ?_⟩
    obtain ⟨m, hz⟩ := hg' z
    obtain ⟨n, hz'⟩ := ha z
    exact ⟨m+n, gcd_power hg ha0 hz hz'⟩
  have hgd : g ∣ gcd g a := by
    by_contra h'
    exact hmin _ hm (dvdNotUnit_of_dvd_of_not_dvd (gcd_dvd_left _ _) h')
  exact hgd.trans (gcd_dvd_right _ _)

end Denominators

namespace Denominators
open PrimeSpectrum

/-- On a principal open contained in W, clear denominators of sections
of W using powers of its defining element. -/
lemma affine_ring (B : CommRingCat.{0}) [IsDomain B] (W : (Spec B).Opens)
    [Nonempty W] (hW : IsAffineOpen W) :
    ∃ u : B →+* Γ(Spec B, W), Function.Injective u ∧
      Set.range (PrimeSpectrum.comap u) = W.carrier ∧
      ∀ b : B, b ≠ 0 → PrimeSpectrum.basicOpen b ≤ W →
        ∀ y : Γ(Spec B, W), ∃ (n : ℕ) (z : B), u z = u b ^ n * y := by
  let Y := Spec B
  let u := (Scheme.ΓSpecIso B).inv ≫ Y.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
  have : IsIntegral Y := (affine_isIntegral_iff B).mpr inferInstance
  refine ⟨u.hom, ?_, ?_, ?_⟩
  · exact (map_injective_of_isIntegral Y (homOfLE (le_top : W ≤ ⊤))).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).inv).1
  · change Set.range (Spec.map u) = _
    have he : Spec.map u = hW.fromSpec := by
      rw [Spec.map_comp, ← hW.fromSpec_toSpecΓ, ← Scheme.isoSpec_Spec_inv, Category.assoc]
      simp
    rw [he, hW.range_fromSpec]
    rfl
  intro b hb h y
  let d := (Scheme.ΓSpecIso B).inv b
  have hd : Y.basicOpen d = PrimeSpectrum.basicOpen b := basicOpen_eq_of_affine b
  have hle : Y.basicOpen d ≤ W := hd.le.trans h
  have : Nonempty (Y.basicOpen d) := by
    rw [hd]
    exact ⟨⟨(⊥ : PrimeSpectrum B), hb⟩⟩
  obtain ⟨n, z, hz⟩ := exists_eq_pow_mul_of_isAffineOpen Y ⊤ (isAffineOpen_top _) d
    (Y.presheaf.map (homOfLE hle).op y)
  obtain ⟨w, hw⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).inv).2 z
  refine ⟨n, w, ?_⟩
  apply map_injective_of_isIntegral Y (homOfLE hle)
  change Y.presheaf.map _ (Y.presheaf.map _ ((Scheme.ΓSpecIso B).inv w)) =
    Y.presheaf.map _ ((Y.presheaf.map _ d)^n * y)
  rw [hw, map_mul, map_pow]
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  exact hz

/-- A principal open of the base whose preimage lies in W gives a
denominator for every section on W. Conversely, lifting primes shows
that such a denominator cuts out an open whose preimage lies in W. -/
lemma cut {A : Type} [CommRing A] [IsDomain A] [GCDMonoid A] [WfDvdMonoid A]
    (B : CommRingCat.{0}) [IsDomain B]
    (f : A →+* B) (hf : f.Finite) (hi : Function.Injective f)
    (W : (Spec B).Opens) [Nonempty W] (hW : IsAffineOpen W)
    (h : ∃ a : A, a ≠ 0 ∧ PrimeSpectrum.basicOpen (f a) ≤ W) :
    ∃ g : A, g ≠ 0 ∧ PrimeSpectrum.basicOpen (f g) ≤ W ∧
      ∀ a : A, PrimeSpectrum.basicOpen (f a) ≤ W → g ∣ a := by
  obtain ⟨u, hu, he, hc⟩ := affine_ring B W hW
  let C := Γ(Spec B, W)
  let := f.toAlgebra
  let := u.toAlgebra
  let := (u.comp f).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  have : IsIntegral (Spec B) := (affine_isIntegral_iff B).mpr inferInstance
  have : IsDomain C := inferInstanceAs (IsDomain Γ(Spec B, W))
  have : Module.IsTorsionFree A C := Module.isTorsionFree_iff_algebraMap_injective.mpr (hu.comp hi)
  have : FaithfulSMul B C := (faithfulSMul_iff_algebraMap_injective _ _).mpr hu
  have ha (a : A) (hna : a ≠ 0) (hle : PrimeSpectrum.basicOpen (f a) ≤ W)
      (z : C) : ∃ m : ℕ, _root_.IsIntegral A (a^m • z) := by
    obtain ⟨m, b, hb⟩ := hc _ (fun e => hna (hi (e.trans (map_zero f).symm))) hle z
    refine ⟨m, ?_⟩
    rw [Algebra.smul_def, map_pow]
    change _root_.IsIntegral A (u (f a) ^ m * z)
    rw [← hb]
    have hbi : _root_.IsIntegral A b := hf.to_isIntegral b
    exact hbi.map (IsScalarTower.toAlgHom A B C)
  obtain ⟨a, hn, hw⟩ := h
  obtain ⟨g, hg, hgc, hgd⟩ := least ⟨a, hn, ha a hn hw⟩
  refine ⟨g, hg, ?_, ?_⟩
  · intro p hp
    apply he.le
    apply over_prime (C := C) (f g) p hp
    intro z
    obtain ⟨m, hm⟩ := hgc z
    refine ⟨m, ?_⟩
    rw [← map_pow]
    exact hm.tower_top
  · intro r hr
    by_cases h0 : r = 0
    · rw [h0]; exact dvd_zero _
    exact hgd _ (ha _ h0 hr)

end Denominators

namespace Denominators

lemma basic_piece {R : Type} [CommRing R] (U : (Spec (.of R)).Opens)
    {x : Spec (.of R)} (hx : x ∈ U) :
    ∃ a : R, x ∈ PrimeSpectrum.basicOpen a ∧ PrimeSpectrum.basicOpen a ≤ U := by
  obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, ha, h⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx U.isOpen
  exact ⟨a, ha, h⟩

/-- Let V be the largest open whose inverse image lies in W. For this finite
surjection onto a factorial affine scheme we find g with D(g) ⊆ V such
that g divides every a with D(a) ⊆ V. In particular V = D(g). -/
lemma cut_scheme {A : Type} [CommRing A] [IsDomain A] [GCDMonoid A] [WfDvdMonoid A]
    {Y : Scheme.{0}} [IsIntegral Y] (p : Y ⟶ Spec (.of A)) [IsFinite p] [Surjective p]
    (W : Y.Opens) (hW : IsAffineOpen W) (V : (Spec (.of A)).Opens) [Nonempty V]
    (h : ∀ a : A, PrimeSpectrum.basicOpen a ≤ V ↔ p ⁻¹ᵁ PrimeSpectrum.basicOpen a ≤ W) :
    ∃ g : A, g ≠ 0 ∧ PrimeSpectrum.basicOpen g ≤ V ∧
      ∀ a : A, PrimeSpectrum.basicOpen a ≤ V → g ∣ a := by
  have : IsAffine Y := isAffine_of_isAffineHom p
  let B := Γ(Y, ⊤)
  let e := Y.isoSpec.inv
  let f := Spec.preimage (e ≫ p)
  have he : Spec.map f = e ≫ p := Spec.map_preimage _
  have hf : f.hom.Finite := (IsFinite.SpecMap_iff _).mp (he.symm ▸
    (inferInstanceAs (IsFinite (e ≫ p))))
  have hs : Surjective (Spec.map f) := by rw [he]; infer_instance
  obtain ⟨q, hq⟩ := (Spec.map f).surjective (⊥ : PrimeSpectrum A)
  have hi : Function.Injective f.hom := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff, ← show
      (PrimeSpectrum.comap f.hom q).asIdeal = ⊥ from congrArg PrimeSpectrum.asIdeal hq]
    exact Ideal.comap_mono bot_le
  have hh (a : A) : PrimeSpectrum.basicOpen a ≤ V ↔
      PrimeSpectrum.basicOpen (f.hom a) ≤ e ⁻¹ᵁ W := by
    rw [h]
    have ee : PrimeSpectrum.basicOpen (f.hom a) = (Spec.map f) ⁻¹ᵁ PrimeSpectrum.basicOpen a := rfl
    rw [ee, he]
    change _ ↔ e ⁻¹ᵁ (p ⁻¹ᵁ PrimeSpectrum.basicOpen a) ≤ e ⁻¹ᵁ W
    exact ⟨fun h _ hx => h hx, fun h y hy => by
      obtain ⟨z, rfl⟩ := e.surjective y
      exact h (show z ∈ e ⁻¹ᵁ (p ⁻¹ᵁ PrimeSpectrum.basicOpen a) from hy)⟩
  obtain ⟨x, hx⟩ := ‹Nonempty V›.some
  obtain ⟨a, ha, ha'⟩ := basic_piece V hx
  have hn : a ≠ 0 := fun h0 => ha (h0.symm ▸ (PrimeSpectrum.asIdeal x).zero_mem)
  have : Nonempty (e ⁻¹ᵁ W) := ⟨⟨(⊥ : PrimeSpectrum B),
    (hh a).mp ha' (show (⊥ : PrimeSpectrum B) ∈ PrimeSpectrum.basicOpen (f.hom a)
      from fun hz => hn (hi (hz.trans (map_zero _).symm)))⟩⟩
  obtain ⟨g, hg, h1, h2⟩ := cut B f.hom hf hi _ (hW.preimage e) ⟨a, hn, (hh a).mp ha'⟩
  exact ⟨g, hg, (hh _).mpr h1, fun b hb => h2 b ((hh _).mp hb)⟩

end Denominators

namespace Parameter
open MvPolynomial

variable {σ : Type} {X Y : Scheme.{0}}

lemma poly_natural {R S : CommRingCat.{0}} (f : R ⟶ S) (j : Spec R ⟶ X) :
    (AffineSpace.SpecIso σ S).inv ≫ AffineSpace.map σ (Spec.map f ≫ j) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := σ) f.hom)) ≫
      (AffineSpace.SpecIso σ R).inv ≫ AffineSpace.map σ j := by
  rw [AffineSpace.map_comp, AffineSpace.map_SpecMap]
  simp

lemma above {R : CommRingCat.{0}} (j : Spec R ⟶ X) (D : 𝔸(σ; X).Opens)
    (x : Spec R) (hx : ∃ a ∈ D, (𝔸(σ; X) ↘ X) a = j x) :
    ∃ a : Spec (.of (MvPolynomial σ R)),
      a ∈ ((AffineSpace.SpecIso σ R).inv ≫ AffineSpace.map σ j) ⁻¹ᵁ D ∧
      PrimeSpectrum.comap C a = x := by
  obtain ⟨b, hb, h⟩ := hx
  obtain ⟨a, ha, ha'⟩ := Scheme.exists_preimage_of_isPullback
    (AffineSpace.isPullback_map (n := σ) j) b x h
  obtain ⟨z, rfl⟩ := (AffineSpace.SpecIso σ R).inv.surjective a
  refine ⟨z, show AffineSpace.map σ j ((AffineSpace.SpecIso σ R).inv z) ∈ D from ha.symm ▸ hb, ?_⟩
  rw [← Scheme.Hom.comp_apply, AffineSpace.SpecIso_inv_over] at ha'
  exact ha'

variable [IsIntegral X]

/-- Pick a principal open in D after base change to the stalk, meeting
the closed fiber. Its polynomial has a unit coefficient, so a generic
divisor of this polynomial can be normalized at the given point. -/
lemma local_content (D : 𝔸(σ; X).Opens)
    (hd : ∀ x : X, ∃ a ∈ D, (𝔸(σ; X) ↘ X) a = x)
    (g : MvPolynomial σ X.functionField)
    (hg : ∀ a : MvPolynomial σ X.functionField, PrimeSpectrum.basicOpen a ≤
      ((AffineSpace.SpecIso σ X.functionField).inv ≫
        AffineSpace.map σ (X.fromSpecStalk (genericPoint X))) ⁻¹ᵁ D → g ∣ a)
    (x : X) [IsIntegrallyClosed (X.presheaf.stalk x)] :
    ∃ i ∈ g.support, ∀ j, g.coeff j / g.coeff i ∈
      (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  let R := X.presheaf.stalk x
  let c := IsLocalRing.closedPoint R
  obtain ⟨a, ha, he⟩ := above (X.fromSpecStalk x) D c (hd _)
  obtain ⟨r, hr, h⟩ := Denominators.basic_piece (R := MvPolynomial σ R) _ ha
  have hm : c ∈ PrimeSpectrum.comap C '' PrimeSpectrum.basicOpen r := ⟨a, hr, he⟩
  obtain ⟨l, hl⟩ := (MvPolynomial.mem_image_comap_C_basicOpen r c).mp hm
  refine Content.ratios g r (hg _ ?_) ⟨l, not_not.mp hl⟩
  let f : R ⟶ X.functionField := CommRingCat.ofHom (algebraMap R X.functionField)
  have hf : Spec.map f ≫ X.fromSpecStalk x = X.fromSpecStalk (genericPoint X) :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x)
  rw [← hf, poly_natural]
  exact fun _ hx => h hx

end Parameter

namespace Parameter
open MvPolynomial
variable {σ : Type} {X Y S : Scheme.{0}} [IsIntegral X]

lemma pullback_test {A B : Scheme.{0}} (f : Y ⟶ A) (j : B ⟶ A)
    (W : Y.Opens) (D : A.Opens) (hD : ∀ a : A, a ∈ D ↔ ∀ y : Y, f y = a → y ∈ W)
    (V : B.Opens) :
    V ≤ j ⁻¹ᵁ D ↔ pullback.snd f j ⁻¹ᵁ V ≤ pullback.fst f j ⁻¹ᵁ W := by
  constructor
  · intro h z hz
    apply (hD _).mp (h hz)
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  · intro h b hb
    apply (hD _).mpr
    intro y hy
    obtain ⟨z, rfl, rfl⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback f j) _ _ hy
    exact h (show z ∈ pullback.snd f j ⁻¹ᵁ V from hb)

lemma generic_cut (t : X ⟶ S) [IsSeparated t] [IsAffine S]
    (f : Y ⟶ 𝔸(σ; X)) [IsFinite f] [Surjective f]
    (W : Y.Opens) (hw : IsAffineOpen W) (D : 𝔸(σ; X).Opens)
    (hD : ∀ a, a ∈ D ↔ ∀ y : Y, f y = a → y ∈ W)
    (hd : ∀ x : X, ∃ a ∈ D, (𝔸(σ; X) ↘ X) a = x)
    (hF : ∀ {Z : Scheme.{0}} (m : Z ⟶ Y) (u : Z ⟶ Spec X.functionField),
      IsPullback m u (f ≫ 𝔸(σ; X) ↘ X) (X.fromSpecStalk (genericPoint X)) → IsIntegral Z) :
    ∃ g : MvPolynomial σ X.functionField, PrimeSpectrum.basicOpen g ≤
      ((AffineSpace.SpecIso σ X.functionField).inv ≫
        AffineSpace.map σ (X.fromSpecStalk (genericPoint X))) ⁻¹ᵁ D ∧
      ∀ a : MvPolynomial σ X.functionField, PrimeSpectrum.basicOpen a ≤
      ((AffineSpace.SpecIso σ X.functionField).inv ≫
        AffineSpace.map σ (X.fromSpecStalk (genericPoint X))) ⁻¹ᵁ D → g ∣ a := by
  let δ := X.fromSpecStalk (genericPoint X)
  let k := X.functionField
  let e := (AffineSpace.SpecIso σ k).inv
  let j := e ≫ AffineSpace.map σ δ
  have : IsAffineHom δ := IsAffineHom.of_comp δ t
  have : IsAffineHom (AffineSpace.map σ δ) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (AffineSpace.isPullback_map _).flip inferInstance
  have hi : IsPullback e (e ≫ 𝔸(σ; Spec k) ↘ Spec k) (𝔸(σ; Spec k) ↘ Spec k) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]⟩
  have hj : IsPullback j (e ≫ 𝔸(σ; Spec k) ↘ Spec k) (𝔸(σ; X) ↘ X) δ := by
    simpa only [Category.id_comp] using hi.paste_horiz (AffineSpace.isPullback_map δ)
  have := hF _ _ ((IsPullback.of_hasPullback f j).paste_vert hj)
  obtain ⟨a, ha, _⟩ := above δ D (IsLocalRing.closedPoint k) (hd _)
  let V := j ⁻¹ᵁ D
  have hv : Nonempty V := ⟨⟨a, ha⟩⟩
  have : IsAffineHom j := by unfold j e; infer_instance
  have : IsAffineHom (pullback.fst f j) := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback f j).flip inferInstance
  let := UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial σ X.functionField)
  obtain ⟨g, _, hg, hg'⟩ := Denominators.cut_scheme (A := MvPolynomial σ X.functionField)
    (pullback.snd f j) _ (hw.preimage (pullback.fst f j)) V
    (fun a => pullback_test f j W D hD (PrimeSpectrum.basicOpen a))
  exact ⟨g, hg, hg'⟩

end Parameter

namespace LinearSystem

open MvPolynomial

variable {X : Scheme.{0}} [IsIntegral X]

lemma represent {x : X} {r : X.functionField}
    (hr : r ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) :
    ∃ V : X.Opens, x ∈ V ∧ ∃ (_h : Nonempty V) (s : Γ(X, V)),
      X.germToFunctionField V s = r := by
  obtain ⟨b, rfl⟩ := hr
  obtain ⟨V, hx, s, rfl⟩ := X.presheaf.exists_germ_eq b
  have hV : Nonempty V := ⟨⟨x, hx⟩⟩
  exact ⟨V, hx, hV, s, (X.algebraMap_germ_eq_germToFunctionField hx s).symm⟩

lemma regular_open (r : X.functionField) :
    IsOpen {x : X | r ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range} := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨V, hxV, hV, s, rfl⟩ := represent (x := x) (r := r) hx
  exact ⟨V, fun y hy => ⟨_, X.algebraMap_germ_eq_germToFunctionField hy s⟩, V.isOpen, hxV⟩

lemma section_of_regular (U : X.Opens) [Nonempty U] (r : X.functionField)
    (hr : ∀ x ∈ U, r ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) :
    ∃ s : Γ(X, U), X.germToFunctionField U s = r := by
  choose V hx hV t ht using fun x : U => represent (hr x.val x.property)
  let W (x : U) := V x ⊓ U
  have hw (x : U) : Nonempty (W x) := ⟨⟨x.val, hx x, x.property⟩⟩
  let s (x : U) := X.presheaf.map (homOfLE (inf_le_left : W x ≤ V x)).op (t x)
  have hs (x : U) : X.germToFunctionField (W x) (s x) = r :=
    (Embedding.germ_res _ _).trans (ht x)
  have hc : U ≤ iSup W := fun x h => (le_iSup W ⟨x, h⟩) (show x ∈ W ⟨x, h⟩ from ⟨hx _, h⟩)
  have ha : TopCat.Presheaf.IsCompatible X.presheaf W s := by
    intro x y
    have hne (z : U) : genericPoint X ∈ W z :=
      ((genericPoint_spec X).mem_open_set_iff (W z).isOpen).mpr ⟨_, trivial, (hw z).some.property⟩
    let L : X.Opens := W x ⊓ W y
    have : Nonempty L := ⟨⟨_, hne x, hne y⟩⟩
    apply X.germToFunctionField_injective L
    exact (Embedding.germ_res (show L ≤ W x from inf_le_left) (s x)).trans
      ((hs x).trans ((hs y).symm.trans
        (Embedding.germ_res (show L ≤ W y from inf_le_right) (s y)).symm))
  obtain ⟨a, hg, _⟩ := X.sheaf.existsUnique_gluing' W U
    (fun x => homOfLE inf_le_right) hc s ha
  let x := (‹Nonempty U›).some
  have := hw x
  refine ⟨a, (Embedding.germ_res (show W x ≤ U from inf_le_right) a).symm.trans ?_⟩
  exact (congrArg (X.germToFunctionField (W x)) (hg x)).trans (hs x)

end LinearSystem

namespace LinearSystem
open MvPolynomial
variable {X : Scheme.{0}} [IsIntegral X] {ι : Type}

lemma regular_generic (r : X.functionField) (x : X) (hx : x = genericPoint X) :
    r ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  subst x
  obtain ⟨U, h, s, hs⟩ := X.presheaf.exists_germ_eq (x := genericPoint X) r
  have : Nonempty U := ⟨⟨_, h⟩⟩
  exact ⟨_, (X.algebraMap_germ_eq_germToFunctionField (x := genericPoint X) h s).trans hs⟩

/-- Where all the ratios with denominator rᵢ are regular, rⱼ / rᵢ is
a unit exactly where the ratios with denominator rⱼ are regular too. -/
lemma overlap (r : ι → X.functionField) (hn : ∀ i, r i ≠ 0) (U : ι → X.Opens)
    [∀ i, Nonempty (U i)]
    (hu : ∀ (i : ι) (x : X), x ∈ U i ↔
      ∀ j, r j / r i ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range)
    (i j : ι) (v : Γ(X, U i)) (hv : X.germToFunctionField (U i) v = r j / r i) :
    X.basicOpen v = U i ⊓ U j := by
  ext x
  by_cases hx : x ∈ U i
  · let f := algebraMap (X.presheaf.stalk x) X.functionField
    let b := X.presheaf.germ (U i) x hx v
    have hb : f b = r j / r i := (X.algebraMap_germ_eq_germToFunctionField hx v).trans hv
    change x ∈ X.basicOpen v ↔ x ∈ U i ∧ x ∈ U j
    rw [Scheme.mem_basicOpen _ _ _ hx]
    change IsUnit b ↔ x ∈ U i ∧ x ∈ U j
    rw [and_iff_right hx, hu, isUnit_iff_exists_inv]
    constructor
    · rintro ⟨c, hc⟩ l
      obtain ⟨d, hd⟩ := (hu i x).mp hx l
      refine ⟨d*c, ?_⟩
      have hbc := congrArg f hc
      rw [map_mul, hb, map_one] at hbc
      change f (d*c) = _
      rw [map_mul, show f d = _ from hd]
      calc
        _ = r l / r j * (r j / r i * f c) := by rw [← mul_assoc, div_mul_div_cancel₀ (hn _)]
        _ = r l / r j := by rw [hbc, mul_one]
    · intro h
      obtain ⟨c, hc⟩ := h i
      refine ⟨c, IsFractionRing.injective (X.presheaf.stalk x) X.functionField ?_⟩
      change f (b*c) = f 1
      rw [map_mul, hb, show f c = _ from hc, map_one, div_mul_div_cancel₀ (hn _), div_self (hn _)]
  · exact iff_of_false (fun h => hx (X.basicOpen_le v h)) (fun h => hx h.1)

end LinearSystem

namespace LinearSystem
open MvPolynomial

variable {X : Scheme.{0}} [IsIntegral X] {σ k : Type} [Field k]

lemma normalized (g : MvPolynomial σ X.functionField) (i : ↥g.support)
    (U : X.Opens) [Nonempty U] (v : ↥g.support → Γ(X, U))
    (hv : ∀ j : ↥g.support, X.germToFunctionField U (v j) = g.coeff j / g.coeff i) :
    ∃ p : MvPolynomial σ Γ(X, U), p.coeff i = 1 ∧
      MvPolynomial.map (X.germToFunctionField U).hom p = C (g.coeff i)⁻¹ * g := by
  classical
  have h : C (g.coeff i)⁻¹ * g ∈ Set.range (MvPolynomial.map (X.germToFunctionField U).hom) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_coeffs_iff.mp ha
    rw [coeff_C_mul, mul_comm, ← div_eq_mul_inv]
    have hs : j ∈ g.support := by
      rw [mem_support_iff, coeff_C_mul] at hj
      exact mem_support_iff.mpr (right_ne_zero_of_mul hj)
    exact ⟨v ⟨j, hs⟩, hv ⟨j, hs⟩⟩
  obtain ⟨p, hp⟩ := h
  refine ⟨p, X.germToFunctionField_injective U ?_, hp⟩
  change (X.germToFunctionField U).hom _ = (X.germToFunctionField U).hom 1
  rw [map_one, ← coeff_map, hp, coeff_C_mul, inv_mul_cancel₀ (mem_support_iff.mp i.property)]

lemma charts {ι : Type} [Finite ι] (r : ι → X.functionField) (i : ι) :
    ∃ U : X.Opens, ∀ x : X, x ∈ U ↔ ∀ j, r j / r i ∈
      (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  let V (j : ι) := {x : X | r j / r i ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range}
  exact ⟨⟨⋂ j, V j, isOpen_iInter_of_finite fun j => regular_open (X := X) (r j / r i)⟩,
    fun x => Set.mem_iInter (s := V) (x := x)⟩

lemma of_dominating [TopologicalSpace.NoetherianSpace X] (t : X ⟶ Spec (.of k)) [IsProper t]
    {ι : Type} [Finite ι] (r : ι → X.functionField) (hn : ∀ i, r i ≠ 0)
    (hc : ∀ x : X, ∃ i, ∀ j, r j / r i ∈
      (algebraMap (X.presheaf.stalk x) X.functionField).range)
    (hq : ∀ (i : ι) (U : X.Opens) [Nonempty U] (v : ι → Γ(X, U)),
      (∀ j, X.germToFunctionField U (v j) = r j / r i) → U.toScheme.IsQuasiAffine) :
    ProjectiveOver (Over.mk t) := by
  choose U hu using charts (X := X) r
  have hne (i) : Nonempty (U i) :=
    ⟨⟨genericPoint X, (hu _ _).mpr fun _ => regular_generic (X := X) _ _ rfl⟩⟩
  choose v hv using fun i j => section_of_regular (U i) (r j / r i)
    (fun x hx => (hu i x).mp hx j)
  exact Embedding.of_quasi_affine t U (fun i => hq i (U i) (v i) (hv i))
    (fun x => (hc x).imp fun i hi => (hu i x).mpr hi) r hn v hv
    (fun i j => overlap (X := X) r hn U hu i j (v i j) (hv i j))

lemma embed [TopologicalSpace.NoetherianSpace X] (t : X ⟶ Spec (.of k)) [IsProper t]
    (g : MvPolynomial σ X.functionField)
    (hc : ∀ x : X, ∃ i ∈ g.support, ∀ j, g.coeff j / g.coeff i ∈
      (algebraMap (X.presheaf.stalk x) X.functionField).range)
    (hq : ∀ (U : X.Opens) [Nonempty U] (p : MvPolynomial σ Γ(X, U)),
      (∃ i, p.coeff i = 1) → (∃ b, MvPolynomial.map (X.germToFunctionField U).hom p =
        C b * g) → U.toScheme.IsQuasiAffine) :
    ProjectiveOver (Over.mk t) := by
  let r (i : ↥g.support) := g.coeff i
  have hn (i : ↥g.support) : r i ≠ 0 := mem_support_iff.mp i.property
  refine of_dominating t r hn ?_ ?_
  · intro x
    obtain ⟨i, hi, h⟩ := hc x
    exact ⟨⟨i, hi⟩, fun j => h j.val⟩
  · intro i U hU v hv
    obtain ⟨p, hp, he⟩ := normalized g i U v hv
    exact hq _ _ ⟨_, hp⟩ ⟨_, he⟩

end LinearSystem

namespace Descent

variable {Z Y X S : Scheme.{0}}

/-- Flat base change preserves an isomorphism on global sections when the
source is quasi-compact and quasi-separated and the two bases are affine. -/
lemma base_change [CompactSpace X] [QuasiSeparatedSpace X] [IsAffine Y] [IsAffine S]
    {f : X ⟶ S} {g : Y ⟶ S} [Flat g] [IsIso f.appTop]
    {p : Z ⟶ X} {q : Z ⟶ Y} (H : IsPullback p q f g) :
    IsIso q.appTop := by
  have h := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H
    (US := ⊤) (UT := ⊤) (UX := ⊤) (UY := ⊤) le_top le_top (by simp)
    (isAffineOpen_top _) (isAffineOpen_top _) isCompact_univ isQuasiSeparated_univ
  have h' := (isIso_pushoutSection_iff ..).mp h
  have eq (A B : Scheme.{0}) (a : A ⟶ B) :
      a.appLE ⊤ ⊤ le_top = a.appTop := a.appLE_eq_app
  rw [eq, eq, eq, eq] at h'
  exact h'.isIso_inr_of_isIso

/-- Descend the open immersion into the affine base. After the flat cover
it is the canonical map to the spectrum of global sections up to isomorphism. -/
lemma quasi_affine [CompactSpace X] [QuasiSeparatedSpace X] [IsAffine Y] [IsAffine S]
    {f : X ⟶ S} {g : Y ⟶ S} [Flat g] [Surjective g] [IsIso f.appTop]
    {p : Z ⟶ X} {q : Z ⟶ Y} (H : IsPullback p q f g) [Z.IsQuasiAffine] :
    X.IsQuasiAffine := by
  have : IsIso q.appTop := base_change H
  have hq : IsOpenImmersion q := by
    have h : IsOpenImmersion (q ≫ Y.toSpecΓ) := by
      rw [Scheme.toSpecΓ_naturality]
      infer_instance
    exact IsOpenImmersion.of_comp q Y.toSpecΓ
  have hf : IsOpenImmersion f := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @IsOpenImmersion) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    H.flip ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hq
  exact Scheme.IsQuasiAffine.of_isImmersion f

end Descent

namespace Descent

variable {V B O A X S R Y T Z : Scheme.{0}} {σ : Type}

/-- Flatness of the parameter space over S suffices. The projection from
the restricted family factors through an open of its base change to R. -/
lemma flat_parameter (p : T ⟶ 𝔸(σ; S)) (r : R ⟶ S)
    [Flat (p ≫ 𝔸(σ; S) ↘ S)] (j : O ⟶ 𝔸(σ; R)) [IsOpenImmersion j] :
    Flat (pullback.snd p (j ≫ AffineSpace.map σ r) ≫ j ≫ 𝔸(σ; R) ↘ R) := by
  let m := AffineSpace.map σ r
  have h := IsPullback.of_hasPullback p m
  have ht : Flat (pullback.snd p m ≫ 𝔸(σ; R) ↘ R) :=
    MorphismProperty.of_isPullback (P := @Flat)
      (h.paste_vert (AffineSpace.isPullback_map r)) inferInstance
  have hp := IsPullback.of_right' (IsPullback.of_hasPullback p (j ≫ m)) h
  have ho := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hp.flip inferInstance
  rw [← Category.assoc, ← hp.w, Category.assoc]
  infer_instance

lemma restrict_quasi {f : Y ⟶ A} {m : A ⟶ S} {a : Y ⟶ T} {p : T ⟶ S}
    (H : IsPullback a f p m) (j : B ⟶ A) [IsOpenImmersion j]
    {b : B ⟶ O} {v : B ⟶ V} {r : O ⟶ R} {θ : V ⟶ R} (h : IsPullback b v r θ)
    (l : O ⟶ S) (he : j ≫ m = b ≫ l)
    [CompactSpace V] [QuasiSeparatedSpace V] [IsAffine R] [IsIso θ.appTop]
    [IsAffine O] [IsFinite p] [Surjective p] [Surjective r] [Flat (pullback.snd p l ≫ r)]
    (W : Y.Opens) (hw : IsAffineOpen W) (hs : Set.range (pullback.fst f j) ⊆ W) :
    V.IsQuasiAffine := by
  have hc := (IsPullback.of_hasPullback f j).paste_horiz H
  rw [he] at hc
  have ht := (hc.of_right' (IsPullback.of_hasPullback p l)).paste_vert h
  have : IsAffine (pullback p l) := isAffine_of_isAffineHom (pullback.snd p l)
  have : QuasiCompact (pullback.snd f j ≫ v) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) ht inferInstance
  have : CompactSpace ↥(pullback f j : Scheme.{0}) :=
    (quasiCompact_iff_compactSpace (pullback.snd f j ≫ v)).mp inferInstance
  have : IsAffine W := hw
  have hl : Set.range (pullback.fst f j) ⊆ Set.range W.ι := by
    rw [W.range_ι]
    exact hs
  have : (pullback f j).IsQuasiAffine := Scheme.IsQuasiAffine.of_isImmersion
    (IsOpenImmersion.lift W.ι (pullback.fst f j) hl)
  exact quasi_affine ht.flip

end Descent

namespace Parameter

open MvPolynomial

variable {σ : Type} {X Y : Scheme.{0}} [IsIntegral X]

/-- Test the chosen principal open over the generic point by restricting
the coefficients of p to the function field. -/
lemma generic_test (U : X.Opens) [Nonempty U] (D : 𝔸(σ; X).Opens)
    (p : MvPolynomial σ Γ(X, U))
    (hg : PrimeSpectrum.basicOpen (MvPolynomial.map (X.germToFunctionField U).hom p) ≤
      ((AffineSpace.SpecIso σ X.functionField).inv ≫
        AffineSpace.map σ (X.fromSpecStalk (genericPoint X))) ⁻¹ᵁ D)
    (u : 𝔸(σ; U.toScheme))
    (hu : U.ι ((𝔸(σ; U.toScheme) ↘ U.toScheme) u) = genericPoint X)
    (hp : (AffineSpace.SpecIso σ Γ(X, U)).hom (AffineSpace.map σ U.toSpecΓ u) ∈
      PrimeSpectrum.basicOpen p) :
    AffineSpace.map σ U.ι u ∈ D := by
  have hη : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  let δ := U.fromSpecStalkOfMem _ hη
  let c : Spec X.functionField := IsLocalRing.closedPoint X.functionField
  have he : (𝔸(σ; U.toScheme) ↘ U.toScheme) u = δ c := by
    apply U.ι.injective
    rw [hu, ← Scheme.Hom.comp_apply, Scheme.Opens.fromSpecStalkOfMem_ι]
    exact X.fromSpecStalk_closedPoint.symm
  obtain ⟨v, hv, _⟩ := Scheme.exists_preimage_of_isPullback
    (AffineSpace.isPullback_map (n := σ) δ) u c he
  obtain ⟨z, rfl⟩ := (AffineSpace.SpecIso σ X.functionField).inv.surjective v
  let f := X.germToFunctionField U
  have ht : δ ≫ U.toSpecΓ = Spec.map f := U.fromSpecStalkOfMem_toSpecΓ _ hη
  have hc : (AffineSpace.SpecIso σ Γ(X, U)).hom (AffineSpace.map σ U.toSpecΓ u) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := σ) f.hom)) z := by
    rw [← hv, ← Scheme.Hom.comp_apply (AffineSpace.map σ δ) (AffineSpace.map σ U.toSpecΓ),
      ← AffineSpace.map_comp, ht, AffineSpace.map_SpecMap]
    simp only [← Scheme.Hom.comp_apply, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hc] at hp
  have hz := hg (show z ∈ PrimeSpectrum.basicOpen (MvPolynomial.map f.hom p) from hp)
  rw [← hv, ← Scheme.Hom.comp_apply, ← AffineSpace.map_comp, Scheme.Opens.fromSpecStalkOfMem_ι]
  exact hz

end Parameter

namespace Parameter
open MvPolynomial
variable {σ : Type} {X Y S : Scheme.{0}}

lemma slice (R : CommRingCat.{0}) (p : MvPolynomial σ R) (hp : ∃ i, p.coeff i = 1) :
    ∃ (O : Scheme.{0}) (_ : IsAffine O) (j : O ⟶ 𝔸(σ; Spec R)),
      IsOpenImmersion j ∧ Surjective (j ≫ 𝔸(σ; Spec R) ↘ Spec R) ∧
      ∀ o : O, (AffineSpace.SpecIso σ R).hom (j o) ∈ PrimeSpectrum.basicOpen p := by
  let W : (Spec (.of (MvPolynomial σ R))).Opens := PrimeSpectrum.basicOpen p
  have hw : IsAffineOpen W := IsAffineOpen.Spec_basicOpen (R := .of (MvPolynomial σ R)) p
  refine ⟨W, hw, W.ι ≫ (AffineSpace.SpecIso σ R).inv, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, AffineSpace.SpecIso_inv_over]
    refine ⟨fun x => ?_⟩
    obtain ⟨i, hi⟩ := hp
    have hx :=
      (MvPolynomial.mem_image_comap_C_basicOpen p x).mpr
        ⟨i, by
          rw [hi]
          exact fun h => (PrimeSpectrum.isPrime x).ne_top ((Ideal.eq_top_iff_one _).mpr h)⟩
    obtain ⟨a, ha, e⟩ := hx
    exact ⟨⟨a, ha⟩, e⟩
  · intro o
    rw [← Scheme.Hom.comp_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact o.property

lemma factor (U : X.Opens) (t : X ⟶ S) [IsAffine S] :
    ∃ r : Spec Γ(X, U) ⟶ S, U.toSpecΓ ≫ r = U.ι ≫ t := by
  refine ⟨Spec.map ((U.ι ≫ t).appTop ≫ U.topIso.hom) ≫ S.isoSpec.inv, ?_⟩
  rw [Scheme.Opens.toSpecΓ, Spec.map_comp]
  simp only [Category.assoc, ← Spec.map_comp_assoc, Iso.hom_inv_id,
    ← Scheme.toSpecΓ_naturality_assoc, Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]

lemma restrict_range [IsIntegral X] (f : Y ⟶ 𝔸(σ; X)) (W : Y.Opens)
    (D : 𝔸(σ; X).Opens) (hD : f ⁻¹ᵁ D ≤ W)
    (hdense : ∀ L : Set Y, IsOpen L → (∀ y ∈ L, (f ≫ 𝔸(σ; X) ↘ X) y =
      genericPoint X → y ∈ W) → L ⊆ W)
    (U : X.Opens) [Nonempty U] (p : MvPolynomial σ Γ(X, U))
    (hg : PrimeSpectrum.basicOpen (MvPolynomial.map (X.germToFunctionField U).hom p) ≤
      ((AffineSpace.SpecIso σ X.functionField).inv ≫
        AffineSpace.map σ (X.fromSpecStalk (genericPoint X))) ⁻¹ᵁ D)
    {B : Scheme.{0}} (e : B ⟶ 𝔸(σ; U.toScheme)) [IsOpenImmersion e]
    (he : ∀ b : B, (AffineSpace.SpecIso σ Γ(X, U)).hom
      (AffineSpace.map σ U.toSpecΓ (e b)) ∈ PrimeSpectrum.basicOpen p) :
    Set.range (pullback.fst f (e ≫ AffineSpace.map σ U.ι)) ⊆ W := by
  have : IsOpenImmersion (AffineSpace.map σ U.ι) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (AffineSpace.isPullback_map _).flip inferInstance
  let j := e ≫ AffineSpace.map σ U.ι
  apply hdense _ (pullback.fst f j).isOpenEmbedding.isOpen_range
  rintro _ ⟨z, rfl⟩ hz
  rw [← Scheme.Hom.comp_apply, pullback.condition_assoc] at hz
  apply hD
  change f (pullback.fst f j z) ∈ D
  rw [← Scheme.Hom.comp_apply, pullback.condition]
  dsimp only [j] at hz ⊢
  rw [Category.assoc, AffineSpace.map_over] at hz
  exact generic_test U D p hg (e (pullback.snd f j z)) hz (he _)

end Parameter

namespace Parameter

open MvPolynomial
variable {σ : Type} {X S T Y : Scheme.{0}} [IsIntegral X] [TopologicalSpace.NoetherianSpace X]

lemma quasi_affine [IsAffine S] (t : X ⟶ S)
    {f : Y ⟶ 𝔸(σ; X)} {a : Y ⟶ T} {π : T ⟶ 𝔸(σ; S)}
    [IsFinite π] [Surjective π] [Flat (π ≫ 𝔸(σ; S) ↘ S)]
    (H : IsPullback a f π (AffineSpace.map σ t))
    (W : Y.Opens) (hw : IsAffineOpen W) (D : 𝔸(σ; X).Opens) (hD : f ⁻¹ᵁ D ≤ W)
    (hdense : ∀ L : Set Y, IsOpen L → (∀ y ∈ L, (f ≫ 𝔸(σ; X) ↘ X) y =
      genericPoint X → y ∈ W) → L ⊆ W)
    (U : X.Opens) [Nonempty U] (p : MvPolynomial σ Γ(X, U)) (hp : ∃ i, p.coeff i = 1)
    (hg : PrimeSpectrum.basicOpen (MvPolynomial.map (X.germToFunctionField U).hom p) ≤
      ((AffineSpace.SpecIso σ X.functionField).inv ≫
        AffineSpace.map σ (X.fromSpecStalk (genericPoint X))) ⁻¹ᵁ D) :
    U.toScheme.IsQuasiAffine := by
  obtain ⟨O, hO, j, hj, hs, ho⟩ := slice Γ(X, U) p hp
  obtain ⟨r, hr⟩ := factor U t
  let m := AffineSpace.map σ U.toSpecΓ
  let v := pullback.fst m j
  let b := pullback.snd m j
  let c := 𝔸(σ; U.toScheme) ↘ U.toScheme
  let d := 𝔸(σ; Spec Γ(X, U)) ↘ Spec Γ(X, U)
  have h : IsPullback b (v ≫ c) (j ≫ d) U.toSpecΓ :=
    (IsPullback.of_hasPullback m j).flip.paste_vert (AffineSpace.isPullback_map U.toSpecΓ)
  have he : (v ≫ AffineSpace.map σ U.ι) ≫ AffineSpace.map σ t =
      b ≫ j ≫ AffineSpace.map σ r := by
    rw [Category.assoc, ← AffineSpace.map_comp, ← hr, AffineSpace.map_comp]
    exact pullback.condition_assoc _
  have : IsIso U.toSpecΓ.appTop := by rw [U.toSpecΓ_appTop]; infer_instance
  have : IsOpenImmersion (AffineSpace.map σ U.ι) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (AffineSpace.isPullback_map _).flip inferInstance
  have : TopologicalSpace.NoetherianSpace U.toScheme :=
    U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiSeparatedSpace U.toScheme :=
    ⟨fun _ _ _ _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have := Descent.flat_parameter π r j
  refine Descent.restrict_quasi H _ h (j ≫ AffineSpace.map σ r) he W hw
    (restrict_range f W D hD hdense U p hg v ?_)
  intro z
  change (AffineSpace.SpecIso σ Γ(X, U)).hom (m (pullback.fst m j z)) ∈ _
  rw [← Scheme.Hom.comp_apply (pullback.fst m j) m, pullback.condition]
  exact ho _

end Parameter

namespace Parameter

open MvPolynomial
variable {σ k : Type} [Field k] {X Y T : Scheme.{0}}

lemma good_open (f : Y ⟶ 𝔸(σ; X)) [IsFinite f] (W : Y.Opens)
    (h : ∀ x : X, ∃ y ∈ W, (f ≫ 𝔸(σ; X) ↘ X) y = x ∧
      ∀ z : Y, (f ≫ 𝔸(σ; X) ↘ X) z = x → y ⤳ z) :
    ∃ D : 𝔸(σ; X).Opens, (∀ a, a ∈ D ↔ ∀ y : Y, f y = a → y ∈ W) ∧
      ∀ x : X, ∃ a ∈ D, (𝔸(σ; X) ↘ X) a = x := by
  let D : 𝔸(σ; X).Opens := ⟨(f '' (W : Set Y)ᶜ)ᶜ,
    (f.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
  have hd (a) : a ∈ D ↔ ∀ y : Y, f y = a → y ∈ W := by
    exact ⟨fun h y e => Classical.byContradiction fun hw => h ⟨y, hw, e⟩,
      fun h ⟨y, hw, e⟩ => hw (h y e)⟩
  refine ⟨D, hd, fun x => ?_⟩
  obtain ⟨y, hy, he, hs⟩ := h x
  refine ⟨f y, (hd _).mpr ?_, he⟩
  intro z hz
  have hs' : y ⤳ z := hs z (by rw [Scheme.Hom.comp_apply, hz]; exact he)
  have : y = z := (f.isDiscrete_preimage_singleton (f y)).eq_of_specializes hs' rfl hz
  exact this ▸ hy

/-- Projectivity criterion for an affine open in a family with a finite map
to relative affine space. It suffices to control the generic points of the
fibers and the closure of the part of the complement over the generic point. -/
lemma apply_family [IsIntegral X] (t : X ⟶ Spec (.of k)) [IsProper t] [Smooth t]
    {π : T ⟶ 𝔸(σ; Spec (.of k))} [IsFinite π] [Surjective π]
    {a : Y ⟶ T} {q : Y ⟶ X}
    (H : IsPullback a q (π ≫ 𝔸(σ; Spec (.of k)) ↘ Spec (.of k)) t)
    (W : Y.Opens) (hw : IsAffineOpen W)
    (h : ∀ x : X, ∃ y ∈ W, q y = x ∧ ∀ z : Y, q z = x → y ⤳ z)
    (hdense : ∀ L : Set Y, IsOpen L → (∀ y ∈ L, q y = genericPoint X → y ∈ W) → L ⊆ W)
    (hF : ∀ {Z : Scheme.{0}} (m : Z ⟶ Y) (u : Z ⟶ Spec X.functionField),
      IsPullback m u q (X.fromSpecStalk (genericPoint X)) → IsIntegral Z) :
    ProjectiveOver (Over.mk t) := by
  have hX : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian t
  have hX' : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace t
  have : IsNoetherian X := ⟨⟩
  have H' := IsPullback.of_bot' H (AffineSpace.isPullback_map t)
  let f := (AffineSpace.isPullback_map (n := σ) t).lift (a ≫ π) q
    (by rw [Category.assoc, H.w])
  have hf : IsPullback a f π (AffineSpace.map σ t) := H'
  have eq : f ≫ 𝔸(σ; X) ↘ X = q := IsPullback.lift_snd _ _ _ _
  have : IsFinite f := MorphismProperty.of_isPullback (P := @IsFinite) hf inferInstance
  have : Surjective f := MorphismProperty.of_isPullback (P := @Surjective) hf inferInstance
  rw [← eq] at h hdense hF
  obtain ⟨D, hD, hd⟩ := good_open f W h
  obtain ⟨g, hg, hg'⟩ := generic_cut t f W hw D hD hd hF
  refine LinearSystem.embed t g (fun x => ?_) ?_
  · have := Normality.normal_stalk t x
    exact local_content D hd g hg' x
  · intro U hU p hp he
    obtain ⟨b, hb⟩ := he
    have hle : f ⁻¹ᵁ D ≤ W := fun y hy => (hD _).mp hy y rfl
    apply quasi_affine t hf W hw D hle hdense U p hp
    rw [hb, PrimeSpectrum.basicOpen_mul]
    exact inf_le_of_right_le hg

end Parameter

namespace Moving
open MonoidalCategory CartesianMonoidalCategory MonObj

variable {Y A X : Scheme.{0}}

/-- In a geometrically integral fiber the image of its generic point
specializes to every point over the base point. -/
lemma fiber_point (q : A ⟶ X) [GeometricallyIntegral q] (x : X) :
    ∃ a : A, q a = x ∧ ∀ b : A, q b = x → a ⤳ b := by
  let a := genericPoint (q.fiber x)
  refine ⟨q.fiberι x a, ?_, ?_⟩
  · exact (q.range_fiberι x).le ⟨a, rfl⟩
  intro b hb
  obtain ⟨b, rfl⟩ := (q.range_fiberι x).ge hb
  exact (genericPoint_specializes b).map (q.fiberι x).continuous

lemma good_point (q : A ⟶ X) [GeometricallyIntegral q] (l : Y ⟶ A)
    [IsOpenImmersion l] (U : A.Opens)
    (h : ∀ x : X, ∃ a ∈ U, q a = x) (hs : Function.Surjective (l ≫ q)) (x : X) :
    ∃ y ∈ l ⁻¹ᵁ U, (l ≫ q) y = x ∧ ∀ z : Y, (l ≫ q) z = x → y ⤳ z := by
  obtain ⟨a, ha, he⟩ := fiber_point q x
  obtain ⟨u, hu, hux⟩ := h x
  obtain ⟨b, hb⟩ := hs x
  obtain ⟨y, hy⟩ := (he _ hb).mem_open l.isOpenEmbedding.isOpen_range (Set.mem_range_self b)
  subst a
  refine ⟨y, (he _ hux).mem_open U.isOpen hu, ha, fun z hz => ?_⟩
  exact l.isOpenEmbedding.isInducing.specializes_iff.mp (he _ hz)

lemma integral_lift (q : A ⟶ X) [GeometricallyIntegral q] (l : Y ⟶ A)
    [IsOpenImmersion l] (hs : Function.Surjective (l ≫ q))
    {K : Type} [Field K] (δ : Spec (.of K) ⟶ X)
    {Z : Scheme.{0}} (m : Z ⟶ Y) (u : Z ⟶ Spec (.of K)) (H : IsPullback m u (l ≫ q) δ) :
    IsIntegral Z := by
  have : IsIntegral (pullback q δ) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd q δ)
  obtain ⟨c⟩ : Nonempty (Spec (.of K)) := inferInstance
  obtain ⟨y, hy⟩ := hs (δ c)
  obtain ⟨z, _⟩ := Scheme.exists_preimage_of_isPullback H y c hy
  have : Nonempty Z := ⟨z⟩
  have hd := IsPullback.of_bot' H (IsPullback.of_hasPullback q δ)
  have ho := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hd inferInstance
  exact isIntegral_of_isOpenImmersion ((IsPullback.of_hasPullback q δ).lift (m ≫ l) u
    ((Category.assoc m l q).trans H.w))

end Moving

namespace Moving
open MonoidalCategory CartesianMonoidalCategory MonObj
variable {k : Type} [Field k] (X : Over (Spec (.of k)))

/-- The argument of `Curves.open_sample` also works over nonclosed points. -/
lemma open_section (W : Set (X ⊗ X).left) (hW : IsOpen W)
    (v : X.left) :
    IsOpen ((snd X X).left '' (W ∩ (fst X X).left ⁻¹' {v})) := by
  let g := X.left.fromSpecResidueField v
  let V := Over.mk (g ≫ X.hom)
  let i : V ⟶ X := Over.homMk g rfl
  have hi : Set.range i.left = {v} := Scheme.range_fromSpecResidueField ..
  have hu : UniversallyOpen (snd V X).left := by
    change UniversallyOpen (pullback.snd (g ≫ X.hom) X.hom)
    infer_instance
  have hr : Set.range (i ▷ X).left = (fst X X).left ⁻¹' {v} := by
    rw [← hi]
    refine Set.Subset.antisymm ?_ (fun p hp => range_right i X p hp)
    rintro _ ⟨p, rfl⟩
    refine ⟨(fst V X).left p, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Over.fst_left,
      Over.fst_left, Over.whiskerRight_left_fst]
  rw [← hr, ← Set.image_preimage_eq_inter_range, ← Set.image_comp]
  have he : (i ▷ X).left ≫ (snd X X).left = (snd V X).left :=
    Over.whiskerRight_left_snd _
  change IsOpen (((i ▷ X).left ≫ (snd X X).left) '' _)
  rw [he]
  exact (snd V X).left.isOpenMap _ (hW.preimage (i ▷ X).left.continuous)

lemma dense [IsIntegral X.left] {Y : Scheme.{0}} (l : Y ⟶ (X ⊗ X).left)
    [IsOpenImmersion l] (U : X.left.Opens)
    (L : Set Y) (hL : IsOpen L)
    (h : ∀ y ∈ L, (l ≫ (snd X X).left) y = genericPoint X.left →
        y ∈ l ⁻¹ᵁ ((fst X X).left ⁻¹ᵁ U)) :
    L ⊆ l ⁻¹ᵁ ((fst X X).left ⁻¹ᵁ U) := by
  intro y hy
  let v := (fst X X).left (l y)
  have ho := open_section X (l '' L) (l.isOpenMap L hL) v
  have hh := ((genericPoint_spec X.left).mem_open_set_iff ho).mpr
    ⟨(snd X X).left (l y), trivial, l y, ⟨⟨y, hy, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨_, ⟨⟨z, hz, rfl⟩, hv⟩, he⟩ := hh
  change (fst X X).left (l z) = v at hv
  change v ∈ U
  rw [← hv]
  exact h z hz he

end Moving

namespace Moving
open MonoidalCategory CartesianMonoidalCategory MonObj

variable {S : Scheme.{0}} {T X : Over S} [GrpObj X]

lemma twist (X : Over S) [GrpObj X] :
    ∃ e : X ⊗ X ≅ X ⊗ X,
      e.hom ≫ fst _ _ = (fst _ _)⁻¹ * snd _ _ ∧ e.hom ≫ snd _ _ = snd _ _ := by
  let l := lift ((fst X X)⁻¹ * snd X X) (snd X X)
  let r := lift (snd X X * (fst X X)⁻¹) (snd X X)
  have hl : l ≫ r = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [l, r, MonObj.comp_mul, GrpObj.comp_inv]
    · simp [l, r]
  have hr : r ≫ l = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [l, r, MonObj.comp_mul, GrpObj.comp_inv]
    · simp [l, r]
  exact ⟨⟨l, r, hl, hr⟩, lift_fst _ _, lift_snd _ _⟩

/-- The map (a, x) ↦ (a⁻¹x, x) is an open immersion. Its first component
is affine by the shear isomorphism on T × X. -/
lemma moving_chart (i : T ⟶ X) [IsOpenImmersion i.left] [IsAffineHom T.hom] :
    ∃ l : (T ⊗ X).left ⟶ (X ⊗ X).left, IsOpenImmersion l ∧
      l ≫ (snd X X).left = (snd T X).left ∧ IsAffineHom (l ≫ (fst X X).left) := by
  obtain ⟨e, he, he'⟩ := twist X
  obtain ⟨d, _, hd⟩ := shear i
  let l := (i ▷ X) ≫ e.hom
  have h1 : l ≫ fst X X = d.inv ≫ snd T X := by
    simp only [l, Category.assoc, he, hd, MonObj.comp_mul, GrpObj.comp_inv]
    simp
  have h2 : l ≫ snd X X = snd T X := by simp [l, he']
  have : IsOpenImmersion (i ▷ X).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (pb_right i X) inferInstance
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have : IsIso d.inv.left := inferInstanceAs (IsIso ((Over.forget _).map d.inv))
  have : IsAffineHom (snd T X).left :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback T.hom X.hom) inferInstance
  refine ⟨l.left, ?_, congrArg (fun f => f.left) h2, ?_⟩
  · change IsOpenImmersion ((i ▷ X).left ≫ e.hom.left)
    infer_instance
  · change IsAffineHom (l ≫ fst X X).left
    rw [h1]
    change IsAffineHom (d.inv.left ≫ (snd T X).left)
    infer_instance

end Moving

namespace Moving

variable (k : Type) [Field k]

lemma finite_parameters (A : CommRingCat.{0}) [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] :
    ∃ (n : ℕ) (π : Spec A ⟶ 𝔸(Fin n; Spec (.of k))),
      IsFinite π ∧ Surjective π ∧
      π ≫ 𝔸(Fin n; Spec (.of k)) ↘ Spec (.of k) =
        Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
  obtain ⟨n, f, hf, hi⟩ := exists_integral_inj_algHom_of_fg k A
  let P := MvPolynomial (Fin n) k
  let φ : CommRingCat.of P ⟶ A := CommRingCat.ofHom f.toRingHom
  have eq : φ.hom.comp (MvPolynomial.C (σ := Fin n)) = algebraMap k A :=
    RingHom.ext fun x => f.commutes x
  have hft : φ.hom.FiniteType := RingHom.FiniteType.of_comp_finiteType (f := MvPolynomial.C)
    (by rw [eq]; exact RingHom.finiteType_algebraMap.mpr inferInstance)
  have hint : φ.hom.IsIntegral := fun a => hi a
  have : IsFinite (Spec.map φ) := (IsFinite.SpecMap_iff φ).mpr
    (RingHom.finite_iff_isIntegral_and_finiteType.mpr ⟨hint, hft⟩)
  have : Surjective (Spec.map φ) := ⟨hint.comap_surjective hf⟩
  refine ⟨n, Spec.map φ ≫ (AffineSpace.SpecIso (Fin n) (.of k)).inv,
    inferInstance, inferInstance, ?_⟩
  rw [Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext eq)

end Moving

namespace Moving
open MonoidalCategory CartesianMonoidalCategory MonObj
variable {k : Type} [Field k] {T X : Over (Spec (.of k))}

/-- The same affine open T supplies both the parameter space and the open
to be translated. The inverse image of T under (a, x) ↦ a⁻¹x has the
two fiber properties needed for the projectivity criterion. -/
lemma family [GrpObj X] [IsIntegral X.left] [GeometricallyIntegral X.hom]
    [IsAffine T.left] [Nonempty T.left] (i : T ⟶ X) [IsOpenImmersion i.left] :
    ∃ W : (T ⊗ X).left.Opens, IsAffineOpen W ∧
      (∀ x : X.left, ∃ y ∈ W, (snd T X).left y = x ∧
        ∀ z : (T ⊗ X).left, (snd T X).left z = x → y ⤳ z) ∧
      (∀ L : Set (T ⊗ X).left, IsOpen L →
        (∀ y ∈ L, (snd T X).left y = genericPoint X.left → y ∈ W) → L ⊆ W) ∧
      (∀ {Z : Scheme.{0}} (m : Z ⟶ (T ⊗ X).left) (u : Z ⟶ Spec X.left.functionField),
        IsPullback m u (snd T X).left (X.left.fromSpecStalk (genericPoint X.left)) →
        IsIntegral Z) := by
  have : IsAffineHom T.hom := isAffineHom_of_isAffine _
  obtain ⟨l, hl, he, ha⟩ := moving_chart i
  let U := i.left.opensRange
  let q := (snd X X).left
  have : GeometricallyIntegral q :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd X.hom X.hom))
  let V := (fst X X).left ⁻¹ᵁ U
  have hu : IsAffineOpen (l ⁻¹ᵁ V) := (isAffineOpen_opensRange i.left).preimage (l ≫ (fst X X).left)
  obtain ⟨b⟩ : Nonempty T.left := inferInstance
  have hs : Function.Surjective (l ≫ q) := by
    rw [show l ≫ q = _ from he]
    intro x
    obtain ⟨y, _, hy⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := T.hom) (g := X.hom) b x (Subsingleton.elim _ _)
    exact ⟨y, hy⟩
  have hv (x : X.left) : ∃ a ∈ V, q a = x := by
    obtain ⟨a, ha, ha'⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := X.hom) (g := X.hom) (i.left b) x (Subsingleton.elim _ _)
    exact ⟨a, ⟨b, ha.symm⟩, ha'⟩
  rw [← he]
  refine ⟨_, hu, good_point q l V hv hs, dense X l U, ?_⟩
  intro Z m u h
  exact integral_lift q l hs (K := X.left.functionField) _ m u h

end Moving

namespace Moving
open MonoidalCategory CartesianMonoidalCategory MonObj

/-- Projectivity over the ground field, with no restriction on its cardinality. -/
lemma projective {k : Type} [Field k] (X : Over (Spec (.of k)))
    [IsProper X.hom] [GeometricallyIntegral X.hom] [GrpObj X] :
    ProjectiveOver X := by
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have : Smooth X.hom := smooth X
  obtain ⟨A, hA, ak, hft, i, hi, he, _⟩ := chart X
  obtain ⟨n, π, hπ, hs, hπk⟩ := finite_parameters k A
  let T := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))
  let j : T ⟶ X := Over.homMk i he.symm
  have : IsOpenImmersion j.left := hi
  have : IsAffine T.left := inferInstanceAs (IsAffine (Spec A))
  have : Nonempty T.left := inferInstanceAs (Nonempty (Spec A))
  obtain ⟨W, hw, h, hd, hF⟩ := family j
  have H : IsPullback (fst T X).left (snd T X).left
      (π ≫ 𝔸(Fin n; Spec (.of k)) ↘ Spec (.of k)) X.hom := by
    rw [hπk]
    exact IsPullback.of_hasPullback T.hom X.hom
  exact Parameter.apply_family X.hom H W hw h hd hF

end Moving

end
end OMA.WeilProjectivity

theorem mo384850_sol_h1 : OMA.R_mo_384850_R1.H1 := by
  intro k _ _ X _ _ _
  exact OMA.WeilProjectivity.Moving.projective X
end OMAWrapH1

section OMAWrapH2R1

-- Credit: @Qwert-ly

/-!
# Interpolation via a finite projection

First place the marked points in one affine chart by homogeneous prime avoidance.
Project finitely to affine space by Noether normalization. For each projected
point choose a parameter in a finite extension that generates that extension
and avoids the preceding parameters. Interpolation then gives a whole congruence
class of paths through the projected points.

The remaining arithmetic input is Hilbert specialization in this congruence
class. Going down along the finite projection then puts every marked point
above the same prime. The last two inputs concern only curves and properness.
-/

namespace OMA.R_mo_384850_R1_H2_R1

open AlgebraicGeometry CategoryTheory OMA.S_mo_384850
open OMA.R_mo_384850_R1.Curves
open scoped Polynomial

/-- Polynomial Hilbert specialization with prescribed congruences. In a finite
dominant cover of affine space, specialize the coordinates along a polynomial
path so the generic point of its image has just one prime above it and that
prime defines a geometrically irreducible variety. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (d : ℕ), 2 ≤ d →
    ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
      [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A)))]
      (f : MvPolynomial (Fin d) k →ₐ[k] A), Function.Injective f → f.toRingHom.IsIntegral →
    ∀ (b : Fin d → k[X]) (m : k[X]), m ≠ 0 →
      ∃ u : Fin d → k[X],
        let g := (MvPolynomial.aeval (R := k) (fun i => b i + m * u i)).toRingHom
        g.IsIntegral ∧ ∃ P : Ideal A, P.IsPrime ∧ P.comap f.toRingHom = RingHom.ker g ∧
          (∀ Q : Ideal A, Q.IsPrime → Q.comap f.toRingHom = RingHom.ker g → Q = P) ∧
          GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k (A ⧸ P))))

/-- Existence of a smooth projective model of a geometrically irreducible
affine integral curve over a finite field. Only dominance on an open is needed. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (A : Type) [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A]
    [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A)))],
    ringKrullDim A = 1 →
    ∃ (C : Over (Spec (.of k))), IsSmoothProjectiveCurve C ∧
      ∃ (U : Scheme.{0}) (j : U ⟶ C.left) (p : U ⟶ Spec (.of A)),
        IsOpenImmersion j ∧ IsDominant p ∧
        p ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = j ≫ C.hom

/-- Extension of a map from an open of a smooth projective curve to a proper target. -/
def H3 : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (C X : Over (Spec (.of k))) [IsProper X.hom],
    IsSmoothProjectiveCurve C →
    ∀ (U : Scheme.{0}) [Nonempty U] (j : U ⟶ C.left) [IsOpenImmersion j] (p : U ⟶ X.left),
      p ≫ X.hom = j ≫ C.hom → ∃ i : C ⟶ X, j ≫ i.left = p

section Avoidance

open TopologicalSpace
variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

lemma positive_basic {U : (Proj 𝒜).Opens} {x : Proj 𝒜} (hx : x ∈ U) :
    ∃ (d : ℕ) (f : A), 0 < d ∧ f ∈ 𝒜 d ∧ x ∈ Proj.basicOpen 𝒜 f ∧
      Proj.basicOpen 𝒜 f ≤ U := by
  classical
  obtain ⟨_,⟨a,rfl⟩,ha,hle⟩ := Opens.isBasis_iff_nbhd.mp (Proj.isBasis_basicOpen 𝒜) hx
  rw [Proj.basicOpen_eq_iSup_proj] at ha hle
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ha
  have hex : ∃ (j : ℕ) (b : A), 0 < j ∧ b ∈ 𝒜 j ∧ x ∈ Proj.basicOpen 𝒜 b := by
    by_contra! he
    apply x.not_irrelevant_le
    intro b hb
    change b ∈ x.asHomogeneousIdeal.toIdeal
    rw [← DirectSum.sum_support_decompose 𝒜 b]
    refine Ideal.sum_mem _ fun j _ => ?_
    by_cases hj : j = 0
    · subst j
      convert! Ideal.zero_mem _
    · by_contra h
      exact he j _ (Nat.pos_of_ne_zero hj) (((DirectSum.decompose 𝒜) b j).property) h
  obtain ⟨j,b,hj,hb,hx'⟩ := hex
  refine ⟨i+j, GradedRing.proj 𝒜 i a * b, by omega,
    SetLike.mul_mem_graded (((DirectSum.decompose 𝒜) a i).property) hb, ?_, ?_⟩
  · rw [Proj.basicOpen_mul]
    exact ⟨hi,hx'⟩
  · exact (Proj.basicOpen_mul 𝒜 _ _).le.trans (inf_le_left.trans ((le_iSup _ i).trans hle))

lemma avoid_finite (s : Set (Proj 𝒜)) (hs : s.Finite) (hc : s ⊆ closedPoints (Proj 𝒜)) :
    ∃ (d : ℕ) (f : A), 0 < d ∧ f ∈ 𝒜 d ∧ s ⊆ Proj.basicOpen 𝒜 f := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1,0,by decide,zero_mem _,Set.empty_subset _⟩
  | @insert x s hx hs ih =>
    have hcs : s ⊆ closedPoints (Proj 𝒜) := (Set.subset_insert _ _).trans hc
    obtain ⟨d,f,hd,hf,hsf⟩ := ih hcs
    by_cases hxf : x ∈ Proj.basicOpen 𝒜 f
    · exact ⟨d,f,hd,hf,Set.insert_subset hxf hsf⟩
    have hclosed : IsClosed s := by
      rw [← Set.biUnion_of_singleton s]
      exact hs.isClosed_biUnion fun y hy => hcs hy
    obtain ⟨e,g,he,hg,hxg,hsg⟩ := positive_basic 𝒜 (U := ⟨sᶜ,hclosed.isOpen_compl⟩) hx
    have hp : f ^ e ∈ 𝒜 (e*d) := by simpa using SetLike.pow_mem_graded e hf
    have hq : g ^ d ∈ 𝒜 (e*d) := by simpa [mul_comm] using SetLike.pow_mem_graded d hg
    refine ⟨e*d, f ^ e + g ^ d, Nat.mul_pos he hd, add_mem hp hq, ?_⟩
    rintro y (rfl | hy) h
    · apply (show y ∈ Proj.basicOpen 𝒜 (g ^ d) by rwa [Proj.basicOpen_pow _ _ _ hd])
      have hm : f ^ e ∈ y.asHomogeneousIdeal.toIdeal := by
        by_contra hn
        apply hxf
        rw [← Proj.basicOpen_pow 𝒜 f e he]
        exact hn
      simpa using y.asHomogeneousIdeal.toIdeal.sub_mem h hm
    · apply (show y ∈ Proj.basicOpen 𝒜 (f ^ e) by
        rw [Proj.basicOpen_pow _ _ _ he]
        exact hsf hy)
      have hm : g ^ d ∈ y.asHomogeneousIdeal.toIdeal := by
        by_contra hn
        apply hsg (show y ∈ Proj.basicOpen 𝒜 g by
          rw [← Proj.basicOpen_pow 𝒜 g d hd]
          exact hn) hy
      simpa using y.asHomogeneousIdeal.toIdeal.sub_mem h hm

end Avoidance

variable {k : Type} [Field k]

lemma common_chart (X : Over (Spec (.of k))) (hp : ProjectiveOver X)
    (s : Set X.left) (hs : s.Finite) (hc : s ⊆ closedPoints X.left) :
    ∃ (A : CommRingCat.{0}) (i : Spec A ⟶ X.left), IsOpenImmersion i ∧ s ⊆ Set.range i := by
  obtain ⟨n,j,hj,-⟩ := hp
  let := MvPolynomial.gradedAlgebra (σ := Fin (n+1)) (R := k)
  have h : j '' s ⊆ closedPoints (projectiveSpace k n) := by
    rintro _ ⟨x,hx,rfl⟩
    simpa using j.isClosedMap _ (show IsClosed {x} from hc hx)
  obtain ⟨d,f,hd,hf,hsub⟩ := avoid_finite (projectiveGrading k n) _ (hs.image j) h
  let U : (projectiveSpace k n).Opens := Proj.basicOpen (projectiveGrading k n) f
  have hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ f hf hd
  have hu := hU.preimage j
  refine ⟨_,hu.fromSpec,inferInstance,?_⟩
  rw [hu.range_fromSpec]
  exact fun x hx => hsub ⟨x,hx,rfl⟩

section Interpolation

variable [Finite k] {d : ℕ}

lemma finite_adjoin (s : Set (AlgebraicClosure k)) (hs : s.Finite) :
    Finite (IntermediateField.adjoin k s) := by
  have := hs.to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := k) (S := s)
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  exact Module.finite_of_finite k

lemma extension (v : Fin d → AlgebraicClosure k) (m : k[X]) (hm : m ≠ 0) :
    ∃ (E : IntermediateField k (AlgebraicClosure k)) (a : E),
      (∀ i, v i ∈ E) ∧ Polynomial.aeval a m ≠ 0 ∧
        Function.Surjective (Polynomial.aeval (R := k) a) := by
  let L := AlgebraicClosure k
  let r := m.map (algebraMap k L)
  have hr : r ≠ 0 := Polynomial.map_ne_zero hm
  let S := {z : L | r.IsRoot z}
  have hs : S.Finite := Polynomial.finite_setOfPred_isRoot hr
  let K := IntermediateField.adjoin k S
  have : Finite K := finite_adjoin S hs
  obtain ⟨y,hy⟩ := (Set.finite_coe_iff.mp (show Finite (K : Set L) from this)).exists_notMem
  let T := insert y (Set.range v)
  let E := IntermediateField.adjoin k T
  have : Finite E := finite_adjoin T ((Set.finite_range v).insert y)
  obtain ⟨a,ha⟩ := Field.exists_primitive_element_of_finite_top k E
  have sur : Function.Surjective (Polynomial.aeval (R := k) a) := by
    intro b
    change b ∈ (Polynomial.aeval (R := k) a).range
    rw [← Algebra.adjoin_singleton_eq_range_aeval,
      ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic (R := k) a), ha]
    trivial
  refine ⟨E,a,fun i => IntermediateField.subset_adjoin k T (Set.mem_insert_of_mem _ ⟨i,rfl⟩),
    ?_,sur⟩
  intro h
  have har : E.val a ∈ S := by
    change Polynomial.eval (E.val a) (m.map (algebraMap k L)) = 0
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, h, map_zero]
  have hak : E.val a ∈ K := IntermediateField.subset_adjoin k S har
  obtain ⟨p,hp⟩ := sur ⟨y,IntermediateField.subset_adjoin k T (Set.mem_insert _ _)⟩
  apply hy
  have he : Polynomial.aeval (E.val a) p = y := by
    rw [Polynomial.aeval_algHom_apply, hp]
    rfl
  rw [← he]
  change Polynomial.aeval (K.val ⟨_,hak⟩) p ∈ K
  rw [Polynomial.aeval_algHom_apply]
  exact Subtype.property _

lemma interpolate (s : Set (Fin d → AlgebraicClosure k)) (hs : s.Finite) :
    ∃ (b : Fin d → k[X]) (m : k[X]), m ≠ 0 ∧
      ∀ (u : Fin d → k[X]) (v : Fin d → AlgebraicClosure k), v ∈ s →
        ∃ a : AlgebraicClosure k, ∀ i, Polynomial.aeval a (b i + m * u i) = v i := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0,1,one_ne_zero,fun _ _ h => h.elim⟩
  | @insert v s _ _ ih =>
    obtain ⟨b,m,hm,hb⟩ := ih
    obtain ⟨E,a,hv,hne,sur⟩ := extension v m hm
    let w (i : Fin d) : E := ⟨v i,hv i⟩
    choose c hc using fun i => sur ((w i - Polynomial.aeval a (b i)) / Polynomial.aeval a m)
    let p := minpoly k a
    have hp : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)
    refine ⟨fun i => b i + m * c i, m * p, mul_ne_zero hm hp, ?_⟩
    rintro u z (hz | hz)
    · subst z
      refine ⟨E.val a, fun i => ?_⟩
      rw [Polynomial.aeval_algHom_apply]
      change E.val _ = E.val (w i)
      apply congrArg E.val
      rw [map_add, map_add, map_mul, hc i, map_mul, map_mul, minpoly.aeval,
        mul_zero, zero_mul, add_zero, mul_div_cancel₀ _ hne, add_sub_cancel]
    · obtain ⟨a,ha⟩ := hb (fun i => c i + p * u i) z hz
      refine ⟨a, fun i => ?_⟩
      rw [add_assoc, mul_assoc, ← mul_add]
      exact ha i

end Interpolation

section Projection

variable {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] {d : ℕ}

lemma geometric_point (x : PrimeSpectrum A) (hx : IsClosed {x}) :
    ∃ φ : A →ₐ[k] AlgebraicClosure k, RingHom.ker φ = x.asIdeal := by
  have : x.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx
  let := Ideal.Quotient.field x.asIdeal
  have : Module.Finite k (A ⧸ x.asIdeal) := finite_of_finite_type_of_isJacobsonRing k _
  let e : (A ⧸ x.asIdeal) →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  refine ⟨e.comp (Ideal.Quotient.mkₐ k x.asIdeal),?_⟩
  ext a
  rw [RingHom.mem_ker, AlgHom.comp_apply, ← map_zero e, (show Function.Injective e from e.injective).eq_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

lemma congruences [Finite k] (f : MvPolynomial (Fin d) k →ₐ[k] A)
    (s : Set (PrimeSpectrum A)) (hs : s.Finite) (hc : s ⊆ closedPoints (PrimeSpectrum A)) :
    ∃ (b : Fin d → k[X]) (m : k[X]), m ≠ 0 ∧
      ∀ (u : Fin d → k[X]) (x : PrimeSpectrum A), x ∈ s →
        RingHom.ker (MvPolynomial.aeval (R := k) (fun i => b i + m * u i)).toRingHom ≤
          x.asIdeal.comap f.toRingHom := by
  have := hs.to_subtype
  choose φ hφ using fun x : s => geometric_point (k := k) x.val (hc x.property)
  let v (x : s) (i : Fin d) := φ x (f (MvPolynomial.X i))
  obtain ⟨b,m,hm,hb⟩ := interpolate _ (Set.finite_range v)
  refine ⟨b,m,hm,?_⟩
  intro u x hx
  let y : s := ⟨x,hx⟩
  obtain ⟨a,ha⟩ := hb u (v y) ⟨y,rfl⟩
  let g := MvPolynomial.aeval (R := k) (fun i => b i + m * u i)
  have he : (Polynomial.aeval a).comp g = (φ y).comp f := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, show g (MvPolynomial.X i) = _ from MvPolynomial.aeval_X _ i]
    exact ha i
  intro z hz
  change f z ∈ y.val.asIdeal
  rw [← hφ y, RingHom.mem_ker, ← AlgHom.comp_apply, ← he, AlgHom.comp_apply,
    show g z = 0 from hz, map_zero]

lemma kernel_dim {R : Type} [CommRing R] (g : R →+* k[X]) (hg : g.IsIntegral) :
    ringKrullDim (R ⧸ RingHom.ker g) = 1 := by
  let := g.toAlgebra
  let := g.kerLift.toAlgebra
  have : Algebra.IsIntegral R k[X] := ⟨hg⟩
  have : IsScalarTower R (R ⧸ RingHom.ker g) k[X] :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral (R ⧸ RingHom.ker g) k[X] := Algebra.IsIntegral.tower_top R
  rw [← Ruling.integral_dim (A := R ⧸ RingHom.ker g) (B := k[X]) g.kerLift_injective,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

lemma lift_unique {R B : Type} [CommRing R] [CommRing B] [IsDomain B]
    [IsIntegrallyClosed R] [Algebra R B] [FaithfulSMul R B] [Algebra.IsIntegral R B]
    {p : Ideal R} [p.IsPrime] {P : Ideal B}
    (hu : ∀ Q : Ideal B, Q.IsPrime → Q.comap (algebraMap R B) = p → Q = P)
    (x : PrimeSpectrum B) (hx : p ≤ x.asIdeal.comap (algebraMap R B)) : P ≤ x.asIdeal := by
  have : x.asIdeal.LiesOver (x.asIdeal.comap (algebraMap R B)) := ⟨rfl⟩
  obtain ⟨Q,hQ,hp,hq⟩ := Ideal.exists_ideal_le_liesOver_of_le x.asIdeal hx
  rwa [← hu Q hp (Ideal.over_def Q p).symm]

lemma affine_curve [Finite k] [IsDomain A]
    [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A)))]
    (h : H1) (n : ℕ) (hn : 2 ≤ n) (hd : ringKrullDim A = n)
    (s : Set (PrimeSpectrum A)) (hs : s.Finite) (hc : s ⊆ closedPoints (PrimeSpectrum A)) :
    ∃ P : Ideal A, P.IsPrime ∧ ringKrullDim (A ⧸ P) = 1 ∧
      GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k (A ⧸ P)))) ∧
      ∀ x ∈ s, P ≤ x.asIdeal := by
  obtain ⟨d,f,hf,hi⟩ := exists_integral_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin d) k
  let : Algebra R A := f.toRingHom.toAlgebra
  have : Algebra.IsIntegral R A := ⟨fun x => hi x⟩
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hf
  have he : d = n := by
    rw [Ruling.integral_dim (A := R) (B := A) hf] at hd
    simp [R,MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at hd
    exact_mod_cast hd
  obtain ⟨b,m,hm,hb⟩ := congruences f s hs hc
  obtain ⟨u,hg,P,hp,hP,hu,hgeom⟩ := h k d (he.symm ▸ hn) A f hf hi b m hm
  have : (RingHom.ker (MvPolynomial.aeval (R := k) (fun i => b i + m * u i)).toRingHom).IsPrime :=
    RingHom.ker_isPrime _
  refine ⟨P,hp,?_,hgeom,fun x hx => lift_unique (R := R) hu x (hb u x hx)⟩
  rw [Ruling.integral_dim (A := R ⧸ P.comap (algebraMap R A)) (B := A ⧸ P)
    Ideal.algebraMap_quotient_injective]
  change ringKrullDim (R ⧸ P.comap f.toRingHom) = 1
  rw [hP]
  exact kernel_dim _ hg

end Projection

section Models

variable [Finite k] {A : Type} [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

lemma cover_affine (h₂ : H2) (h₃ : H3)
    [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A)))]
    (hd : ringKrullDim A = 1) (X : Over (Spec (.of k))) [IsProper X.hom]
    (a : Spec (.of A) ⟶ X.left) (ha : a ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    ∃ (C : Over (Spec (.of k))), IsSmoothProjectiveCurve C ∧
      ∃ i : C ⟶ X, Set.range a ⊆ Set.range i.left := by
  obtain ⟨C,hC,U,j,p,hj,hp,he⟩ := h₂ k A hd
  have : Nonempty U := p.denseRange.nonempty
  obtain ⟨i,hi⟩ := h₃ k C X hC U j (p ≫ a) (by rw [Category.assoc,ha,he])
  have : IsProper (i.left ≫ X.hom) := by rw [Over.w]; exact proper hC.2.1
  have := IsProper.of_comp i.left X.hom
  have hall : closure (Set.range p) ⊆ a ⁻¹' Set.range i.left := by
    refine closure_minimal ?_ (i.left.isClosedMap.isClosed_range.preimage a.continuous)
    rintro _ ⟨x,rfl⟩
    exact ⟨j x,congrArg (fun f : U ⟶ X.left => f x) hi⟩
  refine ⟨C,hC,i,?_⟩
  rintro _ ⟨y,rfl⟩
  exact hall (p.denseRange y)

omit [IsDomain A] [Algebra.FiniteType k A] [Algebra k A] [Finite k] in
lemma quotient_range (P : Ideal A) (x : PrimeSpectrum A) (h : P ≤ x.asIdeal) :
    x ∈ Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P))) := by
  let q := Ideal.Quotient.mk P
  have hs : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hk : RingHom.ker q ≤ x.asIdeal := by rwa [Ideal.mk_ker]
  refine ⟨(⟨x.asIdeal.map q, Ideal.map_isPrime_of_surjective hs hk⟩ : PrimeSpectrum (A ⧸ P)),?_⟩
  apply PrimeSpectrum.ext
  change (x.asIdeal.map q).comap q = x.asIdeal
  exact (x.asIdeal.comap_map_of_surjective _ hs).trans (sup_eq_left.mpr hk)

lemma solve_chart (h₁ : H1) (h₂ : H2) (h₃ : H3)
    [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A)))]
    (n : ℕ) (hn : 2 ≤ n) (hd : ringKrullDim A = n)
    (X : Over (Spec (.of k))) [IsProper X.hom]
    (a : Spec (.of A) ⟶ X.left) [IsOpenImmersion a]
    (ha : a ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (s : Set X.left) (hs : s.Finite) (hc : s ⊆ closedPoints X.left) (hs' : s ⊆ Set.range a) :
    ∃ (C : Over (Spec (.of k))), IsSmoothProjectiveCurve C ∧
      ∃ i : C ⟶ X, s ⊆ Set.range i.left := by
  have ht : (a ⁻¹' s).Finite := hs.preimage a.isOpenEmbedding.injective.injOn
  have htc : a ⁻¹' s ⊆ closedPoints (Spec (.of A)) := by
    intro x hx
    have h : IsClosed {a x} := hc hx
    have he : a ⁻¹' {a x} = {x} := Set.ext fun _ => a.isOpenEmbedding.injective.eq_iff
    change IsClosed {x}
    rw [← he]
    exact h.preimage a.continuous
  obtain ⟨P,hP,hdim,hg,hsub⟩ := affine_curve (A := A) (k := k) h₁ n hn hd _ ht htc
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P))
  have he : (q ≫ a) ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k (A ⧸ P))) := by
    rw [Category.assoc,ha,← Spec.map_comp]
    rfl
  obtain ⟨C,hC,i,hi⟩ := cover_affine (A := A ⧸ P) h₂ h₃ hdim X (q ≫ a) he
  refine ⟨C,hC,i,Set.Subset.trans ?_ hi⟩
  intro x hx
  obtain ⟨y,rfl⟩ := hs' hx
  obtain ⟨z,hz⟩ := quotient_range P y (hsub y hx)
  exact ⟨z,congrArg a hz⟩

end Models

lemma pass_to_chart [Finite k] (h₁ : H1) (h₂ : H2) (h₃ : H3)
    (X : Over (Spec (.of k))) [Smooth X.hom] [GeometricallyIntegral X.hom]
    [IsProper X.hom] (n : ℕ) (hn : 2 ≤ n) (hd : topologicalKrullDim X.left = n)
    (s : Set X.left) (hs : s.Finite) (hc : s ⊆ closedPoints X.left)
    (A : CommRingCat.{0}) (a : Spec A ⟶ X.left) [IsOpenImmersion a]
    [Nonempty (Spec A)] (ha : s ⊆ Set.range a) :
    ∃ (C : Over (Spec (.of k))), IsSmoothProjectiveCurve C ∧
      ∃ i : C ⟶ X, s ⊆ Set.range i.left := by
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have : IsDomain A := (affine_isIntegral_iff A).mp (isIntegral_of_isOpenImmersion a)
  let g := Spec.preimage (a ≫ X.hom)
  let := g.hom.toAlgebra
  have hft : LocallyOfFiniteType (Spec.map g) := by
    rw [Spec.map_preimage]
    infer_instance
  have : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.Spec_iff.mp hft)
  have hgeom : GeometricallyIrreducible (Spec.map g) := by
    rw [Spec.map_preimage]
    infer_instance
  have : GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A))) := hgeom
  exact solve_chart (A := A) h₁ h₂ h₃ n hn ((Ruling.chart_dim X.hom a).symm.trans hd)
    X a (Spec.map_preimage _).symm s hs hc ha

lemma dimension_one (X : Over (Spec (.of k))) [Smooth X.hom] [GeometricallyIntegral X.hom]
    (hp : ProjectiveOver X) (hd : topologicalKrullDim X.left = 1) (s : Set X.left) :
    ∃ (C : Over (Spec (.of k))), IsSmoothProjectiveCurve C ∧
      ∃ i : C ⟶ X, s ⊆ Set.range i.left := by
  refine ⟨X,⟨inferInstance,hp,inferInstance,hd⟩,𝟙 X,?_⟩
  exact fun x _ => ⟨x,rfl⟩

theorem main : H1 → H2 → H3 → OMA.R_mo_384850_R1.H2 := by
  intro h₁ h₂ h₃ k _ _ X _ _ hp n hn hd s hs hc
  by_cases he : n = 1
  · subst n
    exact dimension_one X hp (by simpa using hd) s
  have := proper hp
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨x,_,hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X.left))
    isOpen_univ.isLocallyClosed
  obtain ⟨A,a,ha,hsub⟩ := common_chart X hp (insert x s) (hs.insert x) (Set.insert_subset hx hc)
  obtain ⟨y,-⟩ := hsub (Set.mem_insert x s)
  have : Nonempty (Spec A) := ⟨y⟩
  exact pass_to_chart h₁ h₂ h₃ X n (by omega) hd s hs hc A a ((Set.subset_insert _ _).trans hsub)

end OMA.R_mo_384850_R1_H2_R1
end OMAWrapH2R1

section OMAWrapH2R1H1

-- Credit: @Qwert-ly

noncomputable section
open Classical Polynomial Filter
open scoped nonZeroDivisors TensorProduct
namespace PathSpecialization

variable {L σ : Type} [Field L]

abbrev Forms (σ L : Type) [Field L] := MvPolynomial σ L
def PathField (L : Type) [Field L] : Type := FractionRing L[X]

namespace PathField
noncomputable instance instCommRing (L : Type) [Field L] : CommRing (PathField L) :=
  inferInstanceAs (CommRing (FractionRing L[X]))
noncomputable instance instField (L : Type) [Field L] : Field (PathField L) :=
  inferInstanceAs (Field (FractionRing L[X]))
noncomputable instance instAlgebra (L : Type) [Field L] : Algebra L[X] (PathField L) :=
  inferInstanceAs (Algebra L[X] (FractionRing L[X]))
noncomputable instance instIsFractionRing (L : Type) [Field L] :
    IsFractionRing L[X] (PathField L) :=
  inferInstanceAs (IsFractionRing L[X] (FractionRing L[X]))
noncomputable instance instAlgebraBase (L : Type) [Field L] : Algebra L (PathField L) :=
  ((algebraMap L[X] (PathField L)).comp Polynomial.C).toAlgebra
noncomputable instance instScalarTower (L : Type) [Field L] :
    IsScalarTower L L[X] (PathField L) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
end PathField

abbrev inc (L : Type) [Field L] := algebraMap L[X] (PathField L)

section Detection

lemma finiteTests {K V ι : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : ι → V →ₗ[K] K) :
    ∃ s : Finset ι, ∀ x : V, (∀ i ∈ s, f i x = 0) → ∀ i, f i x = 0 := by
  let W (s : Finset ι) : Submodule K V := ⨅ i ∈ s, LinearMap.ker (f i)
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := wellFounded_lt.has_min (Set.range W) (Set.range_nonempty W)
  refine ⟨s,fun x hx i => ?_⟩
  have hle : W (insert i s) ≤ W s :=
    le_iInf₂ fun j hj => iInf₂_le j (Finset.mem_insert_of_mem hj)
  have he : W s ≤ W (insert i s) := by
    by_contra hn
    exact hs _ ⟨insert i s,rfl⟩ (lt_of_le_not_ge hle hn)
  have h : x ∈ W (insert i s) := he (by simpa [W,Submodule.mem_iInf] using hx)
  exact (iInf₂_le i (Finset.mem_insert_self i s) : W (insert i s) ≤ LinearMap.ker (f i)) h

lemma detect [Finite σ] (u : σ → Set (PathField L)) (hu : ∀ i, (u i).Infinite) (m : ℕ) :
    ∃ s : Finset (Set.pi Set.univ u), ∀ P : Forms σ (PathField L), P.totalDegree ≤ m →
      (∀ a ∈ s, MvPolynomial.eval a.val P = 0) → P = 0 := by
  let V := MvPolynomial.restrictTotalDegree σ (PathField L) m
  let f : Set.pi Set.univ u → V →ₗ[PathField L] PathField L := fun a =>
    (MvPolynomial.aeval (R := PathField L) a.val).toLinearMap.comp V.subtype
  obtain ⟨s,hs⟩ := finiteTests (K := PathField L) (V := V) f
  refine ⟨s,fun P hp h => ?_⟩
  have hv : P ∈ V := (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hp
  apply MvPolynomial.funext_set u hu
  intro a ha
  rw [map_zero]
  exact hs ⟨P,hv⟩ h ⟨a,ha⟩

lemma clearRow {ι : Type} [Fintype ι] (f : (ι → PathField L) →ₗ[PathField L] PathField L) :
    ∃ w : ι → L[X], ∀ y : ι → L[X],
      f (inc L ∘ y) = 0 ↔ ∑ i, w i * y i = 0 := by
  let e (i : ι) : ι → PathField L := Pi.single i 1
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite L[X]⁰ (fun i => f (e i))
  change ∀ i, ∃ a : L[X], inc L a = b.val • f (e i) at hb
  choose w hw using hb
  refine ⟨w,fun y => ?_⟩
  have h : inc L ∘ y = ∑ i, inc L (y i) • e i := by
    funext j
    simp [Finset.sum_apply,e,Pi.single_apply,Algebra.algebraMap_eq_smul_one]
  have hn := IsFractionRing.injective L[X] (PathField L)
  have hb' : inc L b.val ≠ 0 := fun h => nonZeroDivisors.coe_ne_zero b (hn (h.trans (map_zero _).symm))
  have he : inc L (∑ i, w i * y i) = inc L b.val * f (inc L ∘ y) := by
    rw [h,map_sum,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,map_smul,hw i,Algebra.smul_def,smul_eq_mul]
    ring
  constructor
  · intro hfy
    exact hn (by rw [map_zero,he,hfy,mul_zero])
  · intro hy
    exact (mul_eq_zero.mp (he.symm.trans (by rw [hy,map_zero]))).resolve_left hb'

lemma recover {ι : Type} [Fintype ι] (V : Submodule (PathField L) (ι → PathField L))
    (π : L[X]) (hπ : π.natDegree = 1) (B C : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ y z : ι → L[X], (inc L ∘ z) ∈ V →
      (∀ i, (y i).natDegree ≤ B*N+C) →
      (∀ i, π ^ ((B+1)*N) ∣ y i - z i) → (inc L ∘ y) ∈ V := by
  obtain ⟨s,hs⟩ := finiteTests (K := PathField L)
    (fun f : V.dualAnnihilator => f.val)
  have aux (f : V.dualAnnihilator) :
      ∀ᶠ N : ℕ in atTop, ∀ y z : ι → L[X], (inc L ∘ z) ∈ V →
        (∀ i, (y i).natDegree ≤ B*N+C) →
        (∀ i, π ^ ((B+1)*N) ∣ y i - z i) → f.val (inc L ∘ y) = 0 := by
    obtain ⟨w,hw⟩ := clearRow f.val
    filter_upwards [eventually_gt_atTop (C + Finset.univ.sup fun i => (w i).natDegree)]
      with N hN y z hz hy hd
    rw [hw]
    have h0 := (hw z).mp ((Submodule.mem_dualAnnihilator _).mp f.property _ hz)
    have hdiv : π ^ ((B+1)*N) ∣ ∑ i, w i * y i := by
      rw [← sub_zero (∑ i, w i * y i), ← h0, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun i _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (hd i) _
    by_contra hn
    have hle := natDegree_le_of_dvd hdiv hn
    rw [natDegree_pow,hπ,mul_one,add_mul,one_mul] at hle
    have hlt : (∑ i, w i * y i).natDegree ≤
        Finset.univ.sup (fun i => (w i).natDegree) + (B*N+C) :=
      natDegree_sum_le_of_forall_le _ _ fun i hi =>
        natDegree_mul_le.trans (Nat.add_le_add (Finset.le_sup (f := fun i => (w i).natDegree) hi) (hy i))
    omega
  filter_upwards [eventually_all_finset s |>.mpr (fun f _ => aux f)] with N h y z hz hy hd
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro f hf
  exact hs _ (fun i hi => h i hi y z hz hy hd) ⟨f,hf⟩

end Detection


section Degree

lemma complexity (p : Forms σ L) : ∃ b : ℕ, ∀ (T : Type) [CommRing T] (g : Forms σ L →+* T)
      (v : T → ℕ), (∀ x y, v (x+y) ≤ max (v x) (v y)) →
      (∀ x y, v (x*y) ≤ v x + v y) → (∀ a, v (g (MvPolynomial.C a)) = 0) →
      ∀ n : ℕ, (∀ i, v (g (MvPolynomial.X i)) ≤ n) → v (g p) ≤ b*n := by
  induction p using MvPolynomial.induction_on with
    | C a => exact ⟨0,fun T _ g v _ _ h n _ => by simp [h]⟩
    | add p q hp hq =>
      obtain ⟨a,ha⟩ := hp
      obtain ⟨b,hb⟩ := hq
      refine ⟨max a b,fun T _ g v u w h n e => ?_⟩
      rw [map_add,max_mul]
      exact (u _ _).trans (max_le_max (ha T g v u w h n e) (hb T g v u w h n e))
    | mul_X p i hp =>
      obtain ⟨a,ha⟩ := hp
      refine ⟨a+1,fun T _ g v u w h n e => ?_⟩
      rw [map_mul,add_mul,one_mul]
      exact (w _ _).trans (Nat.add_le_add (ha T g v u w h n e) (e i))

def cost (p : Forms σ L) := (complexity p).choose

def width (F : (Forms σ L)[X]) :=
  (Finset.range (F.natDegree+1)).sup fun i => cost (F.coeff i)

lemma coeff_bound {S : Type} [CommRing S] (δ : S → ℕ)
    (hadd : ∀ x y, δ (x+y) ≤ max (δ x) (δ y))
    (hmul : ∀ x y, δ (x*y) ≤ δ x + δ y)
    (f : Forms σ L →+* S) (hc : ∀ a, δ (f (MvPolynomial.C a)) = 0)
    (d : ℕ) (hx : ∀ i, δ (f (MvPolynomial.X i)) ≤ d) (F : (Forms σ L)[X])
    (i : ℕ) (hi : i ≤ F.natDegree) :
    δ ((F.map f).coeff i) ≤ width F * d := by
  rw [coeff_map]
  exact ((complexity _).choose_spec S f δ hadd hmul hc d hx).trans
    (Nat.mul_le_mul_right d (Finset.le_sup (f := fun i => cost (F.coeff i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))))

lemma root_bound (F : (Forms σ L)[X]) (hm : F.Monic)
    (w : σ → L[X]) (d : ℕ) (hd : ∀ i, (w i).natDegree ≤ d)
    (y : L[X]) (hy : (F.map (MvPolynomial.aeval w).toRingHom).eval y = 0) :
    y.natDegree ≤ width F * d := by
  let f := (MvPolynomial.aeval (R := L) w).toRingHom
  let G := F.map f
  have hg : G.Monic := hm.map _
  change G.eval y = 0 at hy
  by_contra! h
  have hp : 0 < G.natDegree := natDegree_pos_of_monic_of_aeval_eq_zero hg
    (by simpa [coe_aeval_eq_eval] using hy : aeval y G = 0)
  rw [eval_eq_sum_range,Finset.sum_range_succ,hg.coeff_natDegree,one_mul,
    add_eq_zero_iff_eq_neg] at hy
  have he := congrArg natDegree hy
  rw [natDegree_neg,natDegree_pow] at he
  have hc : ∀ a : L, (f (MvPolynomial.C a)).natDegree = 0 := by
    intro a
    have h : f (MvPolynomial.C a) = Polynomial.C a := by simp [f]
    rw [h]
    exact Polynomial.natDegree_C a
  have hx : ∀ i : σ, (f (MvPolynomial.X i)).natDegree ≤ d := by
    intro i
    have h : f (MvPolynomial.X i) = w i := by simp [f]
    rw [h]
    exact hd i
  have hb : (∑ i ∈ Finset.range G.natDegree, G.coeff i * y ^ i).natDegree ≤
      width F * d + (G.natDegree-1)*y.natDegree := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have hi' := Finset.mem_range.mp hi
    refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
    · exact coeff_bound (S := L[X]) Polynomial.natDegree
        (fun p q => Polynomial.natDegree_add_le p q)
        (fun p q => Polynomial.natDegree_mul_le) f hc
        d hx F i (hi'.le.trans natDegree_map_le)
    · rw [natDegree_pow]
      exact Nat.mul_le_mul_right _ (by omega)
  rw [he] at hb
  have eq : (G.natDegree-1)*y.natDegree + y.natDegree = G.natDegree*y.natDegree := by
    rw [← Nat.succ_mul]
    simp only [Nat.succ_eq_add_one]
    rw [Nat.sub_add_cancel hp]
  omega

lemma subst_bound {S : Type} [CommRing S] [Nontrivial S] (F : (Forms σ L)[X]) (hm : F.Monic)
    (f : Forms σ L →+* MvPolynomial σ S)
    (hc : ∀ a, (f (MvPolynomial.C a)).totalDegree = 0)
    (hx : ∀ i, (f (MvPolynomial.X i)).totalDegree ≤ 1)
    (P : MvPolynomial σ S) (m : ℕ) (hp : P.totalDegree ≤ m) :
    ((F.map f).eval P).totalDegree ≤ width F + F.natDegree*m := by
  rw [eval_eq_sum_range,hm.natDegree_map]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  apply (MvPolynomial.totalDegree_mul _ _).trans
  refine Nat.add_le_add ?_ ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul h hp))
  have hcb := coeff_bound (S := MvPolynomial σ S) MvPolynomial.totalDegree
    (fun p q => MvPolynomial.totalDegree_add p q)
    (fun p q => MvPolynomial.totalDegree_mul p q)
    f hc 1 hx F i h
  simpa only [mul_one] using hcb

end Degree


section Lift

def atPoint {S : Type} [CommRing S] [Algebra L S] (w : σ → S)
    (F : (Forms σ L)[X]) := F.map (MvPolynomial.aeval w).toRingHom

lemma specialize {S T : Type} [CommRing S] [CommRing T] [Algebra L S] [Algebra L T]
    (φ : S →ₐ[L] T) (w : σ → S) (F : (Forms σ L)[X]) (y : S) :
    φ ((atPoint w F).eval y) = (atPoint (φ ∘ w) F).eval (φ y) := by
  have he : φ.comp (MvPolynomial.aeval (R := L) w) =
      MvPolynomial.aeval (R := L) (φ ∘ w) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  have hcomp : φ.toRingHom.comp (MvPolynomial.aeval (R := L) w).toRingHom =
      (MvPolynomial.aeval (R := L) (φ ∘ w)).toRingHom := by
    change (φ.comp (MvPolynomial.aeval (R := L) w)).toRingHom = _
    rw [he]
  unfold atPoint
  rw [Polynomial.eval_map, Polynomial.eval_map]
  have h := Polynomial.hom_eval₂ (p := F)
    (f := (MvPolynomial.aeval w).toRingHom) (g := φ.toRingHom) y
  rw [hcomp] at h
  exact h

lemma sameMod (w w' : σ → L[X]) (F : (Forms σ L)[X]) (y y' q : L[X])
    (hw : ∀ i, q ∣ w i - w' i) (hy : q ∣ y - y') :
    q ∣ (atPoint w F).eval y - (atPoint w' F).eval y' := by
  let I := Ideal.span {q}
  let φ := Ideal.Quotient.mkₐ L I
  have iff (x z : L[X]) : q ∣ x-z ↔ φ x = φ z :=
    Ideal.mem_span_singleton.symm.trans (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).symm
  rw [iff,specialize,specialize,(iff _ _).mp hy,show φ ∘ w = φ ∘ w' from funext
    fun i => (iff _ _).mp (hw i)]

def liftSize (e n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => max (liftSize e n i) (e+n*liftSize e n i)

def line {S : Type} [CommRing S] (c : σ → S) (t : S) (i : σ) :=
  MvPolynomial.C (c i) + MvPolynomial.C t * MvPolynomial.X i

lemma line_degree {S : Type} [CommRing S] [Nontrivial S] (c : σ → S) (t : S) (i : σ) :
    (line c t i).totalDegree ≤ 1 := by
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · simp
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

lemma newton {ι : Type} (F : (Forms σ L)[X]) (hm : F.Monic)
    (c : σ → L[X]) (t : L[X]) (α β : L) (N : ℕ) (hn : 0 < N)
    (ht : (X-C α)^N ∣ t) (a : ι → σ → L[X]) (y : ι → L[X])
    (hy : ∀ j, (atPoint (fun i => c i + t * a j i) F).eval (y j) = 0)
    (hb : ∀ j, (y j).eval α = β)
    (hs : ((atPoint (fun i => (c i).eval α) F).derivative).eval β ≠ 0)
    (r : ℕ) :
    ∃ P : MvPolynomial σ L[X], P.totalDegree ≤ liftSize (width F) F.natDegree r ∧
      ∀ j, (X-C α)^((r+1)*N) ∣ y j - MvPolynomial.eval (a j) P := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0,by simp,fun j => isEmptyElim j⟩
  | inr h =>
    let j₀ := Classical.choice h
    let π := X-C α
    let w (j : ι) (i : σ) := c i + t * a j i
    let G (j : ι) := atPoint (w j) F
    let d := (G j₀).derivative.eval (y j₀)
    have hw (j : ι) (i : σ) : π^N ∣ w j i - w j₀ i := by
      simp only [w,add_sub_add_left_eq_sub,← mul_sub]
      exact dvd_mul_of_dvd_left ht _
    have ht0 : t.eval α = 0 :=
      dvd_iff_isRoot.mp ((dvd_pow_self π hn.ne').trans ht)
    have hd : d.eval α ≠ 0 := by
      change Polynomial.aeval (R := L) α d ≠ 0
      have he : (G j₀).derivative = atPoint (w j₀) F.derivative := by
        simp [G,atPoint,derivative_map]
      unfold d
      rw [he,specialize]
      simpa [Function.comp_def,w,coe_aeval_eq_eval,ht0,hb,atPoint,derivative_map] using hs
    have cp : IsCoprime (π^N) d :=
      ((irreducible_X_sub_C α).coprime_iff_not_dvd.mpr
        (fun e => hd (dvd_iff_isRoot.mp e))).pow_left
    obtain ⟨u,v,hv⟩ := cp
    have hbase (j : ι) : π^N ∣ y j - y j₀ := by
      let z := y j - y j₀
      have hz : z.eval α = 0 := by simp [z,hb]
      obtain ⟨s,hs'⟩ := exists_mul_sq_add_linear_part_eq_eval_add (G j₀) (y j₀) z
      rw [show y j₀ + z = y j by unfold z; abel,show (G j₀).eval (y j₀) = 0 from hy _,add_zero] at hs'
      have hdv : π^N ∣ (G j₀).eval (y j) := by
        have hh := sameMod (w j) (w j₀) F (y j) (y j) (π^N) (hw j) (by simp)
        rw [show (atPoint (w j) F).eval (y j) = 0 from hy j,zero_sub,dvd_neg] at hh
        exact hh
      have cp' : IsCoprime (π^N) (s*z+d) := by
        apply IsCoprime.pow_left
        apply (irreducible_X_sub_C α).coprime_iff_not_dvd.mpr
        intro he
        have he' : (s*z+d).eval α = 0 := dvd_iff_isRoot.mp he
        exact hd (by simpa [hz] using he')
      apply cp'.dvd_of_dvd_mul_left
      change π^N ∣ (s*z+d)*z
      rw [show (s*z+d)*z = (G j₀).eval (y j) by rw [← hs']; unfold d; ring]
      exact hdv
    induction r with
    | zero => exact ⟨MvPolynomial.C (y j₀),by simp [liftSize],by simpa using hbase⟩
    | succ r ih =>
      obtain ⟨P,hP,herr⟩ := ih
      let H := (atPoint (line c t) F).eval P
      refine ⟨P - MvPolynomial.C v * H,?_,?_⟩
      · have hH : H.totalDegree ≤ width F + F.natDegree * liftSize (width F) F.natDegree r :=
          subst_bound F hm _ (by intro x; simp)
            (by intro i; simpa using line_degree c t i) P _ hP
        apply (MvPolynomial.totalDegree_sub _ _).trans
        exact max_le_max hP ((MvPolynomial.totalDegree_mul _ _).trans (by simpa using hH))
      intro j
      let x := MvPolynomial.eval (a j) P
      let z := y j - x
      have hx : π^N ∣ z := (pow_dvd_pow π (show N ≤ (r+1)*N by nlinarith)).trans (herr j)
      have hx' : π^N ∣ x - y j₀ := by
        rw [show x - y j₀ = (y j - y j₀) - z by unfold z; abel]
        exact dvd_sub (hbase j) hx
      have hD : π^N ∣ (G j).derivative.eval x - d := by
        simpa only [G,d,atPoint,derivative_map] using sameMod (w j) (w j₀) F.derivative x (y j₀)
          (π^N) (hw j) hx'
      obtain ⟨s,htay⟩ := exists_mul_sq_add_linear_part_eq_eval_add (G j) x z
      rw [show x+z = y j by unfold z; abel,show (G j).eval (y j) = 0 from hy j] at htay
      have hv' : π^N ∣ 1 - v*((G j).derivative.eval x + s*z) := by
        rw [show 1 - v*((G j).derivative.eval x + s*z) =
          u*π^N - v*(((G j).derivative.eval x-d) + s*z) by linear_combination -hv]
        exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right
          (dvd_add hD (dvd_mul_of_dvd_right hx _)) _)
      have hEval : MvPolynomial.eval (a j) H = (G j).eval x := by
        let φ : MvPolynomial σ L[X] →ₐ[L] L[X] :=
          (MvPolynomial.aeval (R := L[X]) (a j)).restrictScalars L
        change φ ((atPoint (line c t) F).eval P) = _
        rw [specialize,show φ ∘ line c t = w j by funext i; simp [φ,line,w]]
        rfl
      rw [map_sub,map_mul,MvPolynomial.eval_C,hEval]
      change π^((r+1+1)*N) ∣ y j - (x-v*(G j).eval x)
      rw [add_mul (r+1) 1,one_mul,pow_add,show y j - (x-v*(G j).eval x) =
        z * (1-v*((G j).derivative.eval x + s*z)) by
          rw [show y j = z+x by unfold z; abel]
          linear_combination v * htay]
      exact mul_dvd_mul (herr j) hv'

end Lift


section Obstructions

abbrev FF (σ L : Type) [Field L] := FractionRing (Forms σ L)

structure Test (σ L : Type) [Field L] where
  F : (Forms σ L)[X]
  mon : F.Monic
  sep : (F.map (algebraMap _ (FF σ L))).Separable
  no : ∀ y : FF σ L, (F.map (algebraMap _ (FF σ L))).eval y ≠ 0

def Test.disc (A : Test σ L) : Forms σ L := A.F.resultant A.F.derivative

lemma Test.good (A : Test σ L) : A.disc ≠ 0 ∧
    ∀ w : σ → L, MvPolynomial.eval w A.disc ≠ 0 →
      ∀ β, (atPoint w A.F).eval β = 0 → (atPoint w A.F).derivative.eval β ≠ 0 := by
  let j := algebraMap (Forms σ L) (FF σ L)
  have hj := IsFractionRing.injective (Forms σ L) (FF σ L)
  have h : IsCoprime (A.F.map j) (A.F.derivative.map j) := by
    rw [← derivative_map]
    exact A.sep
  constructor
  · have hh := resultant_ne_zero _ _ h
    rw [natDegree_map_eq_of_injective hj,natDegree_map_eq_of_injective hj,
      resultant_map_map] at hh
    exact fun he => hh (congrArg j he |>.trans (map_zero _))
  intro w hw β hb hd
  have hn : A.F.natDegree ≠ 0 := by
    intro e
    have he := eq_C_of_natDegree_eq_zero e
    -- Degree zero has no roots at the chosen point.
    rw [atPoint,he,map_C,eval_C] at hb
    have he' := A.mon.coeff_natDegree
    rw [e] at he'
    simp [he'] at hb
  obtain ⟨p,q,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant A.F A.F.derivative
    le_rfl le_rfl (Or.inl hn)
  have hh := congrArg (fun P : (Forms σ L)[X] => (P.map (MvPolynomial.aeval (R := L) w).toRingHom).eval β) he
  unfold atPoint at hb hd
  rw [derivative_map] at hd
  apply hw
  change MvPolynomial.eval w (A.F.resultant A.F.derivative) = 0
  have hh' : (MvPolynomial.aeval (R := L) w).toRingHom
      (A.F.resultant A.F.derivative) = 0 := by
    simpa only [Polynomial.map_add,Polynomial.map_mul,map_C,eval_add,eval_mul,eval_C,hb,hd,
      zero_mul,add_zero] using hh.symm
  simpa only [AlgHom.toRingHom_eq_coe,RingHom.coe_coe,MvPolynomial.aeval_eq_eval] using hh'

lemma integralRoot {D K : Type} [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    [Field K] [Algebra D K] [IsFractionRing D K] (F : D[X]) (hm : F.Monic)
    (y : K) (hy : (F.map (algebraMap _ K)).eval y = 0) :
    ∃ x : D, F.eval x = 0 := by
  have hi : IsIntegral D y := ⟨F,hm,by rwa [← eval_map]⟩
  obtain ⟨x,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  rw [eval_map_apply] at hy
  exact ⟨x, IsFractionRing.injective D K (hy.trans (map_zero _).symm)⟩

lemma affine_nonzero (A : Test σ L) (c : σ → PathField L) (t : PathField L) (ht : t ≠ 0)
    (Q : Forms σ (PathField L)) : (atPoint (line c t) A.F).eval Q ≠ 0 := by
  intro he
  let K := FF σ L
  let j := algebraMap (Forms σ L) K
  let i := j.comp MvPolynomial.C
  let U := FractionRing K[X]
  let r := algebraMap K[X] U
  let g := r.comp (mapRingHom i)
  have hg : Function.Injective g := (IsFractionRing.injective K[X] U).comp
    (Polynomial.map_injective i i.injective)
  let ψ : PathField L →+* U := IsFractionRing.lift hg
  let z (a : σ) := (r (C (j (MvPolynomial.X a))) - ψ (c a)) / ψ t
  let φ := MvPolynomial.eval₂Hom ψ z
  have eq : φ.comp (MvPolynomial.aeval (R := L) (line c t)).toRingHom =
      r.comp (C.comp j) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change φ (MvPolynomial.aeval (line c t) (MvPolynomial.C (σ := σ) x)) = _
      rw [MvPolynomial.aeval_C]
      change φ (MvPolynomial.C (algebraMap L (PathField L) x)) = _
      rw [MvPolynomial.eval₂Hom_C,IsScalarTower.algebraMap_apply L L[X] (PathField L)]
      simp [ψ,IsFractionRing.lift_algebraMap,g,algebraMap_eq,i]
    · intro a
      have ht' : ψ t ≠ 0 := (map_ne_zero ψ).mpr ht
      change φ (MvPolynomial.aeval (R := L) (line c t) (MvPolynomial.X a)) = _
      rw [MvPolynomial.aeval_X]
      simp [line,φ,z,mul_div_cancel₀ _ ht']
  have eq' := congrArg φ he
  unfold atPoint at eq'
  rw [map_zero,← eval_map_apply,Polynomial.map_map,eq,← Polynomial.map_map] at eq'
  obtain ⟨x,hx⟩ := integralRoot _ (A.mon.map (C.comp j)) _ eq'
  apply A.no (x.eval 0)
  have h := congrArg (evalRingHom (0 : K)) hx
  rw [map_zero,← eval_map_apply,Polynomial.map_map,← RingHom.comp_assoc,
    show (evalRingHom (0 : K)).comp C = RingHom.id K by apply RingHom.ext; intro a; simp,RingHom.id_comp] at h
  exact h

variable {ι : Type} [Fintype ι]

def degLimit (A : Test σ L) (B : ℕ) :=
  width A.F + A.F.natDegree * liftSize (width A.F) A.F.natDegree B

lemma exclude (A : Test σ L) (a : ι → σ → L[X]) (α β : L) (B D : ℕ)
    (c : σ → L[X]) (hs : (atPoint (fun i => (c i).eval α) A.F).derivative.eval β ≠ 0) :
    ∀ᶠ N : ℕ in atTop, ∀ t : L[X], t ≠ 0 → (X-C α)^N ∣ t →
    ∀ y : ι → L[X], (∀ j, (atPoint (fun i => c i + t * a j i) A.F).eval (y j) = 0) →
      (∀ j, (y j).eval α = β) → (∀ j, (y j).natDegree ≤ B*N+D) →
      ∃ P : Forms σ (PathField L), P ≠ 0 ∧ P.totalDegree ≤ degLimit A B ∧
        ∀ j, MvPolynomial.eval (inc L ∘ a j) P = 0 := by
  let m := liftSize (width A.F) A.F.natDegree B
  let V := MvPolynomial.restrictTotalDegree σ (PathField L) m
  let ev : V →ₗ[PathField L] (ι → PathField L) := LinearMap.pi fun j =>
    (MvPolynomial.aeval (R := PathField L) (inc L ∘ a j)).toLinearMap.comp V.subtype
  filter_upwards [eventually_gt_atTop 0,recover ev.range (X-C α)
    (natDegree_X_sub_C _) B D] with N hn hr t ht hd y hy hb hy'
  obtain ⟨P,hP,hz⟩ := newton A.F A.mon c t α β N hn hd a y hy hb hs B
  let z j := MvPolynomial.eval (a j) P
  have hv : inc L ∘ z ∈ ev.range := by
    have hdeg : MvPolynomial.map (inc L) P ∈ V := by
      unfold V
      rw [MvPolynomial.mem_restrictTotalDegree]
      unfold MvPolynomial.totalDegree
      rw [MvPolynomial.support_map_of_injective _ (IsFractionRing.injective _ _)]
      exact hP
    refine ⟨⟨_,hdeg⟩,?_⟩
    funext j
    change MvPolynomial.eval (inc L ∘ a j) (MvPolynomial.map (inc L) P) = inc L (z j)
    unfold z
    rw [MvPolynomial.eval_map,MvPolynomial.eval₂_comp]
  obtain ⟨Q,hQ⟩ := hr y z hv hy' hz
  let w := line (inc L ∘ c) (inc L t)
  have ht' : inc L t ≠ 0 := fun e => ht (IsFractionRing.injective _ _ (e.trans (map_zero _).symm))
  refine ⟨(atPoint w A.F).eval Q.val,affine_nonzero A _ _ ht' _,?_,?_⟩
  · refine subst_bound A.F A.mon (MvPolynomial.aeval w).toRingHom ?_ ?_ Q.val m
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp Q.property)
    · intro x; simp
    · intro i
      simpa [w] using line_degree (inc L ∘ c) (inc L t) i
  intro j
  let φ := (MvPolynomial.aeval (R := PathField L) (inc L ∘ a j)).restrictScalars L
  let ψ := IsScalarTower.toAlgHom L L[X] (PathField L)
  have hw : φ ∘ w = ψ ∘ (fun i => c i + t * a j i) := by
    funext i
    simp [φ,w,line,ψ,inc]
  have eq : φ Q.val = ψ (y j) := congrFun hQ j
  change φ _ = 0
  rw [specialize,hw,eq,← specialize,hy,map_zero]

end Obstructions


section Avoidance

variable {k : Type} [Field k] [Finite k] [Algebra k L] [IsAlgClosure k L]
  [Fintype σ] {J : Type} [Fintype J]

def extP (k L : Type) [Field k] [Field L] [Algebra k L] :=
  mapRingHom (algebraMap k L)

omit [Finite k] [IsAlgClosure k L] in
lemma injP : Function.Injective (extP k L) :=
  Polynomial.map_injective _ (algebraMap k L).injective

omit [IsAlgClosure k L] [Fintype σ] in
lemma center (b : σ → k[X]) (m : k[X]) (hm : m ≠ 0) (H : Forms σ L) (hh : H ≠ 0) :
    ∃ v : σ → k[X], (∀ i, 0 < (b i + m*v i).natDegree) ∧
      MvPolynomial.aeval (extP k L ∘ (fun i => b i + m*v i)) H ≠ 0 := by
  let f i (x : k[X]) := extP k L (b i + m*x)
  let U i := Set.range (f i) \ Set.range (extP k L ∘ (C : k → k[X]))
  have hu (i : σ) : (U i).Infinite := by
    apply Set.Infinite.sdiff _ (Set.finite_range _)
    apply Set.infinite_range_of_injective
    exact fun x y e => mul_left_cancel₀ hm (add_left_cancel (injP e))
  by_contra! h
  apply hh
  apply MvPolynomial.map_injective (algebraMap L L[X]) (FaithfulSMul.algebraMap_injective _ _)
  rw [map_zero]
  apply MvPolynomial.funext_set U hu
  intro w hw
  choose v hv using fun i => (hw i (Set.mem_univ i)).1
  have he : extP k L ∘ (fun i => b i + m*v i) = w := funext hv
  have hp (i : σ) : 0 < (b i + m*v i).natDegree := by
    apply Nat.pos_of_ne_zero
    intro e
    exact (hw i (Set.mem_univ i)).2 ⟨_,(congrArg (extP k L)
      (eq_C_of_natDegree_eq_zero e).symm).trans (hv i)⟩
  rw [map_zero,MvPolynomial.eval_map,← he]
  exact h v hp

abbrev Label (A : J → Test σ L) (w : σ → L) :=
  Σ j, {β : L // (atPoint w (A j).F).eval β = 0}

instance labelFinite (A : J → Test σ L) (w : σ → L) : Finite (Label A w) := by
  have h (j : J) : Finite {β : L // (atPoint w (A j).F).eval β = 0} :=
    (finite_setOfPred_isRoot ((A j).mon.map (MvPolynomial.aeval w).toRingHom).ne_zero).to_subtype
  unfold Label
  let hfin := h
  infer_instance

omit [Finite k] [IsAlgClosure k L] in
lemma grid (A : J → Test σ L) (c : σ → L[X]) (α : L)
    (hs : ∀ j, MvPolynomial.eval (fun i => (c i).eval α) (A j).disc ≠ 0)
    (p m : k[X]) (hp : p ≠ 0) (hm : m ≠ 0) (hα : (extP k L p).eval α = 0) :
    ∀ᶠ N : ℕ in atTop, ∃ a : σ → k[X], ∀ j y,
      (atPoint (fun i => c i + extP k L (m*p^N) * extP k L (a i)) (A j).F).eval y ≠ 0 := by
  let w (i : σ) := (c i).eval α
  let Z := Label A w
  let hFintypeZ : Fintype Z := Fintype.ofFinite _
  let W := Finset.univ.sup fun j => width (A j).F
  let B := W * p.natDegree
  let l (z : Z) := degLimit (A z.1) B
  let u := inc L ∘ extP k L
  have hu : (Set.range u).Infinite := Set.infinite_range_of_injective
    ((IsFractionRing.injective L[X] (PathField L)).comp (injP (k := k) (L := L)))
  obtain ⟨s,hs'⟩ := detect (σ := σ) (fun _ => Set.range u) (fun _ => hu) (∑ z, l z)
  choose a ha using fun (j : s) (i : σ) => j.val.property i (Set.mem_univ i)
  let b (j : s) := extP k L ∘ a j
  let d := Finset.univ.sup fun i => (c i).natDegree
  let e := Finset.univ.sup fun j : s => Finset.univ.sup fun i => (b j i).natDegree
  let D := W * (d + m.natDegree + e)
  have aux (z : Z) (I : Set s) := exclude (A z.1) (fun j : I => b j.val)
    α z.2.val B D c ((A z.1).good.2 w (hs z.1) z.2.val z.2.property)
  filter_upwards [eventually_gt_atTop 0, eventually_all.mpr fun z =>
    eventually_all.mpr fun I => aux z I] with N hn hN
  let t := extP k L (m*p^N)
  have ht : t ≠ 0 := fun h => mul_ne_zero hm (pow_ne_zero N hp)
    (injP (h.trans (map_zero _).symm))
  have ht' : (X-C α)^N ∣ t := by
    unfold t
    rw [map_mul,map_pow]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hα) N) _
  have ht0 : t.eval α = 0 :=
    dvd_iff_isRoot.mp ((dvd_pow_self _ hn.ne').trans ht')
  by_contra! bad
  choose j y hy using fun i : s => bad (a i)
  have hy' (i : s) : (atPoint w (A (j i)).F).eval ((y i).eval α) = 0 := by
    have h := congrArg (Polynomial.aeval (R := L) α) (hy i)
    rw [specialize,map_zero] at h
    simpa only [Function.comp_def,w,coe_aeval_eq_eval,eval_add,eval_mul,show (extP k L (m*p^N)).eval α = 0 from ht0,zero_mul,add_zero] using h
  let label : s → Z := fun i => ⟨j i,(y i).eval α,hy' i⟩
  have bound (i : s) : (y i).natDegree ≤ B*N+D := by
    have he (r : σ) : (c r + t * b i r).natDegree ≤
        p.natDegree*N + (d + m.natDegree + e) := by
      have hd : (c r).natDegree ≤ d := Finset.le_sup (f := fun i => (c i).natDegree) (Finset.mem_univ r)
      have hb : (b i r).natDegree ≤ e := le_trans
        (Finset.le_sup (f := fun r => (b i r).natDegree) (Finset.mem_univ r))
        (Finset.le_sup (f := fun j : s => Finset.univ.sup fun r => (b j r).natDegree) (Finset.mem_univ i))
      have hdeg : t.natDegree ≤ m.natDegree + N*p.natDegree := by
        change ((m*p^N).map (algebraMap k L)).natDegree ≤ _
        exact natDegree_map_le.trans (natDegree_mul_le.trans (by rw [natDegree_pow]))
      refine (natDegree_add_le _ _).trans ?_
      apply max_le
      · omega
      · apply natDegree_mul_le.trans
        rw [Nat.mul_comm p.natDegree]
        omega
    apply (root_bound _ (A (j i)).mon _ _ he _ (hy i)).trans
    unfold B D
    rw [mul_assoc,← mul_add]
    exact Nat.mul_le_mul_right _ (Finset.le_sup (f := fun j => width (A j).F) (Finset.mem_univ _))
  have vanish (z : Z) : ∃ P : Forms σ (PathField L), P ≠ 0 ∧ P.totalDegree ≤ l z ∧
      ∀ i : s, label i = z → MvPolynomial.eval i.val.val P = 0 := by
    let I : Set s := {i | label i = z}
    obtain ⟨P,hp',hd,hv⟩ := hN z I t ht ht' (fun i => y i.val)
      (fun i => by
        have eq : j i.val = z.1 := congrArg Sigma.fst (show label i.val = z from i.property)
        rw [← eq]; exact hy _)
      (fun i => congrArg (fun x : Z => x.2.val) (show label i.val = z from i.property))
      (fun i => bound _)
    refine ⟨P,hp',hd,fun i hi => ?_⟩
    rw [← show inc L ∘ b i = i.val.val from funext (ha i)]
    exact hv ⟨i,hi⟩
  choose P hP hd hv using vanish
  apply (Finset.prod_ne_zero_iff.mpr (fun i _ => hP i) : ∏ i, P i ≠ 0)
  apply hs'
  · exact (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => hd i)
  intro i hi
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (label ⟨i,hi⟩)) (hv _ ⟨i,hi⟩ rfl)

lemma avoid (A : J → Test σ L) (H : Forms σ L) (hh : H ≠ 0)
    (b : σ → k[X]) (m : k[X]) (hm : m ≠ 0) :
    ∃ u : σ → k[X], (∀ i, 0 < (b i + m*u i).natDegree) ∧
    let w := extP k L ∘ (fun i => b i + m*u i)
    MvPolynomial.aeval w H ≠ 0 ∧ ∀ j y, (atPoint w (A j).F).eval y ≠ 0 := by
  let T := H * ∏ j, (A j).disc
  obtain ⟨v,hv,he⟩ := center b m hm T
    (mul_ne_zero hh (Finset.prod_ne_zero_iff.mpr fun j _ => (A j).good.1))
  let c₀ i := b i + m*v i
  let c := extP k L ∘ c₀
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed k
  obtain ⟨α,hα⟩ := (finite_setOfPred_isRoot he).exists_notMem
  let p := minpoly k α
  have hi := Algebra.IsIntegral.isIntegral (R := k) α
  have hp : p ≠ 0 := minpoly.ne_zero hi
  have hp' : 0 < p.natDegree := minpoly.natDegree_pos hi
  have hroot : (extP k L p).eval α = 0 := by
    change (p.map _).eval α = _
    rw [eval_map,← aeval_def,minpoly.aeval]
  let w i := (c i).eval α
  have hw : MvPolynomial.eval w T ≠ 0 := by
    change (Polynomial.aeval α) (MvPolynomial.aeval c T) ≠ 0 at hα
    rw [MvPolynomial.comp_aeval_apply] at hα
    exact hα
  unfold T at hw
  rw [map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at hw
  obtain ⟨N,hN,a,ha⟩ := ((eventually_gt_atTop (Finset.univ.sup fun i => (c₀ i).natDegree)).and
    (grid A c α (fun j => hw.2 j (Finset.mem_univ _)) p m hp hm hroot)).exists
  refine ⟨fun i => v i + p^N*a i,?_,?_⟩
  · intro i
    rw [mul_add,← add_assoc]
    by_cases h : a i = 0
    · simpa [h] using hv i
    have hn : (c₀ i).natDegree < N :=
      lt_of_le_of_lt (Finset.le_sup (f := fun i => (c₀ i).natDegree) (Finset.mem_univ i)) hN
    have hd : (c₀ i).natDegree < (m*(p^N*a i)).natDegree := by
      rw [natDegree_mul hm (mul_ne_zero (pow_ne_zero _ hp) h),natDegree_mul (pow_ne_zero _ hp) h,
        natDegree_pow]
      nlinarith
    rw [natDegree_add_eq_right_of_natDegree_lt hd]
    exact Nat.zero_lt_of_lt hd
  · have hn : N ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hN)
    have e : extP k L ∘ (fun i => b i + m*(v i + p^N*a i)) =
        fun i => c i + extP k L (m*p^N)*extP k L (a i) := by
      funext i
      simp only [Function.comp_apply,c,c₀,map_add,map_mul]
      ring
    dsimp only
    rw [e]
    refine ⟨fun h => hw.1 ?_,ha⟩
    have he' := congrArg (Polynomial.aeval (R := L) α) h
    rw [MvPolynomial.comp_aeval_apply,map_zero] at he'
    have h0 : (extP k L (m*p^N)).eval α = 0 := by simp [hroot,hn]
    have hfun : (fun i => (Polynomial.aeval (R := L) α)
        (c i + extP k L (m*p^N) * extP k L (a i))) = w := by
      funext i
      rw [map_add, map_mul]
      change (c i).eval α + ((extP k L (m*p^N)).eval α) *
        ((extP k L (a i)).eval α) = (c i).eval α
      rw [h0, zero_mul, add_zero]
    rw [hfun] at he'
    simpa only [MvPolynomial.aeval_eq_eval] using he'

end Avoidance


section Factors

variable {R S : Type} [CommRing R] [CommRing S]

abbrev Res (p : Ideal R) [p.IsPrime] := FractionRing (R ⧸ p)
def red (p : Ideal R) [p.IsPrime] : R →+* Res p :=
  (algebraMap _ _).comp (Ideal.Quotient.mk p)

lemma red_zero (p : Ideal R) [p.IsPrime] (x : R) : red p x = 0 ↔ x ∈ p := by
  rw [red,RingHom.comp_apply,IsFractionRing.to_map_eq_zero_iff,Ideal.Quotient.eq_zero_iff_mem]

lemma extendRed (p : Ideal R) [p.IsPrime] {K : Type} [Field K] (g : R →+* K)
    (he : RingHom.ker g = p) : ∃ i : Res p →+* K, i.comp (red p) = g := by
  subst p
  refine ⟨IsFractionRing.lift g.kerLift_injective,?_⟩
  apply RingHom.ext
  intro x
  rw [RingHom.comp_apply,red,RingHom.comp_apply,IsFractionRing.lift_algebraMap]
  rfl

lemma liftPrime [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S]
    (p : Ideal R) [p.IsPrime] : ∃ Q : Ideal S, Q.IsPrime ∧ Q.comap (algebraMap R S) = p := by
  obtain ⟨Q,_,h,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := S) p ⊥
    (by simp [← RingHom.ker_eq_comap_bot])
  exact ⟨Q,h,e⟩

lemma redOver [Algebra R S] {p : Ideal R} [p.IsPrime] {Q : Ideal S} [Q.IsPrime]
    (h : Q.comap (algebraMap R S) = p) :
    ∃ i : Res p →+* Res Q, i.comp (red p) = (red Q).comp (algebraMap R S) := by
  apply extendRed
  apply Ideal.ext
  intro x
  rw [RingHom.mem_ker,RingHom.comp_apply,red_zero]
  exact SetLike.ext_iff.mp h x

def pieces (s : Multiset S) : S[X] := (s.map fun x => X-C x).prod

lemma subpiece [IsDomain S] {K : Type} [Field K] (g : S →+* K)
    (f : S[X]) (hm : f.Monic) (hs : f.Splits) (q : K[X]) (hq : q.Monic)
    (hd : q ∣ f.map g) :
    ∃ s ∈ f.roots.powerset, (pieces s).map g = q := by
  have hle := roots.le_of_dvd (hm.map g).ne_zero hd
  rw [hs.roots_map_of_ne_zero (hm.map g).ne_zero] at hle
  have hx := Multiset.mem_powersetCard.mpr ⟨hle,rfl⟩
  rw [Multiset.powersetCard_map] at hx
  obtain ⟨s,hsub,he⟩ := Multiset.mem_map.mp hx
  refine ⟨s,Multiset.mem_powerset.mpr (Multiset.mem_powersetCard.mp hsub).1,?_⟩
  have hh := (hs.map g).of_dvd (hm.map g).ne_zero hd
  conv_rhs => rw [hh.eq_prod_roots_of_monic hq,← he]
  simp [pieces,Polynomial.map_multiset_prod,Multiset.map_map]

lemma witness [IsDomain R] [IsDomain S] (j : R →+* S) (hj : Function.Injective j)
    (F : R[X]) (hm : F.Monic) (hi : Irreducible F) (hs : (F.map j).Splits)
    (s : Multiset S) (hle : s ∈ (F.map j).roots.powerset)
    (hd : (pieces s).natDegree ∈ Finset.Ioc 0 (F.natDegree/2)) :
    ∃ n, (pieces s).coeff n ∉ j.range := by
  by_contra! h
  have hh : pieces s ∈ Polynomial.lifts j := (lifts_iff_coeff_lifts _).mpr h
  obtain ⟨q,hq⟩ := (mem_lifts _).mp hh
  have hq' : q.Monic := monic_of_injective hj (by rw [hq]; exact monic_multisetProd_X_sub_C _)
  have hdv : pieces s ∣ F.map j := by
    rw [hs.eq_prod_roots_of_monic (hm.map _)]
    exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (Multiset.mem_powerset.mp hle))
  rw [← hq,hq'.natDegree_map] at hd
  rw [← hq,Polynomial.map_dvd_map _ hj hq'] at hdv
  exact (hm.irreducible_iff_lt_natDegree_lt (fun e => hi.not_isUnit (by rw [e]; exact isUnit_one))).mp hi
    q hq' hd hdv

lemma makeTest {M : Type} [Field M] [Algebra (FF σ L) M] [Algebra (Forms σ L) M]
    [IsScalarTower (Forms σ L) (FF σ L) M] [Algebra.IsSeparable (FF σ L) M]
    (z : integralClosure (Forms σ L) M)
    (hz : z ∉ (algebraMap (Forms σ L) (integralClosure (Forms σ L) M)).range) :
    ∃ A : Test σ L, aeval z A.F = 0 := by
  let R := Forms σ L
  let K := FF σ L
  let S := integralClosure R M
  have hi : IsIntegral R z.val := z.property
  have h := minpoly.isIntegrallyClosed_eq_field_fractions' K hi
  refine ⟨⟨minpoly R z.val,minpoly.monic hi,?_,?_⟩,?_⟩
  · rw [← h]
    exact Algebra.IsSeparable.isSeparable K _
  · intro y hy
    rw [← h] at hy
    have he := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible
      (Algebra.IsIntegral.isIntegral (R := K) z.val))
      (show aeval y (minpoly K z.val) = 0 by simpa [coe_aeval_eq_eval] using hy)
      (minpoly.monic (Algebra.IsIntegral.isIntegral _))
    have hd : (minpoly K z.val).degree = 1 := by rw [he,minpoly.eq_X_sub_C']; simp
    obtain ⟨x,hx⟩ := minpoly.mem_range_of_degree_eq_one K z.val hd
    rw [← hx] at hi
    obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      ((isIntegral_algebraMap_iff (algebraMap K M).injective).mp hi)
    apply hz
    refine ⟨a,Subtype.ext ?_⟩
    change algebraMap R M a = z.val
    rw [IsScalarTower.algebraMap_apply R K M,ha,hx]
  · change aeval z (minpoly R z.val) = 0
    apply (show Function.Injective S.val from Subtype.val_injective)
    rw [← Polynomial.aeval_algHom_apply,map_zero]
    exact minpoly.aeval _ _

lemma testsFor (F : (Forms σ L)[X]) (hm : F.Monic) (hi : Irreducible F)
    (hs : (F.map (algebraMap _ (FF σ L))).Separable) :
    ∃ (J : Type) (_ : Fintype J) (A : J → Test σ L), ∀ (p : Ideal (Forms σ L)) [p.IsPrime],
      (∀ j y, ((A j).F.map (red p)).eval y ≠ 0) → Irreducible (F.map (red p)) := by
  let R := Forms σ L
  let K := FF σ L
  let f := F.map (algebraMap R K)
  let M := f.SplittingField
  have : IsGalois K M := IsGalois.of_separable_splitting_field (p := f) hs
  let S := integralClosure R M
  let j := algebraMap R S
  have hj : Function.Injective j := by
    intro a b he
    apply IsFractionRing.injective R K
    apply (algebraMap K M).injective
    exact congrArg Subtype.val he
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective _ _).mpr hj
  have spl : (F.map j).Splits := by
    apply Splits.of_splits_map_of_injective (show Function.Injective (algebraMap S M) from
      Subtype.val_injective)
    · rw [Polynomial.map_map,show (algebraMap S M).comp j = algebraMap R M from rfl,
        IsScalarTower.algebraMap_eq R K M,← Polynomial.map_map]
      exact SplittingField.splits f
    · intro x hx
      rw [Polynomial.map_map,show (algebraMap S M).comp j = algebraMap R M from rfl] at hx
      exact ⟨⟨x,roots_mem_integralClosure hm hx⟩,rfl⟩
  let I := (F.map j).roots.powerset.toFinset.filter fun s =>
    (pieces s).natDegree ∈ Finset.Ioc 0 (F.natDegree/2)
  choose n hn using fun s : I => witness j hj F hm hi spl s.val
    (Multiset.mem_toFinset.mp (Finset.mem_filter.mp s.property).1)
    (Finset.mem_filter.mp s.property).2
  choose A hA using fun s : I => makeTest (M := M) _ (hn s)
  refine ⟨I,inferInstance,A,?_⟩
  intro p hp hav
  obtain ⟨Q,hQ,hq⟩ := liftPrime (S := S) p
  obtain ⟨i,hi'⟩ := redOver hq
  have hne : F.map (red p) ≠ 1 := by
    intro e
    have ht := congrArg natDegree e
    rw [hm.natDegree_map,natDegree_one] at ht
    exact hi.not_isUnit (by rw [hm.natDegree_eq_zero.mp ht]; exact isUnit_one)
  rw [(hm.map _).irreducible_iff_lt_natDegree_lt hne,hm.natDegree_map]
  intro q hmon hd hdv
  have hdd := Polynomial.map_dvd i hdv
  rw [Polynomial.map_map,hi',← Polynomial.map_map] at hdd
  obtain ⟨s,hmem,he⟩ := subpiece (red Q) _ (hm.map j) spl _ (hmon.map i) hdd
  have hh : s ∈ I := by
    refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hmem,?_⟩
    rw [← (show (pieces s).Monic from monic_multisetProd_X_sub_C s).natDegree_map (red Q),
      he,hmon.natDegree_map]
    exact hd
  let z : I := ⟨s,hh⟩
  have eq := congrArg (fun P : (Res Q)[X] => P.coeff (n z)) he
  simp only [coeff_map] at eq
  apply hav z (q.coeff (n z))
  apply i.injective
  rw [map_zero,← eval_map_apply,Polynomial.map_map,hi',← Polynomial.map_map,← eq,
    eval_map_apply,eval_map_algebraMap]
  exact (congrArg (red Q) (hA z)).trans (map_zero _)

end Factors


section Normalization

open IntermediateField

variable {R B K J : Type} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
  [Field K] [Field J]

lemma finiteFrac (R B K J : Type) [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
    [Field K] [Field J] [Algebra R B] [Module.Finite R B] [Algebra R K] [IsFractionRing R K]
    [Algebra B J] [IsFractionRing B J] [Algebra R J] [Algebra K J] [IsScalarTower R B J]
    [IsScalarTower R K J] : Module.Finite K J := by
  obtain ⟨s,hs⟩ := (Module.Finite.fg_top (R := R) (M := B))
  have inj : Function.Injective (algebraMap R J) := by
    rw [IsScalarTower.algebraMap_eq R K J]
    exact (algebraMap K J).injective.comp (IsFractionRing.injective R K)
  have he := IsFractionRing.ideal_span_singleton_map_subset R (S := B) (K := K)
    (a := (1 : B)) (b := (s : Set B)) inj (by rw [hs]; exact Set.subset_univ _)
  rw [map_one,Ideal.span_singleton_one] at he
  exact ⟨Submodule.fg_def.mpr ⟨_,s.finite_toSet.image (algebraMap B J),
    top_unique (fun x _ => he (show x ∈ (⊤ : Ideal J) from trivial))⟩⟩

variable [Algebra R K] [IsFractionRing R K] [Algebra R J] [Algebra K J]
  [IsScalarTower R K J] [FiniteDimensional K J]

lemma generator (R K J : Type) [CommRing R] [IsDomain R] [Field K] [Field J]
    [Algebra R K] [IsFractionRing R K] [Algebra R J] [Algebra K J]
    [IsScalarTower R K J] [FiniteDimensional K J] [Algebra.IsSeparable K J] :
    ∃ θ : J, IsIntegral R θ ∧ Function.Surjective (aeval (R := K) θ) := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element K J
  obtain ⟨b,hb⟩ := IsIntegral.exists_multiple_integral_of_isLocalization R⁰ x
    (Algebra.IsIntegral.isIntegral (R := K) x)
  let y := b.val • x
  refine ⟨y,hb,?_⟩
  have hn : algebraMap R K b.val ≠ 0 := fun h =>
    nonZeroDivisors.coe_ne_zero b (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  have he : K⟮y⟯ = ⊤ := by
    apply top_unique
    rw [← hx]
    apply IntermediateField.adjoin_simple_le_iff.mpr
    have hm := K⟮y⟯.toSubalgebra.smul_mem (mem_adjoin_simple_self K y) (algebraMap R K b.val)⁻¹
    have hs : algebraMap K J (algebraMap R K b.val) ≠ 0 :=
      (map_ne_zero (algebraMap K J)).mpr hn
    have hmem : (algebraMap R K b.val)⁻¹ • y ∈ K⟮y⟯ := hm
    have hxy' : (algebraMap R K b.val)⁻¹ • y = x := by
      simp only [y, Algebra.smul_def, IsScalarTower.algebraMap_apply R K J, map_inv₀]
      rw [inv_mul_cancel_left₀ hs]
    rw [← hxy']
    exact hmem
  intro a
  change a ∈ (aeval (R := K) y).range
  rw [← Algebra.adjoin_singleton_eq_range_aeval,
    ← adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic (R := K) y),he]
  trivial

lemma uniformDenom (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra K J] [IsScalarTower R K J] [FiniteDimensional K J] [Algebra.IsSeparable K J]
    [IsIntegrallyClosed R] [IsNoetherianRing R] (θ : J)
    (hθ : Function.Surjective (aeval (R := K) θ)) :
    ∃ h : R, h ≠ 0 ∧ ∀ z : J, IsIntegral R z → ∃ f : R[X], aeval θ f = h • z := by
  let S := integralClosure R J
  have : Module.Finite R S := IsIntegralClosure.finite R K J S
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R := R) (M := S)
  choose p hp using fun i => hθ (s i).val
  choose b hb he using fun i => IsLocalization.integerNormalization_spec R⁰ (p i)
  let h := ∏ i, b i
  have hn : h ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (hb i)
  refine ⟨h,hn,fun z hz => ?_⟩
  suffices ∀ a : S, a ∈ Submodule.span R (Set.range s) →
      ∃ f : R[X], aeval θ f = h • a.val from this ⟨z,hz⟩ (by rw [hs]; trivial)
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨u,hu⟩ : b i ∣ h := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨C u * IsLocalization.integerNormalization R⁰ (p i),?_⟩
    rw [aeval_mul,aeval_C,← aeval_map_algebraMap K,he i,
      show b i • p i = (algebraMap R K (b i)) • p i by rw [algebraMap_smul],
      map_smul,hp,hu]
    simp only [Algebra.smul_def,map_mul,IsScalarTower.algebraMap_apply R K J]
    ring
  | zero => exact ⟨0,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨f,hf⟩ := ha
    obtain ⟨g,hg⟩ := hb
    exact ⟨f+g,by simp [hf,hg,smul_add]⟩
  | smul r a _ ha =>
    obtain ⟨f,hf⟩ := ha
    exact ⟨r • f,by rw [map_smul,hf,smul_comm]; rfl⟩

lemma presentation (R K J : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsNoetherianRing R] [Field K] [Field J] [Algebra R K] [IsFractionRing R K]
    [Algebra R J] [Algebra K J] [IsScalarTower R K J] [FiniteDimensional K J] :
    ∃ (θ : integralClosure R J) (F : R[X]) (h : R), h ≠ 0 ∧ F.Monic ∧
      Irreducible F ∧ (F.map (algebraMap R K)).Separable ∧ aeval θ F = 0 ∧
      ∀ z : integralClosure R J, ∃ (n : ℕ) (f : R[X]), 0 < n ∧ aeval θ f = h • (z ^ n) := by
  let S := separableClosure K J
  have : IsScalarTower R S J := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨x,hx,hgen⟩ := generator R K S
  obtain ⟨h,hn,hu⟩ := uniformDenom (R := R) (J := S) K x hgen
  let φ := S.val.restrictScalars R
  let θ : integralClosure R J := ⟨φ x,hx.map φ⟩
  let ι := (integralClosure R J).val
  refine ⟨θ,minpoly R x,h,hn,minpoly.monic hx,minpoly.irreducible hx,?_,?_,?_⟩
  · rw [← minpoly.isIntegrallyClosed_eq_field_fractions' K hx]
    exact Algebra.IsSeparable.isSeparable K x
  · apply (show Function.Injective ι from Subtype.val_injective)
    rw [map_zero,← Polynomial.aeval_algHom_apply]
    change aeval (φ x) _ = _
    rw [Polynomial.aeval_algHom_apply,minpoly.aeval,map_zero]
  intro z
  obtain ⟨q,hq⟩ := ExpChar.exists S
  obtain ⟨n,y,hy⟩ := IsPurelyInseparable.pow_mem S q z.val
  have hy' : IsIntegral R y := (isIntegral_algebraMap_iff (algebraMap S J).injective).mp
    (by rw [hy]; exact z.property.pow _)
  obtain ⟨f,hf⟩ := hu y hy'
  refine ⟨q^n,f,expChar_pow_pos S q n,(show Function.Injective ι from Subtype.val_injective) ?_⟩
  rw [← Polynomial.aeval_algHom_apply,map_smul,map_pow]
  change aeval (φ x) f = h • (z.val ^ _)
  rw [Polynomial.aeval_algHom_apply,hf,map_smul]
  exact congrArg (fun t : J => h • t) hy

omit [IsDomain R] [IsDomain B] in
lemma vanishes [Algebra R B] {p : Ideal R} [p.IsPrime] (Q : Ideal B) [Q.IsPrime]
    (hQ : Q.comap (algebraMap R B) = p) (θ : B) (F : R[X]) (hm : F.Monic)
    (hi : Irreducible (F.map (red p))) (he : aeval θ F = 0) (f : R[X]) :
    aeval θ f ∈ Q ↔ F.map (red p) ∣ f.map (red p) := by
  obtain ⟨i,hi'⟩ := redOver hQ
  let hAlg := i.toAlgebra
  have h (g : R[X]) : aeval (red Q θ) (g.map (red p)) = red Q (aeval θ g) := by
    rw [← eval_map_algebraMap]
    change ((g.map (red p)).map i).eval _ = _
    rw [Polynomial.map_map,hi',← Polynomial.map_map,eval_map_apply,eval_map_algebraMap]
  have eq := minpoly.eq_of_irreducible_of_monic hi
    ((h F).trans (by rw [he,map_zero])) (hm.map _)
  rw [← red_zero,← h,eq]
  exact ⟨minpoly.dvd _ _,fun h' => aeval_eq_zero_of_dvd_aeval_eq_zero h' (minpoly.aeval _ _)⟩

def UniqueOver (R B : Type) [CommRing R] [CommRing B] [Algebra R B] (p : Ideal R) :=
  ∀ Q Q' : Ideal B, Q.IsPrime → Q'.IsPrime →
    Q.comap (algebraMap R B) = p → Q'.comap (algebraMap R B) = p → Q = Q'

omit [IsDomain R] [IsDomain B] in
lemma uniqueNormal [Algebra R B] (p : Ideal R) [p.IsPrime] (θ : B) (F : R[X])
    (hm : F.Monic) (hi : Irreducible (F.map (red p))) (he : aeval θ F = 0)
    (h : R) (hh : h ∉ p)
    (hu : ∀ z : B, ∃ (n : ℕ) (f : R[X]), 0 < n ∧ aeval θ f = h • (z ^ n)) :
    UniqueOver R B p := by
  intro Q Q' hQ hQ' h₁ h₂
  ext z
  obtain ⟨n,f,hn,hf⟩ := hu z
  have aux (I : Ideal B) [ip : I.IsPrime] (hI : I.comap (algebraMap R B) = p) :
      z ∈ I ↔ F.map (red p) ∣ f.map (red p) := by
    have ht : algebraMap R B h ∉ I := fun e => hh (hI ▸ (show h ∈ I.comap _ from e))
    rw [← vanishes I hI θ F hm hi he f,hf,Algebra.smul_def,ip.mul_mem_iff_mem_or_mem,
      or_iff_right ht,ip.pow_mem_iff_mem _ hn]
  exact (aux Q h₁).trans (aux Q' h₂).symm

lemma contractUnique (R B S : Type) [CommRing R] [CommRing B] [CommRing S]
    [Algebra R B] [Algebra R S] [Algebra B S] [IsScalarTower R B S]
    [FaithfulSMul B S] [Algebra.IsIntegral B S] (p : Ideal R)
    (h : UniqueOver R S p) : UniqueOver R B p := by
  intro Q Q' hQ hQ' h₁ h₂
  obtain ⟨U,hU,rfl⟩ := liftPrime (S := S) Q
  obtain ⟨V,hV,rfl⟩ := liftPrime (S := S) Q'
  rw [Ideal.comap_comap,← IsScalarTower.algebraMap_eq] at h₁ h₂
  rw [h U V hU hV h₁ h₂]

end Normalization


section Selection

variable {k : Type} [Field k] [Finite k] [Algebra k L] [IsAlgClosure k L]
    [Fintype σ] {B : Type} [CommRing B] [IsDomain B]

abbrev pathMap (L : Type) [Field L] [Algebra k L] (w : σ → k[X]) :=
  (MvPolynomial.aeval (R := L) (extP k L ∘ w)).toRingHom

lemma preserve (F : (Forms σ L)[X]) (hm : F.Monic) (hi : Irreducible F)
    (hs : (F.map (algebraMap _ (FF σ L))).Separable)
    (H : Forms σ L) (hh : H ≠ 0) (b : σ → k[X]) (m : k[X]) (hn : m ≠ 0) :
    ∃ u : σ → k[X], (∀ i, 0 < (b i + m*u i).natDegree) ∧
      let p := RingHom.ker (pathMap L (fun i => b i + m*u i))
      have : p.IsPrime := RingHom.ker_isPrime _
      H ∉ p ∧ Irreducible (F.map (red p)) := by
  obtain ⟨I,hI,A,ht⟩ := testsFor F hm hi hs
  obtain ⟨u,hu,hH,ha⟩ := avoid A H hh b m hn
  let g := pathMap L (fun i => b i + m*u i)
  have he : RingHom.ker ((inc L).comp g) = RingHom.ker g := by
    ext x
    rw [RingHom.mem_ker,RingHom.mem_ker,RingHom.comp_apply,IsFractionRing.to_map_eq_zero_iff]
  have : (RingHom.ker g).IsPrime := RingHom.ker_isPrime _
  obtain ⟨i,hi'⟩ := extendRed _ _ he
  refine ⟨u,hu,hH,ht _ ?_⟩
  intro j y hy
  have h := congrArg i hy
  rw [map_zero,← eval_map_apply,Polynomial.map_map,hi',← Polynomial.map_map] at h
  obtain ⟨x,hx⟩ := integralRoot _ ((A j).mon.map g) _ h
  exact ha j x hx

lemma select (B : Type) [CommRing B] [IsDomain B] [Algebra (Forms σ L) B]
    [FaithfulSMul (Forms σ L) B] [Module.Finite (Forms σ L) B]
    (b : σ → k[X]) (m : k[X]) (hn : m ≠ 0) :
    ∃ u : σ → k[X], (∀ i, 0 < (b i + m*u i).natDegree) ∧
      UniqueOver (Forms σ L) B (RingHom.ker (pathMap L (fun i => b i + m*u i))) := by
  let R := Forms σ L
  let K := FF σ L
  let J := FractionRing B
  let hAlgKJ : Algebra K J := FractionRing.liftAlgebra R J
  have : IsScalarTower R K J := FractionRing.isScalarTower_liftAlgebra R J
  have : Module.Finite K J := finiteFrac R B K J
  obtain ⟨θ,F,h,hh,hm,hi,hs,he,hu⟩ := presentation R K J
  obtain ⟨u,hpos,ha,hf⟩ := preserve F hm hi hs h hh b m hn
  have : (RingHom.ker (pathMap L (fun i => b i + m*u i))).IsPrime :=
    RingHom.ker_isPrime _
  let S := integralClosure R J
  let ι : B →ₐ[R] S :=
    (IsScalarTower.toAlgHom R B J).codRestrict S (fun x =>
      (Algebra.IsIntegral.isIntegral (R := R) x).map (IsScalarTower.toAlgHom R B J))
  let hAlgBS := ι.toRingHom.toAlgebra
  have : IsScalarTower R B S := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  have : FaithfulSMul B S := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (fun _ _ e => IsFractionRing.injective B J (congrArg Subtype.val e))
  have : Algebra.IsIntegral B S := Algebra.IsIntegral.tower_top R
  exact ⟨u,hpos,contractUnique R B S _ (uniqueNormal _ θ F hm hf he h ha hu)⟩

end Selection


section Geometry

open AlgebraicGeometry CategoryTheory

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

abbrev geom (k A : Type) [Field k] [CommRing A] [Algebra k A] :=
  GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A)))

lemma groundPrime [geom k A] (L : Type) [Field L] [Algebra k L] :
    (nilradical (L ⊗[k] A)).IsPrime := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let g := Spec.map (CommRingCat.ofHom (algebraMap k A))
  have : IrreducibleSpace (Limits.pullback (C := Scheme) f g) :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton
      (f := Limits.pullback.fst f g)
  apply PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp
  exact (pullbackSpecIso k L A).hom.homeomorph.irreducibleSpace_iff.mp inferInstance

lemma primeDescend {B D : Type} [CommRing B] [CommRing D] (f : B →+* D)
    (hf : Function.Injective f) (h : (nilradical D).IsPrime) :
    (nilradical B).IsPrime := by
  have he : nilradical B = (nilradical D).comap f := by
    ext x
    rw [Ideal.mem_comap,mem_nilradical,mem_nilradical]
    exact ⟨fun e => e.map f,fun ⟨n,hn⟩ => ⟨n,hf (by rw [map_pow,hn,map_zero])⟩⟩
  rw [he]
  exact Ideal.comap_isPrime _ _

variable {D : Type} [CommRing D] [Algebra L D]

lemma sample [IsAlgClosed L] [Algebra.FiniteType L D] (h : (nilradical D).IsPrime)
    (x : D) (hx : x ∉ nilradical D) :
    ∃ φ : D →ₐ[L] L, φ x ≠ 0 := by
  have hj : IsJacobsonRing D := isJacobsonRing_of_finiteType (A := L)
  rw [← hj.out h.isRadical] at hx
  unfold Ideal.jacobson at hx
  rw [Ideal.mem_sInf] at hx
  push Not at hx
  obtain ⟨I,⟨_,hi⟩,hn⟩ := hx
  let hFieldI := Ideal.Quotient.field I
  have : Module.Finite L (D ⧸ I) := finite_of_finite_type_of_isJacobsonRing L _
  let f : (D ⧸ I) →ₐ[L] L := IsAlgClosed.lift
  exact ⟨f.comp (Ideal.Quotient.mkₐ L I),fun e =>
    hn (Ideal.Quotient.eq_zero_iff_mem.mp (f.injective (e.trans (map_zero _).symm)))⟩

variable {W : Type} [Field W] [Algebra L W]

def evalTensor (W : Type) [Field W] [Algebra L W] (φ : D →ₐ[L] L) :
    W ⊗[L] D →ₐ[L] W :=
  (Algebra.TensorProduct.rid L L W).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id L W) φ)

lemma nonvanish (x : W ⊗[L] D) (hx : x ∉ nilradical _) :
    ∃ d : D, d ∉ nilradical D ∧ ∀ φ : D →ₐ[L] L, φ d ≠ 0 → evalTensor W φ x ≠ 0 := by
  let b := Module.Free.chooseBasis L W
  obtain ⟨c,rfl⟩ := TensorProduct.eq_repr_basis_left b x
  have he : ∃ i ∈ c.support, c i ∉ nilradical D := by
    by_contra! e
    apply hx
    apply Ideal.sum_mem
    intro i hi
    obtain ⟨n,hn⟩ := mem_nilradical.mp (e i hi)
    exact mem_nilradical.mpr ⟨n,by rw [Algebra.TensorProduct.tmul_pow,hn,TensorProduct.tmul_zero]⟩
  obtain ⟨i,hi,hd⟩ := he
  refine ⟨c i,hd,fun φ hφ he => ?_⟩
  have hh : ∑ j ∈ c.support, φ (c j) • b j = 0 := by
    simpa [Finsupp.sum,evalTensor,Algebra.TensorProduct.rid_tmul] using he
  have hz := congrArg (b.coord i) hh
  apply hφ
  simpa [map_sum,Module.Basis.coord_apply,hi,Finsupp.single_apply] using hz

lemma tensorPrime [IsAlgClosed L] [Algebra.FiniteType L D]
    (h : (nilradical D).IsPrime) (W : Type) [Field W] [Algebra L W] :
    (nilradical (W ⊗[L] D)).IsPrime := by
  have : Nontrivial D := ⟨⟨1, 0, fun e => h.ne_top ((Ideal.eq_top_iff_one _).mpr
    (mem_nilradical.mpr ⟨1, by simpa using e⟩))⟩⟩
  have : Nontrivial (W ⊗[L] D) :=
    (Algebra.TensorProduct.includeRight_injective (B := D) (algebraMap L W).injective).nontrivial
  rw [Ideal.isPrime_iff]
  refine ⟨fun e => ?_,?_⟩
  · have hh : (1 : W ⊗[L] D) ∈ nilradical _ :=
      e.symm ▸ (show (1 : W ⊗[L] D) ∈ (⊤ : Ideal (W ⊗[L] D)) from trivial)
    obtain ⟨n,hn⟩ := mem_nilradical.mp hh
    rw [one_pow] at hn
    exact one_ne_zero hn
  intro x y hxy
  by_contra! e
  obtain ⟨a,ha,hx⟩ := nonvanish x e.1
  obtain ⟨b,hb,hy⟩ := nonvanish y e.2
  obtain ⟨φ,hφ⟩ := sample (L := L) h (a*b) (fun h' => (h.mem_or_mem h').elim ha hb)
  rw [map_mul,mul_ne_zero_iff] at hφ
  have h0 := ((mem_nilradical.mp hxy).map (evalTensor W φ)).eq_zero
  rw [map_mul] at h0
  exact mul_ne_zero (hx φ hφ.1) (hy φ hφ.2) h0

lemma geometric [Algebra.FiniteType k A] (L : Type) [Field L] [Algebra k L] [IsAlgClosure k L]
    (h : (nilradical (L ⊗[k] A)).IsPrime) : geom k A := by
  rw [geom,GeometricallyIrreducible.eq_geometrically,
    geometrically_iff_of_isClosedUnderIsomorphisms]
  intro F _ g
  let f := Spec.preimage g
  let : Algebra k F := f.hom.toAlgebra
  let W := AlgebraicClosure F
  let ψ : L →ₐ[k] W := IsAlgClosed.lift
  let : Algebra L W := ψ.toRingHom.toAlgebra
  let : IsScalarTower k L W := IsScalarTower.of_algebraMap_eq fun x => (ψ.commutes x).symm
  let : IsAlgClosed L := IsAlgClosure.isAlgClosed k
  have hw := tensorPrime (L := L) h W
  have hw' := primeDescend (Algebra.TensorProduct.cancelBaseChange k L L W A).symm.toRingHom
    (Algebra.TensorProduct.cancelBaseChange k L L W A).symm.injective hw
  let e := Algebra.TensorProduct.map (AlgHom.id k A) (IsScalarTower.toAlgHom k F W)
  have he : Function.Injective e := TensorProduct.map_injective_of_flat_flat
    (LinearMap.id (R := k) (M := A)) (IsScalarTower.toAlgHom k F W).toLinearMap
    Function.injective_id (algebraMap F W).injective
  have hp := primeDescend e.toRingHom he (primeDescend
    (Algebra.TensorProduct.comm k A W).toRingHom (Algebra.TensorProduct.comm k A W).injective hw')
  have : IrreducibleSpace (PrimeSpectrum (A ⊗[k] F)) :=
    PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mpr hp
  rw [← Spec.map_preimage g]
  exact (pullbackSpecIso k A F).hom.homeomorph.irreducibleSpace_iff.mpr
    (show IrreducibleSpace (PrimeSpectrum (A ⊗[k] F)) from inferInstance)

end Geometry


section BaseChange

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra k L]

abbrev right (k L A : Type) [Field k] [Field L] [CommRing A] [Algebra k L] [Algebra k A] :
    A →+* L ⊗[k] A := (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := A)).toRingHom

def base (L : Type) [Field L] [Algebra k L] (f : Forms σ k →ₐ[k] A) :
    Forms σ L →+* L ⊗[k] A :=
  (Algebra.TensorProduct.map (AlgHom.id k L) f).toRingHom.comp
    (MvPolynomial.algebraTensorAlgEquiv k L).symm.toRingHom

lemma base_inj (f : Forms σ k →ₐ[k] A) (hf : Function.Injective f) :
    Function.Injective (base L f) := by
  have h : Function.Injective (Algebra.TensorProduct.map (AlgHom.id k L) f) :=
    TensorProduct.map_injective_of_flat_flat (LinearMap.id (R := k) (M := L))
      f.toLinearMap Function.injective_id hf
  exact h.comp (MvPolynomial.algebraTensorAlgEquiv k L).symm.injective

lemma base_finite (f : Forms σ k →ₐ[k] A) (hf : f.toRingHom.Finite) :
    (base L f).Finite :=
  (RingHom.Finite.tensorProductMap (f := AlgHom.id k L) (RingHom.Finite.id _) (g := f) hf).comp
    (MvPolynomial.algebraTensorAlgEquiv k L).symm.toRingEquiv.finite

lemma base_square (f : Forms σ k →ₐ[k] A) :
    (base L f).comp (MvPolynomial.map (algebraMap k L)) = (right k L A).comp f.toRingHom := by
  apply RingHom.ext
  intro x
  have h : (MvPolynomial.algebraTensorAlgEquiv k L).symm (MvPolynomial.map (algebraMap k L) x) =
      (1 : L) ⊗ₜ[k] x := by
    apply (MvPolynomial.algebraTensorAlgEquiv k L).injective
    simp
  rw [RingHom.comp_apply,base,RingHom.comp_apply]
  change
    Algebra.TensorProduct.map (AlgHom.id k L) f
      ((MvPolynomial.algebraTensorAlgEquiv k L).symm _) = _
  rw [h]; rfl

lemma base_path (w : σ → k[X]) :
    (polyEquivTensor k L).symm.toRingHom.comp (base L (MvPolynomial.aeval w)) = pathMap L w := by
  let e : L ⊗[k] Forms σ k ≃ₐ[L] Forms σ L := MvPolynomial.algebraTensorAlgEquiv k L
  let f := Algebra.TensorProduct.map (AlgHom.id L L) (MvPolynomial.aeval (R := k) w)
  change ((polyEquivTensor' k L).symm.toAlgHom.comp (f.comp e.symm.toAlgHom)).toRingHom = _
  apply congrArg AlgHom.toRingHom
  apply MvPolynomial.algHom_ext
  intro i
  simp [f,e,extP]

lemma kerTensor (g : Forms σ k →ₐ[k] k[X]) :
    RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k L) g) =
      (RingHom.ker g.toRingHom).map (right k L _) := by
  let φ := Algebra.TensorProduct.map (AlgHom.id k L) g.rangeRestrict
  let ψ := Algebra.TensorProduct.map (AlgHom.id k L) g.range.val
  have hi : Function.Injective ψ := TensorProduct.map_injective_of_flat_flat
    (LinearMap.id (R := k) (M := L)) g.range.val.toLinearMap Function.injective_id
    Subtype.val_injective
  have he : Algebra.TensorProduct.map (AlgHom.id k L) g = ψ.comp φ := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext; intro x; rfl
    · apply AlgHom.ext; intro x; rfl
  rw [he,show RingHom.ker (ψ.comp φ) = RingHom.ker φ by
    apply Ideal.ext
    intro x
    change ψ (φ x) = 0 ↔ φ x = 0
    exact ⟨fun h => hi (h.trans (map_zero _).symm),fun h => by rw [h,map_zero]⟩]
  have hk : RingHom.ker g.rangeRestrict.toRingHom = RingHom.ker g.toRingHom := by
    apply Ideal.ext
    intro x
    exact ⟨fun h => congrArg Subtype.val (show g.rangeRestrict x = 0 from h),fun h => Subtype.ext h⟩
  rw [← hk]
  exact Algebra.TensorProduct.lTensor_ker g.rangeRestrict g.rangeRestrict_surjective

lemma ker_path (w : σ → k[X]) (I : Ideal (L ⊗[k] A)) (f : Forms σ k →ₐ[k] A)
    (h : RingHom.ker (MvPolynomial.aeval (R := k) w).toRingHom ≤
      (I.comap (right k L A)).comap f.toRingHom) :
    RingHom.ker (pathMap L w) ≤ I.comap (base L f) := by
  let g := MvPolynomial.aeval (R := k) w
  let e : L ⊗[k] Forms σ k ≃ₐ[L] Forms σ L := MvPolynomial.algebraTensorAlgEquiv k L
  let φ := Algebra.TensorProduct.map (AlgHom.id k L) f
  have hle : RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k L) g) ≤ I.comap φ.toRingHom := by
    rw [kerTensor,Ideal.map_le_iff_le_comap]
    exact fun x hx => h hx
  intro x hx
  rw [RingHom.mem_ker,← base_path,RingHom.comp_apply] at hx
  have hz : base L g x = 0 := (polyEquivTensor k L).symm.injective
    (hx.trans (map_zero _).symm)
  exact hle (show e.symm x ∈ RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k L) g)
    from hz)

lemma pullKer (w : σ → k[X]) :
    (RingHom.ker (pathMap L w)).comap (MvPolynomial.map (algebraMap k L)) =
      RingHom.ker (MvPolynomial.aeval (R := k) w).toRingHom := by
  let g := MvPolynomial.aeval (R := k) w
  have he : (pathMap L w).comp (MvPolynomial.map (algebraMap k L)) =
      (extP k L).comp g.toRingHom := by
    rw [← base_path,RingHom.comp_assoc,base_square]
    apply RingHom.ext
    intro x
    change (polyEquivTensor k L).symm ((1 : L) ⊗ₜ[k] g x) = extP k L (g x)
    simp [extP]
  ext x
  rw [Ideal.mem_comap,RingHom.mem_ker,← RingHom.comp_apply,he,RingHom.comp_apply,
    RingHom.mem_ker]
  exact ⟨fun h => injP (h.trans (map_zero _).symm),fun h => (congrArg _ h).trans (map_zero _)⟩

lemma right_integral [Algebra.IsIntegral k L] :
    (right k L A).IsIntegral := by
  have h : (algebraMap A (A ⊗[k] L)).IsIntegral := Algebra.IsIntegral.isIntegral
  have h' := (Algebra.TensorProduct.comm k A L).toRingHom.isIntegral_of_surjective
    (Algebra.TensorProduct.comm k A L).surjective
  exact RingHom.IsIntegral.trans _ _ h h'

lemma primeQuot (P : Ideal A) (U : Ideal (L ⊗[k] A)) [U.IsPrime]
    (he : U.comap (right k L A) = P)
    (h : ∀ V : Ideal (L ⊗[k] A), V.IsPrime → P ≤ V.comap (right k L A) → U ≤ V) :
    (nilradical (L ⊗[k] (A ⧸ P))).IsPrime := by
  let g := Ideal.Quotient.mkₐ k P
  let φ := Algebra.TensorProduct.map (AlgHom.id k L) g
  have hs : Function.Surjective φ := Algebra.TensorProduct.map_surjective (AlgHom.id k L) g
    Function.surjective_id Ideal.Quotient.mk_surjective
  have hk : RingHom.ker φ.toRingHom = P.map (right k L A) := by
    rw [show RingHom.ker φ.toRingHom = (RingHom.ker g.toRingHom).map (right k L A) from
      Algebra.TensorProduct.lTensor_ker g Ideal.Quotient.mk_surjective]
    exact congrArg (Ideal.map (right k L A)) (Ideal.mk_ker (I := P))
  have hu : RingHom.ker φ.toRingHom ≤ U := hk.le.trans (Ideal.map_le_iff_le_comap.mpr he.ge)
  have : (U.map φ.toRingHom).IsPrime := Ideal.map_isPrime_of_surjective hs hu
  have hh : U.map φ.toRingHom = nilradical _ := by
    apply le_antisymm _ (nilradical_le_prime _)
    rw [nilradical_eq_sInf]
    apply le_sInf
    intro V hv
    have : V.IsPrime := hv
    rw [Ideal.map_le_iff_le_comap]
    apply h _ (Ideal.comap_isPrime _ V)
    rw [← Ideal.map_le_iff_le_comap,← hk]
    exact Ideal.ker_le_comap _
  rw [← hh]
  infer_instance

end BaseChange


section Descent

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra k L]

lemma integralPath (w : σ → k[X]) (i : σ) (hi : 0 < (w i).natDegree) :
    (MvPolynomial.aeval (R := k) w).toRingHom.IsIntegral := by
  let R := Forms σ k
  let g := (MvPolynomial.aeval (R := k) w).toRingHom
  let hAlgG := g.toAlgebra
  have hc (a : k) : IsIntegral R (C a) := by
    have he : algebraMap R k[X] (MvPolynomial.C a) = C a := MvPolynomial.aeval_C _ _
    rw [← he]
    exact isIntegral_algebraMap
  let j := algebraMap k R
  let p := (w i).map j - C (MvPolynomial.X i)
  have hj : Function.Injective j := j.injective
  have hl : p.leadingCoeff = j (w i).leadingCoeff := by
    unfold p
    rw [leadingCoeff_sub_of_degree_lt,leadingCoeff_map_of_injective hj]
    exact degree_lt_degree (by rw [natDegree_C,natDegree_map_eq_of_injective hj]; exact hi)
  have he : p.eval₂ g X = 0 := by
    have he' : g.comp j = C := by
      apply RingHom.ext
      intro x
      exact MvPolynomial.aeval_C _ _
    unfold p
    rw [eval₂_sub,eval₂_C,← eval_map,Polynomial.map_map,he',eval_map]
    change aeval (R := k) (X : k[X]) (w i) - g (MvPolynomial.X i) = 0
    rw [aeval_X_left_apply]
    exact sub_eq_zero.mpr (MvPolynomial.aeval_X w i).symm
  have hX : IsIntegral R (X : k[X]) := by
    have h : IsIntegral R (g p.leadingCoeff * X) :=
      g.isIntegralElem_leadingCoeff_mul p _ he
    have hn : (w i).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
      (fun e => by simp [e] at hi)
    rw [hl,show g (j (w i).leadingCoeff) = C (w i).leadingCoeff from
      MvPolynomial.aeval_C w _] at h
    simpa only [← mul_assoc,← C_mul,inv_mul_cancel₀ hn,C_1,one_mul] using
      (hc (w i).leadingCoeff⁻¹).mul h
  intro y
  change IsIntegral R y
  induction y using Polynomial.induction_on' with
  | add x y hx hy => exact hx.add hy
  | monomial n a => rw [← C_mul_X_pow_eq_monomial]; exact (hc a).mul (hX.pow n)

lemma reducedSelection [Finite k] [Fintype σ] [IsAlgClosure k L] [geom k A]
    (f : Forms σ k →ₐ[k] A) (hf : Function.Injective f) (hfin : f.toRingHom.Finite)
    (b : σ → k[X]) (m : k[X]) (hm : m ≠ 0) :
    ∃ u : σ → k[X], (∀ i, 0 < (b i + m*u i).natDegree) ∧
      let p := RingHom.ker (pathMap L (fun i => b i + m*u i))
      ∃ U : Ideal (L ⊗[k] A), U.IsPrime ∧ U.comap (base L f) = p ∧
        ∀ V : Ideal (L ⊗[k] A), V.IsPrime → p ≤ V.comap (base L f) → U ≤ V := by
  let D := L ⊗[k] A
  let R := Forms σ L
  let I := nilradical D
  have : I.IsPrime := groundPrime (A := A) (k := k) L
  let B := D ⧸ I
  let q := Ideal.Quotient.mk I
  let φ := q.comp (base L f)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : IsNilpotent (base L f x) :=
      mem_nilradical.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    obtain ⟨n,hn⟩ := hx'
    exact (show IsNilpotent x from ⟨n,base_inj f hf
      (by rw [map_pow,hn,map_zero])⟩).eq_zero
  let hAlgRB : Algebra R B := φ.toAlgebra
  let hSmulRB : SMul R B := hAlgRB.toSMul
  let hModRB : Module R B := hAlgRB.toModule
  let hFaithRB : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  let hFinRB : Module.Finite R B := RingHom.finite_algebraMap.mp
    ((RingHom.Finite.of_surjective q Ideal.Quotient.mk_surjective).comp (base_finite f hfin))
  obtain ⟨u,hu,huniq⟩ := select (L := L) B b m hm
  let p := RingHom.ker (pathMap L (fun i => b i + m*u i))
  have : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨P,hP,hp⟩ := liftPrime (S := B) p
  refine ⟨u,hu,P.comap q,Ideal.comap_isPrime _ _,?_,?_⟩
  · rw [Ideal.comap_comap]
    exact hp
  intro V hV hle
  have hk : RingHom.ker q ≤ V := (Ideal.mk_ker (I := I)).le.trans (nilradical_le_prime V)
  have hV' : (V.map q).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hk
  have he : (V.map q).comap q = V :=
    (V.comap_map_of_surjective q Ideal.Quotient.mk_surjective).trans (sup_eq_left.mpr hk)
  have hle' : p ≤ (V.map q).comap (algebraMap R B) := by
    change p ≤ (V.map q).comap (q.comp (base L f))
    rw [← Ideal.comap_comap,he]
    exact hle
  have ht : P ≤ V.map q :=
    OMA.R_mo_384850_R1_H2_R1.lift_unique (R := R)
      (fun Q hQ he' => huniq Q P hQ hP he' hp) ⟨V.map q,hV'⟩ hle'
  exact (Ideal.comap_mono (f := q) ht).trans he.le

lemma descend [Algebra.FiniteType k A] [IsAlgClosure k L]
    (f : Forms σ k →ₐ[k] A) (hi : f.toRingHom.IsIntegral) (w : σ → k[X])
    (U : Ideal (L ⊗[k] A)) (hU : U.IsPrime)
    (he : U.comap (base L f) = RingHom.ker (pathMap L w))
    (hu : ∀ V : Ideal (L ⊗[k] A), V.IsPrime →
      RingHom.ker (pathMap L w) ≤ V.comap (base L f) → U ≤ V) :
    ∃ P : Ideal A, P.IsPrime ∧
      P.comap f.toRingHom = RingHom.ker (MvPolynomial.aeval (R := k) w).toRingHom ∧
      (∀ Q : Ideal A, Q.IsPrime →
        Q.comap f.toRingHom = RingHom.ker (MvPolynomial.aeval (R := k) w).toRingHom → Q = P) ∧
      geom k (A ⧸ P) := by
  let P := U.comap (right k L A)
  have hp : P.IsPrime := Ideal.comap_isPrime _ _
  have eq : P.comap f.toRingHom = RingHom.ker (MvPolynomial.aeval (R := k) w).toRingHom := by
    unfold P
    rw [Ideal.comap_comap,← base_square,← Ideal.comap_comap,he,pullKer]
  have aux (V : Ideal (L ⊗[k] A)) (hV : V.IsPrime) (h : P ≤ V.comap (right k L A)) : U ≤ V :=
    hu V hV (ker_path w V f (eq.ge.trans (Ideal.comap_mono h)))
  refine ⟨P,hp,eq,?_,geometric L (primeQuot P U rfl aux)⟩
  intro Q hQ hq
  let hAlgRight := (right k L A).toAlgebra
  have : FaithfulSMul A (L ⊗[k] A) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (Algebra.TensorProduct.includeRight_injective (algebraMap k L).injective)
  have : Algebra.IsIntegral A (L ⊗[k] A) := ⟨right_integral⟩
  obtain ⟨V,hV,hv⟩ := liftPrime (S := L ⊗[k] A) Q
  have hle : P ≤ Q := by
    rw [← hv] at hq ⊢
    exact Ideal.comap_mono (hu V hV (ker_path w V f hq.ge))
  let hAlgF := f.toRingHom.toAlgebra
  have : Algebra.IsIntegral (Forms σ k) A := ⟨hi⟩
  by_contra hn
  exact (Ideal.IsIntegral.comap_lt_comap (R := Forms σ k)
    (lt_of_le_of_ne hle (Ne.symm hn))).ne (eq.trans hq.symm)

end Descent

lemma solve : OMA.R_mo_384850_R1_H2_R1.H1 := by
  intro k _ _ d hd A _ _ _ _ _ f hf hi b m hm
  have hfin : f.toRingHom.Finite := by
    let R := Forms (Fin d) k
    let hAlgF := f.toRingHom.toAlgebra
    have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
    have : Algebra.IsIntegral R A := ⟨hi⟩
    exact RingHom.finite_algebraMap.mpr (Algebra.finite_iff_isIntegral_and_finiteType.mpr
      ⟨inferInstance,Algebra.FiniteType.of_restrictScalars_finiteType k R A⟩)
  obtain ⟨u,hu,U,hU,he,hl⟩ := reducedSelection (L := AlgebraicClosure k) f hf hfin b m hm
  let i : Fin d := ⟨0,by omega⟩
  exact ⟨u,integralPath _ i (hu i),descend f hi _ U hU he hl⟩

end PathSpecialization
end

theorem mo384850_sol_h2r1h1 : OMA.R_mo_384850_R1_H2_R1.H1 := by
  exact PathSpecialization.solve
end OMAWrapH2R1H1

section OMAWrapH2R1H2

-- Credit: @Qwert-ly

noncomputable section
open Classical AlgebraicGeometry CategoryTheory
open OMA.S_mo_384850 OMA.R_mo_384850_R1.Curves
open scoped Polynomial

namespace CurveModel

variable {k : Type} [Field k]

section Regular
open IsLocalRing

variable {B : Type} [CommRing B]

lemma finite_residue (k : Type) [Field k] [Finite k] [Algebra k B] [Algebra.FiniteType k B]
    (q : Ideal B) [q.IsMaximal] : Finite q.ResidueField := by
  have : Algebra.FiniteType k q.ResidueField :=
    Algebra.FiniteType.trans (R := k) (S := B) (A := q.ResidueField)
      inferInstance inferInstance
  have := finite_of_finite_type_of_isJacobsonRing k q.ResidueField
  exact Module.finite_of_finite k

variable [IsDedekindDomain B]

lemma parameter (q : Ideal B) [q.IsPrime] (hq : q ≠ ⊥) :
    ∃ x : B, x ≠ 0 ∧ x ∈ q ∧
      Ideal.span {algebraMap B (Localization.AtPrime q) x} =
        maximalIdeal (Localization.AtPrime q) := by
  let L := Localization.AtPrime q
  have : IsDiscreteValuationRing L :=
    @IsDedekindDomainDvr.is_dvr_at_nonzero_prime B _ _
      (IsDedekindDomain.isDedekindDomainDvr B) q hq inferInstance
  let m := maximalIdeal L
  let z := Submodule.IsPrincipal.generator m
  obtain ⟨⟨x,s⟩,he⟩ := IsLocalization.surj q.primeCompl z
  have hs : Ideal.span {algebraMap B L x} = m := by
    change z * algebraMap B L s.val = algebraMap B L x at he
    rw [← he, Ideal.span_singleton_mul_right_unit (IsLocalization.map_units L s)]
    exact Ideal.span_singleton_generator m
  refine ⟨x,?_,?_,hs⟩
  · intro hx
    apply IsDiscreteValuationRing.not_a_field L
    rw [← show Ideal.span {algebraMap B L x} = maximalIdeal L from hs, hx, map_zero]
    exact Ideal.span_singleton_eq_bot.mpr rfl
  · have hm : algebraMap B L x ∈ m := hs ▸ Ideal.mem_span_singleton_self _
    have hm' : x ∈ m.under B := hm
    rw [show m.under B = q from Localization.AtPrime.under_maximalIdeal] at hm'
    exact hm'

variable (k) [Finite k] [Algebra k B] [Algebra.FiniteType k B]

lemma smooth_at (q : Ideal B) [q.IsMaximal] (hq : q ≠ ⊥) :
    Algebra.IsSmoothAt k q := by
  obtain ⟨x,hx,hxq,hgen⟩ := parameter q hq
  have ht : Transcendental k x := by
    intro ha
    exact (show q.IsPrime from inferInstance).ne_top
      (q.eq_top_of_isUnit_mem hxq (ha.isIntegral.isUnit hx))
  let : Algebra k[X] B := (Polynomial.aeval (R := k) x).toRingHom.toAlgebra
  have : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq
    fun a => ((Polynomial.aeval (R := k) x).commutes a).symm
  have : Algebra.FiniteType k[X] B := Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  have : Algebra.FinitePresentation k[X] B := Algebra.FinitePresentation.of_finiteType.mp
    inferInstance
  have htf : Module.IsTorsionFree k[X] B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (transcendental_iff_injective.mp ht)
  have : Module.Flat k[X] B := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
      ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    exact htf
  let p := q.under k[X]
  let := Localization.AtPrime.algebraOfLiesOver p q
  have hf : Finite q.ResidueField := finite_residue k q
  have : Finite p.ResidueField :=
    Finite.of_injective _ (algebraMap p.ResidueField q.ResidueField).injective
  have hu : Algebra.IsUnramifiedAt k[X] q := by
    apply (Algebra.isUnramifiedAt_iff_map_eq _ p q).mpr
    refine ⟨inferInstance, le_antisymm ?_ ?_⟩
    · rw [Ideal.map_le_iff_le_comap, IsScalarTower.algebraMap_eq k[X] B,
        ← Ideal.comap_comap]
      change p ≤ Ideal.comap (algebraMap k[X] B)
        ((maximalIdeal (Localization.AtPrime q)).under B)
      rw [Localization.AtPrime.under_maximalIdeal]
    · rw [← hgen, Ideal.span_singleton_le_iff_mem]
      have he : algebraMap k[X] B Polynomial.X = x := Polynomial.aeval_X x
      rw [← he, ← IsScalarTower.algebraMap_apply]
      exact Ideal.mem_map_of_mem _ (show algebraMap k[X] B Polynomial.X ∈ q by rwa [he])
  have he : Algebra.IsEtaleAt k[X] q := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat q
  exact Algebra.FormallySmooth.comp k k[X] (Localization.AtPrime q)

lemma smooth_affine (hd : ringKrullDim B = 1) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
  have : Algebra.FinitePresentation k B := Algebra.FinitePresentation.of_finiteType.mp
    inferInstance
  apply HasRingHomProperty.Spec_iff.mpr
  apply RingHom.smooth_algebraMap.mpr
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp ?_, inferInstance⟩
  have : JacobsonSpace (PrimeSpectrum B) := by
    have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
    infer_instance
  by_contra hn
  obtain ⟨q,hq,hc⟩ := nonempty_inter_closedPoints (Set.nonempty_compl.mpr hn)
    (Algebra.isOpen_smoothLocus (R := k) (A := B)).isClosed_compl.isLocallyClosed
  have hm := (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mp hc
  apply hq
  apply smooth_at k q.asIdeal
  intro h
  have hf := Ring.isField_iff_maximal_bot.mpr (h ▸ hm : (⊥ : Ideal B).IsMaximal)
  exact zero_ne_one ((ringKrullDim_eq_zero_of_isField hf).symm.trans hd)

end Regular

variable {F : Type} [Field F] [Algebra k F]

section Functions
open scoped IntermediateField
open IntermediateField

lemma separating [PerfectField k] [Algebra.EssFiniteType k F] (hd : Algebra.trdeg k F = 1) :
    ∃ t : F, Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ F := by
  obtain ⟨s,hs,hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k F
  have hc := hs.cardinalMk_eq_trdeg.trans hd
  have hcard : s.card = 1 := by simpa using hc
  obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp hcard
  refine ⟨t,hs.1.transcendental ⟨t,by simp⟩,?_⟩
  rw [Finset.coe_singleton] at hsep
  exact hsep

open scoped IntermediateField.algebraAdjoinAdjoin

structure Chart (k : Type) [Field k] {F : Type} [Field F] [Algebra k F]
    (t : F) (B : Subalgebra k F) : Prop where
  mem : ∀ x : F, x ∈ B ↔ _root_.IsIntegral (Algebra.adjoin k {t}) x
  frac : IsFractionRing B F
  finite : Algebra.FiniteType k B
  dedekind : IsDedekindDomain B
  dim : ringKrullDim B = 1

lemma chart_exists [Algebra.EssFiniteType k F] (t : F) (ht : Transcendental k t)
    (hs : Algebra.IsSeparable k⟮t⟯ F) : ∃ B : Subalgebra k F, Chart k t B := by
  let R := Algebra.adjoin k ({t} : Set F)
  let K := k⟮t⟯
  let B := integralClosure R F
  let e : k[X] ≃ₐ[k] R := Polynomial.algEquivOfTranscendental k t ht
  have : IsPrincipalIdealRing R := IsPrincipalIdealRing.of_surjective e.toRingEquiv e.surjective
  have : Algebra.EssFiniteType K F := .of_comp k K F
  have : Module.Finite K F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : Module.Finite R B := IsIntegralClosure.finite R K F B
  have : Algebra.FiniteType k R := Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton t)
  have hfin : Algebra.FiniteType k B :=
    Algebra.FiniteType.trans (R := k) (S := R) (A := B) inferInstance inferInstance
  have hfrac : IsFractionRing B F := IsIntegralClosure.isFractionRing_of_finite_extension R K F B
  have hDed : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain R K F B
  refine ⟨B.restrictScalars k,fun _ => Iff.rfl,hfrac,hfin,hDed,?_⟩
  change ringKrullDim B = 1
  have hinj : Function.Injective (algebraMap R B) := by
    intro x y hxy
    apply Subtype.ext
    have hvxy := congrArg (fun z : B => (z : F)) hxy
    simpa using hvxy
  rw [Ruling.integral_dim (A := R) (B := B) hinj,
    ringKrullDim_eq_of_ringEquiv e.symm.toRingEquiv,
    Polynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,zero_add]

lemma both_charts [PerfectField k] [Algebra.EssFiniteType k F] (hd : Algebra.trdeg k F = 1) :
    ∃ (t : F) (B D : Subalgebra k F), t ≠ 0 ∧ Chart k t B ∧ Chart k t⁻¹ D := by
  obtain ⟨t,ht,hs⟩ := separating hd
  have hi : Transcendental k t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
  have he : k⟮t⁻¹⟯ = k⟮t⟯ := by
    apply le_antisymm
    · exact adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self k t))
    · exact adjoin_simple_le_iff.mpr (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹))
  obtain ⟨B,hB⟩ := chart_exists t ht hs
  obtain ⟨D,hD⟩ := chart_exists t⁻¹ hi (by rw [he]; exact hs)
  exact ⟨t,B,D,(fun e => ht (by rw [e]; exact isAlgebraic_zero)),hB,hD⟩

end Functions

section Equations

-- Each coefficient in a monic equation is a linear combination of the
-- coordinates 1,t,...,t^n. The same bound works for all generators.
def Bounded (k : Type) [Field k] {F : Type} [Field F] [Algebra k F]
    (t : F) (n : ℕ) (x : F) : Prop :=
  ∃ (m : ℕ) (a : Fin m → k[X]), (∀ i, (a i).natDegree ≤ n) ∧
    x ^ m + ∑ i : Fin m, Polynomial.aeval t (a i) * x ^ (i : ℕ) = 0

lemma bound_one {t x : F} (hx : _root_.IsIntegral (Algebra.adjoin k {t}) x) :
    ∃ N : ℕ, ∀ n ≥ N, Bounded k t n x := by
  obtain ⟨p,hp,he⟩ := hx
  change Polynomial.aeval x p = 0 at he
  choose a ha using fun i : Fin p.natDegree =>
    Algebra.adjoin_mem_exists_aeval k t (p.coeff i).property
  refine ⟨Finset.univ.sup (fun i => (a i).natDegree),fun n hn =>
    ⟨p.natDegree,a,fun i => (Finset.le_sup (f := fun i => (a i).natDegree)
      (Finset.mem_univ i)).trans hn,?_⟩⟩
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree,
    one_smul, add_comm, ← Fin.sum_univ_eq_sum_range] at he
  simp_rw [Algebra.smul_def, Subalgebra.algebraMap_apply, ← ha] at he
  exact he

lemma bound_set {t : F} {B : Subalgebra k F} (h : Chart k t B) :
    ∃ (s : Set F) (N : ℕ), s.Finite ∧ Algebra.adjoin k s = B ∧
      ∀ n ≥ N, ∀ x ∈ s, Bounded k t n x := by
  obtain ⟨s,hs⟩ := B.fg_iff_finiteType.mpr h.finite
  choose N hN using fun x : s => bound_one ((h.mem x).mp
    (hs ▸ (Algebra.subset_adjoin x.property : x.val ∈ Algebra.adjoin k (s : Set F))))
  refine ⟨s,Finset.univ.sup N,s.finite_toSet,hs,?_⟩
  exact fun n hn x hx => hN ⟨x,hx⟩ n
    ((Finset.le_sup (f := N) (Finset.mem_univ _)).trans hn)

lemma reverse_power {t : F} (ht : t ≠ 0) {i n : ℕ} (hi : i ≤ n) :
    (t⁻¹) ^ n * t ^ i = (t⁻¹) ^ (n-i) := by
  have hc : (t⁻¹)^i * t^i = 1 := by rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero i ht)]
  conv_lhs => rw [← Nat.sub_add_cancel hi,pow_add,mul_assoc,hc,mul_one]

lemma reverse_coeff {t : F} (ht : t ≠ 0) {n : ℕ} (p : k[X]) (hp : p.natDegree ≤ n) :
    (t⁻¹) ^ n * Polynomial.aeval t p ∈ Algebra.adjoin k {t⁻¹} := by
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun i hi => ?_
  have hi' := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hp
  rw [mul_smul_comm, reverse_power ht hi']
  exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) _) _

lemma reverse_integral {t x : F} (ht : t ≠ 0) {n : ℕ} (hx : Bounded k t n x) :
    _root_.IsIntegral (Algebra.adjoin k {t⁻¹}) ((t⁻¹) ^ n * x) := by
  obtain ⟨m,a,ha,he⟩ := hx
  let R := Algebra.adjoin k ({t⁻¹} : Set F)
  let u := (t⁻¹) ^ n
  have hu : u ∈ R := R.pow_mem (Algebra.self_mem_adjoin_singleton _ _) _
  let b (i : Fin m) : R := ⟨u ^ (m-i.val-1) * (u * Polynomial.aeval t (a i)),
    R.mul_mem (R.pow_mem hu _) (reverse_coeff ht _ (ha i))⟩
  let p := (Polynomial.X : R[X]) ^ m + ∑ i : Fin m, Polynomial.C (b i) * Polynomial.X ^ i.val
  refine ⟨p,Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt b),?_⟩
  change Polynomial.aeval (u*x) p = 0
  unfold p
  rw [map_add,map_pow,Polynomial.aeval_X,mul_pow,map_sum]
  trans u ^ m * (x ^ m + ∑ i : Fin m, Polynomial.aeval t (a i) * x ^ i.val)
  · rw [mul_add,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,Polynomial.aeval_C,map_pow,Polynomial.aeval_X,mul_pow]
    change u ^ (m-i.val-1) * (u * _) * (u ^ i.val * _) = _
    have hh : u ^ (m-i.val-1) * u * u ^ i.val = u ^ m := by
      rw [← pow_succ,← pow_add,show m-i.val-1+1+i.val = m by omega]
    rw [← hh]
    ring
  · rw [he,mul_zero]

end Equations

section Coordinates

variable {ι : Type}

lemma scale {R : Type} [CommRing R] [Algebra k R] (v : ι → R) (c : R)
    {p : MvPolynomial ι k} {d : ℕ} (hp : p.IsHomogeneous d) :
    MvPolynomial.aeval (fun i => c * v i) p = c ^ d * MvPolynomial.aeval v p := by
  rw [p.as_sum,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [MvPolynomial.aeval_monomial,MvPolynomial.aeval_monomial,
    hp.degree_eq_sum_deg_support ha]
  simp only [Finsupp.prod,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  ring

def Tests (v : ι → F) (I : Ideal (MvPolynomial ι k)) : Prop :=
  ∀ {d : ℕ} {p : MvPolynomial ι k}, 0 < d → p.IsHomogeneous d →
    MvPolynomial.aeval v p = 0 → p ∈ I

lemma kill_powers {v : ι → F} {I : Ideal (MvPolynomial ι k)} [I.IsPrime]
    (H : Tests v I) (t : F) {n : ℕ} (hn : 0 < n)
    (a : ι) (ha : v a = t ^ n) (h : MvPolynomial.X a ∈ I)
    (b : ι) (hb : v b = 1) (j : ℕ) (hj : j ≤ n) (i : ι) (hi : v i = t ^ j)
    (h0 : MvPolynomial.X b ∈ I) : MvPolynomial.X i ∈ I := by
  apply Ideal.IsPrime.mem_of_pow_mem (show I.IsPrime from inferInstance) n
  let r : MvPolynomial ι k := MvPolynomial.X a ^ j * MvPolynomial.X b ^ (n-j)
  have hr : r.IsHomogeneous n := by
    simpa only [Nat.add_sub_of_le hj] using
      (MvPolynomial.isHomogeneous_X_pow (R := k) a j).mul
        (MvPolynomial.isHomogeneous_X_pow b (n-j))
  have hm : r ∈ I := by
    by_cases hj' : j = 0
    · simpa only [r,hj',pow_zero,one_mul,Nat.sub_zero] using I.pow_mem_of_mem h0 n hn
    · exact I.mul_mem_right _ (I.pow_mem_of_mem h _ (Nat.pos_of_ne_zero hj'))
  have hz : MvPolynomial.X i ^ n - r ∈ I := by
    apply H (p := MvPolynomial.X i ^ n - r) hn (show MvPolynomial.X i ^ n - r ∈ MvPolynomial.homogeneousSubmodule ι k n from
      sub_mem (MvPolynomial.isHomogeneous_X_pow _ _) hr)
    simp [r,hi,ha,hb,← pow_mul,mul_comm j n]
  simpa using I.add_mem hz hm

lemma kill_coeff {v : ι → F} {I : Ideal (MvPolynomial ι k)} (t : F) (n : ℕ)
    (h : ∀ j ≤ n, ∃ i, v i = t ^ j ∧ MvPolynomial.X i ∈ I)
    (p : k[X]) (hp : p.natDegree ≤ n) :
    ∃ q : MvPolynomial ι k, q.IsHomogeneous 1 ∧ q ∈ I ∧
      MvPolynomial.aeval v q = Polynomial.aeval t p := by
  choose f hf using fun j : Fin (p.natDegree+1) => h j (by omega)
  let q (j : Fin (p.natDegree+1)) : MvPolynomial ι k :=
    MvPolynomial.C (p.coeff j) * MvPolynomial.X (f j)
  refine ⟨∑ j, q j,MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
    MvPolynomial.isHomogeneous_C_mul_X _ _, I.sum_mem fun j _ =>
      I.mul_mem_left _ (hf j).2,?_⟩
  rw [map_sum, Polynomial.aeval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => by simp [q,(hf j).1, Algebra.smul_def]

lemma kill_integral {v : ι → F} {I : Ideal (MvPolynomial ι k)} [I.IsPrime]
    (H : Tests v I) (t : F) (n : ℕ)
    (h : ∀ j ≤ n, ∃ i, v i = t ^ j ∧ MvPolynomial.X i ∈ I)
    (b : ι) (hb : v b = 1) (i : ι) (hi : Bounded k t n (v i)) :
    MvPolynomial.X i ∈ I := by
  obtain ⟨m,a,ha,he⟩ := hi
  have hm : 0 < m := by
    by_contra! e
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero e
    subst m
    norm_num at he
  choose q hq hI hv using fun j => kill_coeff t n h (a j) (ha j)
  let r (j : Fin m) := q j * MvPolynomial.X i ^ j.val * MvPolynomial.X b ^ (m-j.val-1)
  have hr (j : Fin m) : (r j).IsHomogeneous m := by
    have hq' : (q j).IsHomogeneous 1 := hq j
    have hh := (hq'.mul (MvPolynomial.isHomogeneous_X_pow i j.val)).mul
      (MvPolynomial.isHomogeneous_X_pow b (m-j.val-1))
    rwa [show 1+j.val+(m-j.val-1) = m by omega] at hh
  have hs : ∑ j, r j ∈ I := I.sum_mem fun j _ =>
    I.mul_mem_right _ (I.mul_mem_right _ (hI j))
  apply Ideal.IsPrime.mem_of_pow_mem (show I.IsPrime from inferInstance) m
  apply (I.add_mem_iff_left hs).mp
  apply H hm ((MvPolynomial.isHomogeneous_X_pow i m).add
    (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => hr j))
  simp only [map_add,map_pow,map_sum,r,map_mul,MvPolynomial.aeval_X,hv,hb,one_pow,mul_one]
  exact he

local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

lemma some_variable {N : ℕ} (x : Proj (projectiveGrading k N)) :
    ∃ i, x ∈ Proj.basicOpen (projectiveGrading k N) (MvPolynomial.X i) := by
  obtain ⟨d,p,hd,hp,hx,-⟩ := OMA.R_mo_384850_R1_H2_R1.positive_basic
    (projectiveGrading k N) (U := ⊤) (x := x) trivial
  let I := x.asHomogeneousIdeal.toIdeal
  by_contra h
  have hall (i : Fin (N+1)) : MvPolynomial.X i ∈ I := by
    by_contra hn
    exact h ⟨i,hn⟩
  let f := Ideal.Quotient.mkₐ k I
  have he : f = MvPolynomial.aeval (fun _ => (0 : MvPolynomial (Fin (N+1)) k ⧸ I)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hall i)
  apply hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f p = 0
  rw [he]
  simpa [zero_pow hd.ne'] using scale (fun _ : Fin (N+1) =>
    (0 : MvPolynomial (Fin (N+1)) k ⧸ I)) 0 (p := p) (d := d) hp

end Coordinates

section Projective

local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
open HomogeneousLocalization
variable {N : ℕ} {B : Subalgebra k F}

lemma range_on_open {U V X : Scheme.{0}} (g : U ⟶ V) (j : V ⟶ X)
    [IsClosedImmersion g] [IsOpenImmersion j] {x : X}
    (hx : x ∈ closure (Set.range (g ≫ j))) (hj : x ∈ Set.range j) :
    x ∈ Set.range (g ≫ j) := by
  obtain ⟨y,rfl⟩ := hj
  have hh : y ∈ j ⁻¹' closure (Set.range (g ≫ j)) := hx
  have he : Set.range (g ≫ j) = j '' Set.range g := by
    rw [← Set.range_comp]
    rfl
  rw [j.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage j.continuous,
    he,Set.preimage_image_eq _ j.isOpenEmbedding.injective,
    g.isClosedMap.isClosed_range.closure_eq] at hh
  rw [he]
  exact Set.mem_image_of_mem j hh

lemma ker_reduced {U X : Scheme.{0}} [AlgebraicGeometry.IsReduced U] (f : U ⟶ X) [QuasiCompact f] :
    Scheme.IdealSheafData.vanishingIdeal f.ker.support = f.ker := by
  rw [Scheme.IdealSheafData.vanishingIdeal_support]
  apply Scheme.IdealSheafData.ext
  funext V
  rw [Scheme.IdealSheafData.radical_ideal, f.ker_apply]
  apply Ideal.radical_eq_iff.mpr
  rintro a ⟨n,hn⟩
  rw [RingHom.mem_ker,map_pow] at hn
  exact RingHom.mem_ker.mpr (IsNilpotent.eq_zero ⟨n,hn⟩)

lemma common_image {U V X : Scheme.{0}} [AlgebraicGeometry.IsReduced U] [AlgebraicGeometry.IsReduced V]
    (f : U ⟶ X) (g : V ⟶ X) [QuasiCompact f] [QuasiCompact g]
    [IsImmersion f] [IsImmersion g] (h : closure (Set.range f) = closure (Set.range g)) :
    ∃ j : V ⟶ f.image, IsOpenImmersion j ∧ j ≫ f.imageι = g := by
  have he : f.ker.support = g.ker.support := by
    apply SetLike.coe_injective
    rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker,h]
  have hk : f.ker = g.ker := by rw [← ker_reduced f,he,ker_reduced g]
  change ∃ j : V ⟶ f.ker.subscheme, IsOpenImmersion j ∧ j ≫ f.ker.subschemeι = g
  rw [hk]
  exact ⟨g.toImage,inferInstance,g.toImage_imageι⟩

variable (v : Fin (N+1) → B) (i : Fin (N+1)) (hi : v i = 1)

def dehom (hi : v i = 1) :
    Away (projectiveGrading k N) (MvPolynomial.X i) →+* B :=
  let e := (MvPolynomial.aeval (R := k) v).toRingHom
  (Localization.awayLift e (MvPolynomial.X i) (by
    change IsUnit (MvPolynomial.aeval v (MvPolynomial.X i))
    rw [MvPolynomial.aeval_X,hi]
    exact isUnit_one)).comp (algebraMap _ (Localization.Away (MvPolynomial.X i)))

lemma dehom_mk {p : MvPolynomial (Fin (N+1)) k} {d : ℕ}
    (hp : p ∈ projectiveGrading k N d) :
    dehom v i hi (Away.isLocalizationElem (𝒜 := projectiveGrading k N)
      (f := MvPolynomial.X i) (d := 1) (g := p) (e := d)
      (MvPolynomial.isHomogeneous_X k i) hp) = MvPolynomial.aeval v p := by
  let e := (MvPolynomial.aeval (R := k) v).toRingHom
  have he : e (MvPolynomial.X i) * 1 = 1 := by
    change MvPolynomial.aeval v (MvPolynomial.X i) * 1 = 1
    rw [MvPolynomial.aeval_X,hi,one_mul]
  unfold dehom
  simp only [RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,
    Away.isLocalizationElem]
  exact (Localization.awayLift_mk e _ (p ^ 1) 1 he d).trans (by simp [e])

lemma dehom_C (c : k) :
    dehom v i hi (fromZeroRingHom (projectiveGrading k N) _
      (constantPolynomial k N c)) = algebraMap k B c := by
  let e := (MvPolynomial.aeval (R := k) v).toRingHom
  have he : e (MvPolynomial.X i) * 1 = 1 := by
    change MvPolynomial.aeval v (MvPolynomial.X i) * 1 = 1
    rw [MvPolynomial.aeval_X,hi,one_mul]
  have hu := isUnit_iff_exists_inv.mpr ⟨(1 : B),he⟩
  change IsLocalization.Away.lift (MvPolynomial.X i) hu
    (algebraMap (MvPolynomial (Fin (N+1)) k) (Localization.Away (MvPolynomial.X i))
      (MvPolynomial.C c)) = _
  rw [IsLocalization.Away.lift_eq]
  exact MvPolynomial.aeval_C v c

lemma dehom_surjective (hv : Algebra.adjoin k (Set.range (fun j => (v j : F))) = B) :
    Function.Surjective (dehom v i hi) := by
  intro b
  have hb : b.val ∈ (MvPolynomial.aeval (R := k) (fun j => (v j : F))).range := by
    rw [MvPolynomial.aeval_range,hv]
    exact b.property
  obtain ⟨p,hp⟩ := hb
  have he : MvPolynomial.aeval v p = b := by
    apply Subtype.ext
    change B.val (MvPolynomial.aeval v p) = _
    rw [MvPolynomial.comp_aeval_apply]
    exact hp
  rw [← he]
  clear he hp
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact ⟨_,dehom_C v i hi a⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b,by rw [map_add,ha,hb,map_add]⟩
  | mul_X p j hp =>
    obtain ⟨a,ha⟩ := hp
    have hj := dehom_mk v i hi (d := 1) (p := MvPolynomial.X j)
      (MvPolynomial.isHomogeneous_X k j)
    exact ⟨a * Away.isLocalizationElem (𝒜 := projectiveGrading k N)
      (f := MvPolynomial.X i) (d := 1) (g := MvPolynomial.X j) (e := 1)
      (MvPolynomial.isHomogeneous_X k i) (MvPolynomial.isHomogeneous_X k j),
      by rw [map_mul,ha,hj,map_mul]⟩

lemma closure_test {U : Scheme.{0}} (f : U ⟶ Proj (projectiveGrading k N))
    (w : Fin (N+1) → F)
    (h : ∀ {d : ℕ} {p : MvPolynomial (Fin (N+1)) k}, 0 < d → p.IsHomogeneous d →
      ((∃ y, f y ∈ Proj.basicOpen (projectiveGrading k N) p) ↔ MvPolynomial.aeval w p ≠ 0))
    (x : Proj (projectiveGrading k N)) :
    x ∈ closure (Set.range f) ↔ Tests w x.asHomogeneousIdeal.toIdeal := by
  constructor
  · intro hx d p hd hp he
    by_contra hn
    obtain ⟨_,hy,y,rfl⟩ := mem_closure_iff.mp hx _
      (Proj.basicOpen (projectiveGrading k N) p).isOpen hn
    exact (h hd hp).mp ⟨y,hy⟩ he
  · intro H
    apply mem_closure_iff.mpr
    intro W ho hx
    obtain ⟨d,p,hd,hp,hx',hsub⟩ := OMA.R_mo_384850_R1_H2_R1.positive_basic
      (projectiveGrading k N) (U := ⟨W,ho⟩) hx
    obtain ⟨y,hy⟩ := (h (p := p) hd hp).mpr (fun he => hx' (H hd hp he))
    exact ⟨f y,hsub hy,y,rfl⟩

lemma project_chart (w : Fin (N+1) → F) (i : Fin (N+1)) (hi : w i = 1)
    (hw : Algebra.adjoin k (Set.range w) = B) :
    ∃ f : Spec (.of B) ⟶ projectiveSpace k N, IsImmersion f ∧
      f ≫ projectiveSpaceMap k N = Spec.map (CommRingCat.ofHom (algebraMap k B)) ∧
      ∀ x : Proj (projectiveGrading k N),
        (x ∈ closure (Set.range f) ↔ Tests w x.asHomogeneousIdeal.toIdeal) ∧
        (x ∈ closure (Set.range f) →
          x ∈ Proj.basicOpen (projectiveGrading k N) (MvPolynomial.X i) → x ∈ Set.range f) := by
  change ∃ f : Spec (.of B) ⟶ Proj (projectiveGrading k N),
    IsImmersion f ∧
      f ≫ (Proj.toSpecZero (projectiveGrading k N) ≫
        Spec.map (CommRingCat.ofHom (constantPolynomial k N))) =
        Spec.map (CommRingCat.ofHom (algebraMap k B)) ∧
      ∀ x : Proj (projectiveGrading k N),
        (x ∈ closure (Set.range f) ↔ Tests w x.asHomogeneousIdeal.toIdeal) ∧
        (x ∈ closure (Set.range f) →
          x ∈ Proj.basicOpen (projectiveGrading k N) (MvPolynomial.X i) → x ∈ Set.range f)
  let v (j : Fin (N+1)) : B := ⟨w j,by rw [← hw]; exact Algebra.subset_adjoin (Set.mem_range_self j)⟩
  have hv : v i = 1 := Subtype.ext hi
  let g := Spec.map (CommRingCat.ofHom (dehom v i hv))
  have hg : IsClosedImmersion g := IsClosedImmersion.spec_of_surjective _
    (dehom_surjective v i hv hw)
  have hx : MvPolynomial.X i ∈ projectiveGrading k N 1 := MvPolynomial.isHomogeneous_X k i
  let j : Spec (.of (Away (projectiveGrading k N) (MvPolynomial.X i))) ⟶
      Proj (projectiveGrading k N) :=
    Proj.awayι (projectiveGrading k N) (MvPolynomial.X i) hx Nat.one_pos
  have hjopen : IsOpenImmersion j := by
    change IsOpenImmersion (Proj.awayι (projectiveGrading k N) (MvPolynomial.X i) hx Nat.one_pos)
    infer_instance
  refine ⟨g ≫ j,inferInstance,?_,fun x => ⟨?_,?_⟩⟩
  · unfold j g
    rw [Category.assoc,Proj.awayι_toSpecZero_assoc,← Spec.map_comp,← Spec.map_comp]
    congr 1
    ext c
    simpa using congrArg (fun x : B => (x : F)) (dehom_C v i hv c)
  · apply closure_test _ w
    intro d p hd hp
    have hh := Proj.awayι_preimage_basicOpen (𝒜 := projectiveGrading k N)
      hx Nat.one_pos (g := p) (m' := d) hp hd
    let z := Away.isLocalizationElem (𝒜 := projectiveGrading k N) hx (g := p) (e := d) hp
    have hz : B.val (dehom v i hv z) = MvPolynomial.aeval w p := by
      rw [show dehom v i hv z = MvPolynomial.aeval v p from
        dehom_mk v i hv (p := p) (d := d) hp,MvPolynomial.comp_aeval_apply]
      rfl
    have he (y : PrimeSpectrum B) : (g ≫ j) y ∈ Proj.basicOpen (projectiveGrading k N) p ↔
        dehom v i hv z ∉ y.asIdeal := by
      change g y ∈ j ⁻¹ᵁ Proj.basicOpen (projectiveGrading k N) p ↔ _
      unfold j
      rw [hh]
      rfl
    rw [show (∃ y, (g ≫ j) y ∈ Proj.basicOpen (projectiveGrading k N) p) ↔
        (∃ y, dehom v i hv z ∉ y.asIdeal) from exists_congr fun y => he y,
      show MvPolynomial.aeval w p = B.val (dehom v i hv z) from hz.symm]
    constructor
    · rintro ⟨y,hy⟩ h
      apply hy
      rw [show dehom v i hv z = 0 from Subtype.ext h]
      exact y.asIdeal.zero_mem
    · intro h
      refine ⟨⟨⊥,inferInstance⟩,fun he' => h ?_⟩
      rw [show dehom v i hv z = 0 from he',map_zero]
  · intro h hj
    apply range_on_open g j h
    change x ∈ j.opensRange
    unfold j
    rw [Proj.opensRange_awayι]
    exact hj

end Projective

section Embedding

open scoped BigOperators
local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra

omit [Field F] in
lemma enumerate {S : Set F} (hs : S.Finite) (hn : S.Nonempty) :
    ∃ (N : ℕ) (w : Fin (N+1) → F), Set.range w = S := by
  let := hs.fintype
  have : Nonempty S := hn.to_subtype
  obtain ⟨N,hN⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := S)).ne'
  let e := (Fintype.equivFinOfCardEq hN).symm
  refine ⟨N,fun i => (e i).val,Set.ext fun x => ⟨?_,?_⟩⟩
  · rintro ⟨i,rfl⟩
    exact (e i).property
  · intro hx
    exact ⟨e.symm ⟨x,hx⟩,by simp⟩

variable {B D : Subalgebra k F} {t : F}

lemma Chart.pow_mem (h : Chart k t B) (j : ℕ) : t ^ j ∈ B := by
  apply B.pow_mem
  apply (h.mem t).mpr
  exact isIntegral_algebraMap (x := (⟨t,Algebra.self_mem_adjoin_singleton k t⟩ :
    Algebra.adjoin k {t}))

lemma coordinates (ht : t ≠ 0) (hB : Chart k t B) (hD : Chart k t⁻¹ D) :
    ∃ (N n : ℕ) (w : Fin (N+1) → F), 0 < n ∧
      (∀ j ≤ n, ∃ i, w i = t ^ j) ∧
      Algebra.adjoin k (Set.range w) = B ∧
      Algebra.adjoin k (Set.range (fun i => (t⁻¹)^n * w i)) = D ∧
      ∀ i, (∃ j ≤ n, w i = t ^ j) ∨ Bounded k t n (w i) ∨
        Bounded k t⁻¹ n ((t⁻¹)^n * w i) := by
  obtain ⟨s,l,hs,es,bs⟩ := bound_set hB
  obtain ⟨r,m,hr,er,br⟩ := bound_set hD
  let n := l+m+1
  have Hs := bs n (by omega)
  have Hr := br n (by omega)
  let S := ((fun j : ℕ => t ^ j) '' Set.Iic n) ∪ s ∪ ((fun x => t ^ n * x) '' r)
  have hpow (j : ℕ) (hj : j ≤ n) : t ^ j ∈ S := Or.inl (Or.inl ⟨j,hj,rfl⟩)
  have hf : S.Finite := (((Set.finite_Iic n).image _).union hs).union (hr.image _)
  obtain ⟨N,w,hw⟩ := enumerate hf ⟨_,hpow n le_rfl⟩
  have hc (y : F) : (t⁻¹)^n * (t^n*y) = y := by
    rw [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero n ht)]
  refine ⟨N,n,w,by omega,fun j hj => (show t^j ∈ Set.range w by rw [hw]; exact hpow j hj),
    ?_,?_,?_⟩
  · rw [hw]
    refine le_antisymm (Algebra.adjoin_le ?_) ?_
    · rintro x ((⟨j,hj,rfl⟩ | hx) | ⟨y,hy,rfl⟩)
      · exact hB.pow_mem _
      · exact (show s ⊆ B from es ▸ Algebra.subset_adjoin) hx
      · apply (hB.mem _).mpr
        have hrev := reverse_integral (t := t⁻¹) (inv_ne_zero ht) (Hr y hy)
        rw [inv_inv] at hrev
        exact hrev
    · rw [← es]
      exact Algebra.adjoin_mono (fun _ hx => Or.inl (Or.inr hx))
  · refine le_antisymm (Algebra.adjoin_le ?_) ?_
    · rintro _ ⟨i,rfl⟩
      change (t⁻¹)^n * w i ∈ (D : Set F)
      have hi : w i ∈ S := hw ▸ Set.mem_range_self i
      rcases hi with ((⟨j,hj,he⟩ | hx) | ⟨y,hy,he⟩)
      · rw [← he, reverse_power ht hj]
        exact hD.pow_mem _
      · exact (hD.mem _).mpr (reverse_integral ht (Hs _ hx))
      · rw [← he,hc]
        exact (show r ⊆ D from er ▸ Algebra.subset_adjoin) hy
    · rw [← er]
      apply Algebra.adjoin_mono
      intro y hy
      obtain ⟨i,hi⟩ : t^n*y ∈ Set.range w := hw.symm ▸ (show t^n*y ∈ S from Or.inr ⟨y,hy,rfl⟩)
      exact ⟨i,by change (t⁻¹)^n * w i = y; rw [hi,hc]⟩
  · intro i
    have hi : w i ∈ S := hw ▸ Set.mem_range_self i
    rcases hi with ((⟨j,hj,he⟩ | hx) | ⟨y,hy,he⟩)
    · exact Or.inl ⟨j,hj,he.symm⟩
    · exact Or.inr (Or.inl (Hs _ hx))
    · exact Or.inr (Or.inr (by rw [← he,hc]; exact Hr y hy))

lemma tests_scale {ι : Type} (w : ι → F) (c : F) (hc : c ≠ 0)
    (I : Ideal (MvPolynomial ι k)) :
    Tests w I ↔ Tests (fun i => c * w i) I := by
  constructor
  · intro H d p hd hp he
    rw [scale w c hp] at he
    exact H hd hp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hc))
  · intro H d p hd hp he
    exact H hd hp (by rw [scale w c hp,he,mul_zero])

lemma covers {N n : ℕ} (ht : t ≠ 0) (hn : 0 < n)
    (w : Fin (N+1) → F) (hp : ∀ j ≤ n, ∃ i, w i = t ^ j)
    (hcase : ∀ i, (∃ j ≤ n, w i = t ^ j) ∨ Bounded k t n (w i) ∨
        Bounded k t⁻¹ n ((t⁻¹)^n * w i))
    (a b : Fin (N+1)) (ha : w a = t^n) (hb : w b = 1)
    (x : Proj (projectiveGrading k N)) (H : Tests w x.asHomogeneousIdeal.toIdeal) :
    x ∈ Proj.basicOpen (projectiveGrading k N) (MvPolynomial.X b) ∨
    x ∈ Proj.basicOpen (projectiveGrading k N) (MvPolynomial.X a) := by
  let I := x.asHomogeneousIdeal.toIdeal
  have : I.IsPrime := x.isPrime
  let v := fun i => (t⁻¹)^n * w i
  have hv : v a = 1 := by simp [v,ha,inv_pow,ht]
  by_contra h
  have h0 : MvPolynomial.X b ∈ I := by by_contra hh; exact h (Or.inl hh)
  have h1 : MvPolynomial.X a ∈ I := by by_contra hh; exact h (Or.inr hh)
  have kill := fun j hj i hi => kill_powers H t hn a ha h1 b hb j hj i hi h0
  have hp' (j : ℕ) (hj : j ≤ n) : ∃ i, w i = t^j ∧ MvPolynomial.X i ∈ I := by
    obtain ⟨i,hi⟩ := hp j hj
    exact ⟨i,hi,kill j hj i hi⟩
  have hv' (j : ℕ) (hj : j ≤ n) : ∃ i, v i = (t⁻¹)^j ∧ MvPolynomial.X i ∈ I := by
    obtain ⟨i,hi,hm⟩ := hp' (n-j) (by omega)
    exact ⟨i,by unfold v; rw [hi,reverse_power ht (Nat.sub_le _ _),Nat.sub_sub_self hj],hm⟩
  obtain ⟨i,hi⟩ := some_variable x
  apply hi
  rcases hcase i with (⟨j,hj,he⟩ | he | he)
  · exact kill j hj i he
  · exact kill_integral H t n hp' b hb i he
  · have Hv : Tests v I := (tests_scale w _ (pow_ne_zero n (inv_ne_zero ht)) I).mp H
    exact kill_integral Hv t⁻¹ n hv' a hv i he

lemma embed (ht : t ≠ 0) (hB : Chart k t B) (hD : Chart k t⁻¹ D) :
    ∃ (C : Over (Spec (.of k))) (j : Spec (.of B) ⟶ C.left) (l : Spec (.of D) ⟶ C.left),
      ProjectiveOver C ∧ IsOpenImmersion j ∧ IsOpenImmersion l ∧ IsDominant j ∧
      j ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap k B)) ∧
      l ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap k D)) ∧
      ∀ x : C.left, x ∈ Set.range j ∨ x ∈ Set.range l := by
  obtain ⟨N,n,w,hn,hp,hw,hv,hh⟩ := coordinates ht hB hD
  obtain ⟨a,ha⟩ := hp n le_rfl
  obtain ⟨b,hb⟩ := hp 0 (Nat.zero_le _)
  rw [pow_zero] at hb
  let v := fun i => (t⁻¹)^n * w i
  have hva : v a = 1 := by simp [v,ha,inv_pow,ht]
  obtain ⟨f,hf,ef,Hf⟩ := project_chart w b hb hw
  obtain ⟨g,hg,eg,Hg⟩ := project_chart v a hva hv
  have := proper_proj (K := k) N
  have : QuasiSeparatedSpace (projectiveSpace k N) :=
    quasiSeparatedSpace_of_quasiSeparated (projectiveSpaceMap k N)
  have he : closure (Set.range f) = closure (Set.range g) := by
    ext x
    exact ((Hf x).1).trans
      ( (tests_scale (k := k) w ((t⁻¹)^n) (pow_ne_zero n (inv_ne_zero ht))
          (x.asHomogeneousIdeal.toIdeal)).trans ((Hg x).1).symm )
  obtain ⟨l,hl,el⟩ := common_image f g he
  let C := Over.mk (f.imageι ≫ projectiveSpaceMap k N)
  refine ⟨C,f.toImage,l,⟨N,f.imageι,inferInstance,rfl⟩,inferInstance,hl,inferInstance,
    ?_,?_,?_⟩
  · exact (f.toImage_imageι_assoc _).trans ef
  · change l ≫ f.imageι ≫ _ = _
    rw [← Category.assoc,el,eg]
  · intro y
    let x := f.imageι y
    have hx : x ∈ closure (Set.range f) := by
      rw [← f.support_ker, ← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨y,rfl⟩
    rcases covers ht hn w hp hh a b ha hb x ((Hf x).1.mp hx) with h | h
    · obtain ⟨z,hz⟩ := (Hf x).2 hx h
      left
      refine ⟨z,f.imageι.isEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply,f.toImage_imageι]
      exact hz
    · obtain ⟨z,hz⟩ := (Hg x).2 (he ▸ hx) h
      right
      refine ⟨z,f.imageι.isEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply,el]
      exact hz

end Embedding

section BaseChange
open scoped TensorProduct nonZeroDivisors
open CategoryTheory.Limits

variable {A : Type} [CommRing A] [IsDomain A] [Algebra k A]

lemma tensor_reduced [Finite k] (K : Type) [Field K] [Algebra k K] :
    _root_.IsReduced (K ⊗[k] A) := by
  let := Fintype.ofFinite k
  let f := FiniteField.frobeniusAlgHom k K
  let g := FiniteField.frobeniusAlgHom k A
  have hg : Function.Injective g := by
    intro x y h
    apply sub_eq_zero.mp
    apply (isReduced_iff_pow_one_lt (Fintype.card k) Fintype.one_lt_card).mp
      (inferInstance : _root_.IsReduced A) (x-y)
    change g (x-y) = 0
    rw [map_sub,h,sub_self]
  let φ := Algebra.TensorProduct.map f g
  have hi : Function.Injective φ :=
    TensorProduct.map_injective_of_flat_flat f.toLinearMap g.toLinearMap f.injective hg
  have he : φ = FiniteField.frobeniusAlgHom k (K ⊗[k] A) := by
    apply AlgHom.toLinearMap_injective
    apply TensorProduct.ext'
    intro a b
    change Algebra.TensorProduct.map f g (a ⊗ₜ[k] b) = (a ⊗ₜ[k] b) ^ Fintype.card k
    rw [Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.tmul_pow]
    rfl
  apply (isReduced_iff_pow_one_lt (Fintype.card k) Fintype.one_lt_card).mpr
  intro x hx
  apply hi
  rw [map_zero,he]
  exact hx

include A in
lemma tensor_frac (K : Type) [Field K] [Algebra k K] [IsDomain (K ⊗[k] A)]
    [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F] :
    IsDomain (K ⊗[k] F) := by
  let h := Algebra.TensorProduct.map (AlgHom.id k K) (IsScalarTower.toAlgHom k A F)
  let : Algebra (K ⊗[k] A) (K ⊗[k] F) := h.toRingHom.toAlgebra
  have : IsScalarTower K (K ⊗[k] A) (K ⊗[k] F) := IsScalarTower.of_algebraMap_eq fun x => by
    change x ⊗ₜ[k] (1 : F) = h (x ⊗ₜ[k] (1 : A))
    simp [h]
  let r : A →ₐ[k] K ⊗[k] A := Algebra.TensorProduct.includeRight
  have hr : Function.Injective r :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
  have : IsLocalization ((nonZeroDivisors A).map r) (K ⊗[k] F) := by
    apply IsLocalization.tensorProduct_tensorProduct_right k K (nonZeroDivisors A) F
    ext x
    change h ((1 : K) ⊗ₜ[k] x) = (1 : K) ⊗ₜ[k] (algebraMap A F x)
    simp [h]
  apply IsLocalization.isDomain_of_le_nonZeroDivisors (K ⊗[k] F)
    (M := (nonZeroDivisors A).map r)
  rintro _ ⟨x,hx,rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (fun he => nonZeroDivisors.ne_zero hx
    (hr (he.trans (map_zero r).symm)))

variable [Finite k]

include A in
lemma tensor_chart [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]
    [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A)))]
    (K : Type) [Field K] [Algebra k K] (B : Subalgebra k F) :
    IsDomain (K ⊗[k] B) := by
  let f : Spec (.of A) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k A))
  let y : Spec (.of K) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k K))
  let P : Scheme.{0} := pullback y f
  have hir : IrreducibleSpace P :=
    GeometricallyIrreducible.geometrically_irreducibleSpace (f := f) y _ _
      (IsPullback.of_hasPullback y f).flip
  have : IrreducibleSpace (Spec (.of (K ⊗[k] A))) :=
    (pullbackSpecIso k K A).hom.homeomorph.surjective.irreducibleSpace
      (pullbackSpecIso k K A).hom.continuous
  have : _root_.IsReduced (K ⊗[k] A) := tensor_reduced K
  have : IsDomain (K ⊗[k] A) := (affine_isIntegral_iff _).mp
    (isIntegral_of_irreducibleSpace_of_isReduced (Spec (.of (K ⊗[k] A))))
  have : IsDomain (K ⊗[k] F) := tensor_frac (A := A) K
  let u := Algebra.TensorProduct.map (AlgHom.id k K) B.val
  have hu : Function.Injective u :=
    TensorProduct.map_injective_of_flat_flat (LinearMap.id (R := k) (M := K))
      B.val.toLinearMap Function.injective_id Subtype.val_injective
  exact hu.isDomain u.toRingHom

include A in
lemma geometric_chart [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]
    [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A)))]
    (B : Subalgebra k F) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
  constructor
  intro K _ y Z u v H
  let g := Spec.preimage y
  let : Algebra k K := g.hom.toAlgebra
  have he : Spec.map (CommRingCat.ofHom (algebraMap k K)) = y := Spec.map_preimage y
  have : IsDomain (K ⊗[k] B) := tensor_chart (A := A) K B
  let e : Z ≅ Spec (.of (K ⊗[k] B)) :=
    (show IsPullback v u (Spec.map (CommRingCat.ofHom (algebraMap k K)))
      (Spec.map (CommRingCat.ofHom (algebraMap k B))) by rw [he]; exact H.flip).isoPullback ≪≫
      pullbackSpecIso k K B
  exact AlgebraicGeometry.IsIntegral.of_isIso e.inv

lemma irreducible_of_dense {U X : Scheme.{0}} (j : U ⟶ X) [IrreducibleSpace U]
    (hj : DenseRange j) : IrreducibleSpace X := by
  apply (irreducibleSpace_def _).mpr
  have h := ((IrreducibleSpace.isIrreducible_univ U).image j j.continuous.continuousOn).closure
  rw [Set.image_univ,denseRange_iff_closure_range.mp hj] at h
  exact h

lemma reduced_cover {U V X : Scheme.{0}} (j : U ⟶ X) (l : V ⟶ X)
    [IsOpenImmersion j] [IsOpenImmersion l] [AlgebraicGeometry.IsReduced U] [AlgebraicGeometry.IsReduced V]
    (cover : ∀ x, x ∈ Set.range j ∨ x ∈ Set.range l) : AlgebraicGeometry.IsReduced X := by
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    rcases cover x with (⟨z,rfl⟩ | ⟨z,rfl⟩)
    · exact isReduced_of_injective _ (asIso (j.stalkMap z)).commRingCatIsoToRingEquiv.injective
    · exact isReduced_of_injective _ (asIso (l.stalkMap z)).commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk _

omit [Finite k] in
lemma global_integral {U V X : Scheme.{0}} (g : X ⟶ Spec (.of k))
    (j : U ⟶ X) (l : V ⟶ X) [IsOpenImmersion j] [IsOpenImmersion l]
    [AlgebraicGeometry.IsIntegral U] [IsDominant j] [GeometricallyIntegral (j ≫ g)]
    [GeometricallyIntegral (l ≫ g)]
    (cover : ∀ x, x ∈ Set.range j ∨ x ∈ Set.range l) : GeometricallyIntegral g := by
  have : IrreducibleSpace X := irreducible_of_dense j j.denseRange
  constructor
  intro K _ y Z a b H
  have hy : Flat y := by
    let φ := Spec.preimage y
    let := φ.hom.toAlgebra
    have hf : Flat (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
      Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    exact (show Spec.map (CommRingCat.ofHom (algebraMap k K)) = y from
      Spec.map_preimage y) ▸ hf
  have : Flat a := MorphismProperty.of_isPullback (P := @Flat) H.flip hy
  have hu : AlgebraicGeometry.IsIntegral (pullback a j) :=
    GeometricallyIntegral.geometrically_isIntegral (f := j ≫ g) y _ _
      ((IsPullback.of_hasPullback a j).flip.paste_vert H)
  have hv : AlgebraicGeometry.IsIntegral (pullback a l) :=
    GeometricallyIntegral.geometrically_isIntegral (f := l ≫ g) y _ _
      ((IsPullback.of_hasPullback a l).flip.paste_vert H)
  have : AlgebraicGeometry.IsReduced Z := reduced_cover (pullback.fst a j) (pullback.fst a l) fun z => by
    rw [Scheme.Pullback.range_fst,Scheme.Pullback.range_fst]
    exact cover (a z)
  have hd : DenseRange (pullback.fst a j) := by
    intro z
    obtain ⟨z',hz,he⟩ := Flat.generalizingMap a (genericPoint_specializes (a z))
    refine closure_minimal (Set.singleton_subset_iff.mpr ?_) isClosed_closure
      (specializes_iff_mem_closure.mp hz)
    apply subset_closure
    rw [Scheme.Pullback.range_fst,Set.mem_preimage,he]
    obtain ⟨u⟩ : Nonempty U := inferInstance
    exact (genericPoint_specializes (j u)).mem_open j.isOpenEmbedding.isOpen_range ⟨u,rfl⟩
  have := irreducible_of_dense (pullback.fst a j) hd
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end BaseChange

section Assembly
open scoped nonZeroDivisors

local instance smoothRespectsIso : MorphismProperty.RespectsIso (@Smooth : MorphismProperty Scheme.{0}) := by
  rw [HasRingHomProperty.eq_affineLocally (@Smooth : MorphismProperty Scheme.{0})]
  exact affineLocally_respectsIso (P := RingHom.Smooth) RingHom.Smooth.respectsIso

local instance smoothZariski : IsZariskiLocalAtSource (@Smooth : MorphismProperty Scheme.{0}) :=
  @HasRingHomProperty.instIsZariskiLocalAtSource (@Smooth : MorphismProperty Scheme.{0})
    RingHom.Smooth inferInstance

lemma smooth_range {X Y U : Scheme.{0}} (f : X ⟶ Y) (j : U ⟶ X)
    [IsOpenImmersion j] (h : Smooth (j ≫ f)) : Smooth (j.opensRange.ι ≫ f) := by
  rw [← IsOpenImmersion.isoOfRangeEq_inv_fac j (Scheme.Opens.ι _)
    (congr_arg TopologicalSpace.Opens.carrier j.opensRange.opensRange_ι.symm),
    Category.assoc,MorphismProperty.cancel_left_of_respectsIso @Smooth]
  exact h

lemma smooth_cover {X Y U V : Scheme.{0}} (f : X ⟶ Y) (j : U ⟶ X) (l : V ⟶ X)
    [IsOpenImmersion j] [IsOpenImmersion l]
    (hj : Smooth (j ≫ f)) (hl : Smooth (l ≫ f))
    (cover : ∀ x, x ∈ Set.range j ∨ x ∈ Set.range l) : Smooth f := by
  let W : Bool → X.Opens := fun b => if b then j.opensRange else l.opensRange
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) W
  · apply top_unique
    intro x _
    rcases cover x with hx | hx
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨true,hx⟩
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨false,hx⟩
  · rintro (_ | _)
    · exact smooth_range f l hl
    · exact smooth_range f j hj

variable {A : Type} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]

omit [IsDomain A] in
lemma clear_denominators {B : Type} [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra B F] [IsScalarTower k B F] [IsFractionRing B F]
    (f : A →ₐ[k] F) (hf : Function.Injective f) :
    ∃ (d : B) (g : A →ₐ[k] Localization.Away d), Function.Injective g := by
  obtain ⟨s,hs⟩ := (show Algebra.FiniteType k A from inferInstance).out
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors B) s f
  let L := Localization.Away d.val
  let b := IsScalarTower.toAlgHom k B F
  have hb : Function.Injective b := IsFractionRing.injective B F
  have hunit : IsUnit (b d.val) :=
    isUnit_iff_ne_zero.mpr (fun he => nonZeroDivisors.ne_zero d.property
      (hb (he.trans (map_zero b).symm)))
  let e : L →ₐ[k] F := IsLocalization.Away.liftAlgHom d.val (f := b) hunit
  have he (x : B) : e (algebraMap B L x) = b x := by
    rw [show e = IsLocalization.Away.liftAlgHom d.val (f := b) hunit from rfl,
      IsLocalization.Away.liftAlgHom_apply]
    exact IsLocalization.Away.lift_eq d.val (g := b.toRingHom) hunit x
  have hi : Function.Injective e := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d.val)
      e.toRingHom).mpr
    intro x y
    change _ ↔ e (algebraMap B L x) = e (algebraMap B L y)
    rw [he,he,hb.eq_iff]
    exact (IsLocalization.injective L
      (powers_le_nonZeroDivisors_of_noZeroDivisors (nonZeroDivisors.ne_zero d.property))).eq_iff
  have hall : (⊤ : Subalgebra k A) ≤ e.range.comap f := by
    rw [← hs]
    apply Algebra.adjoin_le
    intro x hx
    obtain ⟨z,hz⟩ := hd x hx
    rw [Algebra.smul_def] at hz
    obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp (IsLocalization.Away.algebraMap_isUnit d.val
      (S := L))
    change f x ∈ e.range
    refine ⟨w * algebraMap B L z,?_⟩
    change e (w * algebraMap B L z) = f x
    rw [map_mul, he]
    change e w * (algebraMap B F) z = f x
    rw [hz]
    have he' : e (algebraMap B L d.val) = (algebraMap B F) d.val := he d.val
    rw [← he', ← mul_assoc, ← map_mul, mul_comm w, hw, map_one, one_mul]
  let u := f.codRestrict e.range (fun x => hall (show x ∈ (⊤ : Subalgebra k A) from trivial))
  let E := AlgEquiv.ofInjective e hi
  refine ⟨d.val,E.symm.toAlgHom.comp u,E.symm.injective.comp ?_⟩
  exact fun x y h => hf (congrArg Subtype.val (show u x = u y from h))

omit [IsDomain A] in
lemma dominant_open {C : Over (Spec (.of k))} {B : Subalgebra k F}
    [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F] [IsFractionRing B F]
    (j : Spec (.of B) ⟶ C.left) [IsOpenImmersion j]
    (hj : j ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap k B))) :
    ∃ (U : Scheme.{0}) (i : U ⟶ C.left) (p : U ⟶ Spec (.of A)),
      IsOpenImmersion i ∧ IsDominant p ∧
      p ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = i ≫ C.hom := by
  obtain ⟨d,g,hg⟩ := clear_denominators (B := B) (IsScalarTower.toAlgHom k A F)
    (IsFractionRing.injective A F)
  let l := Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away d)))
  let p := Spec.map (CommRingCat.ofHom g.toRingHom)
  refine ⟨_,l ≫ j,p,inferInstance,?_,?_⟩
  · constructor
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical g.toRingHom).mpr
    rw [(RingHom.injective_iff_ker_eq_bot g.toRingHom).mp hg]
    exact bot_le
  · rw [Category.assoc,hj]
    unfold p l
    rw [← Spec.map_comp,← Spec.map_comp]
    congr 1
    ext c
    exact (g.commutes c).trans (IsScalarTower.algebraMap_apply k B (Localization.Away d) c)

lemma field_dimension (hd : ringKrullDim A = 1)
    [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F] : Algebra.trdeg k F = 1 := by
  obtain ⟨d,h,h'⟩ := Ruling.affine_dim k A
  have he : d = 1 := by exact_mod_cast h.symm.trans hd
  have : Algebra.IsAlgebraic A F := IsLocalization.isAlgebraic F (nonZeroDivisors A)
  rw [← trdeg_add_eq k A (A := F),show Algebra.trdeg A F = 0 from trdeg_eq_zero,
    add_zero,h',he,Nat.cast_one]

variable [Finite k]
  [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k A)))]

lemma model (hd : ringKrullDim A = 1) :
    ∃ (C : Over (Spec (.of k))), IsSmoothProjectiveCurve C ∧
      ∃ (U : Scheme.{0}) (j : U ⟶ C.left) (p : U ⟶ Spec (.of A)),
        IsOpenImmersion j ∧ IsDominant p ∧
        p ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = j ≫ C.hom := by
  let L := FractionRing A
  have : Algebra.EssFiniteType A L := Algebra.EssFiniteType.of_isLocalization L
    (nonZeroDivisors A)
  have : Algebra.EssFiniteType k L := Algebra.EssFiniteType.comp k A L
  obtain ⟨t,B,D,ht,hB,hD⟩ := both_charts (field_dimension (F := L) (k := k) hd)
  obtain ⟨C,j,l,hproj,hj,hl,hdom,ej,el,hcov⟩ := embed ht hB hD
  have := hB.frac
  have := hB.finite
  have := hB.dedekind
  have := hD.finite
  have := hD.dedekind
  have sm : Smooth C.hom := smooth_cover C.hom j l
    (by rw [ej]; exact smooth_affine k hB.dim) (by rw [el]; exact smooth_affine k hD.dim) hcov
  have gj : GeometricallyIntegral (j ≫ C.hom) := by
    rw [ej]
    exact geometric_chart (A := A) B
  have gl : GeometricallyIntegral (l ≫ C.hom) := by
    rw [el]
    exact geometric_chart (A := A) D
  have gi : GeometricallyIntegral C.hom := global_integral C.hom j l hcov
  have : AlgebraicGeometry.IsIntegral C.left := GeometricallyIntegral.isIntegral_of_subsingleton C.hom
  have dim : topologicalKrullDim C.left = 1 := (Ruling.chart_dim C.hom j).trans hB.dim
  exact ⟨C,⟨sm,hproj,gi,dim⟩,dominant_open (A := A) (B := B) j ej⟩

end Assembly
end CurveModel
end

theorem mo384850_sol_h2r1h2 : OMA.R_mo_384850_R1_H2_R1.H2 := by
  intro k _ _ A _ _ _ _ _ hd
  exact CurveModel.model (k := k) hd
end OMAWrapH2R1H2

section OMAWrapH2R1H3

-- Credit: @Qwert-ly

open AlgebraicGeometry CategoryTheory

namespace CurveExtension

open IsLocalRing

lemma valuation_of_principal (B : Type) [CommRing B] [IsDomain B] [IsLocalRing B]
    [IsNoetherianRing B] (h : (maximalIdeal B).IsPrincipal) : ValuationRing B := by
  by_cases hf : IsField B
  · let := hf.toField
    infer_instance
  exact ((IsDiscreteValuationRing.TFAE B hf).out 4 1).mp h

-- Going down bounds the height of the contracted prime. Unramifiedness
-- then identifies its extension to the local ring with the maximal ideal.
lemma valuation_etale (R A : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [UniqueFactorizationMonoid R] [CommRing A] [IsDomain A] [Algebra R A]
    [Algebra.Etale R A] (hd : ringKrullDim A ≤ 1) (q : Ideal A) [q.IsPrime] :
    ValuationRing (Localization.AtPrime q) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  let p := q.under R
  have hp : p.height ≤ 1 := by
    have hq : q.height ≤ 1 := WithBot.coe_le_coe.mp
      (Ideal.height_le_ringKrullDim_of_isPrime.trans hd)
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p q] at hq
    exact le_trans le_self_add hq
  have hpr : p.IsPrincipal := by
    rcases hp.eq_or_lt with h | h
    · exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one h
    · rw [Ideal.height_eq_zero_iff_eq_bot.mp (Order.lt_one_iff.mp h)]
      infer_instance
  let := Localization.AtPrime.algebraOfLiesOver p q
  apply valuation_of_principal
  rw [← ((Algebra.isUnramifiedAt_iff_map_eq R p q).mp inferInstance).2]
  infer_instance

lemma valuation_iso {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    (e : R ≃+* S) (h : ValuationRing S) : ValuationRing R := by
  refine ValuationRing.iff_dvd_total.mpr ⟨fun a b => ?_⟩
  rcases (ValuationRing.iff_dvd_total.mp h).total (e a) (e b) with h' | h'
  · exact Or.inl (by simpa using map_dvd e.symm h')
  · exact Or.inr (by simpa using map_dvd e.symm h')

variable {k : Type} [Field k] {C : Scheme.{0}} [IsIntegral C]

lemma valuation_chart (s : C ⟶ Spec (.of k)) [Smooth s] (hd : topologicalKrullDim C = 1)
    (A : CommRingCat.{0}) (j : Spec A ⟶ C) [IsOpenImmersion j] (x : PrimeSpectrum A) :
    ValuationRing (C.presheaf.stalk (j x)) := by
  let g := Spec.preimage (j ≫ s)
  let := g.hom.toAlgebra
  have hs : Smooth (Spec.map g) := by
    rw [Spec.map_preimage]
    infer_instance
  have : Algebra.Smooth k A := RingHom.smooth_algebraMap.mp
    (HasRingHomProperty.Spec_iff.mp hs)
  obtain ⟨f,hf,n,alg,_,he⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := x.asIdeal)
  let B := Localization.Away f
  let i : Spec (.of B) ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have : IsOpenImmersion i := IsOpenImmersion.of_isLocalization f
  have hx : x ∈ Set.range i := by
    change x ∈ Set.range (PrimeSpectrum.comap (algebraMap A B))
    rw [PrimeSpectrum.localization_away_comap_range B f]
    exact hf
  obtain ⟨y, rfl⟩ := hx
  have : Nonempty (Spec (.of B)) := ⟨y⟩
  have : IsDomain B := (affine_isIntegral_iff (.of B)).mp (isIntegral_of_isOpenImmersion (i ≫ j))
  have hB : ringKrullDim B ≤ 1 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ← hd]
    exact (i ≫ j).isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le
  have : (y : PrimeSpectrum B).asIdeal.IsPrime := (y : PrimeSpectrum B).isPrime
  let e := asIso ((i ≫ j).stalkMap y) ≪≫ Spec.stalkIso (.of B) y
  exact valuation_iso e.commRingCatIsoToRingEquiv
    (valuation_etale (MvPolynomial (Fin n) k) B hB (y : PrimeSpectrum B).asIdeal)

lemma valuation_stalk (s : C ⟶ Spec (.of k)) [Smooth s] (hd : topologicalKrullDim C = 1)
    (x : C) : ValuationRing (C.presheaf.stalk x) := by
  obtain ⟨A,j,hj,⟨y,rfl⟩,-⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (show x ∈ (⊤ : C.Opens) from trivial)
  exact valuation_chart s hd A j y

variable {Y S : Scheme.{0}}

lemma generic_restriction (f : C.PartialMap Y) (x : C) (hx : x ∈ f.domain) :
    Spec.map (C.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
      f.fromSpecStalkOfMem hx = f.fromFunctionField := by
  unfold Scheme.PartialMap.fromFunctionField Scheme.PartialMap.fromSpecStalkOfMem
  rw [← Category.assoc]
  congr 1
  apply (cancel_mono f.domain.ι).mp
  rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

lemma valuative_lift (t : Y ⟶ S) [IsProper t]
    (R K : CommRingCat.{0}) [IsDomain R] [ValuationRing R] (hK : IsField K)
    (u : R ⟶ K) (hfrac : letI := u.hom.toAlgebra; IsFractionRing R K)
    (a : Spec K ⟶ Y) (b : Spec R ⟶ S) (w : a ≫ t = Spec.map u ≫ b) :
    ∃ l : Spec R ⟶ Y, Spec.map u ≫ l = a ∧ l ≫ t = b := by
  let := hK.toField
  let := u.hom.toAlgebra
  have : IsFractionRing R K := hfrac
  have hv : ValuativeCriterion.Existence t := by
    have h : UniversallyClosed t := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  obtain ⟨l,hl,hl'⟩ := (hv { R := R, K := K, i₁ := a, i₂ := b, commSq := ⟨w⟩ }).exists_lift
  exact ⟨l,hl,hl'⟩

lemma stalk_lift (s : C ⟶ S) (t : Y ⟶ S) [IsProper t]
    (f : C.PartialMap Y) (hf : f.hom ≫ t = f.domain.ι ≫ s)
    (x : C) [ValuationRing (C.presheaf.stalk x)] :
    ∃ l : Spec (C.presheaf.stalk x) ⟶ Y,
      Spec.map (C.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ l =
        f.fromFunctionField ∧ l ≫ t = C.fromSpecStalk x ≫ s := by
  have w : f.fromFunctionField ≫ t =
      Spec.map (C.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
        C.fromSpecStalk x ≫ s := by
    unfold Scheme.PartialMap.fromFunctionField Scheme.PartialMap.fromSpecStalkOfMem
    rw [Category.assoc, hf, Scheme.Opens.fromSpecStalkOfMem_ι_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
  exact valuative_lift t (C.presheaf.stalk x) C.functionField
    (isField_stalk_of_closure_mem_irreducibleComponents C _
      (by simp [irreducibleComponents_eq_singleton]))
    (C.presheaf.stalkSpecializes (genericPoint_specializes x))
    (show IsFractionRing (C.presheaf.stalk x) C.functionField from inferInstance)
    f.fromFunctionField (C.fromSpecStalk x ≫ s) w

lemma mem_domain (s : C ⟶ S) (t : Y ⟶ S) [IsProper t]
    (f : C.PartialMap Y) (hf : f.hom ≫ t = f.domain.ι ≫ s)
    (x : C) [ValuationRing (C.presheaf.stalk x)] : x ∈ f.toRationalMap.domain := by
  obtain ⟨l,hl,hl'⟩ := stalk_lift s t f hf x
  let g := Scheme.PartialMap.ofFromSpecStalk s t l hl'
  have hx : x ∈ g.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk s t l hl'
  have he : g.fromSpecStalkOfMem hx = l :=
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk s t l hl'
  refine Scheme.RationalMap.mem_domain.mpr ⟨g,hx,?_⟩
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  rw [Scheme.RationalMap.fromFunctionField_toRationalMap,
    Scheme.RationalMap.fromFunctionField_toRationalMap, ← generic_restriction g x hx, he]
  exact hl

lemma extend_partial [Y.IsSeparated] (f : C.PartialMap Y)
    (h : ∀ x : C, x ∈ f.toRationalMap.domain) :
    ∃ i : C ⟶ Y, f.domain.ι ≫ i = f.hom := by
  let D := f.toRationalMap.domain
  have hr : Set.range (𝟙 C) ⊆ Set.range D.ι := by
    rw [Scheme.Opens.range_ι]
    exact fun x _ => h x
  let l := IsOpenImmersion.lift D.ι (𝟙 C) hr
  have hl : f.domain.ι ≫ l = C.homOfLE f.le_domain_toRationalMap := by
    apply (cancel_mono D.ι).mp
    rw [Category.assoc, IsOpenImmersion.lift_fac, Category.comp_id, Scheme.homOfLE_ι]
  let m : D.toScheme ⟶ Y := f.toRationalMap.toPartialMap.hom
  refine ⟨l ≫ m, ?_⟩
  rw [← Category.assoc, hl]
  exact f.toPartialMap_toRationalMap_restrict

lemma extend [S.IsSeparated] (s : C ⟶ S) (t : Y ⟶ S) [IsProper t]
    (hv : ∀ x : C, ValuationRing (C.presheaf.stalk x))
    {U : Scheme.{0}} [Nonempty U] (j : U ⟶ C) [IsOpenImmersion j] (p : U ⟶ Y)
    (hp : p ≫ t = j ≫ s) : ∃ i : C ⟶ Y, i ≫ t = s ∧ j ≫ i = p := by
  have : Y.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from t]
    infer_instance
  have hd : Dense (j.opensRange : Set C) :=
    j.opensRange.2.dense (Set.range_nonempty j)
  let f : C.PartialMap Y := ⟨j.opensRange, hd, j.isoOpensRange.inv ≫ p⟩
  have hf : f.hom ≫ t = f.domain.ι ≫ s := by
    change (j.isoOpensRange.inv ≫ p) ≫ t = j.opensRange.ι ≫ s
    rw [Category.assoc, hp, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
  obtain ⟨i,hi⟩ := extend_partial f (fun x => by
    have := hv x
    exact mem_domain s t f hf x)
  refine ⟨i, ?_, ?_⟩
  · have : IsDominant f.domain.ι := Opens.isDominant_ι f.dense_domain
    exact ext_of_isDominant f.domain.ι (by rw [← Category.assoc, hi, hf])
  · change j.opensRange.ι ≫ i = j.isoOpensRange.inv ≫ p at hi
    rw [← Scheme.Hom.isoOpensRange_hom_ι j, Category.assoc, hi, Iso.hom_inv_id_assoc]

end CurveExtension

theorem mo384850_sol_h2r1h3 : OMA.R_mo_384850_R1_H2_R1.H3 := by
  intro k _ _ C X _ hC U _ j _ p hp
  obtain ⟨hs, -, hg, hd⟩ := hC
  have : IsIntegral C.left := GeometricallyIntegral.isIntegral_of_subsingleton C.hom
  obtain ⟨i,hi,hj⟩ := CurveExtension.extend C.hom X.hom
    (CurveExtension.valuation_stalk C.hom hd) j p hp
  exact ⟨Over.homMk i hi, hj⟩
end OMAWrapH2R1H3

theorem mo384850_sol_h2 : OMA.R_mo_384850_R1.H2 :=
  OMA.R_mo_384850_R1_H2_R1.main mo384850_sol_h2r1h1 mo384850_sol_h2r1h2 mo384850_sol_h2r1h3

theorem OMA.solution : type_of% @OMA.S_mo_384850.main :=
  OMA.R_mo_384850_R1.main mo384850_sol_h1 mo384850_sol_h2
