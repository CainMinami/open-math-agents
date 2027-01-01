import OMAStatements.S_mo_247253_c2

open CategoryTheory AlgebraicGeometry Opposite OMA.S_mo_247253_c2

noncomputable section

namespace MO247253

private theorem ff {K A : Type} [Field K] [CommRing A] [Nontrivial A] (i : K →+* A) :
    i.FaithfullyFlat := by
  let := i.toAlgebra
  change Module.FaithfullyFlat K A
  infer_instance

private theorem descent {T S : Scheme.{0}} (p : T ⟶ S)
    [Flat p] [Surjective p] [QuasiCompact p] (M : Family) [M.IsPrestack Scheme.fpqcTopology] :
    (restrict M p).Faithful ∧
      ∀ (X Y : M.obj (.mk (op S))) (e : (restrict M p).obj X ≅ (restrict M p).obj Y),
        (∃! d : X ≅ Y, (restrict M p).mapIso d = e) ↔ Compatible M p X Y e := by
  let D := M.toDescentData (fun _ : Unit => p)
  have hcover : Sieve.ofArrows _ (fun _ : Unit => p) ∈ Scheme.fpqcTopology S := by
    unfold Sieve.ofArrows
    rw [Presieve.ofArrows_pUnit]
    exact Precoverage.generate_mem_toGrothendieck p.singleton_mem_fpqcPrecoverage
  let fullFaithful : D.FullyFaithful := M.fullyFaithfulToDescentData _ hcover
  have : D.Full := fullFaithful.full
  have : D.Faithful := fullFaithful.faithful
  have faithful : (restrict M p).Faithful := by
    constructor
    intro X Y a b hab
    apply D.map_injective
    exact Pseudofunctor.DescentData.hom_ext (fun _ => hab)
  refine ⟨faithful, ?_⟩
  intro X Y e
  constructor
  · rintro ⟨d, rfl, _⟩
    intro W q a b ha hb
    exact (D.map d.hom).comm q (i₁ := ()) (i₂ := ()) a b ha hb
  · intro h
    let E : D.obj X ≅ D.obj Y :=
      Pseudofunctor.DescentData.isoMk (fun _ => e)
        (fun W q _ _ a b ha hb => h W q a b ha hb)
    have he : (restrict M p).mapIso (D.preimageIso E) = e := by
      apply Iso.ext
      exact congrArg (fun k : D.obj X ⟶ D.obj Y => k.hom ()) (D.map_preimage E.hom)
    exact ⟨D.preimageIso E, he, fun d hd => (restrict M p).mapIso_injective (hd.trans he.symm)⟩

private theorem closedBase {K L : Type} [Field K] [Field L] [IsAlgClosed K]
    (p : Spec (.of L) ⟶ Spec (.of K)) (M : Family)
    (hg : ∀ (T : Scheme.{0}) (A B : M.obj (.mk (op T))) (f : A ⟶ B), IsIso f)
    (X Y : M.obj (.mk (op (Spec (.of K))))) (hc : HasIsoCover M X Y)
    (h : Nonempty ((restrict M p).obj X ≅ (restrict M p).obj Y)) : Nonempty (X ≅ Y) := by
  obtain ⟨U, hft, c, cover⟩ := hc
  obtain ⟨e⟩ := h
  obtain ⟨V, _, v, u, _, _⟩ := cover (Over.mk p) e.hom (IsLocalRing.closedPoint L)
  have : JacobsonSpace U.left := LocallyOfFiniteType.jacobsonSpace U.hom
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints
    (Z := Set.univ) ⟨u.left v, Set.mem_univ _⟩ isOpen_univ.isLocallyClosed
  let s : Over.mk (𝟙 (Spec (.of K))) ⟶ U :=
    Over.homMk (pointOfClosedPoint U.hom x hx) (pointOfClosedPoint_comp U.hom x hx)
  let d : X ⟶ Y := M.presheafHomObjHomEquiv.symm (c.app _ s)
  have := hg _ X Y d
  exact ⟨asIso d⟩

open Polynomial

private abbrev RealAlg := Under (CommRingCat.of ℝ)

private def roots (a : ℤ) : RealAlg ⥤ Type where
  obj A := {x : A.right // x ^ 2 = (a : A.right)}
  map {A B} f := ↾fun x => ⟨f.right.hom x.val, by rw [← map_pow, x.property, map_intCast]⟩
  map_id A := by rfl
  map_comp f g := by rfl

private theorem represented (a : ℤ) :
    ∃ B : RealAlg, B.hom.hom.FaithfullyFlat ∧ ∃ z : (roots a).obj B,
      ∀ A : RealAlg, Function.Bijective (fun f : B ⟶ A => (roots a).map f z) := by
  let p : ℝ[X] := X ^ 2 - C (a : ℝ)
  let B := Under.mk (CommRingCat.ofHom (AdjoinRoot.of p))
  have : Nontrivial (AdjoinRoot p) :=
    AdjoinRoot.nontrivial p (by unfold p; rw [degree_X_pow_sub_C (by decide)]; norm_num)
  have hz : AdjoinRoot.root p ^ 2 = (a : AdjoinRoot p) := by
    have h := AdjoinRoot.eval₂_root p
    rw [show p = X ^ 2 - C (a : ℝ) from rfl, eval₂_sub, eval₂_pow, eval₂_X,
      eval₂_C, map_intCast, sub_eq_zero] at h
    exact h
  refine ⟨B, ff (AdjoinRoot.of p), ⟨AdjoinRoot.root p, hz⟩, ?_⟩
  intro A
  constructor
  · intro f g h
    apply Under.UnderMorphism.ext
    apply CommRingCat.hom_ext
    apply AdjoinRoot.ringHom_ext (p := p)
    · exact congrArg CommRingCat.Hom.hom ((Under.w f).trans (Under.w g).symm)
    · exact congrArg Subtype.val h
  · intro x
    have h : p.eval₂ A.hom.hom x.val = 0 := by
      unfold p
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_intCast, x.property, sub_self]
    let g := AdjoinRoot.lift A.hom.hom x.val h
    have hg : B.hom ≫ CommRingCat.ofHom g = A.hom :=
      CommRingCat.hom_ext (AdjoinRoot.lift_comp_of h)
    exact ⟨Under.homMk (CommRingCat.ofHom g) hg, Subtype.ext (AdjoinRoot.lift_root h)⟩

private theorem principalRoots {A : Type} [CommRing A] (a : ℤ) (ha : a ^ 2 = 1)
    (x y : {x : A // x ^ 2 = (a : A)}) :
    ∃! u : {u : A // u ^ 2 = 1}, u.val * x.val = y.val := by
  have h : (a : A) ^ 2 = 1 := by rw [← Int.cast_pow, ha, Int.cast_one]
  have hi : x.val * (x.val * (a : A)) = 1 := by
    rw [← mul_assoc, ← sq, x.property, ← sq, h]
  refine ⟨⟨y.val * (x.val * (a : A)), ?_⟩, ?_, ?_⟩
  · rw [mul_pow, mul_pow, y.property, x.property, h, mul_one, ← sq, h]
  · dsimp
    rw [mul_assoc, mul_comm _ x.val, hi, mul_one]
  · intro u hu
    apply Subtype.ext
    change u.val = y.val * (x.val * (a : A))
    rw [← hu, mul_assoc, hi, mul_one]

private def torsor (a : ℤ) (ha : a ^ 2 = 1) : MuTorsor (.of ℝ) where
  points := roots a
  affine := represented a
  act A u hu x := ⟨u * x.val, by rw [mul_pow, hu, one_mul, x.property]⟩
  one A x := Subtype.ext (one_mul _)
  mul A u v _ _ x := Subtype.ext (mul_assoc u v x.val)
  natural f u _ x := Subtype.ext (map_mul f.right.hom u x.val)
  principal A x y := by
    obtain ⟨u, hu, uniq⟩ := principalRoots (A := A.right) a ha x y
    exact ⟨u, Subtype.ext hu, fun v hv => uniq v (congrArg Subtype.val hv)⟩

private abbrev trivialTorsor := torsor 1 (by decide)
private abbrev twistedTorsor := torsor (-1) (by decide)
private abbrev inclusion := CommRingCat.ofHom (algebraMap ℝ ℂ)

private def rotate (A : Under (CommRingCat.of ℂ)) :
    {x : A.right // x ^ 2 = ((1 : ℤ) : A.right)} ≃
      {y : A.right // y ^ 2 = ((-1 : ℤ) : A.right)} where
  toFun x := ⟨A.hom.hom Complex.I * x.val, by
    rw [mul_pow, ← map_pow, Complex.I_sq, x.property]
    simp⟩
  invFun y := ⟨-A.hom.hom Complex.I * y.val, by
    rw [mul_pow, neg_sq, ← map_pow, Complex.I_sq, y.property]
    simp⟩
  left_inv x := by
    apply Subtype.ext
    dsimp
    rw [← mul_assoc, neg_mul, ← sq, ← map_pow, Complex.I_sq]
    simp
  right_inv y := by
    apply Subtype.ext
    dsimp
    rw [← mul_assoc, mul_neg, ← sq, ← map_pow, Complex.I_sq]
    simp

private def complexIso : MuIsoOver inclusion trivialTorsor twistedTorsor where
  iso := NatIso.ofComponents (fun A => (rotate A).toIso) (by
    intro A B f
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    let t : A.right := x.val
    change B.hom.hom Complex.I * f.right.hom t =
      f.right.hom (A.hom.hom Complex.I * t)
    have hi : f.right.hom (A.hom.hom Complex.I) = B.hom.hom Complex.I :=
      congrArg (fun g => CommRingCat.Hom.hom g Complex.I) (Under.w f)
    rw [map_mul, hi])
  equivariant A u _ x := by
    apply Subtype.ext
    exact mul_left_comm (A.hom.hom Complex.I) u x.val

private theorem noRealIso :
    ¬ Nonempty (MuIsoOver (𝟙 (.of ℝ)) trivialTorsor twistedTorsor) := by
  rintro ⟨e⟩
  let A := Under.mk (𝟙 (CommRingCat.of ℝ))
  let x : {x : ℝ // x ^ 2 = ((1 : ℤ) : ℝ)} := ⟨1, by norm_num⟩
  let y : {y : ℝ // y ^ 2 = ((-1 : ℤ) : ℝ)} := e.iso.hom.app A x
  have hy := y.property
  norm_num at hy
  nlinarith [sq_nonneg y.val]

end MO247253

open MO247253

theorem OMA.solution : type_of% @OMA.S_mo_247253_c2.main := by
  constructor
  · intro K L _ _ i p
    obtain ⟨hflat, hsurj⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom i)).mpr (ff i)
    refine ⟨inferInstance, Flat.epi_of_flat_of_surjective p, ?_, ?_⟩
    · intro M _
      exact descent p M
    · intro _ M _ hg X Y
      exact closedBase p M hg X Y
  · intro i
    obtain ⟨hflat, hsurj⟩ :=
      (flat_and_surjective_SpecMap_iff i).mpr (ff (algebraMap ℝ ℂ))
    exact ⟨inferInstance, trivialTorsor, twistedTorsor, ⟨complexIso⟩, noRealIso⟩

end

