import OMAStatements.S_mo_385211_c2

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_385211_c2

private theorem cover_surj {U X : Scheme.{0}} (i : U ⟶ X) [IsOpenImmersion i]
    (h : pushout.inl i i = pushout.inr i i) : Surjective i := by
  constructor
  intro x
  have he : colimit.ι (span i i) WalkingSpan.left x =
      colimit.ι (span i i) WalkingSpan.right x :=
    congrArg (fun f : X ⟶ pushout i i => f x) h
  obtain ⟨k, a, b, y, ha, _⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (span i i)).mp he
  change WidePushoutShape.Hom k WalkingSpan.left at a
  change WidePushoutShape.Hom k WalkingSpan.right at b
  cases k with
  | none =>
    cases a
    exact ⟨y, ha⟩
  | some j =>
    cases j
    · cases b
    · cases a

private theorem obstruction (F : Representation) {A B : CommRingCat.{0}} (φ : A ⟶ B)
    [IsOpenImmersion (Spec.map φ)] (hinj : Function.Injective φ.hom) :
    Function.Bijective φ.hom := by
  let _ := F.ring
  apply isIso_SpecMap_iff.mp
  refine (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, cover_surj _ ?_⟩
  apply F.faithful
  ext x
  apply (F.affine A).injective
  apply hinj
  rw [← F.natural, ← F.natural]
  have e := congrArg (fun f => F.pull f) (pushout.condition (f := Spec.map φ) (g := Spec.map φ))
  rw [F.composition, F.composition] at e
  exact congrArg (fun f : F.R (pushout (Spec.map φ) (Spec.map φ)) →ₙ+* F.R (Spec B) => F.affine B (f x)) e

theorem OMA.solution : type_of% @OMA.S_mo_385211_c2.main := by
  rintro ⟨F⟩
  let S := Localization.Away (2 : ℤ)
  let φ := CommRingCat.ofHom (algebraMap ℤ S)
  have hb := obstruction F φ (IsLocalization.injective S
    (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num : (2 : ℤ) ≠ 0)))
  let e := RingEquiv.ofBijective φ.hom hb
  have hu : IsUnit (e (2 : ℤ)) := IsLocalization.Away.algebraMap_isUnit (2 : ℤ)
  have h : IsUnit (2 : ℤ) := by simpa only [RingEquiv.symm_apply_apply] using hu.map e.symm
  norm_num [Int.isUnit_iff] at h
