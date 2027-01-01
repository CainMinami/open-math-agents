import OMAStatements.S_mo_480250_c2

theorem OMA.solution : type_of% @OMA.S_mo_480250_c2.main := by
  intro n B G _ _ _ _ _ _ _ _ _free S hS f
  let R := MvPolynomial (Fin n) ℝ
  let K := FractionRing R
  let i := IsScalarTower.toAlgHom ℝ R K
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨i.comp F, fun s => congrArg i (hF s)⟩
  rintro ⟨P, hP⟩
  let : Algebra.IsInvariant S B G :=
    ⟨fun b hb => ⟨⟨b, (hS b).mpr hb⟩, rfl⟩⟩
  have hi : Algebra.IsIntegral S B := Algebra.IsInvariant.isIntegral S B G
  have he : (algebraMap R K).comp f.toRingHom =
      P.toRingHom.comp (algebraMap S B) :=
    RingHom.ext fun s => (hP s).symm
  have hex (b : B) : ∃ r : R, i r = P b :=
    (IsIntegrallyClosed.isIntegral_iff (R := R) (K := K)).mp
      (IsIntegral.map_of_comp_eq f.toRingHom P.toRingHom he (hi.1 b))
  choose F hF using hex
  have inj : Function.Injective i := IsFractionRing.injective R K
  let L : B →ₐ[ℝ] R := {
    toFun := F
    map_zero' := inj (by rw [hF, map_zero, map_zero])
    map_one' := inj (by rw [hF, map_one, map_one])
    map_add' := fun x y => inj (by rw [hF, map_add, map_add, hF, hF])
    map_mul' := fun x y => inj (by rw [hF, map_mul, map_mul, hF, hF])
    commutes' := fun r => inj (by rw [hF, P.commutes, i.commutes]) }
  exact ⟨L, fun s => inj ((hF s).trans (hP s))⟩
