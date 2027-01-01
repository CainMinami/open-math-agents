import OMAStatements.S_mo_143830_c2

open OMA.S_mo_143830_c2
open NumberField
open scoped nonZeroDivisors

private theorem span_units (K : Type) [Field K] [NumberField K] :
    (Subring.closure (normUnits K : Set (𝓞 K))).toIntSubmodule =
      Submodule.span ℤ (normUnits K : Set (𝓞 K)) := by
  ext x
  change x ∈ Subring.closure (normUnits K : Set (𝓞 K)) ↔ _
  rw [Subring.mem_closure_iff, Submonoid.closure_eq]
  exact Iff.of_eq (congrArg (fun S : Submodule ℤ (𝓞 K) => x ∈ S)
    (AddSubgroup.toIntSubmodule_closure _))

private noncomputable def scaleIdeal {R : Type} [CommRing R] [IsDomain R]
    (I : Ideal R) (a : R) (ha : a ≠ 0) : I ≃ₗ[R] Ideal.span {a} * I := by
  let f : I →ₗ[R] Ideal.span {a} * I :=
    { toFun := fun x => ⟨a * x, Ideal.mem_span_singleton_mul.mpr ⟨x, x.property, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (mul_add a x y)
      map_smul' := fun r x => Subtype.ext (by
        change a * (r * x) = r * (a * x)
        ac_rfl) }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (mul_left_cancel₀ ha (congrArg Subtype.val h))
  · intro y
    obtain ⟨x, hx, he⟩ := Ideal.mem_span_singleton_mul.mp y.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩

theorem OMA.solution : type_of% @OMA.S_mo_143830_c2.main := by
  intro K _ _
  constructor
  · constructor
    · intro h P hP f hf
      apply AddMonoidHom.ext
      intro x
      have hx : x ∈ Submodule.span ℤ (normUnits K : Set (𝓞 K)) := by
        rw [← span_units, h]
        trivial
      exact Submodule.span_induction hf (map_zero f)
        (fun a b _ _ ha hb => by simp [map_add, ha, hb])
        (fun n a _ ha => by
          change f a = 0 at ha
          change f (n • a) = 0
          rw [map_zsmul, ha, smul_zero]) hx
    · intro h
      by_contra hn
      let S := Submodule.span ℤ (normUnits K : Set (𝓞 K))
      have hS : S ≠ ⊤ := by
        intro eq
        apply hn
        ext x
        change x ∈ (Subring.closure (normUnits K : Set (𝓞 K))).toIntSubmodule ↔ _
        rw [span_units, show Submodule.span ℤ (normUnits K : Set (𝓞 K)) = ⊤ from eq]
        simp
      obtain ⟨M, hM, hSM⟩ := (eq_top_or_exists_le_coatom S).resolve_left hS
      obtain ⟨P, hP, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (isSimpleModule_iff_isCoatom.mpr hM)
      let f := (e.toLinearMap.comp M.mkQ).toAddMonoidHom
      have hf := h P hP f fun u hu => by
        change e (M.mkQ u) = 0
        have huM : M.mkQ u = 0 :=
          (Submodule.Quotient.mk_eq_zero M).mpr (hSM (Submodule.subset_span hu))
        rw [huM, map_zero]
      apply hM.ne_top (top_unique ?_)
      intro x _
      have hx := DFunLike.congr_fun hf x
      change e (M.mkQ x) = 0 at hx
      apply (Submodule.Quotient.mk_eq_zero M).mp
      exact e.injective (hx.trans (map_zero e).symm)
  · intro h I J
    rw [ClassGroup.mk0_eq_mk0_iff]
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      let e := (scaleIdeal I.val a ha).trans
        ((LinearEquiv.ofEq _ _ hab).trans (scaleIdeal J.val b hb).symm)
      exact ⟨e.toAddEquiv, fun u _ x => e.map_smul u x⟩
    · rintro ⟨e, he⟩
      have hall (u : 𝓞 K) (x : I.val) : e (u • x) = u • e x := by
        have hu : u ∈ Submodule.span ℤ (normUnits K : Set (𝓞 K)) := by
          rw [← span_units, h]
          trivial
        exact Submodule.span_induction (fun u hu => he u hu x) (by simp)
          (fun a b _ _ ha hb => by simp [add_smul, ha, hb])
          (fun n a _ ha => by rw [smul_assoc, smul_assoc, map_zsmul, ha]) hu
      obtain ⟨a, haI, ha⟩ := (Submodule.ne_bot_iff I.val).mp (nonZeroDivisors.ne_zero I.property)
      let x : I.val := ⟨a, haI⟩
      let b : 𝓞 K := e x
      have hb : b ≠ 0 := fun hb => ha (congrArg Subtype.val (e.injective (by ext; simpa [b] using hb)))
      have relation (w : I.val) : b * w = a * (e w : 𝓞 K) := by
        have heq : (w : 𝓞 K) • x = a • w := Subtype.ext (mul_comm _ _)
        have eq := (hall w x).symm.trans ((congrArg e heq).trans (hall a w))
        exact (mul_comm b w).trans (congrArg Subtype.val eq)
      refine ⟨b, a, hb, ha, ?_⟩
      ext y
      simp only [Ideal.mem_span_singleton_mul]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨e ⟨z, hz⟩, (e ⟨z, hz⟩).property, (relation ⟨z, hz⟩).symm⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨w, hw⟩ := e.surjective ⟨z, hz⟩
        exact ⟨w, w.property, (relation w).trans (congrArg (fun t : J.val => a * t) hw)⟩
