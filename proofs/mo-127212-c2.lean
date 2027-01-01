import OMAStatements.S_mo_127212_c2

namespace OMA.S_mo_127212_c2
open Polynomial Submodule.IsPrincipal

private theorem intJac : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.mpr fun P hp => ?_
  by_cases h : P = ⊥
  · subst P
    apply le_bot_iff.mp
    intro x hx
    have hu := Int.isUnit_iff_abs_eq.mp (Ideal.mem_jacobson_bot.mp hx 3)
    rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at hu
    change x = 0
    omega
  · have : P.IsMaximal := IsPrime.to_maximal_ideal h
    exact Ideal.jacobson_eq_self_of_isMaximal

private def Kind (c : Prop) {A : Type} [CommRing A] (P : Ideal A) :=
  P.IsPrime ∧ (c → P.IsMaximal)

private theorem pid {A : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    (nf : ¬ IsField A) (c : Prop) (P : Ideal A) :
    Kind c P ↔ ∃ a : A, Allowed c a ∧ P = Ideal.span {a} := by
  constructor
  · rintro ⟨hp, hm⟩
    by_cases h : P = ⊥
    · exact ⟨0, Or.inr ⟨fun hc => Ring.ne_bot_of_isMaximal_of_not_isField (hm hc) nf h,
        rfl⟩, by simpa using h⟩
    · exact ⟨generator P, Or.inl (prime_generator_of_isPrime P h).irreducible,
        (Ideal.span_singleton_generator P).symm⟩
  · rintro ⟨a, ha, rfl⟩
    rcases ha with ha | ⟨hn, rfl⟩
    · have hm : (Ideal.span {a}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible ha
      exact ⟨hm.isPrime, fun _ => hm⟩
    · rw [Ideal.span_singleton_eq_bot.mpr rfl]
      exact ⟨inferInstance, fun hc => (hn hc).elim⟩

private theorem step {A : Type} [CommRing A] [IsJacobsonRing A]
    (c : Prop) (L : Ideal A → Prop) (ih : ∀ P, Kind c P ↔ L P) (Q : Ideal A[X]) :
    Kind c Q ↔ ExtendList c L Q := by
  constructor
  · rintro ⟨hq, hmax⟩
    let P := Q.comap (C : A →+* A[X])
    have hp : P.IsPrime := Ideal.comap_isPrime C Q
    have pm : c → P.IsMaximal := by
      intro hc
      have := hmax hc
      exact Polynomial.isMaximal_comap_C_of_isJacobsonRing Q
    refine ⟨P, hp, (ih P).mp ⟨hp, pm⟩, ?_⟩
    let u := algebraMap A P.ResidueField
    let v := algebraMap A[X] Q.ResidueField
    let m := mapRingHom u
    let e := eval₂RingHom (Ideal.ResidueField.map P Q C rfl) (v X)
    have he : e.comp m = v := by
      apply Polynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, m, coe_mapRingHom, map_C, e,
          coe_eval₂RingHom, eval₂_C]
        exact Ideal.ResidueField.map_algebraMap P Q C rfl a
      · simp [e, m]
    let J := RingHom.ker e
    have hj : J.IsPrime := RingHom.ker_isPrime e
    have eq : Q = J.comap m := by
      apply Ideal.ext
      intro f
      rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, he]
      exact Ideal.algebraMap_residueField_eq_zero.symm
    have jm : c → J.IsMaximal := by
      intro hc
      have := pm hc
      have sur : Function.Surjective m := map_surjective u P.algebraMap_residueField_surjective
      have mm := hmax hc
      rw [eq] at mm
      have H := Ideal.map_eq_top_or_isMaximal_of_surjective m sur mm
      rw [Ideal.map_comap_of_surjective m sur] at H
      exact H.resolve_left hj.ne_top
    obtain ⟨g, hg, eg⟩ := (pid (Polynomial.not_isField _) c J).mp ⟨hj, jm⟩
    refine ⟨g, hg, fun f => ?_⟩
    rw [eq, eg, Ideal.mem_comap, Ideal.mem_span_singleton]
    rfl
  · rintro ⟨P, hp, hl, g, hg, hmem⟩
    let m := mapRingHom (algebraMap A P.ResidueField)
    let J : Ideal (Polynomial P.ResidueField) := Ideal.span {g}
    have eq : Q = J.comap m := by
      apply Ideal.ext
      intro f
      rw [hmem, Ideal.mem_comap, Ideal.mem_span_singleton]
      rfl
    obtain ⟨hj, jm⟩ := (pid (Polynomial.not_isField _) c J).mpr ⟨g, hg, rfl⟩
    rw [eq]
    refine ⟨Ideal.comap_isPrime m J, fun hc => ?_⟩
    have := ((ih P).mpr hl).2 hc
    have := jm hc
    exact Ideal.comap_isMaximal_of_surjective m
      (map_surjective _ P.algebraMap_residueField_surjective)

private theorem plane (c : Prop) (Q : Ideal ZXY) : Kind c Q ↔ PlaneList c Q := by
  have := intJac
  exact step c _ (step c (IntegerList c) (pid Int.not_isField c)) Q

end OMA.S_mo_127212_c2

open OMA.S_mo_127212_c2

theorem OMA.solution : type_of% @OMA.S_mo_127212_c2.main := by
  constructor
  · intro P
    exact ⟨fun hp => (plane False P).mp ⟨hp, False.elim⟩,
      fun h => ((plane False P).mpr h).1⟩
  · intro I M
    exact ⟨fun ⟨h, hm⟩ => ⟨(plane True M).mp ⟨hm.isPrime, fun _ => hm⟩, fun _ => @h _⟩,
      fun ⟨hm, h⟩ => ⟨fun {f} => h f, ((plane True M).mpr hm).2 trivial⟩⟩
