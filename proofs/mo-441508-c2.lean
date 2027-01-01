import OMAStatements.S_mo_441508_c2

open FirstOrder Filter

namespace CurveParametrization

variable {K : Type} [Field K] {B : Type} [CommRing B] [Algebra K B]

private theorem curve_point [IsDomain B] [Algebra.FiniteType K B]
    [Ring.KrullDimLE 1 B] [Infinite (B →ₐ[K] K)] (b : B) (hb : b ≠ 0) :
    ∃ y : B →ₐ[K] K, y b ≠ 0 := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  have inj : Function.Injective (fun y : B →ₐ[K] K => RingHom.ker y) := by
    intro y z h
    ext t
    have ht : t - algebraMap K B (y t) ∈ RingHom.ker y := by
      rw [RingHom.mem_ker, map_sub, y.commutes, Algebra.algebraMap_self_apply, sub_self]
    change RingHom.ker y = RingHom.ker z at h
    rw [h, RingHom.mem_ker, map_sub, z.commutes, Algebra.algebraMap_self_apply,
      sub_eq_zero] at ht
    exact ht.symm
  by_contra! hall
  let J := Ideal.span ({b} : Set B)
  apply Set.infinite_range_of_injective inj
  apply (Ideal.finite_minimalPrimes_of_isNoetherianRing B J).subset
  rintro _ ⟨y, rfl⟩
  have le : J ≤ RingHom.ker y :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (show b ∈ RingHom.ker y from hall y))
  have : (RingHom.ker y).IsPrime := RingHom.ker_isPrime y
  obtain ⟨p, hp, hle⟩ := Ideal.exists_minimalPrimes_le le
  have hne : p ≠ ⊥ := by
    intro he
    have hmem : b ∈ p := hp.1.2 (Ideal.subset_span (Set.mem_singleton b))
    rw [he, Ideal.mem_bot] at hmem
    exact hb hmem
  have eq := (hp.1.1.isMaximal_of_ne_bot hne).eq_of_le (RingHom.ker_isPrime y).ne_top hle
  change RingHom.ker y ∈ J.minimalPrimes
  rw [← eq]
  exact hp

private theorem product_point [Infinite K] [IsDomain B] [Algebra.FiniteType K B]
    [Ring.KrullDimLE 1 B] [Infinite (B →ₐ[K] K)] {n : ℕ}
    (p : MvPolynomial (Fin n) B) (hp : p ≠ 0) :
    ∃ y : MvPolynomial (Fin n) B →ₐ[K] K, y p ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hp
  obtain ⟨y, hy⟩ := curve_point (K := K) _ hm
  let q := MvPolynomial.map y.toRingHom p
  have hq : q ≠ 0 := by
    intro he
    apply hy
    change y.toRingHom _ = _
    rw [← MvPolynomial.coeff_map, show MvPolynomial.map y.toRingHom p = 0 from he,
      MvPolynomial.coeff_zero]
  by_contra! h
  apply hq
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  exact h ((MvPolynomial.aeval x).comp (MvPolynomial.mapAlgHom y))

private theorem open_point {R : Type} [CommRing R] [IsDomain R] [Algebra K R]
    (pts : ∀ p : R, p ≠ 0 → ∃ y : R →ₐ[K] K, y p ≠ 0)
    (d : R) (hd : d ≠ 0) (z : Localization.Away d) (hz : z ≠ 0) :
    ∃ x : Localization.Away d →ₐ[K] K, x z ≠ 0 := by
  obtain ⟨⟨p,s⟩, he⟩ := IsLocalization.surj (Submonoid.powers d) z
  change z * algebraMap R (Localization.Away d) s.val = algebraMap R _ p at he
  have hp : p ≠ 0 := by
    intro h
    rw [h, map_zero] at he
    exact hz ((IsLocalization.map_units (Localization.Away d) s).mul_left_eq_zero.mp he)
  obtain ⟨y, hy⟩ := pts (p * d) (mul_ne_zero hp hd)
  rw [map_mul, mul_ne_zero_iff] at hy
  have hu : ∀ t : Submonoid.powers d, IsUnit (y t.val) := by
    rintro ⟨t, k, rfl⟩
    change IsUnit (y (d ^ k))
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr hy.2).pow k
  let x : Localization.Away d →ₐ[K] K := IsLocalization.liftAlgHom (f := y) hu
  refine ⟨x, fun hx => hy.1 ?_⟩
  have he' := congrArg x he
  rw [map_mul, hx, zero_mul] at he'
  exact (IsLocalization.lift_eq (S := Localization.Away d) (g := y.toRingHom) hu p).symm.trans he'.symm

end CurveParametrization

open CurveParametrization

theorem OMA.solution : type_of% @OMA.S_mo_441508_c2.main := by
  constructor
  · intro K _ _ A B _ _ _ _ _ _ _ _ _ _ n d hd φ hinj I hI
    obtain ⟨a, ha, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have hφ : φ a ≠ 0 := fun e => hne (hinj (e.trans (map_zero φ).symm))
    obtain ⟨x, hx⟩ := open_point (K := K) product_point d hd (φ a) hφ
    exact ⟨x.comp φ, fun h => hx (h a ha)⟩
  · intro ι u F _ _ growth
    let : ∀ i, Language.ring.Structure (F i) :=
      fun i => (FirstOrder.Ring.compatibleRingOfRing (F i)).toStructure
    constructor
    · apply (Language.model_infiniteTheory_iff Language.ring).mp
      constructor
      rintro _ ⟨m, rfl⟩
      rw [Language.Ultraproduct.sentence_realize]
      filter_upwards [growth m] with i hi
      rw [Language.Sentence.realize_cardGe, Cardinal.mk_fintype]
      exact_mod_cast hi
    · intro r n V W c
      simpa only [Language.Formula.realize_iExs, Language.Formula.realize_inf,
        Language.Formula.realize_not] using!
        (Language.Ultraproduct.realize_formula_cast (u := u) (M := F)
          ((V ⊓ W.not).iExs (Fin n)) c)
