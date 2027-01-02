import OMAStatements.S_mo_95638_c2

open Algebra Polynomial OMA.S_mo_95638_c2

private theorem generic (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [IsDomain R] [IsDomain S] [CharZero R] [FaithfulSMul R S]
    [Algebra.IsAlgebraic R (Localization.AtPrime (⊥ : Ideal S))] :
    IsUnramifiedAt R (⊥ : Ideal S) := by
  have : IsFractionRing S (Localization.AtPrime (⊥ : Ideal S)) := by
    simpa [Ideal.primeCompl_bot] using Localization.isLocalization (M := (⊥ : Ideal S).primeCompl)
  let : Field (Localization.AtPrime (⊥ : Ideal S)) := IsFractionRing.toField S
  have : FaithfulSMul R (Localization.AtPrime (⊥ : Ideal S)) := by
    rw [faithfulSMul_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq R S (Localization.AtPrime ⊥)]
    exact (IsFractionRing.injective S _).comp (FaithfulSMul.algebraMap_injective R S)
  let := FractionRing.liftAlgebra R (Localization.AtPrime (⊥ : Ideal S))
  have : Algebra.IsAlgebraic (FractionRing R) (Localization.AtPrime (⊥ : Ideal S)) :=
    Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective R (FractionRing R))
  have : FormallyUnramified (FractionRing R) (Localization.AtPrime (⊥ : Ideal S)) :=
    FormallyUnramified.of_isSeparable _ _
  exact FormallyUnramified.comp R (FractionRing R) (Localization.AtPrime ⊥)


theorem OMA.solution : type_of% @OMA.S_mo_95638_c2.main := by
  intro A _ _ _ _ _ _ _ x h
  let f := IsScalarTower.toAlgHom K K[X] A
  have he : aeval (x (algebraMap K[X] A X)) = x.comp f := by
    ext
    simp [f]
  by_contra ht
  have hi : Function.Injective (x.comp f) := by
    rw [← he]
    exact transcendental_iff_injective.mp ht
  have : FaithfulSMul K[X] A :=
    by
      rw [faithfulSMul_iff_algebraMap_injective]
      exact fun _ _ e => hi (congrArg x e)
  have : IsFractionRing A (Localization.AtPrime (⊥ : Ideal A)) := by
    simpa [Ideal.primeCompl_bot] using Localization.isLocalization (M := (⊥ : Ideal A).primeCompl)
  have : Algebra.IsAlgebraic K[X] A :=
    Algebra.IsAlgebraic.of_injective (IsScalarTower.toAlgHom K[X] A
      (Localization.AtPrime (⊥ : Ideal A))) (IsFractionRing.injective A _)
  have hk : RingHom.ker x.toRingHom = ⊥ := by
    apply bot_unique
    intro a ha
    change a = 0
    by_contra hn
    obtain ⟨p, hp, b, hb⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := K[X]) a).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero hn)
    apply hp
    apply hi
    rw [map_zero]
    change x (algebraMap K[X] A p) = 0
    rw [hb, map_mul, show x a = 0 from ha, zero_mul]
  apply h
  simp only [hk]
  exact generic K[X] A
