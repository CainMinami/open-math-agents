import OMAStatements.S_mo_280109_c2
import Mathlib

namespace W14N
open MvPolynomial OMA.S_mo_280109_c2

lemma coord_mul {A : Type} [CommRing A] (t : A) : coord A t 0 * coord A t 1 = algebraMap A (B A t) t := by
  rw [coord, coord, ← map_mul]
  exact Ideal.Quotient.eq.2 (Ideal.subset_span rfl)

/-- A factorization `t = a b` inside `𝔪` gives a lift: the section `(a, b)`. -/
lemma lift_of_factor {A : Type} [CommRing A] (𝔪 : Ideal A) (a b : A) (ha : a ∈ 𝔪) (hb : b ∈ 𝔪) :
    NodeLifts A (a * b) 𝔪 := by
  let φ : B A (a * b) →ₐ[A] A := Ideal.Quotient.liftₐ _ (aeval ![a, b]) (by
    intro f hf
    have : Ideal.span {(X 0 * X 1 - C (a * b) : MvPolynomial (Fin 2) A)} ≤
        RingHom.ker (aeval (R := A) ![a, b]) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      simp [RingHom.mem_ker]
    exact this hf)
  have h0 : φ (coord A (a * b) 0) = a := by
    change aeval ![a, b] (X 0 : MvPolynomial (Fin 2) A) = a
    simp
  have h1 : φ (coord A (a * b) 1) = b := by
    change aeval ![a, b] (X 1 : MvPolynomial (Fin 2) A) = b
    simp
  letI : Module (B A (a * b)) A := Module.compHom A φ.toRingHom
  have hs : ∀ (r : B A (a * b)) (m : A), r • m = φ r * m := fun _ _ => rfl
  haveI : IsScalarTower A (B A (a * b)) A := ⟨fun r f m => by
    rw [hs, hs, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]⟩
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance,
    Module.Finite.of_restrictScalars_finite A _ _, inferInstance,
    (Ideal.Quotient.mkₐ A 𝔪).toLinearMap, Ideal.Quotient.mk_surjective, ?_, ?_⟩
  · ext x
    rw [smul_eq_mul, Ideal.mul_top, LinearMap.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem
  · intro i m
    change Ideal.Quotient.mk 𝔪 (φ (coord A (a * b) i) * m) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    fin_cases i
    · exact Ideal.mul_mem_right _ _ (by simpa [h0] using ha)
    · exact Ideal.mul_mem_right _ _ (by simpa [h1] using hb)

/-- A uniformizer admits no lift: `x M` and `y M` lie in `t M`, so `t M ⊆ t² M` and `M = t M`. -/
lemma no_lift {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] (t : A)
    (ht : Irreducible t) : ¬ NodeLifts A t (IsLocalRing.maximalIdeal A) := by
  rintro ⟨M, _, _, _, _, -, hflat, p, hp, hker, hz⟩
  have hdiv : ∀ m : M, p m = 0 → ∃ m', m = t • m' := by
    intro m hm
    have h : m ∈ LinearMap.ker p := hm
    rw [hker, ht.maximalIdeal_eq, Submodule.ideal_span_singleton_smul] at h
    obtain ⟨m', -, h'⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.1 h
    exact ⟨m', h'.symm⟩
  obtain ⟨m, hm⟩ := hp 1
  obtain ⟨m1, h1⟩ := hdiv _ (hz 1 m)
  obtain ⟨m2, h2⟩ := hdiv _ (hz 0 m1)
  have key : t • m = t • (t • m2) := by
    rw [← algebraMap_smul (B A t) t m, ← coord_mul, mul_smul, h1, smul_comm, h2]
  have hreg : IsSMulRegular M t := Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ht.ne_zero)
  have h3 : m = t • m2 := hreg key
  have h4 : p m = 0 := by
    rw [h3, map_smul, Algebra.smul_def]
    have : algebraMap A (A ⧸ IsLocalRing.maximalIdeal A) t = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 ((IsLocalRing.mem_maximalIdeal t).2 ht.not_isUnit)
    rw [this, zero_mul]
  exact one_ne_zero (hm.symm.trans h4)

end W14N

open W14N OMA.S_mo_280109_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_280109_c2.main := by
  refine ⟨fun A _ _ _ t ht0 htm => ⟨fun h hirr => no_lift t hirr h, fun h => ?_⟩,
    fun R _ _ _ t ht => ⟨no_lift t ht, fun 𝔫 h𝔫 => ?_⟩⟩
  · have hu : ¬ IsUnit t := (IsLocalRing.mem_maximalIdeal t).1 htm
    rw [irreducible_iff] at h
    push Not at h
    obtain ⟨a, b, hab, ha, hb⟩ := h hu
    rw [hab]
    exact lift_of_factor _ a b ((IsLocalRing.mem_maximalIdeal a).2 ha)
      ((IsLocalRing.mem_maximalIdeal b).2 hb)
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap R (AlgebraicClosure (FractionRing R)) t) (n := 2) (by norm_num)
    have hsi : IsIntegral R s := by
      apply IsIntegral.of_pow (n := 2) (by norm_num)
      rw [hs]; exact isIntegral_algebraMap
    let s' : integralClosure R (AlgebraicClosure (FractionRing R)) := ⟨s, hsi⟩
    have hs' : algebraMap R (integralClosure R (AlgebraicClosure (FractionRing R))) t = s' * s' := by
      apply Subtype.ext
      change algebraMap R (AlgebraicClosure (FractionRing R)) t = s * s
      rw [← hs, sq]
    have hmax : (𝔫.comap (algebraMap R _)).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal 𝔫
    have htn : s' * s' ∈ 𝔫 := by
      rw [← hs']
      have : t ∈ 𝔫.comap (algebraMap R _) := by
        rw [IsLocalRing.eq_maximalIdeal hmax]
        exact (IsLocalRing.mem_maximalIdeal t).2 ht.not_isUnit
      exact this
    have hsn : s' ∈ 𝔫 := (h𝔫.isPrime.mem_or_mem htn).elim id id
    rw [hs']
    exact lift_of_factor 𝔫 s' s' hsn hsn
