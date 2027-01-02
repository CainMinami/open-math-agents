-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.lean,
-- reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.lean,
-- proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.lean,
-- proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.lean,
-- and proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.lean
-- of this repository (incorporating portions from EllipticCurves, ClassFieldTheory, and the
-- Weierstrass library under the Apache License, Version 2.0).
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1
import Mathlib

/-!
# Residue field and principal-unit pth-power lifting at the first Gaussian division completion

Proves OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1.H2 directly by combining:
1. Existence of a primitive local Gaussian division point with parameter of degree p - 1 and
   signed Hasse unit different from -1 in the residue field.
2. Global comparison transferring the residue field isomorphism and signed uniformizer equation
   to the completion of the first analytic division field.
3. Hensel lifting for the pth-power map on first principal units.
-/

namespace TunnellCMCoefficientCompletion
end TunnellCMCoefficientCompletion
namespace TunnellCMCoefficientNorm
end TunnellCMCoefficientNorm
namespace TunnellCMCritical
end TunnellCMCritical
namespace TunnellCMCriticalCoordinates
end TunnellCMCriticalCoordinates
namespace TunnellCMDivisor
end TunnellCMDivisor
namespace TunnellCMEllipticUnit
end TunnellCMEllipticUnit
namespace TunnellCMExplicitNormWitness
end TunnellCMExplicitNormWitness
namespace TunnellCMGoodDescent
end TunnellCMGoodDescent
namespace TunnellCMLSeries
end TunnellCMLSeries
namespace TunnellCMLocalUnit
end TunnellCMLocalUnit
namespace TunnellCMPrimeDifference
end TunnellCMPrimeDifference
namespace TunnellCMTraceDistribution
end TunnellCMTraceDistribution
namespace TunnellCMUnitCriterion
end TunnellCMUnitCriterion
namespace TunnellCMUnitDistribution
end TunnellCMUnitDistribution
namespace TunnellCMUnitTrace
end TunnellCMUnitTrace
namespace TunnellEllipticZeta
end TunnellEllipticZeta
namespace TunnellFormalQuarter
end TunnellFormalQuarter
namespace TunnellTameParameter
end TunnellTameParameter


/- ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.PrimeContractions -/
section
noncomputable section
namespace HilbertRamification
namespace Dedekind
open Algebra NumberField
open scoped Pointwise
variable {K L : Type*}
variable [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable (G : Type*) [Group G] [MulSemiringAction G L] [SMulCommClass G K L]

theorem ringOfIntegers_under_ne_bot
    {E F : Type*} [Field E] [Field F] [NumberField E] [NumberField F]
    [Algebra E F] (P : Ideal (𝓞 F)) [P.IsMaximal] :
    P.under (𝓞 E) ≠ ⊥ := by
  exact
    Ring.ne_bot_of_isMaximal_of_not_isField
      (M := P.under (𝓞 E)) inferInstance
      (RingOfIntegers.not_isField E)

abbrev basePrime
    (P : Ideal (𝓞 L)) :
    Ideal (𝓞 K) :=
  P.under (𝓞 K)
 
instance basePrime_isPrime
    (P : Ideal (𝓞 L)) [P.IsPrime] :
    (basePrime (K := K) P).IsPrime :=
  inferInstance
end Dedekind
end HilbertRamification
end
end

/- ClassFieldTheory.AlgebraicNumberTheory.Completion.ExtensionIndex -/
section
open NumberField IsDedekindDomain
open scoped NumberField Classical
universe u v
variable {K : Type u} {L : Type v} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
noncomputable def finitePlaceBelow
    (W : HeightOneSpectrum (𝓞 L)) :
    HeightOneSpectrum (𝓞 K) where
  asIdeal := W.asIdeal.under (𝓞 K)
  isPrime := inferInstance
  ne_bot :=
    HilbertRamification.Dedekind.ringOfIntegers_under_ne_bot
      (E := K) (F := L) W.asIdeal
end

/- EllipticCurves.Mathlib.Basic -/
section
section
section Group
variable {G H : Type*} [Group G] [Group H]
end Group
section Units
variable {α : Type*} [Monoid α]
end Units
section modPow
namespace Units.modPow
variable {α β : Type*} [CommMonoid α] [CommMonoid β] {a b c : α}
open QuotientGroup
end Units.modPow
end modPow
section Ideal
end Ideal
section LinearAlgebra
end LinearAlgebra
section Valuation
open Polynomial
variable {L Γ : Type*} [CommRing L] [LinearOrderedCommGroupWithZero Γ] (ν : Valuation L Γ)
  {t a b : L}
end Valuation
section DedekindDomain
open IsDedekindDomain
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable (R) (B : Type*) [CommRing B] [IsDedekindDomain B] [Algebra R B]
namespace IsDiscreteValuationRing
variable (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable {A}
end IsDiscreteValuationRing
namespace IsDedekindDomain.HeightOneSpectrum
variable {B C : Type*} [CommRing B] [IsDedekindDomain B] [CommRing C] [IsDedekindDomain C]

def comapOfNeBot (ψ : B →+* C) (w : HeightOneSpectrum C) (hne : w.asIdeal.comap ψ ≠ ⊥) :
    HeightOneSpectrum B where
  asIdeal := w.asIdeal.comap ψ
  isPrime := w.isPrime.comap ψ
  ne_bot := hne
variable {L N : Type*} [Field L] [Algebra B L] [IsFractionRing B L]
  [Field N] [Algebra C N] [IsFractionRing C N]

theorem comap_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum R) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap R (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((algebraMap R (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
    v.adicCompletion K) = ((algebraMap R K x : K) : v.adicCompletion K) from rfl,
    valuedAdicCompletion_eq_valuation']
end IsDedekindDomain.HeightOneSpectrum
end DedekindDomain
namespace Polynomial
variable {R : Type*} [CommRing R] {g : R[X]}
section
variable [Nontrivial R] {q : R[X]} {n : ℕ}
end
section Sylvester
open Module LinearMap LinearEquiv
variable [Nontrivial R] {p : R[X]} {n : ℕ}
end Sylvester
end Polynomial
open Polynomial LinearMap LinearEquiv
namespace AdjoinRoot
variable {R : Type*} [CommRing R] {g : R[X]} {n : ℕ}
section Map
variable {S : Type*} [CommRing S] (σ : R →+* S)
end Map
end AdjoinRoot
section EtaleDecomposition
open Polynomial UniqueFactorizationMonoid
namespace Polynomial
variable {K : Type*} [Field K] {f : K[X]}
namespace Factors
end Factors
end Polynomial
namespace AdjoinRoot
variable {K : Type*} [Field K] {f : K[X]}
end AdjoinRoot
end EtaleDecomposition
section NumberField
open NumberField
variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable [NumberField K] [FiniteDimensional K L]
end NumberField
section Discriminant
open NumberField Module
variable {K : Type*} [Field K] [NumberField K]
end Discriminant
end
end

/- EllipticCurves.Mathlib.AdicCompletionExtension -/
section
section
open Polynomial IsDedekindDomain WithZero
namespace IsDedekindDomain.HeightOneSpectrum
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)
 
theorem valued_irreducible_adicCompletionIntegers {π : v.adicCompletionIntegers K}
    (hπ : Irreducible π) :
    Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) π) = exp (-1) := by
  have hgen : IsLocalRing.maximalIdeal (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰).valuationSubring = Ideal.span {π} := hπ.maximalIdeal_eq
  have huni := Valuation.isUniformizer_of_maximalIdeal_eq_span
    (v := (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)) hgen
  rwa [Valuation.IsUniformizer.iff,
    Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      (v.valuedAdicCompletion_surjective K)] at huni

theorem span_singleton_eq_maximalIdeal_pow {x : v.adicCompletionIntegers K} {e : ℕ}
    (hx : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) x) =
      exp (-(e : ℤ))) :
    Ideal.span {x} = IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ e := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hx
    exact absurd hx.symm exp_ne_zero
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hπ
  have hu2 : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
      (u : v.adicCompletionIntegers K)) = 1 :=
    (Valuation.valuationSubring.integers (v := Valued.v)).valuation_unit u
  have hval : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
      (↑u * π ^ n)) = exp (-(n : ℤ)) := by
    rw [map_mul, map_mul, hu2, one_mul, map_pow, map_pow,
      v.valued_irreducible_adicCompletionIntegers hπ, ← exp_nsmul]
    simp
  rw [hval, exp_inj, neg_inj, Int.natCast_inj] at hx
  subst hx
  rw [Ideal.span_singleton_eq_span_singleton.mpr (associated_unit_mul_left _ _ u.isUnit),
    ← Ideal.span_singleton_pow, hπ.maximalIdeal_eq]

theorem exists_valued_sub_lt_one (x : v.adicCompletionIntegers K) :
    ∃ a : R, Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a) < 1 := by
  
  have hball : {y | Valued.v (y - (x : v.adicCompletion K)) < 1} ∈
      nhds (x : v.adicCompletion K) := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun y hy ↦ by simpa using hy⟩
  obtain ⟨w, hwball, z, rfl⟩ :=
    mem_closure_iff_nhds.mp (denseRange_algebraMap (K := K) v _) _ hball
  rw [Set.mem_ofPred_eq] at hwball
  
  have hz1 : v.valuation K z ≤ 1 := by
    rw [show v.valuation K z = Valued.v (algebraMap K (v.adicCompletion K) z) from
      (v.valuedAdicCompletion_eq_valuation' z).symm]
    calc Valued.v (algebraMap K (v.adicCompletion K) z)
        = Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)
            + (x : v.adicCompletion K)) := by ring_nf
      _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)))
            (Valued.v (x : v.adicCompletion K)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hwball.le x.2
  
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz1 1
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) z -
      algebraMap R (v.adicCompletion K) a) < 1 := by
    rw [IsScalarTower.algebraMap_apply R K (v.adicCompletion K), ← map_sub,
      show Valued.v (algebraMap K (v.adicCompletion K) (z - algebraMap R K a)) =
        v.valuation K (z - algebraMap R K a) from v.valuedAdicCompletion_eq_valuation' _,
      Valuation.map_sub_swap]
    simpa using ha
  calc Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a)
      = Valued.v (((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) z)
          + (algebraMap K (v.adicCompletion K) z - algebraMap R (v.adicCompletion K) a)) := by
        ring_nf
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ < 1 := max_lt (by rwa [Valuation.map_sub_swap] at hwball) ha'

noncomputable def residueFieldEquivAdicCompletionIntegers :
    (R ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  refine RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap R (v.adicCompletionIntegers K))
    (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)).symm)) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective'
      (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := v.exists_valued_sub_lt_one (K := K) x
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine (Ideal.Quotient.eq).mpr ?_
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰))).mpr ?_
    rw [show ((algebraMap R (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = algebraMap R (v.adicCompletion K) a - (x : v.adicCompletion K)
      from rfl, Valuation.map_sub_swap]
    exact ha

theorem mem_maximalIdeal_pow_iff {x : v.adicCompletionIntegers K} {n : ℕ} :
    x ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n ↔
      Valued.v (x : v.adicCompletion K) ≤ exp (-(n : ℤ)) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  have hπn : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) (π ^ n)) =
      exp (-(n : ℤ)) := by
    rw [map_pow, map_pow, v.valued_irreducible_adicCompletionIntegers hπ, ← exp_nsmul]
    simp
  rw [← span_singleton_eq_maximalIdeal_pow v hπn, Ideal.mem_span_singleton]
  have hint := Valuation.valuationSubring.integers (v := (Valued.v : Valuation
    (v.adicCompletion K) ℤᵐ⁰))
  exact ⟨fun h ↦ (hint.le_of_dvd h).trans hπn.le, fun h ↦ hint.dvd_of_le (h.trans_eq hπn.symm)⟩
instance isTopologicalRing_adicCompletionIntegers :
    IsTopologicalRing (v.adicCompletionIntegers K) :=
  inferInstanceAs (IsTopologicalRing
    (Valued.v (R := v.adicCompletion K)).valuationSubring.toSubring)

theorem isAdic_maximalIdeal_adicCompletionIntegers :
    IsAdic (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  rw [isAdic_iff]
  constructor
  · 
    intro n
    obtain ⟨z, hz⟩ := v.valuedAdicCompletion_surjective K (exp (-(n : ℤ)))
    have hr0 : Valued.v.restrict z ≠ 0 := by
      intro h
      have h0 : Valued.v z = 0 := by rw [← Valuation.embedding_restrict, h, map_zero]
      rw [hz] at h0
      exact exp_ne_zero h0
    have : ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n :
          Ideal (v.adicCompletionIntegers K)) : Set (v.adicCompletionIntegers K)) =
        (fun x : v.adicCompletionIntegers K ↦ (x : v.adicCompletion K)) ⁻¹'
          {y | Valued.v.restrict y ≤ Valued.v.restrict z} := by
      ext x
      rw [Set.mem_preimage, Set.mem_ofPred, Valuation.restrict_le_iff_le_embedding,
        Valuation.embedding_restrict, hz]
      exact v.mem_maximalIdeal_pow_iff (K := K)
    rw [this]
    exact (Valued.isOpen_closedBall _ hr0).preimage continuous_subtype_val
  · 
    intro s hs
    obtain ⟨t, ht, hts⟩ := mem_nhds_subtype _ _ _ |>.mp hs
    rw [ZeroMemClass.coe_zero] at ht
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp ht
    obtain ⟨m, hm⟩ : ∃ m : ℤ, exp m < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
      obtain ⟨a, ha⟩ :=
        WithZero.ne_zero_iff_exists.mp (MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ)
      refine ⟨Multiplicative.toAdd a - 1, ?_⟩
      rw [← ha, show (a : ℤᵐ⁰) = exp (Multiplicative.toAdd a) from rfl]
      exact exp_lt_exp.mpr (by lia)
    refine ⟨(-m).toNat, fun x hx ↦ hts ?_⟩
    refine Set.mem_preimage.mpr (hγ ?_)
    have h1 := v.mem_maximalIdeal_pow_iff (K := K) |>.mp hx
    refine Set.mem_ofPred.mpr ((Valuation.restrict_lt_iff_lt_embedding (v := Valued.v)).mpr
      (h1.trans_lt ?_))
    calc exp (-(((-m).toNat : ℤ))) ≤ exp m := exp_le_exp.mpr (by lia)
      _ < _ := hm
instance completeSpace_adicCompletionIntegers : CompleteSpace (v.adicCompletionIntegers K) :=
  (Valued.isClosed_valuationSubring (v.adicCompletion K)).completeSpace_coe
instance isUniformAddGroup_adicCompletionIntegers :
    IsUniformAddGroup (v.adicCompletionIntegers K) :=
  ((Valued.v (R := v.adicCompletion K)).valuationSubring.toSubring.toAddSubgroup).isUniformAddGroup
instance isAdicComplete_adicCompletionIntegers :
    IsAdicComplete (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))
      (v.adicCompletionIntegers K) :=
  (v.isAdic_maximalIdeal_adicCompletionIntegers (K := K)).isAdicComplete_iff.mpr
    ⟨inferInstance, inferInstance⟩
instance henselianLocalRing_adicCompletionIntegers :
    HenselianLocalRing (v.adicCompletionIntegers K) where
  is_henselian f hf a₀ h₁ h₂ :=
    (IsAdicComplete.henselianRing _
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))).is_henselian f hf a₀ h₁ (h₂.map _)
end IsDedekindDomain.HeightOneSpectrum
namespace IsDedekindDomain.HeightOneSpectrum
section Extension
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra R B] [Module.IsTorsionFree R B]
  {L : Type*} [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [Algebra B L] [IsFractionRing B L] [IsScalarTower R B L]
  (v : HeightOneSpectrum R) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]
variable (K L)
end Extension
end IsDedekindDomain.HeightOneSpectrum
end
end

/- EllipticCurves.VariableChange -/
section
section
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)
namespace Point
variable [W.IsElliptic]
variable [DecidableEq F]
 
def equivOfEq {V V' : WeierstrassCurve F} (h : V = V') :
    V.toAffine.Point ≃+ V'.toAffine.Point := by
  subst h; exact AddEquiv.refl _
@[simp] lemma equivOfEq_some {V V' : WeierstrassCurve F} (h : V = V') {x y : F}
    (hns : V.toAffine.Nonsingular x y) :
    equivOfEq h (some x y hns) = some x y (h ▸ hns) := by
  subst h; rfl
end Point
end WeierstrassCurve.Affine
end
end

/- LSG.LemniscateIndep.Integral -/
section
noncomputable section
open MeasureTheory Set Real
namespace LSG.LemniscateIndep
 
noncomputable def varpi : ℝ := Real.Gamma (1 / 4) ^ 2 / (2 * Real.sqrt (2 * π))
 
def lemInt (t : ℝ) : ℝ := 1 / Real.sqrt (1 - t ^ 4)
 
def betaInt (u : ℝ) : ℝ := u ^ (-(3 / 4 : ℝ)) * (1 - u) ^ (-(1 / 2 : ℝ))
lemma image_pow_four_Ioo : (fun t : ℝ => t ^ 4) '' Ioo 0 1 = Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨pow_pos ht.1 4, pow_lt_one₀ ht.1.le ht.2 (by norm_num)⟩
  · intro hu
    refine ⟨u ^ (1 / 4 : ℝ), ⟨Real.rpow_pos_of_pos hu.1 _,
      Real.rpow_lt_one hu.1.le hu.2 (by norm_num)⟩, ?_⟩
    dsimp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.1.le]
    norm_num
 
lemma setIntegral_betaInt :
    ∫ u in Ioo (0 : ℝ) 1, betaInt u = 4 * ∫ t in Ioo (0 : ℝ) 1, lemInt t := by
  have hinj : InjOn (fun t : ℝ => t ^ 4) (Ioo 0 1) := fun a ha b hb h =>
    (pow_left_inj₀ ha.1.le hb.1.le (by norm_num)).mp h
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ => (hasDerivAt_pow 4 t).hasDerivWithinAt) hinj betaInt
  rw [image_pow_four_Ioo] at h
  rw [h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
  have ht0 : 0 < t := ht.1
  have h1 : 0 < 1 - t ^ 4 := sub_pos.2 (pow_lt_one₀ ht.1.le ht.2 (by norm_num))
  have hpow : (t ^ 4) ^ (-(3 / 4 : ℝ)) = (t ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast t 4, ← Real.rpow_mul ht0.le,
      show ((4 : ℕ) : ℝ) * (-(3 / 4 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg ht0.le, Real.rpow_natCast]
  have hsq : (1 - t ^ 4) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - t ^ 4))⁻¹ := by
    rw [Real.rpow_neg h1.le, Real.sqrt_eq_rpow]
  simp only [betaInt, smul_eq_mul, hpow, hsq, lemInt]
  rw [abs_of_pos (by positivity)]
  have : (t ^ 3) ≠ 0 := by positivity
  field_simp
  ring
 
lemma betaIntegral_quarter_half' :
    Complex.betaIntegral (1 / 4) (1 / 2) = ((∫ u in Ioo (0 : ℝ) 1, betaInt u : ℝ) : ℂ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_ofReal, Complex.betaIntegral]
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [uIcc_of_le zero_le_one] at hx
  simp only [betaInt, Complex.ofReal_mul]
  rw [Complex.ofReal_cpow hx.1, Complex.ofReal_cpow (sub_nonneg.2 hx.2)]
  push_cast
  norm_num
 
theorem varpi_eq_integral : varpi = 2 * ∫ t in (0 : ℝ)..1, lemInt t := by
  
  have hBG := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := 1 / 4) (t := 1 / 2) (by norm_num) (by norm_num)
  rw [betaIntegral_quarter_half', setIntegral_betaInt] at hBG
  have hc : ∀ x : ℝ, Complex.Gamma (x : ℂ) = (Real.Gamma x : ℂ) := Complex.Gamma_ofReal
  have hBG' : Real.Gamma (1 / 4) * Real.Gamma (1 / 2) =
      Real.Gamma (3 / 4) * (4 * ∫ t in Ioo (0 : ℝ) 1, lemInt t) := by
    have e1 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
    have e2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    have e3 : (1 / 4 + 1 / 2 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [e3, e1, e2, hc, hc, hc] at hBG
    exact_mod_cast hBG
  
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 4)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show π * (1 / 4) = π / 4 by ring,
    Real.sin_pi_div_four] at hrefl
  rw [Real.Gamma_one_half_eq] at hBG'
  have hI : ∫ t in (0 : ℝ)..1, lemInt t = ∫ t in Ioo (0 : ℝ) 1, lemInt t := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  set J := ∫ t in Ioo (0 : ℝ) 1, lemInt t
  set g1 := Real.Gamma (1 / 4)
  set g3 := Real.Gamma (3 / 4)
  have hs : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hq : 0 < √2 := by positivity
  have hq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have h2π : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) π
  have hg3 : 0 < g3 := Real.Gamma_pos_of_pos (by norm_num)
  unfold varpi
  rw [hI, h2π]
  have hrefl' : g1 * g3 * √2 = 2 * π := by
    rw [hrefl]; field_simp
  rw [← hs2] at hrefl'
  have key : 2 * J * (2 * √2 * √π) * g3 = g1 ^ 2 * g3 := by
    have h4 : 4 * g3 * J = g1 * √π := by linarith [hBG']
    have hL : 2 * J * (2 * √2 * √π) * g3 * √2 = 2 * g1 * √π ^ 2 := by
      calc _ = (4 * g3 * J) * √π * √2 ^ 2 := by ring
        _ = _ := by rw [h4, hq2]; ring
    have hR : g1 ^ 2 * g3 * √2 = 2 * g1 * √π ^ 2 := by
      calc _ = g1 * (g1 * g3 * √2) := by ring
        _ = _ := by rw [hrefl']; ring
    exact mul_right_cancel₀ hq.ne' (hL.trans hR.symm)
  have hJ : 2 * J * (2 * √2 * √π) = g1 ^ 2 := mul_right_cancel₀ hg3.ne' key
  field_simp
  linarith [hJ]
lemma varpi_pos : 0 < varpi := by
  unfold varpi
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)
  positivity
 
lemma intervalIntegrable_lemInt : IntervalIntegrable lemInt volume 0 1 := by
  by_contra h
  have h0 := intervalIntegral.integral_undef h
  have := varpi_eq_integral
  rw [h0] at this
  linarith [varpi_pos]
 
def lemF (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, lemInt t
lemma lemF_zero : lemF 0 = 0 := by simp [lemF]
lemma lemF_one : lemF 1 = varpi / 2 := by
  rw [lemF, varpi_eq_integral]; ring
lemma continuousOn_lemF : ContinuousOn lemF (Icc 0 1) := by
  have := intervalIntegral.continuousOn_primitive_interval' intervalIntegrable_lemInt
    (left_mem_uIcc (a := (0 : ℝ)) (b := 1))
  rwa [uIcc_of_le zero_le_one] at this
lemma continuousOn_lemInt : ContinuousOn lemInt (Ioo 0 1) := by
  refine continuousOn_const.div (by fun_prop) (fun t ht => ?_)
  have : t ^ 4 < 1 := pow_lt_one₀ ht.1.le ht.2 (by norm_num)
  exact (Real.sqrt_pos.2 (by linarith)).ne'
lemma hasDerivAt_lemF {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt lemF (lemInt x) x := by
  have hint : IntervalIntegrable lemInt volume 0 x :=
    intervalIntegrable_lemInt.mono_set (by
      rw [uIcc_of_le hx.1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl hx.2.le)
  exact intervalIntegral.integral_hasDerivAt_right hint
    (continuousOn_lemInt.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (continuousOn_lemInt.continuousAt (isOpen_Ioo.mem_nhds hx))
end LSG.LemniscateIndep
end
end

/- LSG.Weierstrass.ZetaDef -/
section
open Module Filter
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)

def zetaSummand (l z : ℂ) : ℂ := 1 / (z - l) + 1 / l + z / l ^ 2
lemma zetaSummand_eq (l z : ℂ) (hl : l ≠ 0) (hz : z ≠ l) :
    zetaSummand l z = z ^ 2 / (l ^ 2 * (z - l)) := by
  have : z - l ≠ 0 := sub_ne_zero.mpr hz
  unfold zetaSummand
  field_simp
  ring
 
lemma zetaSummand_bound (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖z‖ < r) (l : ℂ)
    (h : 2 * r ≤ ‖l‖) : ‖zetaSummand l z‖ ≤ 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
  have hl0 : 0 < ‖l‖ := by linarith
  have hl : l ≠ 0 := norm_pos_iff.mp hl0
  have hzl : z ≠ l := by rintro rfl; linarith
  have hzl' : ‖l‖ / 2 ≤ ‖z - l‖ := by
    rw [norm_sub_rev]
    have := norm_sub_norm_le l z
    linarith
  rw [zetaSummand_eq l z hl hzl, Real.rpow_neg hl0.le, norm_div, norm_mul, norm_pow, norm_pow]
  have h3 : ‖l‖ ^ (3 : ℝ) = ‖l‖ ^ 3 := by norm_cast
  rw [h3, div_le_iff₀ (mul_pos (by positivity) (by linarith))]
  have hz2 : ‖z‖ ^ 2 ≤ r ^ 2 := by gcongr
  calc ‖z‖ ^ 2 ≤ r ^ 2 := hz2
    _ = 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * (‖l‖ / 2)) := by field_simp
    _ ≤ 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * ‖z - l‖) := by gcongr
 
def zeta (z : ℂ) : ℂ := ∑' l : L.lattice, zetaSummand l z
lemma hasSumLocallyUniformly_zeta :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ zetaSummand l z) (zeta L) := by
  refine PeriodPair.hasSumLocallyUniformly_aux L (u := fun r l ↦ 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ)) _
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  exact zetaSummand_bound r hr s hs l h
lemma hasSum_zeta (z : ℂ) : HasSum (fun l : L.lattice ↦ zetaSummand l z) (zeta L z) :=
  (hasSumLocallyUniformly_zeta L).hasSum
lemma summable_zetaSummand (z : ℂ) : Summable (fun l : L.lattice ↦ zetaSummand l z) :=
  (hasSum_zeta L z).summable
lemma isOpen_compl_coe_lattice : IsOpen (L.latticeᶜ : Set ℂ) :=
  L.isClosed_lattice.isOpen_compl
lemma hasDerivAt_zetaSummand (l x : ℂ) (hxl : x - l ≠ 0) :
    HasDerivAt (zetaSummand l) (-(1 / (x - l) ^ 2 - 1 / l ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℂ ↦ y - l) 1 x := (hasDerivAt_id x).sub_const _
  have h2 : HasDerivAt (fun y : ℂ ↦ 1 / (y - l)) (-(1 : ℂ) / (x - l) ^ 2) x := by
    simpa only [one_div] using! h1.inv hxl
  have h3 : HasDerivAt (fun y : ℂ ↦ y / l ^ 2) (1 / l ^ 2) x :=
    (hasDerivAt_id x).div_const _
  have h4 : HasDerivAt (fun y ↦ 1 / (y - l) + 1 / l + y / l ^ 2)
      (-(1 : ℂ) / (x - l) ^ 2 + 0 + 1 / l ^ 2) x :=
    (h2.add (hasDerivAt_const x (1 / l))).add h3
  have : zetaSummand l = fun y ↦ 1 / (y - l) + 1 / l + y / l ^ 2 := rfl
  rw [this]
  convert h4 using 1
  ring
lemma sub_coe_ne_zero {x : ℂ} (hx : x ∉ L.lattice) (l : L.lattice) : x - l ≠ 0 :=
  fun e ↦ hx (by rw [sub_eq_zero.mp e]; exact l.2)
lemma differentiableOn_zetaSummand (l : L.lattice) :
    DifferentiableOn ℂ (zetaSummand l) L.latticeᶜ := fun x hx ↦
  (hasDerivAt_zetaSummand l x (sub_coe_ne_zero L hx l)).differentiableAt.differentiableWithinAt
lemma deriv_zetaSummand (l : L.lattice) (x : ℂ) (hx : x ∉ L.lattice) :
    deriv (zetaSummand l) x = -(1 / (x - l) ^ 2 - 1 / (l : ℂ) ^ 2) :=
  (hasDerivAt_zetaSummand l x (sub_coe_ne_zero L hx l)).deriv
 
lemma differentiableOn_zeta : DifferentiableOn ℂ (zeta L) L.latticeᶜ := by
  refine (hasSumLocallyUniformly_zeta L).hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun i _ ↦ differentiableOn_zetaSummand L i)
    (isOpen_compl_coe_lattice L)
lemma hasSumLocallyUniformly_neg_weierstrassP :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ -(1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
      (fun z ↦ -℘[L] z) := by
  have := PeriodPair.hasSumLocallyUniformly_aux L
    (fun (l : L.lattice) (z : ℂ) ↦ -(1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
    (u := fun r l ↦ 10 * r * ‖(l : ℂ)‖ ^ (-3 : ℝ))
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, by
      rintro _ h s hs l rfl
      rw [norm_neg]
      exact PeriodPair.weierstrassP_bound r hr s hs l h⟩
  convert this using 2 with z
  rw [tsum_neg, PeriodPair.weierstrassP]
 
lemma eqOn_deriv_zeta : Set.EqOn (deriv (zeta L)) (fun z ↦ -℘[L] z) L.latticeᶜ := by
  refine ((hasSumLocallyUniformly_zeta L).tendstoLocallyUniformlyOn.deriv
    (.of_forall fun s ↦ ?_) (isOpen_compl_coe_lattice L)).unique ?_
  · exact .fun_sum fun i _ ↦ differentiableOn_zetaSummand L i
  · have := (hasSumLocallyUniformly_neg_weierstrassP L).tendstoLocallyUniformlyOn
      (s := L.latticeᶜ)
    refine this.congr ?_
    intro s x hx
    simp only [Function.comp_apply]
    rw [deriv_fun_sum (fun i _ ↦ (differentiableOn_zetaSummand L i x hx).differentiableAt
      ((isOpen_compl_coe_lattice L).mem_nhds hx))]
    exact Finset.sum_congr rfl fun i _ ↦ (deriv_zetaSummand L i x hx).symm
 
lemma hasDerivAt_zeta {z : ℂ} (hz : z ∉ L.lattice) : HasDerivAt (zeta L) (-℘[L] z) z := by
  have hd : DifferentiableAt ℂ (zeta L) z :=
    (differentiableOn_zeta L z hz).differentiableAt ((isOpen_compl_coe_lattice L).mem_nhds hz)
  have := hd.hasDerivAt
  rwa [eqOn_deriv_zeta L hz] at this
end LSG.Weierstrass
end
end

/- LSG.Weierstrass.SigmaDef -/
section
open Module Filter Complex
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
 
def weierstrassFactor (u : ℂ) : ℂ := (1 - u) * exp (u + u ^ 2 / 2)
@[simp] lemma weierstrassFactor_zero : weierstrassFactor 0 = 1 := by
  simp [weierstrassFactor]
@[simp] lemma weierstrassFactor_one : weierstrassFactor 1 = 0 := by
  simp [weierstrassFactor]
lemma weierstrassFactor_eq_zero_iff {u : ℂ} : weierstrassFactor u = 0 ↔ u = 1 := by
  rw [weierstrassFactor, mul_eq_zero, sub_eq_zero, or_iff_left (exp_ne_zero _), eq_comm]
lemma differentiable_weierstrassFactor : Differentiable ℂ weierstrassFactor := by
  unfold weierstrassFactor; fun_prop
 
lemma hasDerivAt_weierstrassFactor (u : ℂ) :
    HasDerivAt weierstrassFactor (-u ^ 2 * exp (u + u ^ 2 / 2)) u := by
  have h1 : HasDerivAt (fun v : ℂ ↦ v + v ^ 2 / 2) (1 + u) u :=
    ((hasDerivAt_id' u).add ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun v : ℂ ↦ (1 - v) * exp (v + v ^ 2 / 2))
      ((0 - 1) * exp (u + u ^ 2 / 2) + (1 - u) * (exp (u + u ^ 2 / 2) * (1 + u))) u :=
    ((hasDerivAt_const u (1 : ℂ)).sub (hasDerivAt_id' u)).mul h1.cexp
  exact h2.congr_deriv (by ring)
lemma logTaylor_three (z : ℂ) : logTaylor 3 z = z - z ^ 2 / 2 := by
  simp [logTaylor, Finset.sum_range_succ]
  ring
 
lemma norm_weierstrassFactor_sub_one_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖weierstrassFactor u - 1‖ ≤ 2 * ‖u‖ ^ 3 := by
  have hu1 : ‖-u‖ < 1 := by rw [norm_neg]; linarith
  have hne : (1 : ℂ) - u ≠ 0 := by
    intro h
    have : u = 1 := by linear_combination -h
    rw [this] at hu; norm_num at hu
  set w := log (1 + -u) - logTaylor (2 + 1) (-u) with hw
  have hwb := norm_log_sub_logTaylor_le 2 hu1
  rw [← hw, norm_neg] at hwb
  have hw' : w = log (1 - u) + (u + u ^ 2 / 2) := by
    rw [hw, show (2 + 1 : ℕ) = 3 from rfl, logTaylor_three, ← sub_eq_add_neg]; ring
  have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hwle : ‖w‖ ≤ ‖u‖ ^ 3 := by
    calc ‖w‖ ≤ ‖u‖ ^ (2 + 1) * (1 - ‖u‖)⁻¹ / (2 + 1) := by exact_mod_cast hwb
      _ ≤ ‖u‖ ^ 3 * 2 / 3 := by
          norm_num
          gcongr
      _ ≤ ‖u‖ ^ 3 := by nlinarith [pow_nonneg (norm_nonneg u) 3]
  have hu3 : ‖u‖ ^ 3 ≤ 1 := by
    calc ‖u‖ ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
      _ ≤ 1 := by norm_num
  have hexp : weierstrassFactor u = exp w := by
    rw [hw', exp_add, exp_log hne, weierstrassFactor]
  rw [hexp]
  calc ‖exp w - 1‖ ≤ 2 * ‖w‖ := norm_exp_sub_one_le (hwle.trans hu3)
    _ ≤ 2 * ‖u‖ ^ 3 := by gcongr
variable (L : PeriodPair)
 
lemma eventually_le_norm (R : ℝ) : ∀ᶠ l : L.lattice in cofinite, R ≤ ‖(l : ℂ)‖ := by
  rw [Filter.eventually_cofinite]
  refine (isCompact_iff_finite.mp (isCompact_closedBall (0 : L.lattice) R)).subset ?_
  intro l hl
  simp only [Set.mem_ofPred_eq, not_le] at hl
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact hl.le
lemma summable_norm_rpow_neg_three :
    Summable (fun l : L.lattice ↦ ‖(l : ℂ)‖ ^ (-3 : ℝ)) :=
  ZLattice.summable_norm_rpow _ _ (by simp; norm_num)
 
lemma norm_weierstrassFactor_div_sub_one_le {r : ℝ} (hr : 0 < r) {z l : ℂ} (hz : ‖z‖ ≤ r)
    (hl : 2 * r ≤ ‖l‖) : ‖weierstrassFactor (z / l) - 1‖ ≤ 2 * r ^ 3 * ‖l‖ ^ (-3 : ℝ) := by
  have hl0 : 0 < ‖l‖ := by linarith
  have hzl : ‖z / l‖ ≤ r / ‖l‖ := by rw [norm_div]; gcongr
  have hrl : r / ‖l‖ ≤ 1 / 2 := by rw [div_le_iff₀ hl0]; linarith
  refine (norm_weierstrassFactor_sub_one_le (hzl.trans hrl)).trans ?_
  rw [Real.rpow_neg hl0.le, show ‖l‖ ^ (3 : ℝ) = ‖l‖ ^ 3 by norm_cast]
  calc 2 * ‖z / l‖ ^ 3 ≤ 2 * (r / ‖l‖) ^ 3 := by gcongr
    _ = 2 * r ^ 3 * (‖l‖ ^ 3)⁻¹ := by field_simp
lemma summable_norm_weierstrassFactor_div_sub_one (z : ℂ) :
    Summable (fun l : L.lattice ↦ ‖weierstrassFactor (z / l) - 1‖) := by
  set r := ‖z‖ + 1
  have hr : 0 < r := by positivity
  refine ((summable_norm_rpow_neg_three L).mul_left (2 * r ^ 3)).of_norm_bounded_eventually ?_
  filter_upwards [eventually_le_norm L (2 * r)] with l hl
  rw [norm_norm]
  exact norm_weierstrassFactor_div_sub_one_le hr (by simp [r]) hl
 
def sigmaProd (z : ℂ) : ℂ := ∏' l : L.lattice, weierstrassFactor (z / l)
 
def sigma (z : ℂ) : ℂ := z * sigmaProd L z
lemma hasProdLocallyUniformlyOn_sigmaProd :
    HasProdLocallyUniformlyOn (fun (l : L.lattice) (z : ℂ) ↦ weierstrassFactor (z / l))
      (sigmaProd L) Set.univ := by
  have key : HasProdLocallyUniformlyOn
      (fun (l : L.lattice) (z : ℂ) ↦ 1 + (weierstrassFactor (z / l) - 1))
      (fun z ↦ ∏' l : L.lattice, (1 + (weierstrassFactor (z / l) - 1))) Set.univ := by
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
    obtain ⟨r₀, hr₀⟩ := hK.isBounded.subset_closedBall 0
    set r := max r₀ 1
    have hr : 0 < r := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine Summable.hasProdUniformlyOn_one_add hK
      ((summable_norm_rpow_neg_three L).mul_left (2 * r ^ 3)) ?_ fun l ↦ ?_
    · filter_upwards [eventually_le_norm L (2 * r)] with l hl x hx
      refine norm_weierstrassFactor_div_sub_one_le hr ?_ hl
      have := hr₀ hx
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    · exact ((differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).sub_const
        _).continuous.continuousOn
  rw [show sigmaProd L = fun z ↦ ∏' l : L.lattice, weierstrassFactor (z / l) from rfl]
  simpa only [add_sub_cancel] using key
 
lemma differentiable_sigmaProd : Differentiable ℂ (sigmaProd L) := by
  have := (hasProdLocallyUniformlyOn_sigmaProd L).differentiableOn
    (.of_forall fun s ↦ ?_) isOpen_univ
  · exact fun x ↦ (this x (Set.mem_univ x)).differentiableAt (isOpen_univ.mem_nhds trivial)
  · simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun i _ ↦
      (differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).differentiableOn)
 
lemma differentiable_sigma : Differentiable ℂ (sigma L) :=
  differentiable_id.mul (differentiable_sigmaProd L)
lemma weierstrassFactor_div_ne_zero {z : ℂ} (hz : z ∉ L.lattice) (l : L.lattice) :
    weierstrassFactor (z / l) ≠ 0 := by
  rw [Ne, weierstrassFactor_eq_zero_iff]
  intro h
  have hl : (l : ℂ) ≠ 0 := by rintro h'; rw [h', div_zero] at h; exact zero_ne_one h
  rw [div_eq_one_iff_eq hl] at h
  exact hz (h ▸ l.2)
lemma sigmaProd_ne_zero {z : ℂ} (hz : z ∉ L.lattice) : sigmaProd L z ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable
    (f := fun l : L.lattice ↦ weierstrassFactor (z / l) - 1)
    (fun l ↦ by simpa using weierstrassFactor_div_ne_zero L hz l)
    (summable_norm_weierstrassFactor_div_sub_one L z)
  simpa only [add_sub_cancel, sigmaProd] using this
lemma sigmaProd_coe (l : L.lattice) (hl : (l : ℂ) ≠ 0) : sigmaProd L l = 0 :=
  tprod_of_exists_eq_zero ⟨l, by simp [div_self hl]⟩
@[simp] lemma sigmaProd_zero : sigmaProd L 0 = 1 := by
  simp [sigmaProd]
 
lemma sigma_eq_zero_iff {z : ℂ} : sigma L z = 0 ↔ z ∈ L.lattice := by
  constructor
  · intro h
    by_contra hz
    have hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ L.lattice.zero_mem)
    exact mul_ne_zero hz0 (sigmaProd_ne_zero L hz) h
  · intro hz
    by_cases hz0 : z = 0
    · simp [sigma, hz0]
    · simp [sigma, sigmaProd_coe L ⟨z, hz⟩ hz0]
lemma sigma_ne_zero {z : ℂ} (hz : z ∉ L.lattice) : sigma L z ≠ 0 :=
  fun h ↦ hz ((sigma_eq_zero_iff L).mp h)
@[simp] lemma sigma_zero : sigma L 0 = 0 := by simp [sigma]
lemma sigma_coe (l : L.lattice) : sigma L l = 0 := (sigma_eq_zero_iff L).mpr l.2
lemma sigmaProd_neg (z : ℂ) : sigmaProd L (-z) = sigmaProd L z := by
  unfold sigmaProd
  rw [← (Equiv.neg L.lattice).tprod_eq]
  congr 1 with l
  simp [neg_div, div_neg]
 
lemma sigma_neg (z : ℂ) : sigma L (-z) = -sigma L z := by
  simp [sigma, sigmaProd_neg]
 
lemma hasDerivAt_sigma_zero : HasDerivAt (sigma L) 1 0 := by
  have := (hasDerivAt_id' (0 : ℂ)).mul (differentiable_sigmaProd L 0).hasDerivAt
  simpa only [mul_one,one_mul,zero_mul,add_zero,sigmaProd_zero] using! this
lemma deriv_sigma_zero : deriv (sigma L) 0 = 1 := (hasDerivAt_sigma_zero L).deriv
lemma hasDerivAt_weierstrassFactor_div (l x : ℂ) :
    HasDerivAt (fun z ↦ weierstrassFactor (z / l))
      (-(x / l) ^ 2 * exp (x / l + (x / l) ^ 2 / 2) * (1 / l)) x := by
  have h := (hasDerivAt_weierstrassFactor (x / l)).comp x ((hasDerivAt_id' x).div_const l)
  exact h
lemma logDeriv_weierstrassFactor_div (l x : ℂ) (hx : x ≠ l) :
    logDeriv (fun z ↦ weierstrassFactor (z / l)) x = if l = 0 then 0 else zetaSummand l x := by
  rw [logDeriv_apply, (hasDerivAt_weierstrassFactor_div l x).deriv]
  split_ifs with hl
  · simp [hl]
  · rw [zetaSummand_eq l x hl hx, weierstrassFactor]
    have h1 : (1 : ℂ) - x / l ≠ 0 := by
      rw [sub_ne_zero, ne_eq, eq_div_iff hl, one_mul]; exact fun h ↦ hx h.symm
    have h2 : x - l ≠ 0 := sub_ne_zero.mpr hx
    have h3 : (1 : ℂ) - x / l = -(x - l) / l := by field_simp; ring
    rw [h3]
    field_simp
lemma summable_logDeriv_weierstrassFactor_div {x : ℂ} (hx : x ∉ L.lattice) :
    Summable fun l : L.lattice ↦ logDeriv (fun z ↦ weierstrassFactor (z / l)) x := by
  have hxl : ∀ l : L.lattice, x ≠ l := fun l h ↦ hx (h ▸ l.2)
  simp_rw [logDeriv_weierstrassFactor_div _ _ (hxl _)]
  refine (summable_zetaSummand L x).congr_cofinite ?_
  filter_upwards [eventually_le_norm L 1] with l hl
  have : (l : ℂ) ≠ 0 := by rintro h; rw [h, norm_zero] at hl; norm_num at hl
  simp [this]
lemma tsum_logDeriv_weierstrassFactor_div {x : ℂ} (hx : x ∉ L.lattice) :
    ∑' l : L.lattice, logDeriv (fun z ↦ weierstrassFactor (z / l)) x = zeta L x - 1 / x := by
  have hxl : ∀ l : L.lattice, x ≠ l := fun l h ↦ hx (h ▸ l.2)
  simp_rw [logDeriv_weierstrassFactor_div _ _ (hxl _)]
  have hs := summable_zetaSummand L x
  have e : ∀ l : L.lattice, (if (l : ℂ) = 0 then 0 else zetaSummand l x) =
      zetaSummand l x - if l = 0 then 1 / x else 0 := by
    intro l
    by_cases hl : l = 0
    · simp [hl, zetaSummand]
    · have : (l : ℂ) ≠ 0 := fun h ↦ hl (Subtype.ext h)
      simp [hl, this]
  simp_rw [e]
  rw [hs.tsum_sub (summable_of_hasFiniteSupport ((Set.finite_singleton 0).subset (by
    intro l hl; by_contra h; simp_all))), tsum_ite_eq]
  rfl
lemma logDeriv_sigmaProd {x : ℂ} (hx : x ∉ L.lattice) :
    logDeriv (sigmaProd L) x = zeta L x - 1 / x := by
  have h := logDeriv_tprod_eq_tsum (isOpen_compl_coe_lattice L) hx
    (f := fun (l : L.lattice) (z : ℂ) ↦ weierstrassFactor (z / l))
    (weierstrassFactor_div_ne_zero L hx)
    (fun l ↦
      (differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).differentiableOn)
    (summable_logDeriv_weierstrassFactor_div L hx)
    ((hasProdLocallyUniformlyOn_sigmaProd L).multipliableLocallyUniformlyOn.mono
      (Set.subset_univ _))
    (sigmaProd_ne_zero L hx)
  rw [← tsum_logDeriv_weierstrassFactor_div L hx, ← h]
  rfl
 
lemma logDeriv_sigma {x : ℂ} (hx : x ∉ L.lattice) : logDeriv (sigma L) x = zeta L x := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ L.lattice.zero_mem)
  have := logDeriv_mul (f := id) (g := sigmaProd L) x hx0 (sigmaProd_ne_zero L hx)
    differentiableAt_id (differentiable_sigmaProd L x)
  rw [show sigma L = (fun z => id z * sigmaProd L z) from rfl, this, logDeriv_id, logDeriv_sigmaProd L hx]
  ring
 
lemma deriv_sigma {x : ℂ} (hx : x ∉ L.lattice) : deriv (sigma L) x = zeta L x * sigma L x := by
  have := logDeriv_sigma L hx
  rw [logDeriv_apply, div_eq_iff (sigma_ne_zero L hx)] at this
  exact this
end LSG.Weierstrass
end
end

/- LSG.Weierstrass.SigmaQuasiPeriod -/
section
open Module Filter Complex
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
lemma countable_lattice : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := L.latticeEquivProd.injective.countable
  exact Set.countable_coe_iff.mp this
 
lemma isConnected_compl_lattice : IsConnected (L.lattice : Set ℂ)ᶜ :=
  Set.Countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
    (countable_lattice L)
lemma add_notMem_lattice {z ω : ℂ} (hz : z ∉ L.lattice) (hω : ω ∈ L.lattice) :
    z + ω ∉ L.lattice := fun h ↦ hz ((Submodule.add_mem_iff_left _ hω).mp h)
 
lemma eq_of_hasDerivAt_zero {g : ℂ → ℂ} (hg : ∀ z ∉ L.lattice, HasDerivAt g 0 z) {z w : ℂ}
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) : g z = g w :=
  (isOpen_compl_coe_lattice L).is_const_of_deriv_eq_zero
    (isConnected_compl_lattice L).isPreconnected
    (fun x hx ↦ (hg x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (hg x hx).deriv)
    hz hw

def eta (ω : ℂ) : ℂ := zeta L (L.ω₁ / 2 + ω) - zeta L (L.ω₁ / 2)
lemma hasDerivAt_zeta_add_sub {ω : ℂ} (hω : ω ∈ L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (fun z ↦ zeta L (z + ω) - zeta L z) 0 z := by
  have h1 := (hasDerivAt_zeta L (add_notMem_lattice L hz hω)).comp_add_const z ω
  have h2 : HasDerivAt (fun z ↦ zeta L (z + ω) - zeta L z) (-℘[L] (z + ω) - -℘[L] z) z :=
    h1.sub (hasDerivAt_zeta L hz)
  have hp : ℘[L] (z + ω) = ℘[L] z := L.weierstrassP_add_coe z ⟨ω, hω⟩
  rwa [hp, sub_self] at h2
 
lemma zeta_add_eta {ω : ℂ} (hω : ω ∈ L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    zeta L (z + ω) = zeta L z + eta L ω := by
  have : zeta L (z + ω) - zeta L z = zeta L (L.ω₁ / 2 + ω) - zeta L (L.ω₁ / 2) :=
    eq_of_hasDerivAt_zero L (g := fun z ↦ zeta L (z + ω) - zeta L z)
      (fun x hx ↦ hasDerivAt_zeta_add_sub L hω hx) hz L.ω₁_div_two_notMem_lattice
  rw [eta]
  linear_combination this
@[simp] lemma eta_zero : eta L 0 = 0 := by simp [eta]
 
lemma eta_add {ω ω' : ℂ} (hω : ω ∈ L.lattice) (hω' : ω' ∈ L.lattice) :
    eta L (ω + ω') = eta L ω + eta L ω' := by
  have h0 := L.ω₁_div_two_notMem_lattice
  have h1 := zeta_add_eta L (add_mem hω hω') h0
  have h2 := zeta_add_eta L hω' (add_notMem_lattice L h0 hω)
  have h3 := zeta_add_eta L hω h0
  rw [← add_assoc, h2, h3] at h1
  linear_combination -h1
lemma hasDerivAt_sigma (z : ℂ) : HasDerivAt (sigma L) (deriv (sigma L) z) z :=
  (differentiable_sigma L z).hasDerivAt
 
lemma exists_sigma_add {ω : ℂ} (hω : ω ∈ L.lattice) :
    ∃ c : ℂ, ∀ z, sigma L (z + ω) = c * exp (eta L ω * z) * sigma L z := by
  let G : ℂ → ℂ := fun z ↦ sigma L (z + ω) * exp (-(eta L ω * z)) / sigma L z
  have hG : ∀ z ∉ L.lattice, HasDerivAt G 0 z := by
    intro z hz
    have hz' := add_notMem_lattice L hz hω
    have h1 := (hasDerivAt_sigma L (z + ω)).comp_add_const z ω
    have h2 : HasDerivAt (fun z ↦ exp (-(eta L ω * z))) (exp (-(eta L ω * z)) * -(eta L ω * 1))
        z := ((hasDerivAt_id' z).const_mul (eta L ω)).neg.cexp
    have h3 := (h1.mul h2).div (hasDerivAt_sigma L z) (sigma_ne_zero L hz)
    refine h3.congr_deriv ?_
    rw [deriv_sigma L hz', deriv_sigma L hz, zeta_add_eta L hω hz]
    simp only [Pi.mul_apply]
    ring
  refine ⟨G (L.ω₁ / 2), fun z ↦ ?_⟩
  by_cases hz : z ∈ L.lattice
  · rw [sigma_coe L ⟨z, hz⟩, sigma_coe L ⟨z + ω, add_mem hz hω⟩, mul_zero]
  · have := eq_of_hasDerivAt_zero L hG hz L.ω₁_div_two_notMem_lattice
    have h1 := sigma_ne_zero L hz
    have h2 : exp (-(eta L ω * z)) * exp (eta L ω * z) = 1 := by rw [← exp_add]; simp
    have h3 : sigma L (z + ω) * exp (-(eta L ω * z)) = G (L.ω₁ / 2) * sigma L z := by
      rw [← this]; simp only [G]; rw [div_mul_cancel₀ _ h1]
    calc sigma L (z + ω) = sigma L (z + ω) * (exp (-(eta L ω * z)) * exp (eta L ω * z)) := by
          rw [h2, mul_one]
      _ = (sigma L (z + ω) * exp (-(eta L ω * z))) * exp (eta L ω * z) := by ring
      _ = _ := by rw [h3]; ring
 
lemma sigma_add_of_half_notMem {ω : ℂ} (hω : ω ∈ L.lattice) (hω2 : ω / 2 ∉ L.lattice) (z : ℂ) :
    sigma L (z + ω) = -exp (eta L ω * (z + ω / 2)) * sigma L z := by
  obtain ⟨c, hc⟩ := exists_sigma_add L hω
  set e := eta L ω
  have hs := sigma_ne_zero L hω2
  have h := hc (-(ω / 2))
  rw [show -(ω / 2) + ω = ω / 2 by ring, sigma_neg] at h
  have he : exp (e * -(ω / 2)) * exp (e * (ω / 2)) = 1 := by rw [← exp_add]; ring_nf; simp
  have hce : c * exp (e * -(ω / 2)) = -1 := by
    have : sigma L (ω / 2) * (c * exp (e * -(ω / 2)) + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hs
    · linear_combination h'
  have hc' : c = -exp (e * (ω / 2)) := by linear_combination exp (e * (ω / 2)) * hce - c * he
  rw [hc z, hc', mul_add, exp_add]
  ring
end LSG.Weierstrass
end
end

/- LSG.Weierstrass.ZetaQuasiPeriod -/
section
open Module Filter Complex
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
 
def zetaExcept (l₀ : L.lattice) (z : ℂ) : ℂ :=
  ∑' l : L.lattice, if l = l₀ then 0 else zetaSummand l z
lemma hasSumLocallyUniformly_zetaExcept (l₀ : L.lattice) :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ if l = l₀ then 0 else zetaSummand l z)
      (zetaExcept L l₀) := by
  refine PeriodPair.hasSumLocallyUniformly_aux L (u := fun r l ↦ 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ))
    _ (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  split_ifs
  · rw [norm_zero]; positivity
  · exact zetaSummand_bound r hr s hs l h
lemma zeta_eq_zetaExcept_add (l₀ : L.lattice) (z : ℂ) :
    zeta L z = zetaExcept L l₀ z + zetaSummand l₀ z := by
  have h := ((hasSumLocallyUniformly_zetaExcept L l₀).hasSum (x := z)).add
    (hasSum_ite_eq l₀ (zetaSummand l₀ z))
  refine (hasSum_zeta L z).unique ?_
  convert h using 1
  funext l
  by_cases hl : l = l₀
  · simp [hl]
  · simp [hl]
lemma continuousAt_zetaExcept (l₀ : L.lattice) : ContinuousAt (zetaExcept L l₀) l₀ := by
  have hU : IsOpen (L.lattice \ {(l₀ : ℂ)} : Set ℂ)ᶜ := L.isOpen_compl_lattice_sdiff
  have hd : DifferentiableOn ℂ (zetaExcept L l₀) (L.lattice \ {(l₀ : ℂ)} : Set ℂ)ᶜ := by
    refine (hasSumLocallyUniformly_zetaExcept L l₀).tendstoLocallyUniformlyOn.differentiableOn
      (.of_forall fun s ↦ .fun_sum fun l _ ↦ ?_) hU
    intro x hx
    split_ifs with hl
    · exact differentiableWithinAt_const _
    · have hxl : x - l ≠ 0 := by
        intro e
        have hxe : x = l := sub_eq_zero.mp e
        apply hx
        refine ⟨hxe ▸ l.2, ?_⟩
        rw [Set.mem_singleton_iff, hxe]
        exact fun h' ↦ hl (Subtype.ext h')
      exact (hasDerivAt_zetaSummand l x hxl).differentiableAt.differentiableWithinAt
  exact ((hd _ (by simp)).differentiableAt (hU.mem_nhds (by simp))).continuousAt

theorem zeta_add {ω : ℂ} (hω : ω ∈ L.lattice) (z : ℂ) :
    zeta L (z + ω) = zeta L z + eta L ω := by
  by_cases hz : z ∉ L.lattice
  · exact zeta_add_eta L hω hz
  replace hz := not_not.mp hz
  set l₀ : L.lattice := ⟨z, hz⟩
  set l₁ : L.lattice := ⟨z + ω, add_mem hz hω⟩
  let G : ℂ → ℂ := fun w ↦ zetaExcept L l₁ (w + ω) - zetaExcept L l₀ w +
    (1 / (z + ω) + (w + ω) / (z + ω) ^ 2 - 1 / z - w / z ^ 2) - eta L ω
  have hG : ∀ w, zeta L (w + ω) - zeta L w - eta L ω = G w := by
    intro w
    rw [zeta_eq_zetaExcept_add L l₁ (w + ω), zeta_eq_zetaExcept_add L l₀ w]
    simp only [G, zetaSummand, l₀, l₁]
    rw [show w + ω - (z + ω) = w - z by ring]
    ring
  have hc : ContinuousAt G z := by
    have h1 : ContinuousAt (fun w ↦ zetaExcept L l₁ (w + ω)) z :=
      (continuousAt_zetaExcept L l₁).comp (f := fun w ↦ w + ω) (continuousAt_id.add_const ω)
    have h2 : ContinuousAt (zetaExcept L l₀) z := continuousAt_zetaExcept L l₀
    exact ((h1.sub h2).add (by fun_prop)).sub continuousAt_const
  have hev : G =ᶠ[𝓝[≠] z] fun _ ↦ 0 := by
    have := L.compl_lattice_sdiff_singleton_mem_nhds z
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with w hw hwz
    have hw' : w ∉ L.lattice := fun h ↦ hw ⟨h, hwz⟩
    rw [← hG, zeta_add_eta L hω hw']
    ring
  have hlim : Tendsto G (𝓝[≠] z) (𝓝 (G z)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : G z = 0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  have := hG z
  rw [h0] at this
  linear_combination this
end LSG.Weierstrass
end
end

/- LSG.Weierstrass.RectInv -/
section
open Complex MeasureTheory intervalIntegral Set
open scoped Real ComplexConjugate Interval
noncomputable section
namespace LSG.Weierstrass

def rectIntegral (F : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, F (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, F (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, F (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, F (z.re + y * I))
 
lemma rectIntegral_eq_zero {F : ℂ → ℂ} {z w : ℂ}
    (H : DifferentiableOn ℂ F ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) : rectIntegral F z w = 0 :=
  Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w H
lemma intervalIntegrable_comp {F : ℂ → ℂ} {s t : ℝ} {g : ℝ → ℂ} (hg : Continuous g)
    (hF : ∀ x ∈ [[s, t]], ContinuousAt F (g x)) :
    IntervalIntegrable (fun x => F (g x)) volume s t :=
  ContinuousOn.intervalIntegrable fun x hx => ((hF x hx).comp hg.continuousAt).continuousWithinAt
 
lemma rectIntegral_add {F₁ F₂ : ℂ → ℂ} {z w : ℂ}
    (h₁ : ∀ p ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]],
      (p.re = z.re ∨ p.re = w.re ∨ p.im = z.im ∨ p.im = w.im) → ContinuousAt F₁ p)
    (h₂ : ∀ p ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]],
      (p.re = z.re ∨ p.re = w.re ∨ p.im = z.im ∨ p.im = w.im) → ContinuousAt F₂ p) :
    rectIntegral (fun p => F₁ p + F₂ p) z w = rectIntegral F₁ z w + rectIntegral F₂ z w := by
  have hz : z.im ∈ [[z.im, w.im]] := left_mem_uIcc
  have hw : w.im ∈ [[z.im, w.im]] := right_mem_uIcc
  have hz' : z.re ∈ [[z.re, w.re]] := left_mem_uIcc
  have hw' : w.re ∈ [[z.re, w.re]] := right_mem_uIcc
  have hor : ∀ (F : ℂ → ℂ), (∀ p ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]],
      (p.re = z.re ∨ p.re = w.re ∨ p.im = z.im ∨ p.im = w.im) → ContinuousAt F p) →
      ∀ c ∈ ({z.im, w.im} : Set ℝ),
      IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume z.re w.re := by
    intro F hF c hc
    refine intervalIntegrable_comp (g := fun x : ℝ => (x : ℂ) + c * I) (by fun_prop) ?_
    intro x hx
    rcases hc with rfl | rfl
    · exact hF _ (by simp [mem_reProdIm, hx, hz]) (by simp)
    · exact hF _ (by simp [mem_reProdIm, hx, hw]) (by simp)
  have ver : ∀ (F : ℂ → ℂ), (∀ p ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]],
      (p.re = z.re ∨ p.re = w.re ∨ p.im = z.im ∨ p.im = w.im) → ContinuousAt F p) →
      ∀ c ∈ ({z.re, w.re} : Set ℝ),
      IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume z.im w.im := by
    intro F hF c hc
    refine intervalIntegrable_comp (g := fun y : ℝ => (c : ℂ) + y * I) (by fun_prop) ?_
    intro y hy
    rcases hc with rfl | rfl
    · exact hF _ (by simp [mem_reProdIm, hy, hz']) (by simp)
    · exact hF _ (by simp [mem_reProdIm, hy, hw']) (by simp)
  unfold rectIntegral
  rw [integral_add (hor F₁ h₁ _ (by simp)) (hor F₂ h₂ _ (by simp)),
    integral_add (hor F₁ h₁ _ (by simp)) (hor F₂ h₂ _ (by simp)),
    integral_add (ver F₁ h₁ _ (by simp)) (ver F₂ h₂ _ (by simp)),
    integral_add (ver F₁ h₁ _ (by simp)) (ver F₂ h₂ _ (by simp))]
  simp only [smul_add]
  ring
lemma hasDerivAt_log_line {c d : ℂ} {x : ℝ} (h : c + x * d ∈ slitPlane) :
    HasDerivAt (fun t : ℝ => log (c + t * d)) ((c + x * d)⁻¹ * d) x := by
  have h1 : HasDerivAt (fun w : ℂ => log (c + w * d)) ((c + x * d)⁻¹ * d) (x : ℂ) := by
    have := (hasDerivAt_log h).comp (x : ℂ) (((hasDerivAt_id (x : ℂ)).mul_const d).const_add c)
    simpa [Function.comp_def] using this
  exact h1.comp_ofReal
lemma integral_inv_line {c d : ℂ} {s t : ℝ} (hd : d ≠ 0)
    (h : ∀ x ∈ [[s, t]], c + x * d ∈ slitPlane) :
    ∫ x : ℝ in s..t, (c + x * d)⁻¹ = d⁻¹ * (log (c + t * d) - log (c + s * d)) := by
  have hcont : ∀ x ∈ [[s, t]], c + x * d ≠ 0 := fun x hx => slitPlane_ne_zero (h x hx)
  have := integral_eq_sub_of_hasDerivAt (fun x hx => hasDerivAt_log_line (h x hx))
    (ContinuousOn.intervalIntegrable (u := fun x : ℝ => (c + x * d)⁻¹ * d) (by
      refine ContinuousOn.mul ?_ continuousOn_const
      exact ContinuousOn.inv₀ (by fun_prop) hcont))
  rw [intervalIntegral.integral_mul_const] at this
  rw [← this, mul_comm _ d, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
 
theorem rectIntegral_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rectIntegral (fun z => z⁻¹) ⟨-a, -b⟩ ⟨a, b⟩ = 2 * π * I := by
  unfold rectIntegral
  simp only
  
  have hB : ∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹ =
      log (((-b : ℝ) : ℂ) * I + a) - log (((-b : ℝ) : ℂ) * I + (-a : ℝ)) := by
    have := integral_inv_line (c := ((-b : ℝ) : ℂ) * I) (d := 1) (s := -a) (t := a) one_ne_zero
      (fun x _ => by rw [mem_slitPlane_iff]; right; simp; linarith)
    simpa [add_comm] using this
  have hT : ∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹ =
      log ((b : ℂ) * I + a) - log ((b : ℂ) * I + (-a : ℝ)) := by
    have := integral_inv_line (c := (b : ℂ) * I) (d := 1) (s := -a) (t := a) one_ne_zero
      (fun x _ => by rw [mem_slitPlane_iff]; right; simp; linarith)
    simpa [add_comm] using this
  have hR : ∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹ =
      I⁻¹ * (log ((a : ℂ) + b * I) - log ((a : ℂ) + (-b : ℝ) * I)) :=
    integral_inv_line I_ne_zero (fun x _ => by rw [mem_slitPlane_iff]; left; simpa using ha)
  have hL : ∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      I⁻¹ * (log ((a : ℂ) + (-b : ℝ) * I) - log ((a : ℂ) + b * I)) := by
    have := integral_inv_line (c := (a : ℂ)) (d := -I) (s := -b) (t := b) (neg_ne_zero.mpr I_ne_zero)
      (fun x _ => by rw [mem_slitPlane_iff]; left; simpa using ha)
    have e : ∀ y : ℝ, (((-a : ℝ) : ℂ) + y * I)⁻¹ = -((a : ℂ) + y * -I)⁻¹ := by
      intro y; rw [← inv_neg]; congr 1; push_cast; ring
    simp_rw [e, intervalIntegral.integral_neg, this]
    push_cast
    rw [inv_neg]
    ring_nf
  rw [hB, hT, hR, hL]
  
  set p : ℂ := (a : ℂ) + b * I with hp
  have hpre : p.re = a := by simp [hp]
  have hpim : p.im = b := by simp [hp]
  have e1 : ((-b : ℝ) : ℂ) * I + a = conj p := by
    apply Complex.ext <;> simp [hp]
  have e2 : ((-b : ℝ) : ℂ) * I + (-a : ℝ) = -p := by
    apply Complex.ext <;> simp [hp]
  have e3 : (b : ℂ) * I + a = p := by rw [hp]; ring
  have e4 : (b : ℂ) * I + (-a : ℝ) = -conj p := by
    apply Complex.ext <;> simp [hp]
  have e5 : (a : ℂ) + (-b : ℝ) * I = conj p := by
    apply Complex.ext <;> simp [hp]
  rw [e1, e2, e3, e4, e5]
  have hargp : arg p ≠ π := by
    intro h
    have := Complex.arg_eq_pi_iff.mp h
    linarith [this.2, hpim]
  have harg1 : arg (conj p) = -arg p := by rw [arg_conj, ite_eq_right_iff.mpr (fun h => absurd h hargp)]
  have harg2 : arg (-p) = arg p - π := arg_neg_eq_arg_sub_pi_of_im_pos (by rw [hpim]; exact hb)
  have harg3 : arg (-conj p) = -arg p + π := by
    rw [arg_neg_eq_arg_add_pi_of_im_neg (by simp [hpim, hb]), harg1]
  have hn1 : ‖conj p‖ = ‖p‖ := Complex.norm_conj p
  have hn2 : ‖-p‖ = ‖p‖ := norm_neg p
  have hn3 : ‖-conj p‖ = ‖p‖ := by rw [norm_neg, hn1]
  have key : log (-conj p) - log (-p) + log p - log (conj p) = 2 * π * I := by
    apply Complex.ext
    · simp only [sub_re, add_re, log_re, hn1, hn2, hn3]
      simp
    · simp only [sub_im, add_im, log_im, harg1, harg2, harg3]
      simp
      ring
  simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ I_ne_zero, one_mul]
  linear_combination key
end LSG.Weierstrass
end
end

/- LSG.Weierstrass.Basic -/
section
open Complex Filter Topology PeriodPair Real
namespace LSG.Weierstrass
variable (L : PeriodPair)
lemma ω₁_ne_zero : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
 
lemma int_coords_eq {a b c d : ℤ} (h : (a : ℂ) * L.ω₁ + b * L.ω₂ = c * L.ω₁ + d * L.ω₂) :
    a = c ∧ b = d := by
  have := LinearIndependent.pair_iff.mp L.indep ((a : ℝ) - c) ((b : ℝ) - d)
    (by simp only [Complex.real_smul]; push_cast; linear_combination h)
  constructor
  · have h1 := this.1; rw [sub_eq_zero] at h1; exact_mod_cast h1
  · have h2 := this.2; rw [sub_eq_zero] at h2; exact_mod_cast h2
lemma lattice_countable : (L.lattice : Set ℂ).Countable := by
  have : (L.lattice : Set ℂ) ⊆ Set.range (fun p : ℤ × ℤ => (p.1 : ℂ) * L.ω₁ + p.2 * L.ω₂) := by
    intro x hx
    obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hx
    exact ⟨(m, n), h⟩
  exact (Set.countable_range _).mono this
lemma isPreconnected_compl_lattice : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((lattice_countable L).isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
lemma isOpen_compl_lattice : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
 
lemma exists_norm_weierstrassP_gt (M : ℝ) : ∃ z, z ∉ L.lattice ∧ M < ‖℘[L] z‖ := by
  have hc : ContinuousAt (L.weierstrassPExcept 0) 0 :=
    (L.analyticAt_weierstrassPExcept 0).continuousAt
  obtain ⟨δ₁, hδ₁, hb⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.mem_nhds_iff.mp (L.compl_lattice_sdiff_singleton_mem_nhds 0)
  set B := ‖(L.weierstrassPExcept 0) 0‖ + 1
  have hB : 0 ≤ B := by positivity
  set A := |M| + B + 2
  have hA : 2 ≤ A := by have := abs_nonneg M; linarith
  set t : ℝ := min (min δ₁ δ₂ / 2) (1 / A)
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have htδ : t < min δ₁ δ₂ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htA : t ≤ 1 / A := min_le_right _ _
  have htn : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht0]
  have ht1 : ‖(t : ℂ)‖ < δ₁ := by rw [htn]; exact lt_of_lt_of_le htδ (min_le_left _ _)
  have ht2 : ‖(t : ℂ)‖ < δ₂ := by rw [htn]; exact lt_of_lt_of_le htδ (min_le_right _ _)
  have hnot : (t : ℂ) ∉ L.lattice := by
    have := hball (show (t : ℂ) ∈ Metric.ball 0 δ₂ by
      rw [Metric.mem_ball, dist_zero_right]; exact ht2)
    simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at this
    intro hm
    have := this hm
    exact (ne_of_gt ht0) (by exact_mod_cast this)
  refine ⟨t, hnot, ?_⟩
  have hbd : ‖(L.weierstrassPExcept 0) t‖ ≤ B := by
    have := hb (x := (t : ℂ)) (by rw [dist_zero_right]; exact ht1)
    rw [dist_eq_norm] at this
    have := norm_le_norm_add_norm_sub' (L.weierstrassPExcept 0 t) (L.weierstrassPExcept 0 0)
    simp only [B]
    linarith
  have hdecomp : ℘[L] t = (L.weierstrassPExcept 0) t + 1 / (t : ℂ) ^ 2 := by
    rw [← L.weierstrassPExcept_add ⟨0, L.lattice.zero_mem⟩]; simp
  have hinv : A ≤ 1 / t ^ 2 := by
    have h1 : A * t ≤ 1 := by rw [le_div_iff₀ (by linarith)] at htA; linarith
    have ht1' : t ≤ 1 := by
      have : 1 / A ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hnorm : ‖1 / (t : ℂ) ^ 2‖ = 1 / t ^ 2 := by
    simp [norm_pow, abs_of_pos ht0]
  rw [hdecomp]
  have := norm_sub_norm_le (1 / (t : ℂ) ^ 2) (-(L.weierstrassPExcept 0) t)
  rw [sub_neg_eq_add, norm_neg, hnorm, add_comm] at this
  have hM := le_abs_self M
  linarith
lemma hasDerivAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘[L] (℘'[L] z) z := by
  have := (L.differentiableOn_weierstrassP.differentiableAt
    ((isOpen_compl_lattice L).mem_nhds hz)).hasDerivAt
  rwa [L.deriv_weierstrassP] at this
lemma differentiableAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    DifferentiableAt ℂ ℘'[L] z :=
  L.differentiableOn_derivWeierstrassP.differentiableAt ((isOpen_compl_lattice L).mem_nhds hz)
 
lemma derivWeierstrassP_not_eventually_zero {z₀ : ℂ} (hz₀ : z₀ ∉ L.lattice) :
    ¬ (℘'[L] =ᶠ[𝓝 z₀] 0) := by
  intro h
  have hEq := L.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_compl_lattice L) hz₀ h
  have hconst : ∀ x ∈ (L.lattice : Set ℂ)ᶜ, ℘[L] x = ℘[L] z₀ := fun x hx =>
    (isOpen_compl_lattice L).is_const_of_deriv_eq_zero (isPreconnected_compl_lattice L)
      L.differentiableOn_weierstrassP (by intro y hy; simp [hEq hy]) hx hz₀
  obtain ⟨z, hz, hM⟩ := (exists_norm_weierstrassP_gt L) ‖℘[L] z₀‖
  rw [hconst z hz] at hM
  exact lt_irrefl _ hM
 
theorem hasDerivAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] z ^ 2 - L.g₂ / 2) z := by
  
  have key : ∀ w, w ∉ L.lattice →
      ℘'[L] w * (deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2)) = 0 := by
    intro w hw
    have h1 : HasDerivAt (fun x => ℘'[L] x ^ 2) (↑2 * ℘'[L] w ^ (2 - 1) * deriv ℘'[L] w) w :=
      ((differentiableAt_derivWeierstrassP L) hw).hasDerivAt.pow 2
    have hP := (hasDerivAt_weierstrassP L) hw
    have h2 : HasDerivAt (fun x => 4 * ℘[L] x ^ 3 - L.g₂ * ℘[L] x - L.g₃)
        (4 * (↑3 * ℘[L] w ^ (3 - 1) * ℘'[L] w) - L.g₂ * ℘'[L] w) w :=
      (((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃
    have hev : (fun x => ℘'[L] x ^ 2) =ᶠ[𝓝 w] (fun x => 4 * ℘[L] x ^ 3 - L.g₂ * ℘[L] x - L.g₃) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hw] with x hx
      exact L.derivWeierstrassP_sq x hx
    have := h1.unique (h2.congr_of_eventuallyEq hev)
    norm_num at this
    linear_combination this / 2
  set F : ℂ → ℂ := fun w => deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2) with hF
  have hFa : AnalyticAt ℂ F z := by
    have h1 := (L.analyticOnNhd_derivWeierstrassP z hz).deriv
    have h2 := L.analyticOnNhd_weierstrassP z hz
    exact h1.sub ((analyticAt_const.mul (h2.pow 2)).sub analyticAt_const)
  have hne : ∀ᶠ w in 𝓝[≠] z, ℘'[L] w ≠ 0 :=
    (L.analyticOnNhd_derivWeierstrassP z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      ((derivWeierstrassP_not_eventually_zero L) hz)
  have hU : ∀ᶠ w in 𝓝[≠] z, w ∉ L.lattice :=
    nhdsWithin_le_nhds ((isOpen_compl_lattice L).mem_nhds hz)
  have hfreq : ∃ᶠ w in 𝓝[≠] z, F w = 0 := by
    refine (hne.and hU).mono ?_ |>.frequently
    rintro w ⟨h1, h2⟩
    exact (mul_eq_zero.mp (key w h2)).resolve_left h1
  have hFz : F z = 0 := (hFa.frequently_zero_iff_eventually_zero.mp hfreq).self_of_nhds
  have hd := ((differentiableAt_derivWeierstrassP L) hz).hasDerivAt
  rwa [sub_eq_zero.mp hFz] at hd
 
lemma derivWeierstrassP_half {ω : ℂ} (hω : ω ∈ L.lattice) : ℘'[L] (ω / 2) = 0 := by
  have h1 : ℘'[L] (ω / 2) = ℘'[L] (-(ω / 2)) := by
    rw [← L.derivWeierstrassP_sub_coe (ω / 2) ⟨ω, hω⟩]
    congr 1; ring
  rw [L.derivWeierstrassP_neg] at h1
  linear_combination h1 / 2
 
lemma weierstrassP_half_cubic {ω : ℂ} (hω : ω ∈ L.lattice) (h2 : ω / 2 ∉ L.lattice) :
    4 * ℘[L] (ω / 2) ^ 3 - L.g₂ * ℘[L] (ω / 2) - L.g₃ = 0 := by
  have := L.derivWeierstrassP_sq (ω / 2) h2
  rw [(derivWeierstrassP_half L) hω] at this
  linear_combination -this
section AlgIndep
variable {K : Type*} [Field K] [Algebra K ℂ]
end AlgIndep
end LSG.Weierstrass
end

/- LSG.Weierstrass.Legendre -/
section
open Module Filter Complex MeasureTheory intervalIntegral Set
open scoped Topology Real Interval
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
lemma differentiableOn_zetaExcept (l₀ : L.lattice) :
    DifferentiableOn ℂ (zetaExcept L l₀) (L.lattice \ {(l₀ : ℂ)} : Set ℂ)ᶜ := by
  refine (hasSumLocallyUniformly_zetaExcept L l₀).tendstoLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun l _ ↦ ?_) L.isOpen_compl_lattice_sdiff
  intro x hx
  split_ifs with hl
  · exact differentiableWithinAt_const _
  · have hxl : x - l ≠ 0 := by
      intro e
      have hxe : x = l := sub_eq_zero.mp e
      apply hx
      refine ⟨hxe ▸ l.2, ?_⟩
      rw [Set.mem_singleton_iff, hxe]
      exact fun h' ↦ hl (Subtype.ext h')
    exact (hasDerivAt_zetaSummand l x hxl).differentiableAt.differentiableWithinAt
lemma differentiableAt_zetaExcept_zero {w : ℂ} (hw : w ∉ L.lattice ∨ w = 0) :
    DifferentiableAt ℂ (zetaExcept L 0) w := by
  refine (differentiableOn_zetaExcept L 0 w ?_).differentiableAt
    (L.isOpen_compl_lattice_sdiff.mem_nhds ?_) <;>
  · rintro ⟨h1, h2⟩
    rcases hw with hw | hw
    · exact hw h1
    · exact h2 (by simp [hw])
 
lemma zeta_eq_zetaExcept_zero_add (w : ℂ) : zeta L w = zetaExcept L 0 w + w⁻¹ := by
  rw [zeta_eq_zetaExcept_add L 0 w]
  simp [zetaSummand]
 
theorem legendre_of_basis {α β : ℂ} (hα : α ∈ L.lattice) (hβ : β ∈ L.lattice)
    (hspan : ∀ l ∈ L.lattice, ∃ m n : ℤ, l = m * α + n * β) (him : 0 < (β / α).im) :
    eta L α * β - eta L β * α = 2 * π * I := by
  have hα0 : α ≠ 0 := by rintro rfl; simp at him
  set τ := β / α with hτ
  set b := τ.im / 2 with hb_def
  have hb : 0 < b := by positivity
  have hατ : α * τ = β := by rw [hτ]; field_simp
  set c := α * eta L β - eta L α * β with hc
  set f : ℂ → ℂ := fun z => α * zeta L (α * z) - α * eta L α * z with hf
  set G : ℂ → ℂ := fun z => α * zetaExcept L 0 (α * z) - α * eta L α * z with hG
  have hfG : f = fun z => G z + z⁻¹ := by
    funext z
    simp only [hf, hG]
    rw [zeta_eq_zetaExcept_zero_add, mul_inv, mul_add, mul_inv_cancel_left₀ hα0]
    ring
  have hf1 : ∀ z, f (z + 1) = f z := by
    intro z
    simp only [hf]
    rw [mul_add, mul_one, zeta_add L hα]
    ring
  have hfτ : ∀ z, f (z + τ) = f z + c := by
    intro z
    simp only [hf, hc]
    rw [mul_add, hατ, zeta_add L hβ, mul_add (α * eta L α), ← hατ]
    ring
  
  have hmem : ∀ z : ℂ, α * z ∈ L.lattice → ∃ m n : ℤ, z = m + n * τ := by
    intro z hz
    obtain ⟨m, n, hmn⟩ := hspan _ hz
    refine ⟨m, n, ?_⟩
    rw [hτ]
    field_simp
    linear_combination hmn
  have hpole : ∀ z : ℂ, z.re ∈ Icc (-1/2 : ℝ) (1/2) → z.im ∈ Icc (-b) b →
      α * z ∈ L.lattice → z = 0 := by
    intro z hre him' hz
    obtain ⟨m, n, rfl⟩ := hmem z hz
    have hi : ((m : ℂ) + n * τ).im = n * (2 * b) := by
      simp only [add_im, intCast_im, mul_im, intCast_re, zero_mul, add_zero, zero_add]
      rw [hb_def]; ring
    rw [hi] at him'
    have hn : n = 0 := by
      have h1 : (n : ℝ) * (2 * b) ≤ b := him'.2
      have h2 : -b ≤ (n : ℝ) * (2 * b) := him'.1
      have h3 : (n : ℝ) < 1 := by nlinarith
      have h4 : (-1 : ℝ) < n := by nlinarith
      have : n < 1 := by exact_mod_cast h3
      have : -1 < n := by exact_mod_cast h4
      omega
    subst hn
    have hr : ((m : ℂ) + ((0 : ℤ) : ℂ) * τ).re = m := by simp
    rw [hr] at hre
    have hm : m = 0 := by
      have h3 : (m : ℝ) < 1 := by linarith [hre.2]
      have h4 : (-1 : ℝ) < m := by linarith [hre.1]
      have : m < 1 := by exact_mod_cast h3
      have : -1 < m := by exact_mod_cast h4
      omega
    subst hm
    simp
  
  have hline : ∀ z : ℂ, (z.im = -b ∨ z.im = b) → α * z ∉ L.lattice := by
    intro z hz hzm
    obtain ⟨m, n, rfl⟩ := hmem z hzm
    have hi : ((m : ℂ) + n * τ).im = n * (2 * b) := by
      simp only [add_im, intCast_im, mul_im, intCast_re, zero_mul, add_zero, zero_add]
      rw [hb_def]; ring
    rw [hi] at hz
    rcases hz with hz | hz
    · have : (n : ℝ) * 2 = -1 := by nlinarith
      have : n * 2 = -1 := by exact_mod_cast this
      omega
    · have : (n : ℝ) * 2 = 1 := by nlinarith
      have : n * 2 = 1 := by exact_mod_cast this
      omega
  have hfcont : ∀ z : ℂ, α * z ∉ L.lattice → ContinuousAt f z := by
    intro z hz
    have h1 : DifferentiableAt ℂ (zeta L) (α * z) :=
      (differentiableOn_zeta L _ hz).differentiableAt ((isOpen_compl_coe_lattice L).mem_nhds hz)
    have : DifferentiableAt ℂ f z := by
      simp only [hf]
      fun_prop
    exact this.continuousAt
  
  set z₀ : ℂ := ⟨-1/2, -b⟩
  set w₀ : ℂ := ⟨1/2, b⟩
  have hrect : ∀ p ∈ [[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]],
      p.re ∈ Icc (-1/2 : ℝ) (1/2) ∧ p.im ∈ Icc (-b) b := by
    intro p hp
    rw [mem_reProdIm] at hp
    simp only [z₀, w₀] at hp
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by linarith)] at hp
    exact hp
  have hGd : ∀ p ∈ [[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]], DifferentiableAt ℂ G p := by
    intro p hp
    obtain ⟨h1, h2⟩ := hrect p hp
    have hz : α * p ∉ L.lattice ∨ α * p = 0 := by
      by_cases h : α * p ∈ L.lattice
      · right; rw [hpole p h1 h2 h, mul_zero]
      · left; exact h
    have := differentiableAt_zetaExcept_zero L hz
    simp only [hG]
    fun_prop
  have hGzero : rectIntegral G z₀ w₀ = 0 :=
    rectIntegral_eq_zero fun p hp => (hGd p hp).differentiableWithinAt
  
  have hinv : rectIntegral (fun z => z⁻¹) z₀ w₀ = 2 * π * I := by
    have := rectIntegral_inv (a := 1/2) (b := b) (by norm_num) hb
    convert this using 2
    simp [z₀]
    norm_num
  have hbd_ne : ∀ p ∈ [[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]],
      (p.re = z₀.re ∨ p.re = w₀.re ∨ p.im = z₀.im ∨ p.im = w₀.im) → p ≠ 0 := by
    rintro p - h rfl
    simp only [zero_re, zero_im, z₀, w₀] at h
    rcases h with h | h | h | h <;> linarith
  have hsplit : rectIntegral f z₀ w₀ = 2 * π * I := by
    rw [hfG, rectIntegral_add (fun p hp _ => (hGd p hp).continuousAt)
      (fun p hp hb' => continuousAt_inv₀ (hbd_ne p hp hb')), hGzero, hinv, zero_add]
  
  have hver : (∫ y : ℝ in z₀.im..w₀.im, f (w₀.re + y * I)) =
      ∫ y : ℝ in z₀.im..w₀.im, f (z₀.re + y * I) := by
    refine integral_congr fun y _ => ?_
    rw [← hf1 ((z₀.re : ℂ) + y * I)]
    congr 1
    simp only [z₀, w₀]
    push_cast
    ring
  set g : ℝ → ℂ := fun x => f (x + z₀.im * I) with hg
  have hgper : Function.Periodic g 1 := by
    intro x
    simp only [hg]
    rw [← hf1 ((x : ℂ) + z₀.im * I)]
    congr 1
    push_cast
    ring
  have hgcont : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have : ContinuousAt f ((x : ℂ) + z₀.im * I) :=
      hfcont _ (hline _ (Or.inl (by simp [z₀])))
    exact this.comp (g := f) (f := fun x : ℝ => (x : ℂ) + z₀.im * I) (by fun_prop)
  have htop : (∫ x : ℝ in z₀.re..w₀.re, f (x + w₀.im * I)) =
      (∫ x : ℝ in z₀.re..w₀.re, f (x + z₀.im * I)) + c := by
    have e : ∀ x : ℝ, f (x + w₀.im * I) = g (x - τ.re) + c := by
      intro x
      simp only [hg]
      rw [← hfτ]
      congr 1
      apply Complex.ext
      · simp [z₀, w₀, hb_def]
      · simp [z₀, w₀, hb_def]
        ring
    simp_rw [e]
    have hint : IntervalIntegrable (fun x => g (x - τ.re)) volume z₀.re w₀.re :=
      (hgcont.comp (continuous_sub_right τ.re)).intervalIntegrable _ _
    rw [integral_add hint _root_.intervalIntegrable_const, integral_comp_sub_right, intervalIntegral.integral_const]
    have hw : w₀.re - τ.re = (z₀.re - τ.re) + 1 := by simp [z₀, w₀]; ring
    have hw' : w₀.re = z₀.re + 1 := by simp [z₀, w₀]; norm_num
    rw [hw, hgper.intervalIntegral_add_eq (z₀.re - τ.re) z₀.re, ← hw']
    have h1 : w₀.re - z₀.re = 1 := by simp [z₀, w₀]; norm_num
    rw [h1, one_smul]
  have hper : rectIntegral f z₀ w₀ = -c := by
    unfold rectIntegral
    rw [hver, htop]
    ring
  rw [hper] at hsplit
  rw [hc] at hsplit
  linear_combination hsplit
lemma im_div_ne_zero : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro h
  have h1 := ω₁_ne_zero L
  set t := (L.ω₂ / L.ω₁).re
  have ht : L.ω₂ / L.ω₁ = (t : ℂ) := Complex.ext (by simp [t]) (by simp [h])
  have hω : L.ω₂ = t * L.ω₁ := by rw [← ht]; field_simp
  have := LinearIndependent.pair_iff.mp L.indep t (-1) (by
    simp only [Complex.real_smul, hω]; push_cast; ring)
  norm_num at this
 
theorem legendre_of_im_pos (h : 0 < (L.ω₂ / L.ω₁).im) :
    eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁ = 2 * π * I :=
  legendre_of_basis L L.ω₁_mem_lattice L.ω₂_mem_lattice
    (fun l hl => by obtain ⟨m, n, h⟩ := mem_lattice.mp hl; exact ⟨m, n, h.symm⟩) h
 
theorem legendre_of_im_neg (h : (L.ω₂ / L.ω₁).im < 0) :
    eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁ = -(2 * π * I) := by
  have h' : 0 < (L.ω₁ / L.ω₂).im := by
    have : L.ω₁ / L.ω₂ = (L.ω₂ / L.ω₁)⁻¹ := by rw [inv_div]
    rw [this, inv_im, neg_div]
    apply neg_pos.mpr
    apply div_neg_of_neg_of_pos h
    rw [normSq_pos]
    intro h0
    rw [h0] at h
    simp at h
  have := legendre_of_basis L L.ω₂_mem_lattice L.ω₁_mem_lattice
    (fun l hl => by
      obtain ⟨m, n, h⟩ := mem_lattice.mp hl
      exact ⟨n, m, by rw [← h]; ring⟩) h'
  linear_combination -this
 
theorem legendre :
    eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁ =
      2 * π * I * (if 0 < (L.ω₂ / L.ω₁).im then 1 else -1) := by
  split_ifs with h
  · rw [mul_one]; exact legendre_of_im_pos L h
  · rw [legendre_of_im_neg L (lt_of_le_of_ne (not_lt.mp h) (im_div_ne_zero L))]
    ring
lemma legendre_ne_zero : eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁ ≠ 0 := by
  rw [legendre]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  split_ifs <;> simp [hπ, I_ne_zero]
end LSG.Weierstrass
end
end

/- LSG.Weierstrass.Residue -/
section
open Module Filter Complex Set
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
 
def LocBdd (f : ℂ → ℂ) (s : ℂ) : Prop := ∃ M : ℝ, ∀ᶠ u in 𝓝[≠] s, ‖f u‖ ≤ M
 
def Discr (S : Set ℂ) : Prop := ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ S
section LocBdd
variable {f g : ℂ → ℂ} {s : ℂ}
lemma LocBdd.of_continuousAt (h : ContinuousAt f s) : LocBdd f s := by
  refine ⟨‖f s‖ + 1, nhdsWithin_le_nhds ?_⟩
  exact (h.norm.eventually (Iio_mem_nhds (lt_add_one _))).mono fun u hu => le_of_lt hu
lemma LocBdd.congr (h : LocBdd f s) (hfg : ∀ᶠ u in 𝓝[≠] s, f u = g u) : LocBdd g s := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, (hM.and hfg).mono fun u hu => hu.2 ▸ hu.1⟩
lemma LocBdd.sub (hf : LocBdd f s) (hg : LocBdd g s) : LocBdd (fun u => f u - g u) s := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  exact ⟨M + N, (hM.and hN).mono fun u hu => (norm_sub_le _ _).trans (add_le_add hu.1 hu.2)⟩
lemma LocBdd.mul (hf : LocBdd f s) (hg : LocBdd g s) : LocBdd (fun u => f u * g u) s := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  refine ⟨max M 0 * max N 0, (hM.and hN).mono fun u hu => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hu.1.trans (le_max_left _ _)) (hu.2.trans (le_max_left _ _)) (norm_nonneg _)
    (le_max_right _ _)
lemma tendsto_sub_nhdsNE (s ω : ℂ) : Tendsto (fun u => u - ω) (𝓝[≠] (s + ω)) (𝓝[≠] s) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have := (continuous_sub_right ω).tendsto (s + ω)
    simp only [add_sub_cancel_right] at this
    exact this.mono_left nhdsWithin_le_nhds
  · refine eventually_nhdsWithin_of_forall fun u hu => ?_
    simp only [mem_compl_iff, mem_singleton_iff] at hu ⊢
    intro h
    exact hu (by rw [← h]; ring)
lemma tendsto_neg_nhdsNE (s : ℂ) : Tendsto (fun u => -u) (𝓝[≠] (-s)) (𝓝[≠] s) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have := continuous_neg.tendsto (-s)
    simp only [neg_neg] at this
    exact this.mono_left nhdsWithin_le_nhds
  · refine eventually_nhdsWithin_of_forall fun u hu => ?_
    simp only [mem_compl_iff, mem_singleton_iff] at hu ⊢
    intro h
    exact hu (by rw [← h]; ring)
lemma LocBdd.of_periodic {ω : ℂ} (hper : ∀ u, f (u + ω) = f u) (h : LocBdd f s) :
    LocBdd f (s + ω) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, ((tendsto_sub_nhdsNE s ω).eventually hM).mono fun u hu => ?_⟩
  have := hper (u - ω)
  rw [sub_add_cancel] at this
  rw [this]; exact hu
lemma LocBdd.of_even (heven : ∀ u, f (-u) = f u) (h : LocBdd f s) : LocBdd f (-s) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, ((tendsto_neg_nhdsNE s).eventually hM).mono fun u hu => ?_⟩
  have := heven u
  rwa [this] at hu
end LocBdd
 
lemma eq_of_eventuallyEq_nhdsNE {F₁ F₂ : ℂ → ℂ} {u : ℂ} (h₁ : ContinuousAt F₁ u)
    (h₂ : ContinuousAt F₂ u) (h : ∀ᶠ v in 𝓝[≠] u, F₁ v = F₂ v) : F₁ u = F₂ u :=
  tendsto_nhds_unique ((h₁.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
    (h₂.tendsto.mono_left nhdsWithin_le_nhds)
section Discr
variable (L : PeriodPair)
lemma Discr.union {S T : Set ℂ} (hS : Discr S) (hT : Discr T) : Discr (S ∪ T) := fun x =>
  ((hS x).and (hT x)).mono fun _ hy h => h.elim hy.1 hy.2
lemma Discr.eventually_nhds {S : Set ℂ} (hS : Discr S) {x : ℂ} (hx : x ∉ S) :
    ∀ᶠ y in 𝓝 x, y ∉ S := by
  have := hS x
  rw [eventually_nhdsWithin_iff] at this
  filter_upwards [this] with y hy
  by_cases h : y = x
  · rw [h]; exact hx
  · exact hy h
lemma Discr.exists_notMem {S : Set ℂ} (hS : Discr S) : ∃ u, u ∉ S := (hS 0).exists
 
lemma discr_affine {c : ℂ} (hc : c ≠ 0) (d : ℂ) : Discr {u | c * u + d ∈ L.lattice} := by
  intro x
  have h1 := L.compl_lattice_sdiff_singleton_mem_nhds (c * x + d)
  have h2 : Tendsto (fun u => c * u + d) (𝓝 x) (𝓝 (c * x + d)) :=
    ((continuous_const.mul continuous_id).add continuous_const).tendsto x
  filter_upwards [nhdsWithin_le_nhds (h2.eventually h1), self_mem_nhdsWithin] with u hu hux
  intro hmem
  apply hu
  refine ⟨hmem, fun h => hux ?_⟩
  simp only [mem_singleton_iff, add_left_inj] at h ⊢
  exact mul_left_cancel₀ hc h
lemma discr_sub (a : ℂ) : Discr {u | u - a ∈ L.lattice} := by
  have := discr_affine L one_ne_zero (-a)
  simpa [sub_eq_add_neg] using this
lemma discr_add (a : ℂ) : Discr {u | u + a ∈ L.lattice} := by
  have := discr_affine L one_ne_zero a
  simpa using this
end Discr

theorem exists_differentiable_extension {f : ℂ → ℂ} {S : Set ℂ} (hS : Discr S)
    (hd : ∀ x ∉ S, DifferentiableAt ℂ f x) (hb : ∀ s ∈ S, LocBdd f s) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ x ∉ S, F x = f x := by
  classical
  set F : ℂ → ℂ := fun x => if x ∈ S then limUnder (𝓝[≠] x) f else f x with hF
  refine ⟨F, fun x => ?_, fun x hx => by simp [hF, hx]⟩
  by_cases hx : x ∈ S
  · obtain ⟨M, hM⟩ := hb x hx
    have h := (hS x).and hM
    rw [eventually_nhdsWithin_iff] at h
    set U := {y | y ≠ x → y ∉ S ∧ ‖f y‖ ≤ M}
    have hU : U ∈ 𝓝 x := h
    have hdU : DifferentiableOn ℂ f (U \ {x}) := fun y hy =>
      (hd y (hy.1 hy.2).1).differentiableWithinAt
    have hbU : BddAbove (norm ∘ f '' (U \ {x})) :=
      ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact (hy.1 hy.2).2⟩
    have hD := (Complex.differentiableOn_update_limUnder_of_bddAbove hU hdU hbU).differentiableAt hU
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [hU] with y hy
    by_cases hyx : y = x
    · subst hyx; simp [hF, hx]
    · simp [hF, (hy hyx).1, Function.update_of_ne hyx]
  · refine (hd x hx).congr_of_eventuallyEq ?_
    filter_upwards [hS.eventually_nhds hx] with y hy
    simp [hF, hy]
variable (L : PeriodPair)
 
theorem eq_linear_of_add_sub_const {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h : ∀ ω ∈ L.lattice, ∃ c, ∀ u, F (u + ω) = F u + c) :
    ∃ α β : ℂ, ∀ u, F u = α * u + β := by
  have hd : Differentiable ℂ (deriv F) := hF.deriv
  have hper : ∀ u ω, ω ∈ L.lattice → deriv F (u + ω) = deriv F u := by
    intro u ω hω
    obtain ⟨c, hc⟩ := h ω hω
    have e : (fun v => F (v + ω)) = fun v => F v + c := funext hc
    have h1 : deriv (fun v => F (v + ω)) u = deriv F (u + ω) := deriv_comp_add_const F ω u
    rw [← h1, e, deriv_add_const]
  have hc := IsZLattice.isCompact_range_of_periodic L.lattice _ hd.continuous
    (fun z w hw => hper z w hw)
  set α := deriv F 0
  have hconst : ∀ u, deriv F u = α := fun u => hd.apply_eq_apply_of_bounded hc.isBounded u 0
  refine ⟨α, F 0, fun u => ?_⟩
  have hG : Differentiable ℂ (fun v => F v - α * v) := hF.sub (differentiable_id.const_mul α)
  have hG' : ∀ v, deriv (fun v => F v - α * v) v = 0 := by
    intro v
    have : HasDerivAt (fun v => F v - α * v) (deriv F v - α * 1) v :=
      (hF v).hasDerivAt.sub ((hasDerivAt_id' v).const_mul α)
    rw [this.deriv, hconst v]
    ring
  have := is_const_of_deriv_eq_zero hG hG' u 0
  simp only [mul_zero, sub_zero] at this
  linear_combination this

theorem eq_const_of_simple_pole {f : ℂ → ℂ} {S : Set ℂ} (a : ℂ) (hS : Discr S)
    (hSinv : ∀ u ∈ S, ∀ ω ∈ L.lattice, u + ω ∈ S)
    (hper : ∀ u ∉ S, ∀ ω ∈ L.lattice, f (u + ω) = f u)
    (hd : ∀ x ∉ S, DifferentiableAt ℂ f x)
    (hb : ∀ s ∈ S, s - a ∉ L.lattice → LocBdd f s)
    (ha : LocBdd (fun u => (u - a) * f u) a) :
    ∃ C, ∀ u ∉ S, f u = C := by
  set A : Set ℂ := {u | u - a ∈ L.lattice} with hA_def
  set S' := S ∪ A with hS'_def
  have hS' : Discr S' := hS.union (discr_sub L a)
  have hS'inv : ∀ u ∉ S', ∀ ω ∈ L.lattice, u + ω ∉ S' := by
    intro u hu ω hω h
    apply hu
    rcases h with h | h
    · left
      have := hSinv _ h (-ω) (neg_mem hω)
      rwa [add_neg_cancel_right] at this
    · right
      change u + ω - a ∈ L.lattice at h
      change u - a ∈ L.lattice
      have := sub_mem h hω
      rwa [show u + ω - a - ω = u - a by ring] at this
  
  set h : ℂ → ℂ := fun u => (u - a) * f u with hh_def
  obtain ⟨M, hM⟩ := ha
  have hh := (hS a).and hM
  rw [eventually_nhdsWithin_iff] at hh
  set U := {y | y ≠ a → y ∉ S ∧ ‖h y‖ ≤ M}
  have hU : U ∈ 𝓝 a := hh
  have hdU : DifferentiableOn ℂ h (U \ {a}) := fun y hy =>
    ((differentiableAt_id.sub_const a).mul (hd y (hy.1 hy.2).1)).differentiableWithinAt
  have hbU : BddAbove (norm ∘ h '' (U \ {a})) :=
    ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact (hy.1 hy.2).2⟩
  set r := limUnder (𝓝[≠] a) h
  set H := Function.update h a r with hH_def
  have hH : DifferentiableAt ℂ H a :=
    (Complex.differentiableOn_update_limUnder_of_bddAbove hU hdU hbU).differentiableAt hU
  have hdsl : ContinuousAt (dslope H a) a := continuousAt_dslope_same.mpr hH
  have hloc : ∀ u, u ≠ a → f u - r * (u - a)⁻¹ = dslope H a u := by
    intro u hu
    have hu' : u - a ≠ 0 := sub_ne_zero.mpr hu
    rw [dslope_of_ne _ hu, slope_def_field]
    simp only [hH_def, Function.update_of_ne hu, Function.update_self, hh_def]
    field_simp
  
  set g : ℂ → ℂ := fun u => f u - r * zeta L (u - a) with hg_def
  have hzc : ∀ x, x - a ∉ L.lattice → DifferentiableAt ℂ (fun u => zeta L (u - a)) x := by
    intro x hx
    have := (differentiableOn_zeta L _ hx).differentiableAt
      ((isOpen_compl_coe_lattice L).mem_nhds hx)
    exact this.comp x (differentiableAt_id.sub_const a)
  have hgd : ∀ x ∉ S', DifferentiableAt ℂ g x := by
    intro x hx
    have h1 : x ∉ S := fun h => hx (Or.inl h)
    have h2 : x - a ∉ L.lattice := fun h => hx (Or.inr h)
    exact (hd x h1).sub ((hzc x h2).const_mul r)
  have hgper : ∀ u ∉ S', ∀ ω ∈ L.lattice, g (u + ω) = g u + -(r * eta L ω) := by
    intro u hu ω hω
    have h1 : u ∉ S := fun h => hu (Or.inl h)
    simp only [hg_def]
    rw [hper u h1 ω hω, show u + ω - a = (u - a) + ω by ring, zeta_add L hω]
    ring
  have hga : LocBdd g a := by
    have hc : ContinuousAt (fun u => dslope H a u - r * zetaExcept L 0 (u - a)) a := by
      have h1 : ContinuousAt (fun u => zetaExcept L 0 (u - a)) a := by
        have := (differentiableAt_zetaExcept_zero L (w := a - a) (Or.inr (sub_self a))).continuousAt
        exact this.comp (f := fun u => u - a) (continuousAt_id.sub continuousAt_const)
      exact hdsl.sub (continuousAt_const.mul h1)
    refine (LocBdd.of_continuousAt hc).congr ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [← hloc u hu]
    simp only [hg_def]
    rw [zeta_eq_zetaExcept_zero_add]
    ring
  have hgb : ∀ s ∈ S', LocBdd g s := by
    intro s hs
    by_cases hsa : s - a ∈ L.lattice
    · obtain ⟨M', hM'⟩ := hga
      refine ⟨M' + ‖r * eta L (s - a)‖, ?_⟩
      have h1 := (tendsto_sub_nhdsNE a (s - a)).eventually (hM'.and (hS' a))
      rw [show a + (s - a) = s by ring] at h1
      filter_upwards [h1] with u hu
      have := hgper (u - (s - a)) hu.2 (s - a) hsa
      rw [sub_add_cancel] at this
      rw [this]
      exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith [hu.1])
    · have hsS : s ∈ S := hs.resolve_right hsa
      exact (hb s hsS hsa).sub
        (LocBdd.of_continuousAt (continuousAt_const.mul (hzc s hsa).continuousAt))
  obtain ⟨G, hGd, hGg⟩ := exists_differentiable_extension hS' hgd hgb
  have hGper : ∀ ω ∈ L.lattice, ∃ c, ∀ u, G (u + ω) = G u + c := by
    intro ω hω
    refine ⟨-(r * eta L ω), fun u => ?_⟩
    refine eq_of_eventuallyEq_nhdsNE (F₁ := fun u => G (u + ω)) (F₂ := fun u => G u + -(r * eta L ω))
      ((hGd _).continuousAt.comp (continuousAt_id.add continuousAt_const))
      ((hGd u).continuousAt.add continuousAt_const) ?_
    filter_upwards [hS' u] with v hv
    rw [hGg _ (hS'inv v hv ω hω), hGg v hv, hgper v hv ω hω]
  obtain ⟨α, β, hαβ⟩ := eq_linear_of_add_sub_const L hGd hGper
  obtain ⟨u₀, hu₀⟩ := hS'.exists_notMem
  have hαω : ∀ ω ∈ L.lattice, α * ω = -(r * eta L ω) := by
    intro ω hω
    have h1 := hgper u₀ hu₀ ω hω
    rw [← hGg _ (hS'inv u₀ hu₀ ω hω), ← hGg u₀ hu₀, hαβ, hαβ] at h1
    linear_combination h1
  have hr : r = 0 := by
    have h1 := hαω _ L.ω₁_mem_lattice
    have h2 := hαω _ L.ω₂_mem_lattice
    have hl := legendre_ne_zero L
    have : r * (eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁) = 0 := by
      linear_combination L.ω₂ * h1 - L.ω₁ * h2
    exact (mul_eq_zero.mp this).resolve_right hl
  have hα : α = 0 := by
    have h1 := hαω _ L.ω₁_mem_lattice
    rw [hr, zero_mul, neg_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right (ω₁_ne_zero L)
  have hfG : ∀ v ∉ S', f v = β := by
    intro v hv
    have := hGg v hv
    rw [hαβ, hα, zero_mul, zero_add] at this
    simp only [hg_def, hr, zero_mul, sub_zero] at this
    exact this.symm
  refine ⟨β, fun u hu => ?_⟩
  by_cases hua : u - a ∈ L.lattice
  · refine eq_of_eventuallyEq_nhdsNE (F₂ := fun _ => β) (hd u hu).continuousAt continuousAt_const ?_
    filter_upwards [hS' u] with v hv
    exact hfG v hv
  · exact hfG u (fun h => h.elim hu hua)
end LSG.Weierstrass
end
end

/- LSG.Weierstrass.SigmaSign -/
section
open Module Filter Complex
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
open scoped Classical in
 
def sigmaSign (ω : ℂ) : ℂ := if ω / 2 ∈ L.lattice then 1 else -1
lemma sigmaSign_sq (ω : ℂ) : sigmaSign L ω ^ 2 = 1 := by
  unfold sigmaSign; split_ifs <;> norm_num
lemma sigmaSign_ne_zero (ω : ℂ) : sigmaSign L ω ≠ 0 := by
  unfold sigmaSign; split_ifs <;> norm_num
lemma sigmaSign_of_half_notMem {ω : ℂ} (h : ω / 2 ∉ L.lattice) : sigmaSign L ω = -1 := by
  simp [sigmaSign, h]
lemma sigmaSign_of_half_mem {ω : ℂ} (h : ω / 2 ∈ L.lattice) : sigmaSign L ω = 1 := by
  simp [sigmaSign, h]
 
lemma sigma_add_two_mul {ω' : ℂ} (hω' : ω' ∈ L.lattice)
    (ih : ∀ z, sigma L (z + ω') = sigmaSign L ω' * exp (eta L ω' * (z + ω' / 2)) * sigma L z)
    (z : ℂ) :
    sigma L (z + 2 * ω') = sigmaSign L (2 * ω') * exp (eta L (2 * ω') * (z + 2 * ω' / 2)) *
      sigma L z := by
  have h2 : (2 * ω') / 2 ∈ L.lattice := by simpa using hω'
  rw [sigmaSign_of_half_mem L h2, two_mul ω', eta_add L hω' hω',
    show z + (ω' + ω') = (z + ω') + ω' by ring, ih, ih]
  have hs := sigmaSign_sq L ω'
  have e : exp (eta L ω' * (z + ω' + ω' / 2)) * exp (eta L ω' * (z + ω' / 2)) =
      exp ((eta L ω' + eta L ω') * (z + (ω' + ω') / 2)) := by
    rw [← exp_add]; ring_nf
  linear_combination (exp (eta L ω' * (z + ω' + ω' / 2)) * exp (eta L ω' * (z + ω' / 2)) *
    sigma L z) * hs + sigma L z * e

theorem sigma_add {ω : ℂ} (hω : ω ∈ L.lattice) (z : ℂ) :
    sigma L (z + ω) = sigmaSign L ω * exp (eta L ω * (z + ω / 2)) * sigma L z := by
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp hω
  revert z
  induction h : m.natAbs + n.natAbs using Nat.strong_induction_on generalizing m n with
  | _ N ih =>
  intro z
  by_cases h2 : ((m : ℂ) * L.ω₁ + n * L.ω₂) / 2 ∈ L.lattice
  · obtain ⟨m', n', hmn⟩ := mem_lattice.mp h2
    
    have hind := LinearIndependent.pair_iff.mp L.indep ((2 * m' - m : ℤ) : ℝ)
      ((2 * n' - n : ℤ) : ℝ) (by
        simp only [Complex.real_smul]
        push_cast
        linear_combination 2 * hmn)
    have hm : 2 * m' = m := by have := Int.cast_eq_zero.mp hind.1; omega
    have hn : 2 * n' = n := by have := Int.cast_eq_zero.mp hind.2; omega
    by_cases h0 : N = 0
    · have hm0 : m = 0 := by omega
      have hn0 : n = 0 := by omega
      subst hm0 hn0
      simp [sigmaSign]
    · have hlt : m'.natAbs + n'.natAbs < N := by omega
      have ih' := ih _ hlt m' n' (by rw [hmn]; exact h2) rfl
      have e : (m : ℂ) * L.ω₁ + n * L.ω₂ = 2 * ((m' : ℂ) * L.ω₁ + n' * L.ω₂) := by
        rw [← hm, ← hn]; push_cast; ring
      rw [e]
      exact sigma_add_two_mul L (by rw [hmn]; exact h2) ih' z
  · rw [sigmaSign_of_half_notMem L h2, sigma_add_of_half_notMem L hω h2 z]
    ring
end LSG.Weierstrass
end
end

/- LSG.Weierstrass.Degree -/
section
open Module Filter Complex Set
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
lemma sigma_eq_mul_sigmaProd (u : ℂ) : sigma L u = u * sigmaProd L u := rfl
lemma continuous_sigma : Continuous (sigma L) := (differentiable_sigma L).continuous
lemma continuous_sigmaProd : Continuous (sigmaProd L) := (differentiable_sigmaProd L).continuous
lemma differentiableAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    DifferentiableAt ℂ ℘[L] z :=
  L.differentiableOn_weierstrassP.differentiableAt ((isOpen_compl_lattice L).mem_nhds hz)
lemma continuousAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) : ContinuousAt ℘[L] z :=
  (differentiableAt_weierstrassP L hz).continuousAt
lemma continuousAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) : ContinuousAt ℘'[L] z :=
  (differentiableAt_derivWeierstrassP L hz).continuousAt
lemma weierstrassP_add_mem (u : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) : ℘[L] (u + ω) = ℘[L] u :=
  L.weierstrassP_add_coe u ⟨ω, hω⟩
lemma derivWeierstrassP_add_mem (u : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) :
    ℘'[L] (u + ω) = ℘'[L] u :=
  L.derivWeierstrassP_add_coe u ⟨ω, hω⟩
 
lemma weierstrassP_eq_except_zero (u : ℂ) : ℘[L] u = L.weierstrassPExcept 0 u + 1 / u ^ 2 := by
  have := L.weierstrassPExcept_add ⟨0, L.lattice.zero_mem⟩ u
  simp only [sub_zero, div_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at this
  rw [← this]
 
lemma derivWeierstrassP_eq_except_zero (u : ℂ) : ℘'[L] u = L.derivWeierstrassPExcept 0 u - 2 / u ^ 3 := by
  have := L.derivWeierstrassPExcept_def ⟨0, L.lattice.zero_mem⟩ u
  simp only [sub_zero] at this
  rw [this]
  ring
lemma continuousAt_weierstrassPExcept_zero : ContinuousAt (L.weierstrassPExcept 0) 0 :=
  (L.analyticAt_weierstrassPExcept 0).continuousAt
lemma continuousAt_derivWeierstrassPExcept_zero : ContinuousAt (L.derivWeierstrassPExcept 0) 0 :=
  (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
 
lemma sigma_add' {ω : ℂ} (hω : ω ∈ L.lattice) (u : ℂ) :
    sigma L (u + ω) = (sigmaSign L ω * exp (eta L ω * (u + ω / 2))) * sigma L u :=
  sigma_add L hω u
lemma sigmaSign_mul_exp_ne_zero (ω v : ℂ) : sigmaSign L ω * exp v ≠ 0 :=
  mul_ne_zero (sigmaSign_ne_zero L ω) (exp_ne_zero v)
lemma exp_mul_exp_eq {e a b c : ℂ} (h : a + b = 2 * c) :
    exp (e * a) * exp (e * b) = exp (e * c) * exp (e * c) := by
  rw [← exp_add, ← exp_add]
  congr 1
  linear_combination e * h
 
lemma dslope_eq_div {f : ℂ → ℂ} {a u : ℂ} (hu : u ≠ a) :
    dslope f a u = (f u - f a) / (u - a) := by
  rw [dslope_of_ne _ hu, slope_def_field]
 
def degF (z u : ℂ) : ℂ :=
  (℘[L] u - ℘[L] z) * sigma L u ^ 2 / (sigma L (u - z) * sigma L (u + z))
lemma degF_add (z : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) (u : ℂ) :
    degF L z (u + ω) = degF L z u := by
  unfold degF
  rw [weierstrassP_add_mem L u hω, sigma_add' L hω u, show u + ω - z = (u - z) + ω by ring,
    sigma_add' L hω (u - z), show u + ω + z = (u + z) + ω by ring, sigma_add' L hω (u + z)]
  set s := sigmaSign L ω
  set e := eta L ω
  have hE := exp_mul_exp_eq (e := e) (a := u - z + ω / 2) (b := u + z + ω / 2) (c := u + ω / 2)
    (by ring)
  have hK : s * s * (exp (e * (u + ω / 2)) * exp (e * (u + ω / 2))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sigmaSign_ne_zero L ω) (sigmaSign_ne_zero L ω))
      (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _))
  rw [show s * exp (e * (u - z + ω / 2)) * sigma L (u - z) *
      (s * exp (e * (u + z + ω / 2)) * sigma L (u + z)) =
      sigma L (u - z) * sigma L (u + z) *
        (s * s * (exp (e * (u - z + ω / 2)) * exp (e * (u + z + ω / 2)))) by ring, hE,
    show (℘[L] u - ℘[L] z) * (s * exp (e * (u + ω / 2)) * sigma L u) ^ 2 =
      (℘[L] u - ℘[L] z) * sigma L u ^ 2 *
        (s * s * (exp (e * (u + ω / 2)) * exp (e * (u + ω / 2)))) by ring,
    mul_div_mul_right _ _ hK]
lemma degF_neg (z u : ℂ) : degF L z (-u) = degF L z u := by
  unfold degF
  rw [weierstrassP_neg, sigma_neg, show -u - z = -(u + z) by ring, sigma_neg,
    show -u + z = -(u - z) by ring, sigma_neg]
  ring
 
def degS (z : ℂ) : Set ℂ := {u | u ∈ L.lattice ∨ u - z ∈ L.lattice ∨ u + z ∈ L.lattice}
lemma discr_degS (z : ℂ) : Discr (degS L z) := by
  have h := ((discr_add L 0).union (discr_sub L z)).union (discr_add L z)
  convert h using 1
  ext u
  simp [degS, or_assoc]
lemma degS_add {z u ω : ℂ} (hu : u ∈ degS L z) (hω : ω ∈ L.lattice) : u + ω ∈ degS L z := by
  rcases hu with h | h | h
  · exact Or.inl (add_mem h hω)
  · right; left
    rw [show u + ω - z = (u - z) + ω by ring]; exact add_mem h hω
  · right; right
    rw [show u + ω + z = (u + z) + ω by ring]; exact add_mem h hω
lemma differentiableAt_degF {z x : ℂ} (hx : x ∉ degS L z) : DifferentiableAt ℂ (degF L z) x := by
  have h0 : x ∉ L.lattice := fun h => hx (Or.inl h)
  have h1 : x - z ∉ L.lattice := fun h => hx (Or.inr (Or.inl h))
  have h2 : x + z ∉ L.lattice := fun h => hx (Or.inr (Or.inr h))
  have hP := differentiableAt_weierstrassP L h0
  have hs := differentiable_sigma L
  unfold degF
  refine DifferentiableAt.div ?_ ?_ (mul_ne_zero (sigma_ne_zero L h1) (sigma_ne_zero L h2))
  · exact (hP.sub_const _).mul ((hs x).pow 2)
  · exact ((hs _).comp x (differentiableAt_id.sub_const z)).mul
      ((hs _).comp x (differentiableAt_id.add_const z))
 
lemma locBdd_degF_zero {z : ℂ} (hz : z ∉ L.lattice) : LocBdd (degF L z) 0 := by
  have hz' : -z ∉ L.lattice := fun h => hz (by simpa using neg_mem h)
  set g : ℂ → ℂ := fun u => (1 + u ^ 2 * L.weierstrassPExcept 0 u - u ^ 2 * ℘[L] z) * sigmaProd L u ^ 2 /
    (sigma L (u - z) * sigma L (u + z))
  have hc : ContinuousAt g 0 := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact ((continuousAt_const.add ((continuousAt_id.pow 2).mul
        (continuousAt_weierstrassPExcept_zero L))).sub ((continuousAt_id.pow 2).mul
        continuousAt_const)).mul ((continuous_sigmaProd L).continuousAt.pow 2)
    · exact ((continuous_sigma L).continuousAt.comp (continuousAt_id.sub continuousAt_const)).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [zero_sub, zero_add]
      exact mul_ne_zero (sigma_ne_zero L hz') (sigma_ne_zero L hz)
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u ≠ 0 := hu
  simp only [g, degF, sigma_eq_mul_sigmaProd L u, weierstrassP_eq_except_zero L u]
  congr 1
  field_simp
  ring
 
lemma locBdd_degF_self {z : ℂ} (hz : z ∉ L.lattice) (h2 : 2 * z ∉ L.lattice) :
    LocBdd (degF L z) z := by
  set g : ℂ → ℂ := fun u => dslope ℘[L] z u * sigma L u ^ 2 /
    (sigmaProd L (u - z) * sigma L (u + z))
  have hc : ContinuousAt g z := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact (continuousAt_dslope_same.mpr (differentiableAt_weierstrassP L hz)).mul
        ((continuous_sigma L).continuousAt.pow 2)
    · exact ((continuous_sigmaProd L).continuousAt.comp (continuousAt_id.sub continuousAt_const)).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [sub_self, sigmaProd_zero, one_mul]
      exact sigma_ne_zero L (by rwa [← two_mul])
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u - z ≠ 0 := sub_ne_zero.mpr hu
  simp only [g, degF, dslope_eq_div hu, sigma_eq_mul_sigmaProd L (u - z)]
  field_simp
 
lemma locBdd_mul_degF_self_of_two_mul_mem {z : ℂ} (hz : z ∉ L.lattice) (h2 : 2 * z ∈ L.lattice) :
    LocBdd (fun u => (u - z) * degF L z u) z := by
  set s := sigmaSign L (2 * z)
  set e := eta L (2 * z)
  set g : ℂ → ℂ := fun u => dslope ℘[L] z u * sigma L u ^ 2 /
    (sigmaProd L (u - z) ^ 2 * (s * exp (e * u)))
  have hc : ContinuousAt g z := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact (continuousAt_dslope_same.mpr (differentiableAt_weierstrassP L hz)).mul
        ((continuous_sigma L).continuousAt.pow 2)
    · exact (((continuous_sigmaProd L).continuousAt.comp
        (continuousAt_id.sub continuousAt_const)).pow 2).mul (by fun_prop)
    · simp only [sub_self, sigmaProd_zero, one_pow, one_mul]
      exact sigmaSign_mul_exp_ne_zero L _ _
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u - z ≠ 0 := sub_ne_zero.mpr hu
  have hσ : sigma L (u + z) = s * exp (e * u) * sigma L (u - z) := by
    have := sigma_add L h2 (u - z)
    rw [show u - z + 2 * z = u + z by ring, show u - z + 2 * z / 2 = u by ring] at this
    exact this
  have hne := sigmaSign_mul_exp_ne_zero L (2 * z) (e * u)
  simp only [g, degF, dslope_eq_div hu, hσ, sigma_eq_mul_sigmaProd L (u - z)]
  field_simp

theorem sigma_identity {z : ℂ} (hz : z ∉ L.lattice) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ u ∉ L.lattice,
      (℘[L] u - ℘[L] z) * sigma L u ^ 2 = C * (sigma L (u - z) * sigma L (u + z)) := by
  have hb : ∀ s ∈ degS L z, s - z ∉ L.lattice → LocBdd (degF L z) s := by
    intro s hs hsz
    rcases hs with h | h | h
    · have := (locBdd_degF_zero L hz).of_periodic (ω := s) (fun u => degF_add L z h u)
      rwa [zero_add] at this
    · exact absurd h hsz
    · have h2 : 2 * z ∉ L.lattice := by
        intro h2
        apply hsz
        have := sub_mem h h2
        rwa [show s + z - 2 * z = s - z by ring] at this
      have h1 := ((locBdd_degF_self L hz h2).of_even (degF_neg L z)).of_periodic (ω := s + z)
        (fun u => degF_add L z h u)
      rwa [show -z + (s + z) = s by ring] at h1
  have ha : LocBdd (fun u => (u - z) * degF L z u) z := by
    by_cases h2 : 2 * z ∈ L.lattice
    · exact locBdd_mul_degF_self_of_two_mul_mem L hz h2
    · exact (LocBdd.of_continuousAt (f := fun u => u - z) (by fun_prop)).mul
        (locBdd_degF_self L hz h2)
  obtain ⟨C, hC⟩ := eq_const_of_simple_pole L z (discr_degS L z)
    (fun u hu ω hω => degS_add L hu hω) (fun u _ ω hω => degF_add L z hω u)
    (fun x hx => differentiableAt_degF L hx) hb ha
  have key : ∀ u ∉ L.lattice,
      (℘[L] u - ℘[L] z) * sigma L u ^ 2 = C * (sigma L (u - z) * sigma L (u + z)) := by
    intro u hu
    by_cases hS : u ∈ degS L z
    · rcases hS with h | h | h
      · exact absurd h hu
      · have hP : ℘[L] u = ℘[L] z := by
          have := weierstrassP_add_mem L z h
          rwa [show z + (u - z) = u by ring] at this
        rw [hP, (sigma_eq_zero_iff L).mpr h]
        ring
      · have hP : ℘[L] u = ℘[L] z := by
          have := weierstrassP_add_mem L (-z) h
          rwa [show -z + (u + z) = u by ring, weierstrassP_neg] at this
        rw [hP, (sigma_eq_zero_iff L).mpr h]
        ring
    · have h1 : u - z ∉ L.lattice := fun h => hS (Or.inr (Or.inl h))
      have h2 : u + z ∉ L.lattice := fun h => hS (Or.inr (Or.inr h))
      have := hC u hS
      unfold degF at this
      rw [div_eq_iff (mul_ne_zero (sigma_ne_zero L h1) (sigma_ne_zero L h2))] at this
      exact this
  refine ⟨C, fun hC0 => ?_, key⟩
  obtain ⟨u, hu, hM⟩ := exists_norm_weierstrassP_gt L ‖℘[L] z‖
  have := key u hu
  rw [hC0, zero_mul, mul_eq_zero] at this
  rcases this with h | h
  · rw [sub_eq_zero.mp h] at hM
    exact lt_irrefl _ hM
  · exact sigma_ne_zero L hu (pow_eq_zero_iff (by norm_num) |>.mp h)
 
theorem weierstrassP_eq_iff {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) :
    ℘[L] w = ℘[L] z ↔ w - z ∈ L.lattice ∨ w + z ∈ L.lattice := by
  constructor
  · intro h
    obtain ⟨C, hC, key⟩ := sigma_identity L hz
    have := key w hw
    rw [h, sub_self, zero_mul, eq_comm, mul_eq_zero, mul_eq_zero] at this
    rcases this with h0 | h0 | h0
    · exact absurd h0 hC
    · exact Or.inl ((sigma_eq_zero_iff L).mp h0)
    · exact Or.inr ((sigma_eq_zero_iff L).mp h0)
  · rintro (h | h)
    · have := weierstrassP_add_mem L z h
      rwa [show z + (w - z) = w by ring] at this
    · have := weierstrassP_add_mem L (-z) h
      rwa [show -z + (w + z) = w by ring, weierstrassP_neg] at this
 
theorem derivWeierstrassP_eq_zero_iff {z : ℂ} (hz : z ∉ L.lattice) :
    ℘'[L] z = 0 ↔ 2 * z ∈ L.lattice := by
  constructor
  · intro h
    obtain ⟨C, hC, key⟩ := sigma_identity L hz
    have hs := differentiable_sigma L
    have hL : HasDerivAt (fun u => (℘[L] u - ℘[L] z) * sigma L u ^ 2)
        (℘'[L] z * sigma L z ^ 2 + (℘[L] z - ℘[L] z) * (2 * sigma L z ^ 1 * deriv (sigma L) z))
        z := by
      have := ((hasDerivAt_weierstrassP L hz).sub_const (℘[L] z)).mul ((hs z).hasDerivAt.pow 2)
      simpa only [Pi.pow_apply, Pi.mul_apply, sub_self, zero_mul, add_zero] using! this
    have hR : HasDerivAt (fun u => C * (sigma L (u - z) * sigma L (u + z)))
        (C * (deriv (sigma L) (z - z) * 1 * sigma L (z + z) +
          sigma L (z - z) * (deriv (sigma L) (z + z) * 1))) z := by
      have h1 : HasDerivAt (fun u => sigma L (u - z)) (deriv (sigma L) (z - z) * 1) z :=
        (hs (z - z)).hasDerivAt.comp (h := fun u => u - z) z ((hasDerivAt_id' z).sub_const z)
      have h2 : HasDerivAt (fun u => sigma L (u + z)) (deriv (sigma L) (z + z) * 1) z :=
        (hs (z + z)).hasDerivAt.comp (h := fun u => u + z) z ((hasDerivAt_id' z).add_const z)
      exact (h1.mul h2).const_mul C
    have heq : (fun u => (℘[L] u - ℘[L] z) * sigma L u ^ 2) =ᶠ[𝓝 z]
        fun u => C * (sigma L (u - z) * sigma L (u + z)) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with u hu
      exact key u hu
    have := hL.unique (hR.congr_of_eventuallyEq heq)
    rw [h, sub_self, sub_self, deriv_sigma_zero, sigma_zero] at this
    simp only [zero_mul, add_zero, mul_one, one_mul] at this
    have h0 : sigma L (z + z) = 0 := by
      rcases mul_eq_zero.mp this.symm with h' | h'
      · exact absurd h' hC
      · exact h'
    rw [← two_mul] at h0
    exact (sigma_eq_zero_iff L).mp h0
  · intro h
    have := derivWeierstrassP_half L h
    rwa [mul_div_cancel_left₀ _ two_ne_zero] at this
end LSG.Weierstrass
end
end

/- LSG.Weierstrass.Addition -/
section
open Module Filter Complex Set
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
 
lemma vieta_three {a b c x₁ x₂ x₃ : ℂ} (h₁ : 4 * x₁ ^ 3 + a * x₁ ^ 2 + b * x₁ + c = 0)
    (h₂ : 4 * x₂ ^ 3 + a * x₂ ^ 2 + b * x₂ + c = 0) (h₃ : 4 * x₃ ^ 3 + a * x₃ ^ 2 + b * x₃ + c = 0)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) : x₁ + x₂ + x₃ = -a / 4 := by
  have q12 : 4 * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) + a * (x₁ + x₂) + b = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h12)
    linear_combination h₁ - h₂
  have q13 : 4 * (x₁ ^ 2 + x₁ * x₃ + x₃ ^ 2) + a * (x₁ + x₃) + b = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h13)
    linear_combination h₁ - h₃
  have : 4 * (x₁ + x₂ + x₃) + a = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h23)
    linear_combination q12 - q13
  linear_combination this / 4
section Generic
variable {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (hzw : z + w ∉ L.lattice)
  (hd : z - w ∉ L.lattice) (h1 : 2 * z + w ∉ L.lattice) (h2 : z + 2 * w ∉ L.lattice)
 
def chordSlope (z w : ℂ) : ℂ := (℘'[L] z - ℘'[L] w) / (℘[L] z - ℘[L] w)
 
def chordFun (z w t : ℂ) : ℂ :=
  ℘'[L] t - chordSlope L z w * ℘[L] t - (℘'[L] z - chordSlope L z w * ℘[L] z)
 
def addF (z w t : ℂ) : ℂ :=
  chordFun L z w t * sigma L t ^ 3 /
    (sigma L (t - z) * sigma L (t - w) * sigma L (t + (z + w)))
 
def addS (z w : ℂ) : Set ℂ :=
  {t | t ∈ L.lattice ∨ t - z ∈ L.lattice ∨ t - w ∈ L.lattice ∨ t + (z + w) ∈ L.lattice}
lemma discr_addS (z w : ℂ) : Discr (addS L z w) := by
  have h := (((discr_add L 0).union (discr_sub L z)).union (discr_sub L w)).union
    (discr_add L (z + w))
  convert h using 1
  ext u
  simp [addS, or_assoc]
lemma addS_add {t ω : ℂ} (ht : t ∈ addS L z w) (hω : ω ∈ L.lattice) : t + ω ∈ addS L z w := by
  rcases ht with h | h | h | h
  · exact Or.inl (add_mem h hω)
  · right; left; rw [show t + ω - z = (t - z) + ω by ring]; exact add_mem h hω
  · right; right; left; rw [show t + ω - w = (t - w) + ω by ring]; exact add_mem h hω
  · right; right; right; rw [show t + ω + (z + w) = (t + (z + w)) + ω by ring]; exact add_mem h hω
lemma chordFun_add (z w t : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) :
    chordFun L z w (t + ω) = chordFun L z w t := by
  unfold chordFun
  rw [weierstrassP_add_mem L t hω, derivWeierstrassP_add_mem L t hω]
lemma addF_add (z w t : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) : addF L z w (t + ω) = addF L z w t := by
  unfold addF
  rw [chordFun_add L z w t hω, sigma_add' L hω t, show t + ω - z = (t - z) + ω by ring,
    sigma_add' L hω (t - z), show t + ω - w = (t - w) + ω by ring, sigma_add' L hω (t - w),
    show t + ω + (z + w) = (t + (z + w)) + ω by ring, sigma_add' L hω (t + (z + w))]
  set s := sigmaSign L ω
  set e := eta L ω
  have hE : exp (e * (t - z + ω / 2)) * exp (e * (t - w + ω / 2)) *
      exp (e * (t + (z + w) + ω / 2)) =
      exp (e * (t + ω / 2)) * exp (e * (t + ω / 2)) * exp (e * (t + ω / 2)) := by
    simp only [← exp_add]
    congr 1
    ring
  have hK : s * s * s * (exp (e * (t + ω / 2)) * exp (e * (t + ω / 2)) *
      exp (e * (t + ω / 2))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (sigmaSign_ne_zero L ω) (sigmaSign_ne_zero L ω))
      (sigmaSign_ne_zero L ω)) (mul_ne_zero (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _))
      (exp_ne_zero _))
  rw [show s * exp (e * (t - z + ω / 2)) * sigma L (t - z) *
      (s * exp (e * (t - w + ω / 2)) * sigma L (t - w)) *
      (s * exp (e * (t + (z + w) + ω / 2)) * sigma L (t + (z + w))) =
      sigma L (t - z) * sigma L (t - w) * sigma L (t + (z + w)) *
        (s * s * s * (exp (e * (t - z + ω / 2)) * exp (e * (t - w + ω / 2)) *
          exp (e * (t + (z + w) + ω / 2)))) by ring, hE,
    show chordFun L z w t * (s * exp (e * (t + ω / 2)) * sigma L t) ^ 3 =
      chordFun L z w t * sigma L t ^ 3 * (s * s * s * (exp (e * (t + ω / 2)) *
        exp (e * (t + ω / 2)) * exp (e * (t + ω / 2)))) by ring,
    mul_div_mul_right _ _ hK]
lemma differentiableAt_chordFun {t : ℂ} (ht : t ∉ L.lattice) :
    DifferentiableAt ℂ (chordFun L z w) t := by
  unfold chordFun
  exact ((differentiableAt_derivWeierstrassP L ht).sub
    ((differentiableAt_weierstrassP L ht).const_mul _)).sub_const _
lemma differentiableAt_addF {x : ℂ} (hx : x ∉ addS L z w) : DifferentiableAt ℂ (addF L z w) x := by
  have h0 : x ∉ L.lattice := fun h => hx (Or.inl h)
  have h1 : x - z ∉ L.lattice := fun h => hx (Or.inr (Or.inl h))
  have h2 : x - w ∉ L.lattice := fun h => hx (Or.inr (Or.inr (Or.inl h)))
  have h3 : x + (z + w) ∉ L.lattice := fun h => hx (Or.inr (Or.inr (Or.inr h)))
  have hs := differentiable_sigma L
  unfold addF
  refine DifferentiableAt.div ?_ ?_
    (mul_ne_zero (mul_ne_zero (sigma_ne_zero L h1) (sigma_ne_zero L h2)) (sigma_ne_zero L h3))
  · exact (differentiableAt_chordFun L h0).mul ((hs x).pow 3)
  · exact (((hs _).comp x (differentiableAt_id.sub_const z)).mul
      ((hs _).comp x (differentiableAt_id.sub_const w))).mul
      ((hs _).comp x (differentiableAt_id.add_const (z + w)))
include hz hw hzw hd in
lemma pdiff_ne : ℘[L] z - ℘[L] w ≠ 0 := by
  intro h
  rw [sub_eq_zero, eq_comm] at h
  rcases (weierstrassP_eq_iff L hz hw).mp h with h' | h'
  · exact hd (by simpa using neg_mem h')
  · exact hzw (by rwa [add_comm] at h')
lemma chordFun_self : chordFun L z w z = 0 := by unfold chordFun; ring
include hz hw hzw hd in
lemma chordFun_right : chordFun L z w w = 0 := by
  have := pdiff_ne L hz hw hzw hd
  unfold chordFun chordSlope
  field_simp
  ring
include hz hw hzw in
lemma locBdd_addF_zero : LocBdd (addF L z w) 0 := by
  set m := chordSlope L z w
  set ν := ℘'[L] z - m * ℘[L] z
  have hz' : -z ∉ L.lattice := fun h => hz (by simpa using neg_mem h)
  have hw' : -w ∉ L.lattice := fun h => hw (by simpa using neg_mem h)
  set g : ℂ → ℂ := fun t => (t ^ 3 * L.derivWeierstrassPExcept 0 t - 2 -
      m * (t ^ 3 * L.weierstrassPExcept 0 t + t) - ν * t ^ 3) * sigmaProd L t ^ 3 /
    (sigma L (t - z) * sigma L (t - w) * sigma L (t + (z + w)))
  have hc : ContinuousAt g 0 := by
    refine ContinuousAt.div ?_ ?_ ?_
    · refine ContinuousAt.mul ?_ ((continuous_sigmaProd L).continuousAt.pow 3)
      exact ((((continuousAt_id.pow 3).mul (continuousAt_derivWeierstrassPExcept_zero L)).sub
        continuousAt_const).sub (continuousAt_const.mul (((continuousAt_id.pow 3).mul
        (continuousAt_weierstrassPExcept_zero L)).add continuousAt_id))).sub
        (continuousAt_const.mul (continuousAt_id.pow 3))
    · exact (((continuous_sigma L).continuousAt.comp (continuousAt_id.sub continuousAt_const)).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.sub continuousAt_const))).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [zero_sub, zero_add]
      exact mul_ne_zero (mul_ne_zero (sigma_ne_zero L hz') (sigma_ne_zero L hw'))
        (sigma_ne_zero L hzw)
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  simp only [g, addF, chordFun, sigma_eq_mul_sigmaProd L t, weierstrassP_eq_except_zero L t,
    derivWeierstrassP_eq_except_zero L t]
  congr 1
  field_simp
  ring
include hz hd h1 in
lemma locBdd_addF_left : LocBdd (addF L z w) z := by
  set g : ℂ → ℂ := fun t => dslope (chordFun L z w) z t * sigma L t ^ 3 /
    (sigmaProd L (t - z) * sigma L (t - w) * sigma L (t + (z + w)))
  have hc : ContinuousAt g z := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact (continuousAt_dslope_same.mpr (differentiableAt_chordFun L hz)).mul
        ((continuous_sigma L).continuousAt.pow 3)
    · exact (((continuous_sigmaProd L).continuousAt.comp
        (continuousAt_id.sub continuousAt_const)).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.sub continuousAt_const))).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [sub_self, sigmaProd_zero, one_mul]
      refine mul_ne_zero (sigma_ne_zero L hd) (sigma_ne_zero L ?_)
      rwa [show z + (z + w) = 2 * z + w by ring]
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t - z ≠ 0 := sub_ne_zero.mpr ht
  simp only [g, addF, dslope_eq_div ht, chordFun_self, sub_zero, sigma_eq_mul_sigmaProd L (t - z)]
  field_simp
include hz hw hzw hd h2 in
lemma locBdd_addF_right : LocBdd (addF L z w) w := by
  set g : ℂ → ℂ := fun t => dslope (chordFun L z w) w t * sigma L t ^ 3 /
    (sigma L (t - z) * sigmaProd L (t - w) * sigma L (t + (z + w)))
  have hd' : w - z ∉ L.lattice := fun h => hd (by simpa using neg_mem h)
  have hc : ContinuousAt g w := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact (continuousAt_dslope_same.mpr (differentiableAt_chordFun L hw)).mul
        ((continuous_sigma L).continuousAt.pow 3)
    · exact (((continuous_sigma L).continuousAt.comp
        (continuousAt_id.sub continuousAt_const)).mul
        ((continuous_sigmaProd L).continuousAt.comp (continuousAt_id.sub continuousAt_const))).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [sub_self, sigmaProd_zero, mul_one]
      refine mul_ne_zero (sigma_ne_zero L hd') (sigma_ne_zero L ?_)
      rwa [show w + (z + w) = z + 2 * w by ring]
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t - w ≠ 0 := sub_ne_zero.mpr ht
  simp only [g, addF, dslope_eq_div ht, chordFun_right L hz hw hzw hd, sub_zero,
    sigma_eq_mul_sigmaProd L (t - w)]
  field_simp
include hzw h1 h2 in
lemma locBdd_mul_addF_pole : LocBdd (fun t => (t - -(z + w)) * addF L z w t) (-(z + w)) := by
  have ha : -(z + w) ∉ L.lattice := fun h => hzw (by simpa using neg_mem h)
  set g : ℂ → ℂ := fun t => chordFun L z w t * sigma L t ^ 3 /
    (sigma L (t - z) * sigma L (t - w) * sigmaProd L (t + (z + w)))
  have hc : ContinuousAt g (-(z + w)) := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact (differentiableAt_chordFun L ha).continuousAt.mul
        ((continuous_sigma L).continuousAt.pow 3)
    · exact (((continuous_sigma L).continuousAt.comp
        (continuousAt_id.sub continuousAt_const)).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.sub continuousAt_const))).mul
        ((continuous_sigmaProd L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [neg_add_cancel, sigmaProd_zero, mul_one]
      refine mul_ne_zero (sigma_ne_zero L ?_) (sigma_ne_zero L ?_)
      · intro h; apply h1; have := neg_mem h; rwa [show -(-(z + w) - z) = 2 * z + w by ring] at this
      · intro h; apply h2; have := neg_mem h; rwa [show -(-(z + w) - w) = z + 2 * w by ring] at this
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t + (z + w) ≠ 0 := by
    intro h; apply ht; simp only [mem_singleton_iff]; linear_combination h
  simp only [g, addF, sub_neg_eq_add, sigma_eq_mul_sigmaProd L (t + (z + w))]
  field_simp
include hz hw hzw hd h1 h2 in
 
lemma chordFun_neg_add : chordFun L z w (-(z + w)) = 0 := by
  have hb : ∀ s ∈ addS L z w, s - -(z + w) ∉ L.lattice → LocBdd (addF L z w) s := by
    intro s hs hsa
    rcases hs with h | h | h | h
    · have := (locBdd_addF_zero L hz hw hzw).of_periodic (ω := s) (fun t => addF_add L z w t h)
      rwa [zero_add] at this
    · have := (locBdd_addF_left L hz hd h1).of_periodic (ω := s - z)
        (fun t => addF_add L z w t h)
      rwa [show z + (s - z) = s by ring] at this
    · have := (locBdd_addF_right L hz hw hzw hd h2).of_periodic (ω := s - w)
        (fun t => addF_add L z w t h)
      rwa [show w + (s - w) = s by ring] at this
    · exact absurd (by rwa [sub_neg_eq_add]) hsa
  obtain ⟨C, hC⟩ := eq_const_of_simple_pole L (-(z + w)) (discr_addS L z w)
    (fun u hu ω hω => addS_add L hu hω) (fun u _ ω hω => addF_add L z w u hω)
    (fun x hx => differentiableAt_addF L hx) hb (locBdd_mul_addF_pole L hzw h1 h2)
  have ha : -(z + w) ∉ L.lattice := fun h => hzw (by simpa using neg_mem h)
  have hs := continuous_sigma L
  have key := eq_of_eventuallyEq_nhdsNE
    (F₁ := fun t => C * (sigma L (t - z) * sigma L (t - w) * sigma L (t + (z + w))))
    (F₂ := fun t => chordFun L z w t * sigma L t ^ 3) (u := -(z + w)) (by fun_prop)
    ((differentiableAt_chordFun L ha).continuousAt.mul (hs.continuousAt.pow 3)) (by
      filter_upwards [discr_addS L z w (-(z + w))] with t ht
      have h1 : t - z ∉ L.lattice := fun h => ht (Or.inr (Or.inl h))
      have h2 : t - w ∉ L.lattice := fun h => ht (Or.inr (Or.inr (Or.inl h)))
      have h3 : t + (z + w) ∉ L.lattice := fun h => ht (Or.inr (Or.inr (Or.inr h)))
      have := hC t ht
      unfold addF at this
      rw [div_eq_iff (mul_ne_zero (mul_ne_zero (sigma_ne_zero L h1) (sigma_ne_zero L h2))
        (sigma_ne_zero L h3))] at this
      exact this.symm)
  simp only [neg_add_cancel, sigma_zero, mul_zero] at key
  rcases mul_eq_zero.mp key.symm with h | h
  · exact h
  · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) (sigma_ne_zero L ha)
include hz hw hzw hd h1 h2 in
 
lemma addition_generic :
    ℘[L] (z + w) = -℘[L] z - ℘[L] w + chordSlope L z w ^ 2 / 4 ∧
      ℘'[L] (z + w) = -chordSlope L z w * (℘[L] (z + w) - ℘[L] z) - ℘'[L] z := by
  have hφ := chordFun_neg_add L hz hw hzw hd h1 h2
  have hne := pdiff_ne L hz hw hzw hd
  set m := chordSlope L z w with hm
  set ν := ℘'[L] z - m * ℘[L] z with hν
  unfold chordFun at hφ
  rw [L.derivWeierstrassP_neg, L.weierstrassP_neg] at hφ
  rw [← hm] at hφ
  set x₁ := ℘[L] z
  set x₂ := ℘[L] w
  set x₃ := ℘[L] (z + w)
  have hy₃ : ℘'[L] (z + w) = -(m * x₃ + ν) := by linear_combination -hφ
  have hy₂ : ℘'[L] w = m * x₂ + ν := by
    have : m * (x₁ - x₂) = ℘'[L] z - ℘'[L] w := by
      rw [hm]
      show (℘'[L] z - ℘'[L] w) / (℘[L] z - ℘[L] w) * (℘[L] z - ℘[L] w) = _
      exact div_mul_cancel₀ _ hne
    linear_combination this
  have c₁ := L.derivWeierstrassP_sq z hz
  have c₂ := L.derivWeierstrassP_sq w hw
  have c₃ := L.derivWeierstrassP_sq (z + w) hzw
  have e₁ : 4 * x₁ ^ 3 + (-m ^ 2) * x₁ ^ 2 + (-(L.g₂ + 2 * m * ν)) * x₁ + (-(L.g₃ + ν ^ 2)) = 0 := by
    linear_combination -c₁
  have e₂ : 4 * x₂ ^ 3 + (-m ^ 2) * x₂ ^ 2 + (-(L.g₂ + 2 * m * ν)) * x₂ + (-(L.g₃ + ν ^ 2)) = 0 := by
    linear_combination -c₂ + (℘'[L] w + m * x₂ + ν) * hy₂
  have e₃ : 4 * x₃ ^ 3 + (-m ^ 2) * x₃ ^ 2 + (-(L.g₂ + 2 * m * ν)) * x₃ + (-(L.g₃ + ν ^ 2)) = 0 := by
    linear_combination -c₃ + (℘'[L] (z + w) - m * x₃ - ν) * hy₃
  have d₁₂ : x₁ ≠ x₂ := sub_ne_zero.mp hne
  have d₁₃ : x₁ ≠ x₃ := by
    intro h
    rcases (weierstrassP_eq_iff L hz hzw).mp h.symm with h' | h'
    · exact hw (by rwa [show z + w - z = w by ring] at h')
    · exact h1 (by rwa [show z + w + z = 2 * z + w by ring] at h')
  have d₂₃ : x₂ ≠ x₃ := by
    intro h
    rcases (weierstrassP_eq_iff L hw hzw).mp h.symm with h' | h'
    · exact hz (by rwa [show z + w - w = z by ring] at h')
    · exact h2 (by rwa [show z + w + w = z + 2 * w by ring] at h')
  have hsum := vieta_three e₁ e₂ e₃ d₁₂ d₁₃ d₂₃
  refine ⟨by linear_combination hsum, ?_⟩
  rw [hy₃, hν]
  ring
end Generic
 
lemma eventually_generic (z w₀ : ℂ) :
    ∀ᶠ w in 𝓝[≠] w₀, w ∉ L.lattice ∧ z + w ∉ L.lattice ∧ z - w ∉ L.lattice ∧
      2 * z + w ∉ L.lattice ∧ z + 2 * w ∉ L.lattice := by
  filter_upwards [discr_affine L one_ne_zero 0 w₀, discr_affine L one_ne_zero z w₀,
    discr_affine L (neg_ne_zero.mpr one_ne_zero) z w₀, discr_affine L one_ne_zero (2 * z) w₀,
    discr_affine L two_ne_zero z w₀] with w h₁ h₂ h₃ h₄ h₅
  simp only [one_mul, add_zero, neg_mul] at h₁ h₂ h₃ h₄ h₅
  refine ⟨h₁, by rwa [add_comm], by rwa [neg_add_eq_sub] at h₃, by rwa [add_comm],
    by rwa [add_comm]⟩
lemma continuousAt_chordSlope {z w : ℂ} (hw : w ∉ L.lattice) (hne : ℘[L] z - ℘[L] w ≠ 0) :
    ContinuousAt (fun v => chordSlope L z v) w := by
  unfold chordSlope
  exact (continuousAt_const.sub (continuousAt_derivWeierstrassP L hw)).div
    (continuousAt_const.sub (continuousAt_weierstrassP L hw)) hne
 
theorem weierstrassP_add {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hzw : z + w ∉ L.lattice) (hd : z - w ∉ L.lattice) :
    ℘[L] (z + w) = -℘[L] z - ℘[L] w + chordSlope L z w ^ 2 / 4 := by
  refine eq_of_eventuallyEq_nhdsNE (F₁ := fun v => ℘[L] (z + v))
    (F₂ := fun v => -℘[L] z - ℘[L] v + chordSlope L z v ^ 2 / 4)
    ((continuousAt_weierstrassP L hzw).comp (continuousAt_const.add continuousAt_id))
    ((continuousAt_const.sub (continuousAt_weierstrassP L hw)).add
      (((continuousAt_chordSlope L hw (pdiff_ne L hz hw hzw hd)).pow 2).div_const _)) ?_
  filter_upwards [eventually_generic L z w] with v ⟨h₁, h₂, h₃, h₄, h₅⟩
  exact (addition_generic L hz h₁ h₂ h₃ h₄ h₅).1
 
theorem derivWeierstrassP_add {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hzw : z + w ∉ L.lattice) (hd : z - w ∉ L.lattice) :
    ℘'[L] (z + w) = -chordSlope L z w * (℘[L] (z + w) - ℘[L] z) - ℘'[L] z := by
  refine eq_of_eventuallyEq_nhdsNE (F₁ := fun v => ℘'[L] (z + v))
    (F₂ := fun v => -chordSlope L z v * (℘[L] (z + v) - ℘[L] z) - ℘'[L] z)
    ((continuousAt_derivWeierstrassP L hzw).comp (continuousAt_const.add continuousAt_id))
    (((continuousAt_chordSlope L hw (pdiff_ne L hz hw hzw hd)).neg.mul
      (((continuousAt_weierstrassP L hzw).comp (continuousAt_const.add continuousAt_id)).sub
      continuousAt_const)).sub continuousAt_const) ?_
  filter_upwards [eventually_generic L z w] with v ⟨h₁, h₂, h₃, h₄, h₅⟩
  exact (addition_generic L hz h₁ h₂ h₃ h₄ h₅).2
 
def tangentSlope (z : ℂ) : ℂ := (6 * ℘[L] z ^ 2 - L.g₂ / 2) / ℘'[L] z
lemma notMem_of_two_mul_notMem {z : ℂ} (h2 : 2 * z ∉ L.lattice) : z ∉ L.lattice :=
  fun h => h2 (by simpa [two_mul] using add_mem h h)
lemma derivWeierstrassP_ne_zero {z : ℂ} (h2 : 2 * z ∉ L.lattice) : ℘'[L] z ≠ 0 := by
  rw [Ne, derivWeierstrassP_eq_zero_iff L (notMem_of_two_mul_notMem L h2)]
  exact h2
 
lemma chordSlope_eq_dslope {z v : ℂ} (hv : v ≠ z) (hne : ℘[L] z - ℘[L] v ≠ 0) :
    chordSlope L z v = dslope ℘'[L] z v / dslope ℘[L] z v := by
  rw [dslope_eq_div hv, dslope_eq_div hv]
  have hv' : v - z ≠ 0 := sub_ne_zero.mpr hv
  have hne' : ℘[L] v - ℘[L] z ≠ 0 := by
    intro h; apply hne; linear_combination -h
  unfold chordSlope
  field_simp
  ring
lemma continuousAt_slope_quot {z : ℂ} (h2 : 2 * z ∉ L.lattice) :
    ContinuousAt (fun v => dslope ℘'[L] z v / dslope ℘[L] z v) z := by
  have hz := notMem_of_two_mul_notMem L h2
  refine ContinuousAt.div (continuousAt_dslope_same.mpr (differentiableAt_derivWeierstrassP L hz))
    (continuousAt_dslope_same.mpr (differentiableAt_weierstrassP L hz)) ?_
  rw [dslope_same, L.deriv_weierstrassP]
  exact derivWeierstrassP_ne_zero L h2
lemma slope_quot_self {z : ℂ} (h2 : 2 * z ∉ L.lattice) :
    dslope ℘'[L] z z / dslope ℘[L] z z = tangentSlope L z := by
  have hz := notMem_of_two_mul_notMem L h2
  rw [dslope_same, dslope_same, L.deriv_weierstrassP, (hasDerivAt_derivWeierstrassP L hz).deriv]
  rfl
 
lemma eventually_near_self {z : ℂ} (h2 : 2 * z ∉ L.lattice) :
    ∀ᶠ v in 𝓝[≠] z, v ∉ L.lattice ∧ z + v ∉ L.lattice ∧ z - v ∉ L.lattice ∧ v ≠ z := by
  have hz := notMem_of_two_mul_notMem L h2
  have e1 : ∀ᶠ v in 𝓝 z, v ∉ L.lattice := (isOpen_compl_lattice L).mem_nhds hz
  have e2 : ∀ᶠ v in 𝓝 z, v ∉ {u | 1 * u + z ∈ L.lattice} :=
    (discr_affine L one_ne_zero z).eventually_nhds (by simpa [two_mul] using h2)
  filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2,
    discr_affine L (neg_ne_zero.mpr one_ne_zero) z z, self_mem_nhdsWithin] with v h₁ h₂ h₃ h₄
  simp only [one_mul, neg_mul] at h₂ h₃
  exact ⟨h₁, by rwa [add_comm], by rwa [neg_add_eq_sub] at h₃, h₄⟩
 
theorem weierstrassP_two_mul {z : ℂ} (h2 : 2 * z ∉ L.lattice) :
    ℘[L] (2 * z) = -2 * ℘[L] z + tangentSlope L z ^ 2 / 4 := by
  have hz := notMem_of_two_mul_notMem L h2
  have h2' : z + z ∉ L.lattice := by rwa [← two_mul]
  have key := eq_of_eventuallyEq_nhdsNE (F₁ := fun v => ℘[L] (z + v))
    (F₂ := fun v => -℘[L] z - ℘[L] v + (dslope ℘'[L] z v / dslope ℘[L] z v) ^ 2 / 4) (u := z)
    ((continuousAt_weierstrassP L h2').comp (continuousAt_const.add continuousAt_id))
    ((continuousAt_const.sub (continuousAt_weierstrassP L hz)).add
      (((continuousAt_slope_quot L h2).pow 2).div_const _)) (by
      filter_upwards [eventually_near_self L h2] with v ⟨h₁, h₂, h₃, h₄⟩
      have hne := pdiff_ne L hz h₁ h₂ h₃
      rw [weierstrassP_add L hz h₁ h₂ h₃, chordSlope_eq_dslope L h₄ hne])
  simp only [slope_quot_self L h2] at key
  rw [two_mul, key]
  ring
 
theorem derivWeierstrassP_two_mul {z : ℂ} (h2 : 2 * z ∉ L.lattice) :
    ℘'[L] (2 * z) = -tangentSlope L z * (℘[L] (2 * z) - ℘[L] z) - ℘'[L] z := by
  have hz := notMem_of_two_mul_notMem L h2
  have h2' : z + z ∉ L.lattice := by rwa [← two_mul]
  have key := eq_of_eventuallyEq_nhdsNE (F₁ := fun v => ℘'[L] (z + v))
    (F₂ := fun v => -(dslope ℘'[L] z v / dslope ℘[L] z v) * (℘[L] (z + v) - ℘[L] z) - ℘'[L] z)
    (u := z)
    ((continuousAt_derivWeierstrassP L h2').comp (continuousAt_const.add continuousAt_id))
    ((((continuousAt_slope_quot L h2).neg.mul
      (((continuousAt_weierstrassP L h2').comp (continuousAt_const.add continuousAt_id)).sub
      continuousAt_const))).sub continuousAt_const) (by
      filter_upwards [eventually_near_self L h2] with v ⟨h₁, h₂, h₃, h₄⟩
      have hne := pdiff_ne L hz h₁ h₂ h₃
      rw [derivWeierstrassP_add L hz h₁ h₂ h₃, chordSlope_eq_dslope L h₄ hne])
  simp only [slope_quot_self L h2] at key
  rw [two_mul, key]
end LSG.Weierstrass
end
end

/- LSG.LemniscateIndep.Symm -/
section
noncomputable section
open Complex PeriodPair
namespace LSG.LemniscateIndep
variable {L : PeriodPair} {a : ℝ}
lemma mem_lattice_sq (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) {z : ℂ} :
    z ∈ L.lattice ↔ ∃ m n : ℤ, (m : ℂ) * a + n * (I * a) = z := by
  rw [PeriodPair.mem_lattice, h₁, h₂]
lemma I_mul_mem (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) {z : ℂ} (hz : z ∈ L.lattice) :
    I * z ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := (mem_lattice_sq h₁ h₂).1 hz
  refine (mem_lattice_sq h₁ h₂).2 ⟨-n, m, ?_⟩
  push_cast
  linear_combination (-(n : ℂ) * a) * I_sq
lemma conj_mem (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) {z : ℂ} (hz : z ∈ L.lattice) :
    (starRingEnd ℂ) z ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := (mem_lattice_sq h₁ h₂).1 hz
  refine (mem_lattice_sq h₁ h₂).2 ⟨m, -n, ?_⟩
  simp only [map_add, map_mul, map_intCast, conj_ofReal, conj_I]
  push_cast
  ring
 
def mulIEquiv (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) : L.lattice ≃ L.lattice where
  toFun l := ⟨I * l, I_mul_mem h₁ h₂ l.2⟩
  invFun l := ⟨I * (I * (I * l)), I_mul_mem h₁ h₂ (I_mul_mem h₁ h₂ (I_mul_mem h₁ h₂ l.2))⟩
  left_inv l := by
    ext; simp only
    linear_combination (I ^ 2 - 1) * (l : ℂ) * I_sq
  right_inv l := by
    ext; simp only
    linear_combination (I ^ 2 - 1) * (l : ℂ) * I_sq
 
def conjEquiv (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) : L.lattice ≃ L.lattice where
  toFun l := ⟨(starRingEnd ℂ) l, conj_mem h₁ h₂ l.2⟩
  invFun l := ⟨(starRingEnd ℂ) l, conj_mem h₁ h₂ l.2⟩
  left_inv l := by ext; simp
  right_inv l := by ext; simp
lemma tsum_mulI (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (f : ℂ → ℂ) :
    ∑' l : L.lattice, f (I * l) = ∑' l : L.lattice, f l :=
  (mulIEquiv h₁ h₂).tsum_eq (fun l => f l)
lemma tsum_conj (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (f : ℂ → ℂ) :
    ∑' l : L.lattice, f ((starRingEnd ℂ) l) = ∑' l : L.lattice, f l :=
  (conjEquiv h₁ h₂).tsum_eq (fun l => f l)
 
lemma G_six_eq_zero (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) : L.G 6 = 0 := by
  have h := tsum_mulI h₁ h₂ (fun z => (z ^ 6)⁻¹)
  have hI6 : I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, I_sq]; norm_num
  simp only [mul_pow, hI6, neg_one_mul, inv_neg, tsum_neg] at h
  have : L.G 6 = -L.G 6 := by rw [PeriodPair.G]; exact h.symm
  linear_combination this / 2
theorem g₃_eq_zero_of_square (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) : L.g₃ = 0 := by
  rw [PeriodPair.g₃, G_six_eq_zero h₁ h₂, mul_zero]
 
lemma weierstrassP_I_mul (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (z : ℂ) :
    ℘[L] (I * z) = -℘[L] z := by
  have h := tsum_mulI h₁ h₂ (fun w => 1 / (I * z - w) ^ 2 - 1 / w ^ 2)
  have hpt : ∀ w : ℂ, 1 / (I * z - I * w) ^ 2 - 1 / (I * w) ^ 2 =
      -(1 / (z - w) ^ 2 - 1 / w ^ 2) := by
    intro w
    rw [← mul_sub, mul_pow, mul_pow, I_sq]
    simp only [neg_one_mul, one_div, inv_neg]
    ring
  simp only [hpt, tsum_neg] at h
  change ℘[L] (I * z) = -(∑' l : L.lattice, (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
  rw [h]
  rfl
 
lemma weierstrassP_conj (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (z : ℂ) :
    ℘[L] ((starRingEnd ℂ) z) = (starRingEnd ℂ) (℘[L] z) := by
  have h := tsum_conj h₁ h₂ (fun w => 1 / ((starRingEnd ℂ) z - w) ^ 2 - 1 / w ^ 2)
  change _ = (starRingEnd ℂ) (∑' l : L.lattice, (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
  rw [Complex.conj_tsum]
  simp only [map_sub, map_div₀, map_one, map_pow] at h ⊢
  rw [h]
  rfl
 
lemma derivWeierstrassP_conj (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (z : ℂ) :
    ℘'[L] ((starRingEnd ℂ) z) = (starRingEnd ℂ) (℘'[L] z) := by
  have h := tsum_conj h₁ h₂ (fun w => 2 / ((starRingEnd ℂ) z - w) ^ 3)
  change _ = (starRingEnd ℂ) (-∑' l : L.lattice, 2 / (z - l) ^ 3)
  rw [map_neg, Complex.conj_tsum]
  simp only [map_sub, map_div₀, map_ofNat, map_pow] at h ⊢
  rw [h]
  rfl
 
lemma weierstrassP_ofReal (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (t : ℝ) :
    ℘[L] (t : ℂ) = ((℘[L] (t : ℂ)).re : ℂ) := by
  have h := weierstrassP_conj h₁ h₂ (t : ℂ)
  rw [conj_ofReal] at h
  exact (Complex.conj_eq_iff_re.1 h.symm).symm
 
lemma derivWeierstrassP_ofReal (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (t : ℝ) :
    ℘'[L] (t : ℂ) = ((℘'[L] (t : ℂ)).re : ℂ) := by
  have h := derivWeierstrassP_conj h₁ h₂ (t : ℂ)
  rw [conj_ofReal] at h
  exact (Complex.conj_eq_iff_re.1 h.symm).symm
 
lemma ofReal_notMem (ha : 0 < a) (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) {t : ℝ} (ht0 : 0 < t)
    (hta : t < a) : (t : ℂ) ∉ L.lattice := by
  intro hm
  obtain ⟨m, n, h⟩ := (mem_lattice_sq h₁ h₂).1 hm
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [add_re, mul_re, intCast_re, ofReal_re, intCast_im, ofReal_im, mul_zero, sub_zero,
    I_re, zero_mul, I_im, sub_self, mul_im, one_mul, zero_add, add_zero, add_im, mul_eq_zero,
    Int.cast_eq_zero] at hre him
  rcases him with hn | hn
  · subst hn
    have h1 : (0 : ℝ) < m := by
      by_contra hc; rw [not_lt] at hc; nlinarith
    have h2 : (m : ℝ) < 1 := by
      by_contra hc; rw [not_lt] at hc; nlinarith
    have h1' : (0 : ℤ) < m := by exact_mod_cast h1
    have h2' : m < (1 : ℤ) := by exact_mod_cast h2
    omega
  · exact absurd hn ha.ne'
end LSG.LemniscateIndep
end
end

/- LSG.LemniscateIndep.RealLine -/
section
noncomputable section
open Complex PeriodPair Filter Topology Set LSG.Weierstrass
namespace LSG.LemniscateIndep
 
structure Sq (L : PeriodPair) (a : ℝ) : Prop where
  pos : 0 < a
  h₁ : L.ω₁ = a
  h₂ : L.ω₂ = I * a
 
def rP (L : PeriodPair) (t : ℝ) : ℝ := (℘[L] (t : ℂ)).re
 
def rQ (L : PeriodPair) (t : ℝ) : ℝ := (℘'[L] (t : ℂ)).re
 
def rPhi (L : PeriodPair) (t : ℝ) : ℝ := t ^ 2 * (L.weierstrassPExcept 0 (t : ℂ)).re + 1
 
def tau (L : PeriodPair) (a t : ℝ) : ℝ := Real.sqrt (rP L (a / 2)) * t / Real.sqrt (rPhi L t)
variable {L : PeriodPair} {a : ℝ}
namespace Sq
variable (S : Sq L a)
include S
lemma notMem {t : ℝ} (ht0 : 0 < t) (hta : t < a) : (t : ℂ) ∉ L.lattice :=
  ofReal_notMem S.pos S.h₁ S.h₂ ht0 hta
lemma P_ofReal (t : ℝ) : ℘[L] (t : ℂ) = (rP L t : ℂ) := weierstrassP_ofReal S.h₁ S.h₂ t
lemma Q_ofReal (t : ℝ) : ℘'[L] (t : ℂ) = (rQ L t : ℂ) := derivWeierstrassP_ofReal S.h₁ S.h₂ t
lemma hasDerivAt_rP {t : ℝ} (ht0 : 0 < t) (hta : t < a) : HasDerivAt (rP L) (rQ L t) t :=
  (hasDerivAt_weierstrassP L (S.notMem ht0 hta)).real_of_complex
lemma half_eq : L.ω₁ / 2 = ((a / 2 : ℝ) : ℂ) := by rw [S.h₁]; push_cast; ring
lemma rP_half_ne_zero : rP L (a / 2) ≠ 0 := by
  intro he
  have hP : ℘[L] (L.ω₁ / 2) = 0 := by rw [S.half_eq, S.P_ofReal, he, ofReal_zero]
  have hI : ℘[L] (L.ω₂ / 2) = 0 := by
    rw [show L.ω₂ / 2 = I * (L.ω₁ / 2) by rw [S.h₁, S.h₂]; ring, weierstrassP_I_mul S.h₁ S.h₂,
      hP, neg_zero]
  rcases (weierstrassP_eq_iff L L.ω₁_div_two_notMem_lattice L.ω₂_div_two_notMem_lattice).1
    (hI.trans hP.symm) with h | h
  · have := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := -1 / 2) (β := 1 / 2)).1
      (by convert h using 1; push_cast; ring)
    exact absurd this.1 (by norm_num)
  · have := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).1
      (by convert h using 1; push_cast; ring)
    exact absurd this.1 (by norm_num)
 
lemma g₂_eq : L.g₂ = 4 * (rP L (a / 2) : ℂ) ^ 2 := by
  have hc := weierstrassP_half_cubic L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice
  rw [g₃_eq_zero_of_square S.h₁ S.h₂, S.half_eq, S.P_ofReal] at hc
  have h0 : (rP L (a / 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 S.rP_half_ne_zero
  have : (rP L (a / 2) : ℂ) * (4 * (rP L (a / 2) : ℂ) ^ 2 - L.g₂) = 0 := by
    linear_combination hc
  exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h0)).symm
lemma relation {t : ℝ} (ht0 : 0 < t) (hta : t < a) :
    rQ L t ^ 2 = 4 * rP L t ^ 3 - 4 * rP L (a / 2) ^ 2 * rP L t := by
  have h := L.derivWeierstrassP_sq (t : ℂ) (S.notMem ht0 hta)
  rw [S.P_ofReal, S.Q_ofReal, S.g₂_eq, g₃_eq_zero_of_square S.h₁ S.h₂, sub_zero] at h
  exact_mod_cast h
lemma rQ_ne_zero {t : ℝ} (ht0 : 0 < t) (hta : t < a / 2) : rQ L t ≠ 0 := by
  have h := derivWeierstrassP_ne_zero L (z := (t : ℂ)) (by
    rw [show (2 : ℂ) * t = ((2 * t : ℝ) : ℂ) by push_cast; ring]
    exact S.notMem (by linarith) (by linarith))
  rw [S.Q_ofReal] at h
  exact_mod_cast h
end Sq
lemma rPhi_eq {t : ℝ} (ht : t ≠ 0) : rPhi L t = t ^ 2 * rP L t := by
  have h := congrArg Complex.re (weierstrassP_eq_except_zero L (t : ℂ))
  rw [show (1 : ℂ) / (t : ℂ) ^ 2 = ((1 / t ^ 2 : ℝ) : ℂ) by push_cast; ring, add_re,
    ofReal_re] at h
  rw [rPhi, rP, h]
  field_simp
lemma continuousAt_rPhi {t : ℝ} (h : (t : ℂ) ∉ (L.lattice : Set ℂ) \ {0}) :
    ContinuousAt (rPhi L) t := by
  have hw : ContinuousAt (fun s : ℝ => L.weierstrassPExcept 0 (s : ℂ)) t :=
    (L.analyticOnNhd_weierstrassPExcept 0 _ h).continuousAt.comp continuous_ofReal.continuousAt
  exact ((continuousAt_id.pow 2).mul (continuous_re.continuousAt.comp hw)).add continuousAt_const
namespace Sq
variable (S : Sq L a)
include S
lemma exists_large : ∃ t₀ ∈ Ioo 0 (a / 2), |rP L (a / 2)| < rP L t₀ := by
  have h0 : rPhi L 0 = 1 := by simp [rPhi]
  have hφ : Tendsto (rPhi L) (𝓝[>] 0) (𝓝 1) := by
    have := (continuousAt_rPhi (L := L) (t := 0) (by simp)).tendsto
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun t : ℝ => (t⁻¹) ^ 2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero
  have hprod := hφ.pos_mul_atTop one_pos hinv
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (a / 2) := Ioo_mem_nhdsGT (half_pos S.pos)
  obtain ⟨t, ht, hgt⟩ := (hev1.and (hprod.eventually_gt_atTop |rP L (a / 2)|)).exists
  refine ⟨t, ht, ?_⟩
  rw [rPhi_eq ht.1.ne'] at hgt
  have : t ^ 2 * rP L t * (t⁻¹) ^ 2 = rP L t := by
    have := ht.1.ne'; field_simp
  linarith
lemma abs_lt_rP {t : ℝ} (ht : t ∈ Ioo 0 (a / 2)) : |rP L (a / 2)| < rP L t := by
  obtain ⟨t₀, ht₀, hgt⟩ := S.exists_large
  by_contra hle
  rw [not_lt] at hle
  have hsub : uIcc t t₀ ⊆ Ioo 0 (a / 2) := ordConnected_Ioo.uIcc_subset ht ht₀
  have hcont : ContinuousOn (rP L) (uIcc t t₀) := fun x hx =>
    (S.hasDerivAt_rP (hsub hx).1 (by linarith [(hsub hx).2, S.pos])).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hPc⟩ := intermediate_value_uIcc hcont (mem_uIcc.2 (Or.inl ⟨hle, hgt.le⟩))
  have hrel := S.relation (hsub hc).1 (by linarith [(hsub hc).2, S.pos])
  rw [hPc] at hrel
  have h3 : |rP L (a / 2)| ^ 3 = |rP L (a / 2)| ^ 2 * |rP L (a / 2)| := pow_succ _ 2
  have : rQ L c ^ 2 = 0 := by rw [hrel, h3, sq_abs]; ring
  exact S.rQ_ne_zero (hsub hc).1 (hsub hc).2 (pow_eq_zero_iff two_ne_zero |>.1 this)
lemma rP_half_pos : 0 < rP L (a / 2) := by
  have hcont : ContinuousAt (rP L) (a / 2) :=
    (S.hasDerivAt_rP (half_pos S.pos) (half_lt_self S.pos)).continuousAt
  have hle : |rP L (a / 2)| ≤ rP L (a / 2) := by
    refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (a / 2)))) ?_
    filter_upwards [Ioo_mem_nhdsLT (half_pos S.pos)] with t ht using (S.abs_lt_rP ht).le
  exact lt_of_le_of_ne ((abs_nonneg _).trans hle) (Ne.symm S.rP_half_ne_zero)
lemma lt_rP {t : ℝ} (ht : t ∈ Ioo 0 (a / 2)) : rP L (a / 2) < rP L t :=
  (le_abs_self _).trans_lt (S.abs_lt_rP ht)
lemma le_rP {t : ℝ} (ht : t ∈ Ioc 0 (a / 2)) : rP L (a / 2) ≤ rP L t := by
  rcases eq_or_lt_of_le ht.2 with h | h
  · rw [h]
  · exact (S.lt_rP ⟨ht.1, h⟩).le
lemma rPhi_pos {t : ℝ} (ht : t ∈ Icc 0 (a / 2)) : 0 < rPhi L t := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h; simp [rPhi]
  · rw [rPhi_eq h.ne']
    exact mul_pos (pow_pos h 2) (S.rP_half_pos.trans_le (S.le_rP ⟨h, ht.2⟩))
lemma tau_eq {t : ℝ} (ht : t ∈ Ioc 0 (a / 2)) :
    tau L a t = Real.sqrt (rP L (a / 2)) / Real.sqrt (rP L t) := by
  have hP : 0 < rP L t := S.rP_half_pos.trans_le (S.le_rP ht)
  rw [tau, rPhi_eq ht.1.ne', Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.1.le]
  have := Real.sqrt_pos.2 hP
  have := ht.1.ne'
  field_simp
omit S in
lemma tau_zero : tau L a 0 = 0 := by simp [tau]
lemma tau_half : tau L a (a / 2) = 1 := by
  rw [S.tau_eq ⟨half_pos S.pos, le_rfl⟩]
  exact div_self (Real.sqrt_pos.2 S.rP_half_pos).ne'
lemma tau_mem_Icc {t : ℝ} (ht : t ∈ Icc 0 (a / 2)) : tau L a t ∈ Icc 0 1 := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h; rw [tau_zero]; exact ⟨le_rfl, zero_le_one⟩
  · rw [S.tau_eq ⟨h, ht.2⟩]
    have hP : 0 < rP L t := S.rP_half_pos.trans_le (S.le_rP ⟨h, ht.2⟩)
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (Real.sqrt_pos.2 hP)]
    exact Real.sqrt_le_sqrt (S.le_rP ⟨h, ht.2⟩)
lemma tau_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 (a / 2)) : tau L a t ∈ Ioo 0 1 := by
  rw [S.tau_eq ⟨ht.1, ht.2.le⟩]
  have hP : 0 < rP L t := S.rP_half_pos.trans (S.lt_rP ht)
  refine ⟨div_pos (Real.sqrt_pos.2 S.rP_half_pos) (Real.sqrt_pos.2 hP), ?_⟩
  rw [div_lt_one (Real.sqrt_pos.2 hP)]
  exact Real.sqrt_lt_sqrt S.rP_half_pos.le (S.lt_rP ht)
lemma continuousOn_tau : ContinuousOn (tau L a) (Icc 0 (a / 2)) := by
  have hφ : ContinuousOn (rPhi L) (Icc 0 (a / 2)) := by
    intro t ht
    refine (continuousAt_rPhi ?_).continuousWithinAt
    rintro ⟨hm, hne⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; exact hne (by simp)
    · exact S.notMem h (by linarith [ht.2, S.pos]) hm
  exact (continuousOn_const.mul continuousOn_id).div hφ.sqrt
    (fun t ht => (Real.sqrt_pos.2 (S.rPhi_pos ht)).ne')
 
def dtau (L : PeriodPair) (a t : ℝ) : ℝ :=
  (0 * Real.sqrt (rP L t) - Real.sqrt (rP L (a / 2)) * (rQ L t / (2 * Real.sqrt (rP L t)))) /
    Real.sqrt (rP L t) ^ 2
lemma hasDerivAt_tau {t : ℝ} (ht : t ∈ Ioo 0 (a / 2)) : HasDerivAt (tau L a) (dtau L a t) t := by
  have hP : 0 < rP L t := S.rP_half_pos.trans (S.lt_rP ht)
  have hs := (S.hasDerivAt_rP ht.1 (by linarith [ht.2, S.pos])).sqrt hP.ne'
  have hd := (hasDerivAt_const t (Real.sqrt (rP L (a / 2)))).div hs (Real.sqrt_pos.2 hP).ne'
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using S.tau_eq ⟨hs.1, hs.2.le⟩
lemma deriv_sq {t : ℝ} (ht : t ∈ Ioo 0 (a / 2)) :
    (lemInt (tau L a t) * dtau L a t) ^ 2 = rP L (a / 2) := by
  have hP : 0 < rP L t := S.rP_half_pos.trans (S.lt_rP ht)
  have hτ := S.tau_mem_Ioo ht
  have hrel := S.relation ht.1 (by linarith [ht.2, S.pos])
  rw [S.tau_eq ⟨ht.1, ht.2.le⟩] at hτ ⊢
  set r := Real.sqrt (rP L (a / 2)) with hr
  set s := Real.sqrt (rP L t) with hs
  have hr0 : 0 < r := Real.sqrt_pos.2 S.rP_half_pos
  have hs0 : 0 < s := Real.sqrt_pos.2 hP
  have hr2 : r ^ 2 = rP L (a / 2) := Real.sq_sqrt S.rP_half_pos.le
  have hs2 : s ^ 2 = rP L t := Real.sq_sqrt hP.le
  have h4 : (r / s) ^ 4 < 1 := pow_lt_one₀ hτ.1.le hτ.2 (by norm_num)
  set u := Real.sqrt (1 - (r / s) ^ 4) with hu
  have hu0 : 0 < u := Real.sqrt_pos.2 (by linarith)
  have hu2 : u ^ 2 = 1 - (r / s) ^ 4 := Real.sq_sqrt (by linarith)
  have hQ : rQ L t ^ 2 = 4 * s ^ 6 - 4 * r ^ 4 * s ^ 2 := by
    rw [hrel, ← hs2, ← hr2]; ring
  have hX : (dtau L a t) ^ 2 = r ^ 2 * u ^ 2 := by
    rw [dtau, ← hr, ← hs, hu2, div_pow]
    field_simp
    linear_combination r ^ 2 * hQ
  rw [lemInt, ← hu, mul_pow, hX, ← hr2]
  field_simp
 
theorem rP_half_eq : rP L (a / 2) = (varpi / a) ^ 2 := by
  have ha := S.pos
  have hGc : ContinuousOn (fun t => lemF (tau L a t)) (Icc 0 (a / 2)) :=
    continuousOn_lemF.comp S.continuousOn_tau (fun t ht => S.tau_mem_Icc ht)
  have hGd : ∀ x ∈ Ioo 0 (a / 2),
      HasDerivAt (fun t => lemF (tau L a t)) (lemInt (tau L a x) * dtau L a x) x :=
    fun x hx => (hasDerivAt_lemF (S.tau_mem_Ioo hx)).comp x (S.hasDerivAt_tau hx)
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope _ _ (half_pos ha) hGc hGd
  rw [S.tau_half, tau_zero, lemF_one, lemF_zero] at hcd
  have hsl : (varpi / 2 - 0) / (a / 2 - 0) = varpi / a := by
    rw [sub_zero, sub_zero]; field_simp
  rw [← S.deriv_sq hc, hcd, hsl]
 
theorem g₂_eq_of_square : L.g₂ = 4 * ((varpi / a : ℝ) : ℂ) ^ 4 := by
  rw [S.g₂_eq, S.rP_half_eq]; push_cast; ring
end Sq
end LSG.LemniscateIndep
end
end

/- LSG.Weierstrass.Dictionary -/
section
open Module Filter Complex Set WeierstrassCurve WeierstrassCurve.Affine
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
 
def curve : WeierstrassCurve ℂ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -L.g₂ / 4, a₆ := -L.g₃ / 4 }
 
abbrev curveA : WeierstrassCurve.Affine ℂ := (curve L).toAffine
lemma curve_Δ : (curve L).Δ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, curve]
  ring
lemma half_comb_notMem {a b : ℤ} (h : ¬ ((2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b)) :
    ((a : ℂ) * L.ω₁ + b * L.ω₂) / 2 ∉ L.lattice := by
  intro hm
  obtain ⟨m, n, hmn⟩ := mem_lattice.mp hm
  have := int_coords_eq L (a := 2 * m) (b := 2 * n) (c := a) (d := b)
    (by push_cast; linear_combination 2 * hmn)
  exact h ⟨⟨m, by omega⟩, ⟨n, by omega⟩⟩
 
theorem discr_ne_zero : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  have hn : ∀ a b : ℤ, ¬ ((2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b) →
      ((a : ℂ) * L.ω₁ + b * L.ω₂) / 2 ∉ L.lattice := fun a b h => half_comb_notMem L h
  have h1 : L.ω₁ / 2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have h2 : L.ω₂ / 2 ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have h3 : (L.ω₁ + L.ω₂) / 2 ∉ L.lattice := by
    have := hn 1 1 (by omega); push_cast at this; simpa using this
  set e₁ := ℘[L] (L.ω₁ / 2)
  set e₂ := ℘[L] (L.ω₂ / 2)
  set e₃ := ℘[L] ((L.ω₁ + L.ω₂) / 2)
  have c₁ := weierstrassP_half_cubic L L.ω₁_mem_lattice h1
  have c₂ := weierstrassP_half_cubic L L.ω₂_mem_lattice h2
  have c₃ := weierstrassP_half_cubic L (add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice) h3
  have d₁₂ : e₁ ≠ e₂ := by
    intro h
    rcases (weierstrassP_eq_iff L h2 h1).mp h with h' | h'
    · exact hn 1 (-1) (by omega) (by push_cast; rw [show (1 * L.ω₁ + -1 * L.ω₂) / 2 =
        L.ω₁ / 2 - L.ω₂ / 2 by ring]; exact h')
    · exact hn 1 1 (by omega) (by push_cast; rw [show (1 * L.ω₁ + 1 * L.ω₂) / 2 =
        L.ω₁ / 2 + L.ω₂ / 2 by ring]; exact h')
  have d₁₃ : e₁ ≠ e₃ := by
    intro h
    rcases (weierstrassP_eq_iff L h3 h1).mp h with h' | h'
    · exact hn 0 (-1) (by omega) (by push_cast; rw [show (0 * L.ω₁ + -1 * L.ω₂) / 2 =
        L.ω₁ / 2 - (L.ω₁ + L.ω₂) / 2 by ring]; exact h')
    · exact hn 2 1 (by omega) (by push_cast; rw [show (2 * L.ω₁ + 1 * L.ω₂) / 2 =
        L.ω₁ / 2 + (L.ω₁ + L.ω₂) / 2 by ring]; exact h')
  have d₂₃ : e₂ ≠ e₃ := by
    intro h
    rcases (weierstrassP_eq_iff L h3 h2).mp h with h' | h'
    · exact hn (-1) 0 (by omega) (by push_cast; rw [show (-1 * L.ω₁ + 0 * L.ω₂) / 2 =
        L.ω₂ / 2 - (L.ω₁ + L.ω₂) / 2 by ring]; exact h')
    · exact hn 1 2 (by omega) (by push_cast; rw [show (1 * L.ω₁ + 2 * L.ω₂) / 2 =
        L.ω₂ / 2 + (L.ω₁ + L.ω₂) / 2 by ring]; exact h')
  have hs := vieta_three (a := 0) (b := -L.g₂) (c := -L.g₃) (by linear_combination c₁)
    (by linear_combination c₂) (by linear_combination c₃) d₁₂ d₁₃ d₂₃
  have hg₂ : L.g₂ = 4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) := by
    have : (e₁ - e₂) * (4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) - L.g₂) = 0 := by
      linear_combination c₁ - c₂
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) d₁₂
    · linear_combination -h
  have hg₃ : L.g₃ = 4 * e₁ ^ 3 - L.g₂ * e₁ := by linear_combination -c₁
  have he₃ : e₃ = -e₁ - e₂ := by linear_combination hs
  have key : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 =
      16 * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 := by
    rw [hg₃, hg₂, he₃]
    ring
  rw [key]
  have : (e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr d₁₂) (sub_ne_zero.mpr d₁₃)) (sub_ne_zero.mpr d₂₃)
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 this)
lemma curve_Δ_ne_zero : (curveA L).Δ ≠ 0 := by
  rw [show (curveA L).Δ = (curve L).Δ from rfl, curve_Δ]
  exact discr_ne_zero L
lemma equation_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    (curveA L).Equation (℘[L] z) (℘'[L] z / 2) := by
  rw [equation_iff]
  have := L.derivWeierstrassP_sq z hz
  simp only [curveA, curve]
  linear_combination this / 4
lemma nonsingular_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    (curveA L).Nonsingular (℘[L] z) (℘'[L] z / 2) :=
  (equation_iff_nonsingular_of_Δ_ne_zero (curve_Δ_ne_zero L)).mp (equation_weierstrassP L hz)
open Classical in
 
def expE (z : ℂ) : (curveA L).Point :=
  if h : z ∈ L.lattice then 0 else .some _ _ (nonsingular_weierstrassP L h)
lemma expE_of_mem {z : ℂ} (h : z ∈ L.lattice) : expE L z = 0 := by
  simp [expE, h]
lemma expE_of_notMem {z : ℂ} (h : z ∉ L.lattice) :
    expE L z = .some _ _ (nonsingular_weierstrassP L h) := by
  simp [expE, h]
lemma some_eq_some {x y x' y' : ℂ} {h : (curveA L).Nonsingular x y}
    {h' : (curveA L).Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst hx hy; rfl
lemma expE_zero : expE L 0 = 0 := expE_of_mem L L.lattice.zero_mem
 
lemma expE_add_mem (z : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) : expE L (z + ω) = expE L z := by
  by_cases hz : z ∈ L.lattice
  · rw [expE_of_mem L hz, expE_of_mem L (add_mem hz hω)]
  · have hz' : z + ω ∉ L.lattice := add_notMem_lattice L hz hω
    rw [expE_of_notMem L hz, expE_of_notMem L hz']
    exact some_eq_some L (weierstrassP_add_mem L z hω) (by rw [derivWeierstrassP_add_mem L z hω])
 
lemma expE_neg (z : ℂ) : expE L (-z) = -expE L z := by
  by_cases hz : z ∈ L.lattice
  · rw [expE_of_mem L hz, expE_of_mem L (neg_mem hz), Point.neg_zero]
  · have hz' : -z ∉ L.lattice := fun h => hz (by simpa using neg_mem h)
    rw [expE_of_notMem L hz, expE_of_notMem L hz', Point.neg_some]
    refine some_eq_some L (L.weierstrassP_neg z) ?_
    rw [L.derivWeierstrassP_neg, negY]
    simp [curveA, curve]
    ring
 
theorem expE_add (z w : ℂ) : expE L (z + w) = expE L z + expE L w := by
  by_cases hz : z ∈ L.lattice
  · rw [expE_of_mem L hz, zero_add, add_comm, expE_add_mem L w hz]
  by_cases hw : w ∈ L.lattice
  · rw [expE_of_mem L hw, add_zero, expE_add_mem L z hw]
  rw [expE_of_notMem L hz, expE_of_notMem L hw]
  by_cases hzw : z + w ∈ L.lattice
  · 
    rw [expE_of_mem L hzw]
    have hP : ℘[L] z = ℘[L] w := (weierstrassP_eq_iff L hw hz).mpr (Or.inr hzw)
    have hP' : ℘'[L] z = -℘'[L] w := by
      have := derivWeierstrassP_add_mem L (-w) hzw
      rw [show -w + (z + w) = z by ring, L.derivWeierstrassP_neg] at this
      exact this
    refine (Point.add_of_Y_eq hP ?_).symm
    rw [negY, hP']
    simp [curveA, curve]
    ring
  rw [expE_of_notMem L hzw]
  by_cases hd : z - w ∈ L.lattice
  · 
    have hP : ℘[L] z = ℘[L] w := (weierstrassP_eq_iff L hw hz).mpr (Or.inl hd)
    have hP' : ℘'[L] z = ℘'[L] w := by
      have := derivWeierstrassP_add_mem L w hd
      rwa [show w + (z - w) = z by ring] at this
    have h2 : 2 * z ∉ L.lattice := by
      intro h
      apply hzw
      have := sub_mem h hd
      rwa [show 2 * z - (z - w) = z + w by ring] at this
    have hne := derivWeierstrassP_ne_zero L h2
    have hy : ℘'[L] z / 2 ≠ (curveA L).negY (℘[L] w) (℘'[L] w / 2) := by
      rw [negY, ← hP']
      simp only [curveA, curve, zero_mul, sub_zero]
      intro h
      apply hne
      linear_combination h
    rw [Point.add_of_Y_ne hy]
    have hzw' : z + w = 2 * z + (w - z) := by ring
    have hwz : w - z ∈ L.lattice := by simpa using neg_mem hd
    have hsl : (curveA L).slope (℘[L] z) (℘[L] w) (℘'[L] z / 2) (℘'[L] w / 2) =
        tangentSlope L z / 2 := by
      rw [slope_of_Y_ne hP hy, negY]
      simp only [curveA, curve, zero_mul, sub_zero, mul_zero, add_zero]
      unfold tangentSlope
      field_simp
      ring
    have hx : ℘[L] (z + w) = ℘[L] (2 * z) := by rw [hzw', weierstrassP_add_mem L _ hwz]
    have hy' : ℘'[L] (z + w) = ℘'[L] (2 * z) := by rw [hzw', derivWeierstrassP_add_mem L _ hwz]
    have hdx := weierstrassP_two_mul L h2
    have hdy := derivWeierstrassP_two_mul L h2
    refine some_eq_some L ?_ ?_
    · rw [addX, hsl, hx, hdx, ← hP]
      simp only [curveA, curve]
      ring
    · rw [addY, negAddY, addX, negY, hsl, hy', hdy, hdx, ← hP]
      simp only [curveA, curve]
      ring
  · 
    have hdw : z - w ∉ L.lattice := hd
    have hne := pdiff_ne L hz hw hzw hdw
    have hx : ℘[L] z ≠ ℘[L] w := sub_ne_zero.mp hne
    rw [Point.add_of_X_ne hx]
    have hsl : (curveA L).slope (℘[L] z) (℘[L] w) (℘'[L] z / 2) (℘'[L] w / 2) =
        chordSlope L z w / 2 := by
      rw [slope_of_X_ne hx]
      unfold chordSlope
      field_simp
    have hax := weierstrassP_add L hz hw hzw hdw
    have hay := derivWeierstrassP_add L hz hw hzw hdw
    refine some_eq_some L ?_ ?_
    · rw [addX, hsl, hax]
      simp only [curveA, curve]
      ring
    · rw [addY, negAddY, addX, negY, hsl, hay, hax]
      simp only [curveA, curve]
      ring
 
def expHom : ℂ →+ (curveA L).Point where
  toFun := expE L
  map_zero' := expE_zero L
  map_add' := expE_add L
@[simp] lemma expHom_apply (z : ℂ) : expHom L z = expE L z := rfl
lemma expE_intCast_mul (n : ℤ) (z : ℂ) : expE L (n * z) = n • expE L z := by
  rw [← expHom_apply, ← zsmul_eq_mul, map_zsmul, expHom_apply]
section Rational
variable (K : Subfield ℂ) (h₂ : L.g₂ ∈ K)
end Rational
end LSG.Weierstrass
end
end

/- TunnellCMModelUnit -/
section
section
namespace TunnellCMModelUnit
open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open IsLocalRing NumberField TunnellCMLocalUnit TunnellCMUnitCriterion
open scoped NumberField
variable {F : Type*} [Field F] {W : WeierstrassCurve F}
def X : W.toAffine.Point → F
  | .zero => 0
  | .some x _ _ => x
def Y : W.toAffine.Point → F
  | .zero => 0
  | .some _ y _ => y
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [CharZero K]
  [Algebra R K] [IsFractionRing R K] {v : HeightOneSpectrum R}
end TunnellCMModelUnit
end
end

/- TunnellCMGlobalModelUnit -/
section
section
namespace TunnellCMGlobalModelUnit
open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open IsLocalRing NumberField TunnellCMModelUnit TunnellCMUnitCriterion
open scoped NumberField
variable {F : Type*} [Field F] (W : WeierstrassCurve F) (L : Type*) [Field L] [Algebra F L]
  [DecidableEq F] [DecidableEq L]
theorem base_self : W.baseChange F = W := by
  change W.map (algebraMap F F) = W
  rw [Algebra.algebraMap_self,W.map_id]
noncomputable def pointMap : W.toAffine.Point →+ (W.baseChange L).toAffine.Point :=
  (Point.map (W' := W.toAffine) (Algebra.ofId F L)).comp
    (Point.equivOfEq (base_self W).symm).toAddMonoidHom
theorem pointMap_inj : Function.Injective (pointMap W L) :=
  (Point.map_injective _).comp (Point.equivOfEq _).injective
variable {K : Type*} [Field K] [NumberField K]
end TunnellCMGlobalModelUnit
end
end

/- TunnellCoates -/
section
namespace TunnellCoates
abbrev E {K : Type*} [CommRing K] (n : K) : WeierstrassCurve K := ⟨0,0,0,-n^2,0⟩
end TunnellCoates
end

/- TunnellCMAbsoluteUnit -/
section
namespace TunnellCMAbsoluteUnit
open WeierstrassCurve WeierstrassCurve.Affine NumberField TunnellCoates
open TunnellCMModelUnit TunnellCMGlobalModelUnit TunnellCMGoodDescent
open scoped NumberField
noncomputable section
variable (F B : Type*) [Field F] [Field B] [Algebra F B] [DecidableEq F] [DecidableEq B]
lemma eq_E (n : ℕ) : (E (n:F)).baseChange B = E (n:B) := by
  ext <;> simp [WeierstrassCurve.baseChange,E]
def mapPoint (n : ℕ) : (E (n:F)).toAffine.Point →+ (E (n:B)).toAffine.Point :=
  (Point.equivOfEq (eq_E F B n)).toAddMonoidHom.comp (pointMap (E (n:F)) B)
lemma mapPoint_injective (n : ℕ) : Function.Injective (mapPoint F B n) :=
  (Point.equivOfEq _).injective.comp (pointMap_inj _ B)
lemma x_equality {W W' : WeierstrassCurve B} (h : W=W') (P : W.toAffine.Point) :
    X (Point.equivOfEq h P) = X P := by subst W'; rfl
variable {B} [CharZero B] (K : IntermediateField ℚ B) [DecidableEq K]
lemma lift_point (n : ℕ) (P : (E (n:B)).toAffine.Point) (hx : X P ∈ K) (hy : Y P ∈ K) :
    ∃ P' : (E (n:K)).toAffine.Point, mapPoint K B n P'=P := by
  cases P with
  | zero => exact ⟨0,map_zero _⟩
  | some x y hh =>
    let u : K := ⟨x,hx⟩
    let v : K := ⟨y,hy⟩
    have he := eq_E K B n
    have h : (E (n:K)).toAffine.Nonsingular u v := by
      apply ((E (n:K)).toAffine.map_nonsingular (f := algebraMap K B) (algebraMap K B).injective u v).mp
      change ((E (n:K)).baseChange B).toAffine.Nonsingular x y
      rw [he]; exact hh
    refine ⟨.some u v h,?_⟩
    simp only [mapPoint,pointMap,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
      Point.equivOfEq_some,Point.map_some]
    rfl
end
end TunnellCMAbsoluteUnit
end

/- TunnellGaussianHecke -/
section
namespace TunnellGaussian
open GaussianInt Finset
lemma norm_product (z : GaussianInt) : z * star z = (z.norm.natAbs : GaussianInt) := by
  rw [GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]
lemma unit_of_norm_one {z : GaussianInt} (h : z.norm.natAbs = 1) : IsUnit z := by
  apply (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) z).mp
  have h' := GaussianInt.abs_natCast_norm z
  simpa [h] using h'.symm
lemma norm_prime {z : GaussianInt} {p : ℕ} (hp : p.Prime) (h : z.norm.natAbs = p) : Prime z := by
  apply Irreducible.prime
  constructor
  · intro hu
    have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) z).mpr hu
    simp [hn] at h
    exact hp.ne_one h.symm
  · intro a b hab
    rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul] at h
    rcases hp.eq_one_or_self_of_dvd _ (h ▸ dvd_mul_right _ _) with hh | hh
    · exact Or.inl (unit_of_norm_one hh)
    · exact Or.inr (unit_of_norm_one (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [hh] using h)))
end TunnellGaussian
end

/- TunnellCMDistribution -/
section
namespace TunnellCMDistribution
open Complex Filter Set
open scoped Topology PeriodPair
lemma hasDerivP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
  simpa only [L.deriv_weierstrassP] using
    (L.differentiableOn_weierstrassP.differentiableAt (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt
open TunnellEllipticZeta
end TunnellCMDistribution
end

/- TunnellPeriod -/
section
namespace TunnellCoates
open MeasureTheory Set Filter
open scoped Topology
noncomputable def realPeriod (n : ℝ) : ℝ :=
  ∫ x in Ioi n, (Real.sqrt (x^3-n^2*x))⁻¹
end TunnellCoates
end

/- TunnellCMLemniscate -/
section
namespace TunnellCMLemniscate
open MeasureTheory Set Complex LSG.LemniscateIndep
open TunnellCoates
theorem period_one : realPeriod 1 = varpi := by
  let f (t : ℝ) := t⁻¹^2
  let D (t : ℝ) := -2/t^3
  have hd {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) : HasDerivAt f (D t) t := by
    apply (((hasDerivAt_id' t).inv ht.1.ne').pow 2).congr_deriv
    dsimp [D]
    field_simp
    <;> ring
  have hi : StrictAntiOn f (Ioo 0 1) := by
    intro t ht v hv he
    exact pow_lt_pow_left₀ (inv_lt_inv₀ hv.1 ht.1 |>.mpr he) (inv_nonneg.mpr hv.1.le) (by decide)
  have him : f '' Ioo (0:ℝ) 1=Ioi 1 := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      have hp : 1<t⁻¹ := (one_lt_inv₀ ht.1).mpr ht.2
      change 1<t⁻¹^2
      nlinarith
    · intro hx
      change 1<x at hx
      have hp : 1<Real.sqrt x := by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤1) hx
      refine ⟨(Real.sqrt x)⁻¹,⟨inv_pos.mpr (by linarith),(inv_lt_one₀ (by linarith)).mpr hp⟩,?_⟩
      simp [f,Real.sq_sqrt (by linarith : 0≤x)]
  let g (x : ℝ) := (Real.sqrt (x^3-x))⁻¹
  have e := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t ht => (hd ht).hasDerivWithinAt) hi.injOn g
  rw [varpi_eq_integral,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  change (∫ x in Ioi 1, (Real.sqrt (x^3-(1:ℝ)^2*x))⁻¹)=_
  simp only [one_pow,one_mul]
  change (∫ x in Ioi 1, g x)=_
  rw [← him,e]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht0 := ht.1
  have he : (t⁻¹^2)^3-t⁻¹^2=(1-t^4)/(t^3)^2 := by field_simp <;> ring
  have hv : 0≤1-t^4 := by nlinarith [pow_le_pow_left₀ ht.1.le ht.2.le 4]
  change |(-2/t^3)| * (Real.sqrt ((t⁻¹^2)^3-t⁻¹^2))⁻¹=2*(1 / Real.sqrt (1-t^4))
  rw [he,Real.sqrt_div hv,Real.sqrt_sq (by positivity),abs_of_neg (div_neg_of_neg_of_pos (by norm_num : (-2:ℝ)<0) (pow_pos ht0 3))]
  field_simp
noncomputable def twistPeriods (n : ℕ) (hn : 0<n) : PeriodPair where
  ω₁ := (realPeriod n:ℂ)
  ω₂ := I * (realPeriod n:ℂ)
  indep := by
    have h : realPeriod n ≠ 0 := (realPeriod_pos (show (0:ℝ)<n by exact_mod_cast hn)).ne'
    apply LinearIndependent.pair_iff.mpr
    intro x y he
    have hr := congrArg re he
    have hi := congrArg im he
    simp [Complex.mul_re,Complex.mul_im,h] at hr hi
    exact ⟨hr,hi⟩
theorem g₂_twist (n : ℕ) (hn : 0<n) : (twistPeriods n hn).g₂ = 4*(n:ℂ)^2 := by
  have hpos : (0:ℝ)<n := by exact_mod_cast hn
  rw [Sq.g₂_eq_of_square (L := twistPeriods n hn) (a := realPeriod n)
      ⟨realPeriod_pos hpos,rfl,rfl⟩,(show realPeriod n=realPeriod 1/Real.sqrt n from realPeriod_eq hpos),period_one]
  have he : varpi/(varpi/Real.sqrt n)=Real.sqrt n := by field_simp [varpi_pos.ne']
  rw [he]
  have e := congrArg ((↑):ℝ→ℂ) (Real.sq_sqrt hpos.le)
  push_cast at e
  linear_combination 4*((Real.sqrt n:ℂ)^2+(n:ℂ))*e
theorem curve_eq (n : ℕ) (hn : 0<n) :
    LSG.Weierstrass.curve (twistPeriods n hn) = (⟨0,0,0,-(n:ℂ)^2,0⟩ : WeierstrassCurve ℂ) := by
  have hg := g₃_eq_zero_of_square (L := twistPeriods n hn) (a := realPeriod n) rfl rfl
  unfold LSG.Weierstrass.curve
  rw [g₂_twist,hg]
  congr 1 <;> ring
end TunnellCMLemniscate
end

/- TunnellCMTranscendental -/
section
namespace TunnellCMTranscendental
open Polynomial Set Complex LSG.Weierstrass
abbrev F := RatFunc ℚ
abbrev K := AlgebraicClosure F
noncomputable section
local instance : DecidableEq K := Classical.decEq _
noncomputable def Xgeneric : K := algebraMap F K RatFunc.X
lemma specialize {x : ℂ} (hx : Transcendental ℚ x) : ∃ φ : K →ₐ[ℚ] ℂ, φ Xgeneric=x := by
  let h : F →ₐ[ℚ] ℂ := IsFractionRing.liftAlgHom (transcendental_iff_injective.mp hx)
  obtain ⟨φ,hφ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := ℚ) (L := F)
    (E := K) (M := ℂ) h
  refine ⟨φ,?_⟩
  change φ.domRestrict F RatFunc.X = x
  change φ.domRestrict F = h at hφ
  rw [hφ,← RatFunc.algebraMap_X]
  simp only [h,IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
  exact aeval_X x
lemma values_fiber_countable (M : PeriodPair) (x : ℂ) :
    {z : ℂ | z∉M.lattice ∧ M.weierstrassP z=x}.Countable := by
  by_cases h : ∃ b : ℂ, b∉M.lattice ∧ M.weierstrassP b=x
  · obtain ⟨b,hb,rfl⟩ := h
    have hc := lattice_countable M
    refine ((hc.image (fun l : ℂ => l+b)).union (hc.image (fun l : ℂ => l-b))).mono ?_
    rintro z ⟨hz,he⟩
    rcases (weierstrassP_eq_iff M hb hz).mp he with h|h
    · exact Or.inl ⟨z-b,h,sub_add_cancel _ _⟩
    · exact Or.inr ⟨z+b,h,add_sub_cancel_right _ _⟩
  · apply countable_empty.mono
    exact fun z hz => (h ⟨z,hz⟩).elim
lemma generic_analytic_point (M : PeriodPair) (a : ℕ) (ha : 0<a) :
    ∃ z : ℂ, z∉M.lattice ∧ (a:ℂ)*z∉M.lattice ∧ Transcendental ℚ (M.weierstrassP z) := by
  let bad := ⋃ x ∈ {x : ℂ | IsAlgebraic ℚ x}, {z : ℂ | z∉M.lattice ∧ M.weierstrassP z=x}
  have hc : bad.Countable := (Algebraic.countable ℚ ℂ).biUnion (fun x _ => values_fiber_countable M x)
  have hn : (a:ℂ)≠0 := by exact_mod_cast ha.ne'
  have hD := (lattice_countable M).preimage (mul_right_injective₀ hn)
  let B := (bad ∪ (M.lattice : Set ℂ)) ∪ (fun x : ℂ => (a:ℂ)*x) ⁻¹' (M.lattice : Set ℂ)
  let : Uncountable ℂ := Complex.ofReal_injective.uncountable
  have hb : B.Countable := (hc.union (lattice_countable M)).union hD
  obtain ⟨z,hz⟩ : ∃ z, z∉B := by
    by_contra! h
    exact not_countable_univ (α := ℂ) (hb.mono (fun z _ => h z))
  have h1 : z ∉ M.lattice := fun h => hz (Or.inl (Or.inr h))
  refine ⟨z,h1,fun h => hz (Or.inr h),fun he => hz (Or.inl (Or.inl ?_))⟩
  exact mem_iUnion₂.mpr ⟨_,he,h1,rfl⟩
noncomputable def E (n : ℕ) : WeierstrassCurve ℚ := ⟨0,0,0,-(n:ℚ)^2,0⟩
lemma model (n : ℕ) (k : Type*) [Field k] [CharZero k] :
    (E n).baseChange k = (⟨0,0,0,-(n:k)^2,0⟩ : WeierstrassCurve k) := by
  ext <;> simp [E,WeierstrassCurve.baseChange]
instance elliptic (n : ℕ) [NeZero n] : (E n).IsElliptic := by
  constructor
  have hn : (n:ℚ)≠0 := by exact_mod_cast NeZero.ne n
  have h : (E n).Δ=64*(n:ℚ)^6 := by
    simp [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  rw [h]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))
noncomputable def Ygeneric (n : ℕ) : K :=
  (IsAlgClosed.exists_pow_nat_eq (Xgeneric^3-(n:K)^2*Xgeneric) zero_lt_two).choose
lemma generic_nonsingular (n : ℕ) [NeZero n] :
    ((E n).baseChange K).toAffine.Nonsingular Xgeneric (Ygeneric n) := by
  letI : ((E n).baseChange K).IsElliptic :=
    inferInstanceAs (((E n).map (algebraMap ℚ K)).IsElliptic)
  apply WeierstrassCurve.Affine.equation_iff_nonsingular.mp
  rw [WeierstrassCurve.Affine.equation_iff,model]
  have hY : Ygeneric n^2 = Xgeneric^3-(n:K)^2*Xgeneric :=
    (IsAlgClosed.exists_pow_nat_eq (Xgeneric^3-(n:K)^2*Xgeneric) zero_lt_two).choose_spec
  simpa only [zero_mul,zero_add,mul_zero,add_zero,neg_mul,sub_eq_add_neg] using hY
noncomputable def genericPoint (n : ℕ) [NeZero n] : ((E n).baseChange K).toAffine.Point :=
  .some _ _ (generic_nonsingular n)
open WeierstrassCurve.Affine (Point)
lemma generic_killed_iff (n a : ℕ) [NeZero n] {x y : ℂ} (hx : Transcendental ℚ x)
    (h : ((E n).baseChange ℂ).toAffine.Nonsingular x y) :
    a • genericPoint n = 0 ↔ a • (Point.some x y h) = 0 := by
  classical
  obtain ⟨φ,hφ⟩ := specialize hx
  let m := Point.map (W' := (E n).toAffine) φ
  have he : a • genericPoint n=0 ↔ a • m (genericPoint n)=0 := by
    rw [← map_nsmul,← map_zero m]
    exact (Point.map_injective (W' := (E n).toAffine) φ).eq_iff.symm
  rw [he]
  have e := (Point.X_eq_iff (h₁ := (((E n).toAffine.baseChange_nonsingular φ.injective ..).mpr
    (generic_nonsingular n))) (h₂ := h)).mp hφ
  change m (genericPoint n)=Point.some x y h ∨ m (genericPoint n)= -Point.some x y h at e
  rcases e with e|e
  · rw [e]
  · rw [e,smul_neg,neg_eq_zero]
noncomputable def killedAt (W : WeierstrassCurve ℂ) (a : ℕ) (x : ℂ) : Prop :=
  ∃ y, ∃ h : W.toAffine.Nonsingular x y, a • Point.some x y h=0
lemma uniform_killed (n a : ℕ) [NeZero n] {x : ℂ} (hx : Transcendental ℚ x)
    (h : killedAt ((E n).baseChange ℂ) a x) :
    ∀ {x' y' : ℂ}, Transcendental ℚ x' →
      ∀ h' : ((E n).baseChange ℂ).toAffine.Nonsingular x' y', a • Point.some x' y' h'=0 := by
  obtain ⟨y,h,he⟩ := h
  intro x' y' hx' h'
  exact (generic_killed_iff n a hx' h').mp ((generic_killed_iff n a hx h).mpr he)
lemma analytic_killed (M : PeriodPair) (a : ℕ) (z : ℂ) :
    a • expE M z = 0 ↔ (a:ℂ)*z ∈ M.lattice := by
  have e : expE M ((a:ℂ)*z) = a • expE M z := by
    simpa only [Int.cast_natCast,natCast_zsmul] using expE_intCast_mul M (a:ℤ) z
  rw [← e]
  by_cases h : (a:ℂ)*z∈M.lattice
  · simp [h,expE_of_mem M h]
  · rw [expE_of_notMem M h]
    simp [h]
theorem torsion_x_algebraic (n a : ℕ) (hn : 0<n) (ha : 0<a) {x : ℂ}
    (h : killedAt ((E n).baseChange ℂ) a x) : IsAlgebraic ℚ x := by
  classical
  by_contra hx
  letI : NeZero n := ⟨hn.ne'⟩
  let M := TunnellCMLemniscate.twistPeriods n hn
  have eqM : (E n).baseChange ℂ = curve M :=
    (model n ℂ).trans (TunnellCMLemniscate.curve_eq n hn).symm
  obtain ⟨v,hv,hav,hxv⟩ := generic_analytic_point M a ha
  have all := @uniform_killed n a _ x hx h
  rw [eqM] at all
  have hp := all hxv (nonsingular_weierstrassP M hv)
  rw [← expE_of_notMem M hv,analytic_killed] at hp
  exact hav hp
theorem division_x_algebraic (n a : ℕ) (hn : 0<n) (ha : 0<a) {z : ℂ}
    (hz : z∉(TunnellCMLemniscate.twistPeriods n hn).lattice)
    (haz : (a:ℂ)*z∈(TunnellCMLemniscate.twistPeriods n hn).lattice) :
    IsAlgebraic ℚ ((TunnellCMLemniscate.twistPeriods n hn).weierstrassP z) := by
  let M := TunnellCMLemniscate.twistPeriods n hn
  apply torsion_x_algebraic n a hn ha
  rw [(model n ℂ).trans (TunnellCMLemniscate.curve_eq n hn).symm]
  refine ⟨_,nonsingular_weierstrassP M hz,?_⟩
  rw [← expE_of_notMem M hz,analytic_killed]
  exact haz
end
end TunnellCMTranscendental
end

/- TunnellCMAlgebraicUnits -/
section
namespace TunnellCMAlgebraicUnits
open Complex LSG.Weierstrass TunnellCMLemniscate TunnellCMDistribution TunnellCMUnitTrace
open TunnellCMEllipticUnit TunnellCoates TunnellCMLSeries TunnellCMCritical
variable (n : ℕ) (hn : 0<n)
lemma wp_mem {z : ℂ} {m : ℕ} (hm : 0 < m) (h : (m:ℂ)*z∈((twistPeriods n hn)).lattice) :
    ((twistPeriods n hn)).weierstrassP z ∈ (algebraicClosure ℚ ℂ) := by
  by_cases hz : z∈((twistPeriods n hn)).lattice
  · rw [show ((twistPeriods n hn)).weierstrassP z=0 from ((twistPeriods n hn)).weierstrassP_coe ⟨z,hz⟩]
    exact ((algebraicClosure ℚ ℂ)).zero_mem
  exact mem_algebraicClosure_iff.mpr (TunnellCMTranscendental.division_x_algebraic n m hn hm hz h)
lemma y_mem {z : ℂ} {m : ℕ} (hm : 0 < m) (h : (m:ℂ)*z∈((twistPeriods n hn)).lattice) (hz : z∉((twistPeriods n hn)).lattice) :
    ((twistPeriods n hn)).derivWeierstrassP z/2 ∈ (algebraicClosure ℚ ℂ) := by
  have hX := wp_mem n hn hm h
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  have e := equation_weierstrassP (twistPeriods n hn) hz
  change (curve (twistPeriods n hn)).toAffine.Equation _ _ at e
  rw [curve_eq] at e
  rw [(TunnellCoates.E_equation (n:ℂ) _ _).mp e]
  exact mem_algebraicClosure_iff.mp (((algebraicClosure ℚ ℂ)).sub_mem (((algebraicClosure ℚ ℂ)).pow_mem hX (3:ℕ)) (((algebraicClosure ℚ ℂ)).mul_mem (((algebraicClosure ℚ ℂ)).pow_mem (((algebraicClosure ℚ ℂ)).natCast_mem n) 2) hX))
end TunnellCMAlgebraicUnits
end

/- TunnellCMTorus -/
section
namespace TunnellCMTorus
open Complex Filter Set LSG.Weierstrass
open scoped Topology PeriodPair
theorem exists_wp (M : PeriodPair) (x : ℂ) : ∃ z ∉ M.lattice, M.weierstrassP z=x := by
  classical
  by_contra! h
  let f (z : ℂ) := if z∈M.lattice then 0 else (M.weierstrassP z-x)⁻¹
  have hp (z : ℂ) (l : M.lattice) : f (z+l)=f z := by
    simp [f,M.weierstrassP_add_coe,M.lattice.add_mem_iff_left l.property]
  let g (z : ℂ) := z^2/(1+z^2*(M.weierstrassPExcept 0 z-x))
  have h₀ : DifferentiableAt ℂ g 0 := by
    have hD := (M.analyticAt_weierstrassPExcept 0).differentiableAt
    apply (differentiableAt_id.pow 2).div ((differentiableAt_const (c := (1:ℂ))).add
      ((differentiableAt_id.pow 2).mul (hD.sub_const x)))
    simp
  have he : f =ᶠ[𝓝 (0:ℂ)] g := by
    filter_upwards [M.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
    by_cases hzero : z=0
    · simp [hzero,f,g]
    have hz' : z∉M.lattice := fun hm => hz ⟨hm,by simpa using hzero⟩
    have e : M.weierstrassP z=M.weierstrassPExcept 0 z+1/z^2 := by
      rw [← M.weierstrassPExcept_add ⟨0,M.lattice.zero_mem⟩]
      simp
    simp only [f,if_neg hz',g,e]
    have hdiv : M.weierstrassPExcept 0 z+1/z^2-x=(1+z^2*(M.weierstrassPExcept 0 z-x))/z^2 := by
      field_simp
      <;> ring
    rw [hdiv,inv_div]
  have f0 := h₀.congr_of_eventuallyEq he
  have hd : Differentiable ℂ f := by
    intro w
    by_cases hw : w∈M.lattice
    · let l : M.lattice := ⟨w,hw⟩
      have f0' : DifferentiableAt ℂ f (w-w) := by simpa using f0
      have D := f0'.comp (f := fun z : ℂ => z-w) w (differentiableAt_id.sub_const w)
      apply D.congr_of_eventuallyEq
      filter_upwards with z
      simpa [Function.comp_def,l] using hp (z-w) l
    · apply ((M.differentiableOn_weierstrassP.differentiableAt
        (M.isClosed_lattice.isOpen_compl.mem_nhds hw)).sub_const x).inv (sub_ne_zero.mpr (h w hw)) |>.congr_of_eventuallyEq
      filter_upwards [M.isClosed_lattice.isOpen_compl.mem_nhds hw] with z hz using if_neg hz
  have hb := (IsZLattice.isCompact_range_of_periodic M.lattice _ hd.continuous
    (fun z w hw => hp z ⟨w,hw⟩)).isBounded
  have eq0 := hd.apply_eq_apply_of_bounded hb (M.ω₁/2) 0
  simp only [f,if_neg M.ω₁_div_two_notMem_lattice,Submodule.zero_mem,if_true,inv_eq_zero,sub_eq_zero] at eq0
  exact h _ M.ω₁_div_two_notMem_lattice eq0
theorem exp_surjective (M : PeriodPair) : Function.Surjective (expE M) := by
  intro P
  cases P with
  | zero => exact ⟨0,expE_zero M⟩
  | some x y hy =>
    obtain ⟨z,hz,hx⟩ := exists_wp M x
    have e := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := nonsingular_weierstrassP M hz) (h₂ := hy)).mp hx
    rw [← expE_of_notMem M hz] at e
    rcases e with he|he
    · exact ⟨z,he⟩
    · exact ⟨-z,by rw [expE_neg,he,neg_neg]⟩
end TunnellCMTorus
end

/- TunnellLocalCM -/
section
namespace TunnellLocalCM
open TunnellCoates
open WeierstrassCurve WeierstrassCurve.Affine
variable {K : Type*} [Field K] [DecidableEq K] (n i : K) (hi : i^2 = -1) [(E n).IsElliptic]
include hi in
lemma inn : i≠0 := by
  intro h
  rw [h,zero_pow (by decide)] at hi
  simpa using hi
include hi in
lemma ini : i⁻¹ = -i := by
  apply inv_eq_of_mul_eq_one_right
  linear_combination -hi
noncomputable def cmI : (E n).toAffine.Point → (E n).toAffine.Point
  | .zero => .zero
  | .some x y H => Affine.Point.mk ((E_equation n (-x) (i*y)).mpr (by
      rw [mul_pow, hi, (E_equation n x y).mp H.1]
      ring))
lemma cm_negY (x y : K) : (E n).toAffine.negY x y = -y := by simp [E,Affine.negY]
include hi in
lemma cm_slope (x z y t : K) :
    (E n).toAffine.slope (-x) (-z) (i*y) (i*t) = -i*(E n).toAffine.slope x z y t := by
  by_cases h : x=z
  · subst z
    by_cases ht : y = -t
    · rw [Affine.slope_of_Y_eq rfl (by simp only [cm_negY,ht,mul_neg]), Affine.slope_of_Y_eq rfl (by simpa only [cm_negY] using ht)]
      simp
    · have ht' : i*y ≠ (E n).toAffine.negY (-x) (i*t) := by
        rw [cm_negY, ← mul_neg, ne_eq, mul_right_inj' (inn i hi)]
        exact ht
      rw [Affine.slope_of_Y_ne rfl ht', Affine.slope_of_Y_ne rfl (by simpa only [cm_negY] using ht)]
      simp only [cm_negY]
      simp only [E,mul_zero,zero_mul,sub_zero,add_zero,sub_neg_eq_add,neg_sq,
        ← mul_add,div_eq_mul_inv, mul_inv_rev, ini i hi]
      ring
  · rw [Affine.slope_of_X_ne (fun e => h (neg_inj.mp e)), Affine.slope_of_X_ne h]
    rw [← mul_sub, show -x - -z = -(x-z) by ring, div_neg]
    ring
include hi in
lemma cm_addX (x z s : K) :
    (E n).toAffine.addX (-x) (-z) (-i*s) = -(E n).toAffine.addX x z s := by
  simp [Affine.addX,E,mul_pow,hi]
  ring
include hi in
lemma cm_addY (x z y s : K) :
    (E n).toAffine.addY (-x) (-z) (i*y) (-i*s) = i*(E n).toAffine.addY x z y s := by
  simp only [Affine.addY,Affine.negAddY,cm_addX n i hi,cm_negY]
  ring
noncomputable def gaussianI : AddMonoid.End (E n).toAffine.Point where
  toFun := cmI n i hi
  map_zero' := rfl
  map_add' P Q := by
    cases P with
    | zero => simp [show Affine.Point.zero = (0:(E n).toAffine.Point) from rfl, cmI]
    | some x y H =>
      cases Q with
      | zero => simp [show Affine.Point.zero = (0:(E n).toAffine.Point) from rfl, cmI]
      | some z t H' =>
        by_cases h : x=z ∧ y=(E n).toAffine.negY z t
        · rw [Affine.Point.add_of_Y_eq h.1 h.2]
          change 0 = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
          rw [Affine.Point.add_of_Y_eq (congrArg Neg.neg h.1) (by simp only [h.2,cm_negY,mul_neg])]
        · have ht : ¬ (-x = -z ∧ i*y = (E n).toAffine.negY (-z) (i*t)) := by
            simpa only [neg_inj, cm_negY, ← mul_neg, mul_right_inj' (inn i hi)] using h
          rw [Affine.Point.add_some h]
          change Affine.Point.some _ _ _ = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
          rw [Affine.Point.add_some ht]
          simp only [Affine.Point.some.injEq,cm_slope n i hi,cm_addX n i hi,cm_addY n i hi,and_self]
lemma gaussianI_square (P : (E n).toAffine.Point) : gaussianI n i hi (gaussianI n i hi P) = -P := by
  cases P with
  | zero => rfl
  | some x y h =>
    change Affine.Point.some _ _ _ = -Affine.Point.some x y h
    rw [Affine.Point.neg_some]
    simp only [Affine.Point.some.injEq, neg_neg, ← mul_assoc,← sq,hi,neg_one_mul,cm_negY, and_self]
end TunnellLocalCM
end

/- TunnellKummer -/
section
namespace TunnellKummer
open WeierstrassCurve
variable {F L : Type*} [Field F] [Field L] [Algebra F L]
variable (W : WeierstrassCurve F)
abbrev CurvePoints (W : WeierstrassCurve F) (L : Type*) [Field L] [Algebra F L] := (W.baseChange L).toAffine.Point
variable [DecidableEq L]
noncomputable def act (σ : (L ≃ₐ[F] L)) : (CurvePoints W L) →+ (CurvePoints W L) := Affine.Point.map (W' := W.toAffine) σ.toAlgHom
lemma act_mul (σ τ : (L ≃ₐ[F] L)) (P : (CurvePoints W L)) : act W (σ*τ) P = act W σ (act W τ P) := by
  exact (Affine.Point.map_map τ.toAlgHom σ.toAlgHom P).symm
variable (φ : (CurvePoints W L) →+ (CurvePoints W L)) (Q : (CurvePoints W L))
variable (hφ : ∀ (σ : (L ≃ₐ[F] L)) (T : (CurvePoints W L)), φ (act W σ T) = act W σ (φ T))
variable (hP : ∀ σ : (L ≃ₐ[F] L), act W σ (φ Q) = φ Q)
include hφ hP in
lemma translation_mem (σ : (L ≃ₐ[F] L)) : act W σ Q - Q ∈ φ.ker := by
  change φ (act W σ Q - Q) = 0
  rw [map_sub,hφ,hP,sub_self]
noncomputable def rationalPoints (K : IntermediateField F L) : AddSubgroup (CurvePoints W L) :=
  (Affine.Point.map (W' := W.toAffine) K.val).range
lemma rationalPoints_some {K : IntermediateField F L} {x y : L}
    (h : (W.baseChange L).toAffine.Nonsingular x y) :
    Affine.Point.some x y h ∈ rationalPoints W K ↔ x∈K ∧ y∈K := by
  constructor
  · rintro ⟨P,hP⟩
    cases P with
    | zero => cases hP
    | some a b hq =>
      change Affine.Point.some (a:L) (b:L) _ = _ at hP
      have hc := Affine.Point.some.inj hP
      exact ⟨hc.1 ▸ a.property, hc.2 ▸ b.property⟩
  · rintro ⟨hx,hy⟩
    let a : K := ⟨x,hx⟩
    let b : K := ⟨y,hy⟩
    have h' : (W.baseChange K).toAffine.Nonsingular a b :=
      (W.toAffine.baseChange_nonsingular K.val.injective a b).mp h
    exact ⟨Affine.Point.some a b h',rfl⟩
include hφ in

theorem divisionField_normal [Normal F L] {u v : L}
    (hQ : (W.baseChange L).toAffine.Nonsingular u v)
    (hP' : ∀ σ : (L ≃ₐ[F] L), act W σ (φ (Affine.Point.some u v hQ)) = φ (Affine.Point.some u v hQ))
    (ht : φ.ker ≤ rationalPoints W (IntermediateField.adjoin F {u,v})) :
    Normal F (IntermediateField.adjoin F {u,v}) := by
  let K := IntermediateField.adjoin F {u,v}
  let S := rationalPoints W K
  let R := Affine.Point.some u v hQ
  have hR : R∈S := (rationalPoints_some W hQ).mpr
    ⟨IntermediateField.subset_adjoin F _ (by simp), IntermediateField.subset_adjoin F _ (by simp)⟩
  apply IntermediateField.normal_iff_forall_map_le'.mpr
  intro σ
  have hd := ht (translation_mem W φ R hφ hP' σ)
  have hσ : act W σ R ∈ S := by simpa using S.add_mem hd hR
  have he := (rationalPoints_some W _).mp hσ
  rw [IntermediateField.adjoin_map,IntermediateField.adjoin_le_iff]
  rintro x ⟨y,hy,rfl⟩
  rcases hy with (rfl|hy)
  · exact he.1
  · obtain rfl := Set.mem_singleton_iff.mp hy
    exact he.2
end TunnellKummer
end

/- TunnellGaussianEnd -/
section
namespace TunnellGaussianEnd
variable {A : Type*} [AddCommGroup A]
def endo (I : A→+A) (a b : ℤ) : A→+A := a • AddMonoidHom.id _ + b • I
lemma endo_apply (I : A→+A) (a b : ℤ) (x:A) : endo I a b x=a•x+b•I x := rfl
theorem gaussian_kernel_annihilated (I : A→+A) (hi : ∀ x, I (I x)= -x) (a b : ℤ)
    {p : ℕ} (hab : a^2+b^2=(p:ℤ)) (r : ℕ) (x : A) (hx : (endo I a b)^[r] x=0) :
    p^r • x=0 := by
  let f := endo I a b
  let g := endo I a (-b)
  have hgf (y:A) : g (f y) = p • y := by
    simp only [g,f,endo_apply,map_add,map_zsmul,hi]
    rw [← natCast_zsmul y p,←hab]; module
  have hpow (m:ℕ) (y:A) : g^[m] (f^[m] y)=p^m • y := by
    induction m generalizing y with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply,ih,map_nsmul,hgf,smul_smul,pow_succ]
  have h := hpow r x
  change f^[r] x=0 at hx
  rw [hx,Function.iterate_fixed (map_zero g) r] at h
  exact h.symm
end TunnellGaussianEnd
end

/- TunnellGaussianBase -/
section
namespace TunnellGaussianEnd
open TunnellCoates TunnellKummer WeierstrassCurve
variable {K : Type*} [Field K] [DecidableEq K]
def quarterFun {W : WeierstrassCurve K} [W.IsElliptic] {n : K} (hW : W=E n)
    (i:K) (hi : i^2= -1) : W.toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some (-x) (i*y) (by
    subst W
    apply Affine.equation_iff_nonsingular.mp
    apply (E_equation _ _ _).mpr
    rw [mul_pow,hi,(E_equation _ _ _).mp h.1]; ring)
noncomputable def quarter {W : WeierstrassCurve K} [W.IsElliptic] {n : K} (hW : W=E n)
    (i:K) (hi:i^2 = -1) : W.toAffine.Point →+ W.toAffine.Point where
  toFun := quarterFun hW i hi
  map_zero' := rfl
  map_add' x y := by
    subst W
    have he : quarterFun (n:=n) rfl i hi = TunnellLocalCM.gaussianI n i hi := by funext P; cases P <;> rfl
    rw [he,map_add]
lemma quarter_sq {W : WeierstrassCurve K} [W.IsElliptic] {n:K} (hW : W=E n) (i:K) (hi:i^2= -1)
    (x : W.toAffine.Point) : quarter hW i hi (quarter hW i hi x)= -x := by
  subst W
  have he : quarter (n:=n) rfl i hi = TunnellLocalCM.gaussianI n i hi := by ext P; cases P <;> rfl
  rw [he]
  exact TunnellLocalCM.gaussianI_square n i hi x
variable {F L : Type*} [Field F] [Field L] [Algebra F L] [DecidableEq F] [DecidableEq L]
lemma base_E (n:F) : (E n).baseChange L=E (algebraMap F L n) := by
  ext <;> simp [WeierstrassCurve.baseChange,E]
noncomputable def baseI (n i:F) [(E n).IsElliptic] (hi:i^2= -1) :
    CurvePoints (E n) L →+ CurvePoints (E n) L := by
  letI : ((E n).baseChange L).IsElliptic := by change ((E n).map (algebraMap F L)).IsElliptic; infer_instance
  exact quarter (base_E (L:=L) n) (algebraMap F L i) (by simpa only [map_pow,map_neg,map_one] using congrArg (algebraMap F L) hi)
lemma act_baseI (n i:F) [(E n).IsElliptic] (hi:i^2= -1) (σ:L≃ₐ[F]L) (x:CurvePoints (E n) L) :
    baseI n i hi (act (E n) σ x)=act (E n) σ (baseI n i hi x) := by
  cases x with
  | zero => rfl
  | some x y h =>
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    constructor
    · exact (map_neg σ x).symm
    · change algebraMap F L i * σ y = σ ((algebraMap F L i)*y)
      rw [map_mul,σ.commutes]
end TunnellGaussianEnd
end

/- TunnellCMToricDivision -/
section
namespace TunnellCMToricDivision
open Complex LSG.Weierstrass LSG.LemniscateIndep TunnellCMLemniscate TunnellCMDistribution
open TunnellCoates TunnellGaussianEnd
noncomputable section
local instance (M : PeriodPair) : (curve M).IsElliptic := ⟨isUnit_iff_ne_zero.mpr (curve_Δ_ne_zero M)⟩
variable (n : ℕ) (hn : 0<n)
def rot := quarter (n := (n:ℂ)) (curve_eq n hn) I I_sq
lemma rot_exp (z : ℂ) : rot n hn (expE (twistPeriods n hn) z)=expE (twistPeriods n hn) (I*z) := by
  by_cases hz : z∈((twistPeriods n hn)).lattice
  · rw [expE_of_mem (twistPeriods n hn) hz,expE_of_mem (twistPeriods n hn) (I_mul_mem rfl rfl hz),map_zero]
  have hi : I*z ∉ ((twistPeriods n hn)).lattice := by
    intro h
    have e := I_mul_mem (a := realPeriod n) (L := (twistPeriods n hn)) rfl rfl h
    rw [← mul_assoc,I_mul_I,neg_one_mul] at e
    exact hz (neg_mem_iff.mp e)
  have hp := weierstrassP_I_mul (a := realPeriod n) (L := (twistPeriods n hn)) rfl rfl
  have d1 := (hasDerivP (twistPeriods n hn) hi).comp z ((hasDerivAt_id' z).const_mul I)
  have d2 := (hasDerivP (twistPeriods n hn) hz).neg
  have d2' : HasDerivAt (((twistPeriods n hn)).weierstrassP ∘ (fun w : ℂ => I*w)) (-((twistPeriods n hn)).derivWeierstrassP z) z := by
    apply d2.congr_of_eventuallyEq
    filter_upwards with w using hp w
  have ed := d1.unique d2'
  simp only [mul_one] at ed
  have ey : I*(((twistPeriods n hn)).derivWeierstrassP z/2)=((twistPeriods n hn)).derivWeierstrassP (I*z)/2 := by
    linear_combination I/2*ed - (((twistPeriods n hn)).derivWeierstrassP (I*z)/2)*I_sq
  rw [expE_of_notMem (twistPeriods n hn) hz,expE_of_notMem (twistPeriods n hn) hi]
  change WeierstrassCurve.Affine.Point.some _ _ _ = WeierstrassCurve.Affine.Point.some _ _ _
  exact some_eq_some (twistPeriods n hn) (hp z).symm ey
def action (a : GaussianInt) : AddMonoid.End (curveA (twistPeriods n hn)).Point :=
  a.re • AddMonoidHom.id _ + a.im • rot n hn
theorem action_exp (a : GaussianInt) (z : ℂ) :
    action n hn a (expE (twistPeriods n hn) z)=expE (twistPeriods n hn) ((a:ℂ)*z) := by
  change a.re • expE (twistPeriods n hn) z+a.im • rot n hn (expE (twistPeriods n hn) z)=_
  rw [rot_exp,← expE_intCast_mul,← expE_intCast_mul,← expE_add,GaussianInt.toComplex_def]
  congr 1
  ring
end
end TunnellCMToricDivision
end

/- TunnellCMGaussianCRT -/
section
namespace TunnellCMGaussianCRT
open TunnellGaussian
lemma coprime_conj {p : ℕ} (hp : p.Prime) (h2 : p≠2) {z : GaussianInt} (hn : z.norm.natAbs=p) :
    IsCoprime z (star z) := by
  apply (norm_prime hp hn).coprime_iff_not_dvd.mpr
  intro h
  have he : z+star z=((2*z.re:ℤ):GaussianInt) := by ext <;> simp [two_mul]
  have hd : z ∣ ((2*z.re:ℤ):GaussianInt) := he ▸ dvd_add (dvd_refl z) h
  obtain ⟨w,hw⟩ := hd
  have h := congrArg (fun a : GaussianInt => a.norm.natAbs) hw
  have e : (2*z.re.natAbs)^2=p*w.norm.natAbs := by
    have he : Zsqrtd.norm (2:GaussianInt)=4 := by decide
    simp [Zsqrtd.norm_intCast,Int.natAbs_mul,hn,he,sq] at h ⊢
    nlinarith
  have hpow := hp.dvd_of_dvd_pow (show p∣(2*z.re.natAbs)^2 from ⟨_,e⟩)
  have hdv : p∣z.re.natAbs := (hp.dvd_mul.mp hpow).resolve_left
    (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have hn' : z.re.natAbs^2+z.im.natAbs^2=p := by simpa [GaussianInt.natAbs_norm_eq,sq] using hn
  have hz : z.re.natAbs=0 := by
    by_contra hh
    have he := Nat.le_of_dvd (Nat.pos_of_ne_zero hh) hdv
    have hp2 := hp.two_le
    nlinarith [sq_nonneg (z.im.natAbs:ℤ),Nat.pow_le_pow_left he 2]
  rw [hz] at hn'
  simp at hn'
  exact Nat.Prime.not_prime_pow (by decide : 2≤2) (hn' ▸ hp)
lemma real_representative {a : GaussianInt} (hc : IsCoprime a (star a)) (b : GaussianInt) :
    ∃ k : ℤ, a∣(b-(k:GaussianInt)) := by
  obtain ⟨u,v,huv⟩ := hc
  let c := b*(v*star a)
  have hreal : ((2*c.re:ℤ):GaussianInt)=c+star c := by ext <;> simp [two_mul]
  refine ⟨2*c.re,?_⟩
  rw [hreal]
  have h1 : a∣(b-c) := by
    refine ⟨b*u,?_⟩
    dsimp [c]
    linear_combination -b*huv
  have h2 : a∣star c := by
    refine ⟨star v*star b,?_⟩
    simp [c,mul_comm,mul_left_comm,mul_assoc]
  simpa [sub_sub] using dvd_sub h1 h2
lemma int_annihilator {a : GaussianInt} (hc : IsCoprime a (star a)) (k : ℤ) :
    a∣(k:GaussianInt) ↔ a.norm∣k := by
  constructor
  · rintro ⟨v,hv⟩
    have hs : star a∣(k:GaussianInt) := ⟨star v,by simpa [mul_comm] using congrArg star hv⟩
    obtain ⟨w,hw⟩ := hc.mul_dvd ⟨v,hv⟩ hs
    rw [← Zsqrtd.norm_eq_mul_conj] at hw
    exact ⟨w.re,by simpa using congrArg Zsqrtd.re hw⟩
  · rintro ⟨l,rfl⟩
    rw [Int.cast_mul,Zsqrtd.norm_eq_mul_conj,mul_assoc]
    exact dvd_mul_right _ _
theorem prime_power_real {p : ℕ} (hp : p.Prime) (h2 : p≠2) {z : GaussianInt} (hn : z.norm.natAbs=p)
    (r : ℕ) : (∀ b : GaussianInt, ∃ k : ℤ, z^r ∣ b-k) ∧
      ∀ k : ℤ, z^r∣(k:GaussianInt) ↔ (p:ℤ)^r∣k := by
  have hc : IsCoprime (z^r) (star (z^r)) := by simpa using (coprime_conj hp h2 hn).pow (m := r) (n := r)
  refine ⟨real_representative hc,fun k => ?_⟩
  have en : (z^r).norm=z.norm^r := map_pow Zsqrtd.normMonoidHom z r
  rw [int_annihilator hc,en,← GaussianInt.abs_natCast_norm z,hn]
end TunnellCMGaussianCRT
end

/- TunnellCMTorsionOrder -/
section
namespace TunnellCMTorsionOrder
open Complex LSG.Weierstrass LSG.LemniscateIndep TunnellCMToricDivision TunnellCMLemniscate TunnellCoates
variable (n : ℕ) (hn : 0<n)
lemma zero_iff (z : ℂ) : expE (twistPeriods n hn) z=0 ↔ z∈((twistPeriods n hn)).lattice := by
  by_cases h : z∈((twistPeriods n hn)).lattice
  · simp [expE_of_mem (twistPeriods n hn) h,h]
  · simp [expE_of_notMem (twistPeriods n hn) h,h]
noncomputable def generator (a : GaussianInt) : (curveA (twistPeriods n hn)).Point := expE (twistPeriods n hn) ((realPeriod n:ℂ)/(a:ℂ))
lemma annihilator {a : GaussianInt} (ha : a≠0) (b : GaussianInt) :
    action n hn b (generator n hn a)=0 ↔ a∣b := by
  have ah : (a:ℂ)≠0 := fun e => ha (GaussianInt.toComplex_eq_zero.mp e)
  have oh : (realPeriod n:ℂ)≠0 := ofReal_ne_zero.mpr (realPeriod_pos (by exact_mod_cast hn)).ne'
  rw [generator,action_exp,zero_iff,mem_lattice_sq (a := realPeriod n) rfl rfl]
  constructor
  · rintro ⟨k,l,he⟩
    refine ⟨⟨k,l⟩,GaussianInt.toComplex_inj.mp ?_⟩
    rw [GaussianInt.toComplex_mul,GaussianInt.toComplex_def' k l]
    field_simp [ah] at he
    simpa only [mul_comm] using he.symm
  · rintro ⟨q,rfl⟩
    refine ⟨q.re,q.im,?_⟩
    rw [GaussianInt.toComplex_mul,GaussianInt.toComplex_def q]
    field_simp [ah]
    <;> ring
lemma add_action (b c : GaussianInt) (P : (curveA (twistPeriods n hn)).Point) :
    action n hn (b-c) P=action n hn b P-action n hn c P := by
  obtain ⟨z,rfl⟩ := TunnellCMTorus.exp_surjective (twistPeriods n hn) P
  rw [action_exp,action_exp,action_exp,GaussianInt.toComplex_sub,sub_mul,sub_eq_add_neg,expE_add,expE_neg]
  rfl
lemma int_action (k : ℤ) (P : (curveA (twistPeriods n hn)).Point) : action n hn (k:GaussianInt) P=k • P := by
  change ((k:GaussianInt).re) • P+((k:GaussianInt).im) • rot n hn P=k • P
  simp
lemma generator_orbit {a : GaussianInt} (ha : a≠0) (P : (curveA (twistPeriods n hn)).Point)
    (hp : action n hn a P=0) : ∃ b, action n hn b (generator n hn a)=P := by
  obtain ⟨z,rfl⟩ := TunnellCMTorus.exp_surjective (twistPeriods n hn) P
  rw [action_exp,zero_iff,mem_lattice_sq (a := realPeriod n) rfl rfl] at hp
  obtain ⟨k,l,h⟩ := hp
  refine ⟨⟨k,l⟩,?_⟩
  rw [generator,action_exp,GaussianInt.toComplex_def']
  congr 1
  have ah : (a:ℂ)≠0 := fun e => ha (GaussianInt.toComplex_eq_zero.mp e)
  field_simp [ah]
  linear_combination h
theorem split_generator {p : ℕ} (hp : p.Prime) (h2 : p≠2) {a : GaussianInt} (h : a.norm.natAbs=p)
    (r : ℕ) : ∃ T : (curveA (twistPeriods n hn)).Point, action n hn (a^r) T=0 ∧
      addOrderOf T=p^r ∧ ∀ P, action n hn (a^r) P=0 → ∃ k : ℤ, k • T=P := by
  have ha0 : a≠0 := by intro he; subst a; exact hp.ne_zero (by simpa using h.symm)
  have ha := pow_ne_zero r ha0
  let T := generator n hn (a^r)
  obtain ⟨hc,hd⟩ := TunnellCMGaussianCRT.prime_power_real hp h2 h r
  have hz (k : ℤ) : k • T=0 ↔ (p:ℤ)^r∣k := by rw [← int_action,annihilator n hn ha,hd]
  refine ⟨T,(annihilator n hn ha _).mpr dvd_rfl,?_,?_⟩
  · apply Nat.dvd_antisymm
    · rw [addOrderOf_dvd_iff_nsmul_eq_zero,← natCast_zsmul,hz,Nat.cast_pow]
    · have e := (hz (addOrderOf T)).mp (by simp)
      exact_mod_cast e
  · intro P hP
    obtain ⟨b,hb⟩ := generator_orbit n hn ha P hP
    obtain ⟨k,hk⟩ := hc b
    have he := (annihilator n hn ha _).mpr hk
    rw [add_action,sub_eq_zero,int_action] at he
    exact ⟨k,he.symm.trans hb⟩
end TunnellCMTorsionOrder
end

/- TunnellCMNormDistribution -/
section
namespace TunnellCMNormDistribution
open LSG.Weierstrass Complex Filter Set TunnellCMLemniscate TunnellCMDivisor
open TunnellCMToricDivision TunnellCMTorsionOrder TunnellCMEllipticUnit TunnellCMDistribution
noncomputable section
variable (n : ℕ) (hn : 0<n)
lemma cm_lattice (q:GaussianInt) {x:ℂ} (hx:x∈((twistPeriods n hn)).lattice) : (q:ℂ)*x∈((twistPeriods n hn)).lattice := by
  rw [← zero_iff,← action_exp,(zero_iff n hn x).mpr hx,map_zero]
end
end TunnellCMNormDistribution
end

/- TunnellCMCriticalTower -/
section
namespace TunnellCMCriticalTower
open Complex LSG.Weierstrass TunnellCMLemniscate TunnellCMNormDistribution TunnellCMDistribution
open TunnellCMCritical TunnellCMUnitTrace TunnellCMLSeries TunnellCMTraceDistribution TunnellCMUnitDistribution
noncomputable section
variable (n : ℕ) (hn : 0<n)
def parameter (q : GaussianInt) (r : ℕ) := ((twistPeriods n hn)).ω₁/(q : ℂ)^r
lemma parameter_torsion {p : ℕ} (q : GaussianInt) (h : q ≠ 0) (hq : q.norm.natAbs=p) (r : ℕ) :
    ((p^r : ℕ) : ℂ)*parameter n hn q r ∈ ((twistPeriods n hn)).lattice := by
  have h' := GaussianInt.toComplex_eq_zero.not.mpr h
  have e : (q : ℂ)*((star q : GaussianInt) : ℂ) = (p : ℂ) := by
    simpa only [map_mul,map_natCast,hq] using congrArg GaussianInt.toComplex (TunnellGaussian.norm_product q)
  have eqn : ((p^r : ℕ) : ℂ)*parameter n hn q r=(((star q)^r : GaussianInt) : ℂ)*((twistPeriods n hn)).ω₁ := by
    rw [parameter,map_pow,Nat.cast_pow,← e,mul_pow]
    field_simp
  rw [eqn]
  exact cm_lattice n hn _ ((twistPeriods n hn)).ω₁_mem_lattice
end
end TunnellCMCriticalTower
end

/- TunnellCMCriticalIntegers -/
section
namespace TunnellCMCriticalIntegers
open WeierstrassCurve WeierstrassCurve.Affine NumberField Complex LSG.Weierstrass
open TunnellCoates TunnellCMLemniscate TunnellCMDistribution TunnellCMEllipticUnit
open TunnellCMCritical TunnellCMUnitTrace TunnellCMLSeries TunnellCMModelUnit TunnellCMAbsoluteUnit
open TunnellCMNormDistribution TunnellCMAlgebraicUnits
open scoped NumberField
noncomputable section
variable (n : ℕ) (hn : 0<n)
lemma model_eq : curve (twistPeriods n hn) = E (n:ℂ) := curve_eq n hn
def uniformize : ℂ →+ (E (n:ℂ)).toAffine.Point :=
  (Point.equivOfEq (model_eq n hn)).toAddMonoidHom.comp (expHom (twistPeriods n hn))
lemma uniformize_apply (z : ℂ) : uniformize n hn z = Point.equivOfEq (model_eq n hn) (expE (twistPeriods n hn) z) := rfl
lemma x_uniformize (z : ℂ) : X (uniformize n hn z) = ((twistPeriods n hn)).weierstrassP z := by
  rw [uniformize_apply,x_equality]
  by_cases h : z ∈ ((twistPeriods n hn)).lattice
  · rw [expE_of_mem (twistPeriods n hn) h,((twistPeriods n hn)).weierstrassP_coe ⟨z,h⟩]; rfl
  · rw [expE_of_notMem (twistPeriods n hn) h]; rfl
lemma torsion_lift {z : ℂ} {m : ℕ} (hm : 0 < m) (h : (m:ℂ)*z ∈ ((twistPeriods n hn)).lattice) :
    ∃ P : (E (n:(algebraicClosure ℚ ℂ))).toAffine.Point, mapPoint (algebraicClosure ℚ ℂ) ℂ n P=uniformize n hn z := by
  apply lift_point
  · rw [x_uniformize]; exact wp_mem n hn hm h
  · by_cases h' : z ∈ ((twistPeriods n hn)).lattice
    · rw [uniformize_apply,expE_of_mem (twistPeriods n hn) h',map_zero]
      exact ((algebraicClosure ℚ ℂ)).zero_mem
    · rw [uniformize_apply,expE_of_notMem (twistPeriods n hn) h',Point.equivOfEq_some]
      exact y_mem n hn hm h h'
end
end TunnellCMCriticalIntegers
end

/- TunnellCMCriticalCoefficients -/
section
namespace TunnellCMCriticalCoefficients
open Complex LSG.Weierstrass WeierstrassCurve WeierstrassCurve.Affine NumberField
open TunnellCoates TunnellKummer TunnellCMDistribution TunnellCMLemniscate
open TunnellCMUnitTrace TunnellCMCritical TunnellCMLSeries TunnellCMCriticalCoordinates
open TunnellCMEllipticUnit TunnellCMCriticalIntegers TunnellCMModelUnit TunnellCMAbsoluteUnit
open TunnellCMAlgebraicUnits TunnellCMCoefficientNorm
open scoped Classical NumberField
noncomputable section
variable (K : Type*) [Field K] [CharZero K] [Algebra K (algebraicClosure ℚ ℂ)] [DecidableEq K]
variable (n : ℕ) (hn : 0<n)
def realize : CurvePoints (E (n:K)) (algebraicClosure ℚ ℂ) →+ (E (n:ℂ)).toAffine.Point :=
  (mapPoint (algebraicClosure ℚ ℂ) ℂ n).comp (Point.equivOfEq (eq_E K (algebraicClosure ℚ ℂ) n)).toAddMonoidHom
end
end TunnellCMCriticalCoefficients
end

/- TunnellCMTorsionField -/
section
namespace TunnellCMTorsionField
open TunnellCoates TunnellGaussianEnd TunnellKummer WeierstrassCurve
open LSG.Weierstrass TunnellCMToricDivision TunnellCMLemniscate Complex
noncomputable section
variable {F L : Type*} [Field F] [Field L] [Algebra F L] [DecidableEq F] [DecidableEq L]
def cm (n i:F) [(E n).IsElliptic] (hi:i^2= -1) (a : GaussianInt) :
    AddMonoid.End (CurvePoints (E n) L) := endo (baseI n i hi) a.re a.im
lemma cm_apply (n i:F) [(E n).IsElliptic] (hi:i^2= -1) (a : GaussianInt) (P : CurvePoints (E n) L) :
    cm n i hi a P=a.re • P+a.im • baseI n i hi P := rfl
lemma cm_comm (n i:F) [(E n).IsElliptic] (hi:i^2= -1) (a b : GaussianInt)
    (P : CurvePoints (E n) L) : cm n i hi a (cm n i hi b P) = cm n i hi b (cm n i hi a P) := by
  simp only [cm_apply,map_add,map_zsmul]
  module
lemma cm_act (n i:F) [(E n).IsElliptic] (hi:i^2= -1) (a : GaussianInt)
    (σ : L ≃ₐ[F] L) (P : CurvePoints (E n) L) :
    cm n i hi a (act (E n) σ P)=act (E n) σ (cm n i hi a P) := by
  simp [cm_apply,map_add,map_zsmul,act_baseI]
lemma cm_map {L' : Type*} [Field L'] [DecidableEq L'] [Algebra F L'] (f : L →ₐ[F] L')
    (n i : F) [(E n).IsElliptic] (hi:i^2= -1) (a : GaussianInt) (P : CurvePoints (E n) L) :
    (Affine.Point.map (W' := (E n).toAffine) f) (cm n i hi a P) =
    cm n i hi a (Affine.Point.map (W' := (E n).toAffine) f P) := by
  have ei : (Affine.Point.map (W' := (E n).toAffine) f) (baseI n i hi P) =
      baseI n i hi (Affine.Point.map (W' := (E n).toAffine) f P) := by
    cases P with
    | zero => rfl
    | some x y h =>
      change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
      rw [Affine.Point.some.injEq]
      exact ⟨map_neg f _,by simp only [map_mul,f.commutes]⟩
  simp only [cm_apply,map_add,map_zsmul,ei]
def coordField (W : WeierstrassCurve F) : CurvePoints W L → IntermediateField F L
  | .zero => ⊥
  | .some x y _ => IntermediateField.adjoin F {x,y}
lemma point_rational (W : WeierstrassCurve F) (P : CurvePoints W L) :
    P ∈ rationalPoints W (coordField W P) := by
  cases P with
  | zero => exact (rationalPoints W _).zero_mem
  | some x y h =>
    exact (rationalPoints_some W h).mpr
      ⟨IntermediateField.subset_adjoin F _ (by simp),IntermediateField.subset_adjoin F _ (by simp)⟩
theorem abelian_of_cyclic [Normal F L] [CharZero F] (n i:F) [(E n).IsElliptic]
    (hi:i^2= -1) (a : GaussianInt) (T : CurvePoints (E n) L) (hT : cm n i hi a T=0)
    (hgen : ∀ P, cm n i hi a P=0 → ∃ b, cm n i hi b T=P) :
    IsAbelianGalois F (coordField (E n) T) := by
  let W := E n
  let K := coordField W T
  have ht : (cm n i hi a).ker ≤ rationalPoints W K := by
    intro P hp
    obtain ⟨b,rfl⟩ := hgen P hp
    obtain ⟨R,hR⟩ := point_rational W T
    exact ⟨cm n i hi b R,by rw [cm_map,hR]⟩
  have hn : Normal F K := by
    cases T with
    | zero => exact inferInstanceAs (Normal F (⊥ : IntermediateField F L))
    | some x y h =>
      apply divisionField_normal W (cm n i hi a) (cm_act n i hi a) h _ ht
      intro σ
      change act (E n) σ (cm n i hi a _) = cm n i hi a _
      rw [hT,map_zero]
  have hg : IsGalois F K := ⟨⟩
  have hfix (σ τ : Gal(L/F)) : act W (σ*τ) T=act W (τ*σ) T := by
    obtain ⟨b,hb⟩ := hgen (act W σ T) (by rw [cm_act,hT,map_zero])
    obtain ⟨c,hc⟩ := hgen (act W τ T) (by rw [cm_act,hT,map_zero])
    rw [act_mul,act_mul,← hc,← hb,← cm_act,← cm_act,← hc,← hb,cm_comm]
  refine { is_comm.comm := ?_ }
  intro σ τ
  obtain ⟨s,rfl⟩ := AlgEquiv.restrictNormalHom_surjective L σ
  obtain ⟨t,rfl⟩ := AlgEquiv.restrictNormalHom_surjective L τ
  rw [← map_mul,← map_mul]
  ext z
  rw [AlgEquiv.restrictNormalHom_apply,AlgEquiv.restrictNormalHom_apply]
  have hz := z.property
  change z.val∈coordField W T at hz
  have he := hfix s t
  cases T with
  | zero =>
    obtain ⟨k,hk⟩ := IntermediateField.mem_bot.mp hz
    rw [← hk]; simp
  | some x y h =>
    have hxy := Affine.Point.some.inj he
    change z.val∈IntermediateField.adjoin F {x,y} at hz
    generalize z.val = v at *
    induction hz using IntermediateField.adjoin_induction with
    | mem u hu =>
      rcases hu with (rfl|hu)
      · exact hxy.1
      · obtain rfl := Set.mem_singleton_iff.mp hu; exact hxy.2
    | algebraMap k => simp
    | add _ _ _ _ h1 h2 => simp only [map_add,h1,h2]
    | mul _ _ _ _ h1 h2 => simp only [map_mul,h1,h2]
    | inv _ _ hh => simp only [map_inv₀,hh]
end
end TunnellCMTorsionField
end

/- TunnellCMAlgebraicKernel -/
section
namespace TunnellCMAlgebraicKernel
open Complex LSG.Weierstrass WeierstrassCurve WeierstrassCurve.Affine
open TunnellCoates TunnellKummer TunnellCMCriticalCoefficients TunnellCMAbsoluteUnit
open TunnellCMCriticalIntegers TunnellCMLemniscate TunnellCMToricDivision
open TunnellCMNormDistribution TunnellCMTorsionField TunnellGaussianEnd
open scoped Classical
noncomputable section
variable (K : Type*) [Field K] [CharZero K] [Algebra K (algebraicClosure ℚ ℂ)] [DecidableEq K]
variable (n : ℕ) (hn : 0<n)
def toric : CurvePoints (E (n:K)) (algebraicClosure ℚ ℂ) →+ (curve (twistPeriods n hn)).toAffine.Point :=
  (Point.equivOfEq (model_eq n hn)).symm.toAddMonoidHom.comp (realize K n)
theorem toric_inj : Function.Injective (toric K n hn) :=
  (Point.equivOfEq _).symm.injective.comp ((mapPoint_injective (algebraicClosure ℚ ℂ) ℂ n).comp (Point.equivOfEq _).injective)
variable [(E (n:K)).IsElliptic] (i : K) (hi : i^2= -1) (hiC : ((algebraMap K (algebraicClosure ℚ ℂ) i:(algebraicClosure ℚ ℂ)):ℂ)=I)
lemma symm_curve {A : Type*} [Field A] [DecidableEq A] {V V' : WeierstrassCurve A} (h : V=V') :
    (Point.equivOfEq h).symm=Point.equivOfEq h.symm := by cases h; rfl
include hiC in
theorem toric_gaussian (q : GaussianInt) (P : CurvePoints (E (n:K)) (algebraicClosure ℚ ℂ)) :
    toric K n hn ((cm (L := (algebraicClosure ℚ ℂ)) (n:K) i hi) q P)=action n hn q (toric K n hn P) := by
  have eqI : toric K n hn (baseI (n:K) i hi P)=rot n hn (toric K n hn P) := by
    cases P with
    | zero =>
      change toric K n hn (baseI (n:K) i hi 0)=rot n hn (toric K n hn 0)
      simp only [map_zero]
    | some x y h =>
      obtain ⟨h',eh⟩ : ∃ h', baseI (n:K) i hi (Point.some x y h)=Point.some (-x) (algebraMap K (algebraicClosure ℚ ℂ) i*y) h' :=
        ⟨_,rfl⟩
      simp only [eh,toric,realize,mapPoint,TunnellCMGlobalModelUnit.pointMap,AddMonoidHom.comp_apply,
        AddEquiv.coe_toAddMonoidHom,symm_curve,Point.equivOfEq_some,Point.map_some]
      change Point.some ((-(x:(algebraicClosure ℚ ℂ)):(algebraicClosure ℚ ℂ)):ℂ) (((algebraMap K (algebraicClosure ℚ ℂ) i)*y:(algebraicClosure ℚ ℂ)):ℂ) _ =
        Point.some (-(x:ℂ)) (I*(y:ℂ)) _
      exact some_eq_some (twistPeriods n hn) rfl (congrArg (·*(y:ℂ)) hiC)
  rw [cm_apply,map_add,map_zsmul,map_zsmul,eqI]
  rfl
end
end TunnellCMAlgebraicKernel
end

/- TunnellLocalTorsionCoords -/
section
namespace TunnellLocalTorsionCoords
open TunnellCMTranscendental Polynomial
open WeierstrassCurve.Affine (Point)
open LSG.Weierstrass
noncomputable section
variable {C:Type} [Field C] [CharZero C] [IsAlgClosed C]
local instance : DecidableEq K := Classical.decEq _
local instance : DecidableEq C := Classical.decEq _
lemma specialize {x : C} (hx : Transcendental ℚ x) : ∃ φ : K →ₐ[ℚ] C, φ Xgeneric=x := by
  let h : F →ₐ[ℚ] C := IsFractionRing.liftAlgHom (transcendental_iff_injective.mp hx)
  obtain ⟨φ,hφ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := ℚ) (L := F)
    (E := K) (M := C) h
  refine ⟨φ,?_⟩
  change φ.domRestrict F RatFunc.X = x
  change φ.domRestrict F = h at hφ
  rw [hφ,← RatFunc.algebraMap_X]
  simp only [h,IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
  exact aeval_X x
lemma generic_killed_iff (n a : ℕ) [NeZero n] {x y : C} (hx : Transcendental ℚ x)
    (h : ((E n).baseChange C).toAffine.Nonsingular x y) :
    a • genericPoint n = 0 ↔ a • (Point.some x y h) = 0 := by
  classical
  obtain ⟨φ,hφ⟩ := specialize hx
  let m := Point.map (W' := (E n).toAffine) φ
  have he : a • genericPoint n=0 ↔ a • m (genericPoint n)=0 := by
    rw [← map_nsmul,← map_zero m]
    exact (Point.map_injective (W' := (E n).toAffine) φ).eq_iff.symm
  rw [he]
  have e := (Point.X_eq_iff (h₁ := (((E n).toAffine.baseChange_nonsingular φ.injective ..).mpr
    (generic_nonsingular n))) (h₂ := h)).mp hφ
  change m (genericPoint n)=Point.some x y h ∨ m (genericPoint n)= -Point.some x y h at e
  rcases e with e|e
  · rw [e]
  · rw [e,smul_neg,neg_eq_zero]
lemma generic_not_killed (n a:ℕ) (hn:0<n) (ha:0<a) [NeZero n] : a • genericPoint n≠0 := by
  classical
  let M := TunnellCMLemniscate.twistPeriods n hn
  have eqM : (E n).baseChange ℂ = curve M := (model n ℂ).trans (TunnellCMLemniscate.curve_eq n hn).symm
  obtain ⟨z,hz,haz,hx⟩ := generic_analytic_point M a ha
  intro he
  have h := @TunnellCMTranscendental.generic_killed_iff n a _
  rw [eqM] at h
  have hh := (h hx (nonsingular_weierstrassP M hz)).mp he
  rw [← expE_of_notMem M hz,analytic_killed] at hh
  exact haz hh
theorem algebraic_x {M:Type} [Field M] [CharZero M] [DecidableEq M] (n a:ℕ) (hn:0<n) (ha:0<a)
    {x y:M} (h:((E n).baseChange M).toAffine.Nonsingular x y) (ht:a • Point.some x y h=0) : IsAlgebraic ℚ x := by
  classical
  letI : NeZero n := ⟨hn.ne'⟩
  let B := AlgebraicClosure M
  let e := IsScalarTower.toAlgHom ℚ M B
  have hh := (((E n).toAffine.baseChange_nonsingular e.injective ..).mpr h)
  have hm : a • Point.some (e x) (e y) hh=0 := by
    have hmap := congrArg (Point.map (W':=(E n).toAffine) e) ht
    rwa [map_nsmul,map_zero] at hmap
  by_contra hx
  have hhx : Transcendental ℚ (e x) := fun he => hx ((isAlgebraic_algHom_iff e e.injective).mp he)
  exact generic_not_killed n a hn ha ((generic_killed_iff n a hhx hh).mpr hm)
end
end TunnellLocalTorsionCoords
end

/- TunnellCMDivisionExtension -/
section
namespace TunnellCMDivisionExtension
open Complex LSG.Weierstrass TunnellCMLemniscate TunnellCMToricDivision TunnellCMTorsionField
open WeierstrassCurve TunnellCoates TunnellKummer TunnellGaussianEnd
noncomputable section
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] [Algebra F ℂ]
lemma rational_kernel (n : ℕ) (hn : 0<n) [(E (n:F)).IsElliptic] (i : F) (hi : i^2 = -1)
    (a : GaussianInt) (ha : a≠0) (P : CurvePoints (E (n:F)) ℂ) (hp : cm (n:F) i hi a P=0) :
    P ∈ rationalPoints (E (n:F)) (algebraicClosure F ℂ) := by
  let m := a.re.natAbs^2+a.im.natAbs^2
  have hpos : 0 < m := by
    by_contra! h
    have h1 : a.re.natAbs^2=0 := by dsimp [m] at h; omega
    have h2 : a.im.natAbs^2=0 := by dsimp [m] at h; omega
    exact ha (Zsqrtd.ext (by simpa using h1) (by simpa using h2))
  let J := baseI (L := ℂ) (n:F) i hi
  have hJ : ∀ x, J (J x)= -x := by
    intro x
    letI : ((E (n:F)).baseChange ℂ).IsElliptic := inferInstanceAs (((E (n:F)).map (algebraMap F ℂ)).IsElliptic)
    exact quarter_sq (base_E (n:F)) _ _ x
  have hnorm : a.re^2+a.im^2=(m:ℤ) := by
    dsimp [m]
    push_cast
    simp [sq,Int.natAbs_mul_self']
  have h := gaussian_kernel_annihilated J hJ a.re a.im hnorm 1 P (by rw [Function.iterate_one]; exact hp)
  rw [pow_one] at h
  cases P with
  | zero => exact (rationalPoints _ _).zero_mem
  | some x y he =>
    apply (rationalPoints_some _ he).mpr
    have hw : (E (n:F)).baseChange ℂ=(TunnellCMTranscendental.E n).baseChange ℂ := by
      rw [base_E,map_natCast,TunnellCMTranscendental.model]
    have hx : IsAlgebraic ℚ x := by
      apply TunnellCMTranscendental.torsion_x_algebraic n m hn hpos
      rw [← hw]
      exact ⟨y,he,h⟩
    have hy : y^2=x^3-(n:ℂ)^2*x := by
      have hh := he.1
      rw [base_E,map_natCast] at hh
      exact (E_equation _ _ _).mp hh
    have hx' := mem_algebraicClosure_iff.mpr (hx.tower_top F)
    let B := algebraicClosure F ℂ
    refine ⟨hx', mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (n := 2) (by decide) ?_)⟩
    rw [hy]
    exact mem_algebraicClosure_iff.mp (B.sub_mem (B.pow_mem hx' (3:ℕ)) (B.mul_mem (B.pow_mem (B.natCast_mem n) (2:ℕ)) hx'))
end
end TunnellCMDivisionExtension
end

/- TunnellCMTorsionDegree -/
section
namespace TunnellCMTorsionDegree
open TunnellCoates TunnellKummer TunnellGaussianEnd TunnellCMTorsionField TunnellCMDivisionExtension
open WeierstrassCurve Complex LSG.Weierstrass TunnellCMLemniscate TunnellCMToricDivision
noncomputable section
variable {F L : Type*} [Field F] [Field L] [Algebra F L] [DecidableEq F] [DecidableEq L]
lemma restrict_eq (W : WeierstrassCurve F) (T : CurvePoints W L) [Normal F (coordField W T)]
    (s t : Gal(L/F)) (h : act W s T=act W t T) :
    AlgEquiv.restrictNormalHom (coordField W T) s=AlgEquiv.restrictNormalHom (coordField W T) t := by
  ext z
  rw [AlgEquiv.restrictNormalHom_apply,AlgEquiv.restrictNormalHom_apply]
  have hz := z.property
  cases T with
  | zero =>
    obtain ⟨k,hk⟩ := IntermediateField.mem_bot.mp hz
    rw [← hk]; simp
  | some x y he =>
    have hxy := Affine.Point.some.inj h
    change z.val∈IntermediateField.adjoin F {x,y} at hz
    generalize z.val = v at *
    induction hz using IntermediateField.adjoin_induction with
    | mem u hu =>
      rcases hu with (rfl|hu)
      · exact hxy.1
      · obtain rfl := Set.mem_singleton_iff.mp hu; exact hxy.2
    | algebraMap k => simp
    | add _ _ _ _ h1 h2 => simp only [map_add,h1,h2]
    | mul _ _ _ _ h1 h2 => simp only [map_mul,h1,h2]
    | inv _ _ hh => simp only [map_inv₀,hh]
theorem degree_bound [Normal F L] (W : WeierstrassCurve F) (T : CurvePoints W L)
    [FiniteDimensional F (coordField W T)] [IsGalois F (coordField W T)]
    {m : ℕ} (hm : 0 < m) (hord : addOrderOf T=m)
    (h : ∀ σ : Gal(L/F), ∃ k : ℤ, k • T=act W σ T) :
    Module.finrank F (coordField W T) ≤ m.totient := by
  classical
  let K := coordField W T
  let H := AddSubgroup.zmultiples T
  have hcard : Nat.card H=m := (Nat.card_zmultiples T).trans hord
  letI : Finite H := Nat.finite_of_card_ne_zero (hcard.trans_ne hm.ne')
  letI : Fintype H := Fintype.ofFinite _
  let lift (σ : Gal(K/F)) := (AlgEquiv.restrictNormalHom_surjective L σ).choose
  have spec (σ : Gal(K/F)) : AlgEquiv.restrictNormalHom K (lift σ)=σ :=
    (AlgEquiv.restrictNormalHom_surjective L σ).choose_spec
  let eval (σ : Gal(K/F)) : H := ⟨act W (lift σ) T,AddSubgroup.mem_zmultiples_iff.mpr (h _)⟩
  have he (σ : Gal(K/F)) : addOrderOf (eval σ)=m := by
    have hie := Affine.Point.map_injective (W' := W.toAffine) (lift σ).toAlgHom
    rw [← addOrderOf_injective H.subtype Subtype.val_injective]
    change addOrderOf (act W (lift σ) T)=m
    exact (addOrderOf_injective (act W (lift σ)) hie T).trans hord
  let S := Finset.univ.filter (fun x : H => addOrderOf x=m)
  let f (σ : Gal(K/F)) : S := ⟨eval σ,Finset.mem_filter.mpr ⟨Finset.mem_univ _, he σ⟩⟩
  have hf : Function.Injective f := by
    intro s t hst
    have e := congrArg (fun x : S => x.val.val) hst
    exact (spec s).symm.trans ((restrict_eq W T _ _ e).trans (spec t))
  have hle := Nat.card_le_card_of_injective _ hf
  have hc : S.card=m.totient := IsAddCyclic.card_addOrderOf_eq_totient
    (show m∣Fintype.card H by rw [← Nat.card_eq_fintype_card,hcard])
  rw [← IsGalois.card_aut_eq_finrank F K]
  simpa only [Nat.card_eq_fintype_card (α := S),Fintype.card_coe,hc] using hle
lemma split_on_model {W : WeierstrassCurve ℂ} [W.IsElliptic] (n : ℕ) (hn : 0<n)
    (e : W=E (n:ℂ)) {p : ℕ} (hp : p.Prime) (h2 : p≠2) {a : GaussianInt}
    (ha : a.norm.natAbs=p) (r : ℕ) : ∃ T : W.toAffine.Point,
      endo (quarter e I I_sq) (a^r).re (a^r).im T=0 ∧ addOrderOf T=p^r ∧
      ∀ P, endo (quarter e I I_sq) (a^r).re (a^r).im P=0 → ∃ k : ℤ, k • T=P := by
  have e' : W=curve (twistPeriods n hn) := e.trans (curve_eq n hn).symm
  cases e'
  exact TunnellCMTorsionOrder.split_generator n hn hp h2 ha r
theorem split_field [CharZero F] [Algebra F ℂ] (n : ℕ) (hn : 0<n) [(E (n:F)).IsElliptic]
    (i : F) (hi : i^2= -1) (hI : algebraMap F ℂ i=I) {p : ℕ} (hp : p.Prime)
    (h2 : p≠2) {a : GaussianInt} (ha : a.norm.natAbs=p) (r : ℕ) :
    ∃ T : CurvePoints (E (n:F)) (algebraicClosure F ℂ),
      cm (n:F) i hi (a^r) T=0 ∧ addOrderOf T=p^r ∧
      (∀ P, cm (n:F) i hi (a^r) P=0 → ∃ k : ℤ, k • T=P) ∧
      IsAbelianGalois F (coordField (E (n:F)) T) ∧
      FiniteDimensional F (coordField (E (n:F)) T) ∧
      Module.finrank F (coordField (E (n:F)) T)≤(p^r).totient := by
  classical
  let A := algebraicClosure F ℂ
  let W := E (n:F)
  let f := Affine.Point.map (W' := W.toAffine) A.val
  have hf := Affine.Point.map_injective (W' := W.toAffine) A.val
  have hW : W.baseChange ℂ=E (n:ℂ) := by dsimp [W]; rw [base_E,map_natCast]
  letI : (W.baseChange ℂ).IsElliptic := inferInstanceAs ((W.map (algebraMap F ℂ)).IsElliptic)
  have he : baseI (L := ℂ) (n:F) i hi=quarter hW I I_sq := by
    ext P
    cases P with
    | zero => rfl
    | some x y hh =>
      change Affine.Point.some _ _ _=Affine.Point.some _ _ _
      rw [Affine.Point.some.injEq]
      exact ⟨rfl,congrArg (·*y) hI⟩
  obtain ⟨T,hT,ho,ht⟩ := split_on_model n hn hW hp h2 ha r
  rw [← he] at hT ht
  have ha0 : a≠0 := by intro h; subst a; exact hp.ne_zero (by simpa using ha.symm)
  obtain ⟨U,hU⟩ := rational_kernel n hn i hi (a^r) (pow_ne_zero r ha0) T hT
  have u0 : cm (n:F) i hi (a^r) U=0 := hf (by rw [cm_map,hU]; exact hT.trans (map_zero _).symm)
  have uo : addOrderOf U=p^r := by rw [← addOrderOf_injective _ hf U,hU,ho]
  have ug (P : CurvePoints W A) (hP : cm (n:F) i hi (a^r) P=0) : ∃ k : ℤ, k • U=P := by
    have hh : cm (n:F) i hi (a^r) (f P)=0 := by
      change cm (n:F) i hi (a^r) (Affine.Point.map A.val P)=0
      rw [← cm_map,hP,map_zero]
    obtain ⟨k,hk⟩ := ht (f P) hh
    refine ⟨k,hf ?_⟩
    rw [map_zsmul,hU]
    exact hk
  let K := coordField W U
  have hg : IsAbelianGalois F K := abelian_of_cyclic (n:F) i hi (a^r) U u0 (by
    intro P hP
    obtain ⟨k,rfl⟩ := ug P hP
    exact ⟨(k:GaussianInt),by simp only [cm_apply,Zsqrtd.re_intCast,Zsqrtd.im_intCast,zero_zsmul,add_zero]⟩)
  have hfin : FiniteDimensional F K := by
    cases U with
    | zero => exact inferInstanceAs (FiniteDimensional F (⊥ : IntermediateField F A))
    | some x y hh =>
      change FiniteDimensional F (IntermediateField.adjoin F ({x,y}:Set A))
      exact IntermediateField.finiteDimensional_adjoin (fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral)
  refine ⟨U,u0,uo,ug,hg,hfin,degree_bound W U (pow_pos hp.pos r) uo ?_⟩
  intro σ
  apply ug
  rw [cm_act,u0,map_zero]
end
end TunnellCMTorsionDegree
end

/- TunnellLocalCMCoordDegree -/
section
namespace TunnellLocalCMCoordDegree
open TunnellCoates TunnellKummer TunnellGaussianEnd TunnellCMTorsionField WeierstrassCurve
noncomputable section
variable {F L B:Type} [Field F] [Field L] [Field B] [Algebra F L] [Algebra F B]
    [DecidableEq F] [DecidableEq L] [DecidableEq B]
lemma coord_map (W : WeierstrassCurve F) (e:L→ₐ[F]B) (P:CurvePoints W L) :
    (coordField W P).map e = coordField W (Affine.Point.map (W':=W.toAffine) e P) := by
  cases P with
  | zero => change (⊥:IntermediateField F L).map e=⊥; simp
  | some x y h =>
    change (IntermediateField.adjoin F {x,y}).map e=IntermediateField.adjoin F {e x,e y}
    rw [IntermediateField.adjoin_map,Set.image_insert_eq,Set.image_singleton]
lemma coord_le (W:WeierstrassCurve F) {P:CurvePoints W L} {A:IntermediateField F L}
    (hp:P∈rationalPoints W A) : coordField W P ≤ A := by
  cases P with
  | zero => exact bot_le
  | some x y h =>
    obtain ⟨hx,hy⟩ := (rationalPoints_some W h).mp hp
    apply IntermediateField.adjoin_le_iff.mpr
    rintro z (rfl|hh)
    · exact hx
    · exact (Set.mem_singleton_iff.mp hh) ▸ hy
lemma finite_coord [CharZero F] (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (P:CurvePoints (E (n:F)) L) (ht:m • P=0) : FiniteDimensional F (coordField (E (n:F)) P) := by
  classical
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  cases P with
  | zero => exact inferInstanceAs (FiniteDimensional F (⊥:IntermediateField F L))
  | some x y h =>
    have hW : (E (n:F)).baseChange L=(TunnellCMTranscendental.E n).baseChange L := by
      rw [base_E,map_natCast,TunnellCMTranscendental.model]
    have hx : IsAlgebraic ℚ x := by
      have he : ∃ y, ∃ h' : ((E (n:F)).baseChange L).toAffine.Nonsingular x y, m • Affine.Point.some x y h'=0 := ⟨y,h,ht⟩
      rw [hW] at he
      obtain ⟨_,h',ht'⟩ := he
      exact TunnellLocalTorsionCoords.algebraic_x n m hn hm h' ht'
    have hy : y^2=x^3-(n:L)^2*x := by
      have e := h.1
      rw [base_E,map_natCast] at e
      exact (E_equation _ _ _).mp e
    let B := algebraicClosure F L
    have hx' : x∈B := mem_algebraicClosure_iff.mpr (hx.tower_top F)
    have hy' : IsAlgebraic F y := by
      apply IsAlgebraic.of_pow (n:=2) (by decide)
      rw [hy]
      exact mem_algebraicClosure_iff.mp (B.sub_mem (B.toSubalgebra.pow_mem hx' (3:ℕ)) (B.mul_mem (B.toSubalgebra.pow_mem (B.natCast_mem n) (2:ℕ)) hx'))
    change FiniteDimensional F (IntermediateField.adjoin F {x,y})
    apply IntermediateField.finiteDimensional_adjoin
    rintro z (rfl|h)
    · exact (hx.tower_top F).isIntegral
    · exact (Set.mem_singleton_iff.mp h) ▸ hy'.isIntegral
lemma endo_iterate {G:Type*} [AddCommGroup G] (I:G→+G) (hi:∀x,I (I x)= -x)
    (c:GaussianInt) (r:ℕ) (P:G) :
    (endo I c.re c.im)^[r] P=endo I (c^r).re (c^r).im P := by
  induction r with
  | zero => simp [endo_apply]
  | succ r ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ]
    simp only [endo_apply,Zsqrtd.re_mul,Zsqrtd.im_mul,map_add,map_zsmul,hi]
    module
theorem embeds_division_field [CharZero F] [Algebra F ℂ] (n : ℕ) (hn : 0<n) [(E (n:F)).IsElliptic]
    (i:F) (hi:i^2= -1) (hI:algebraMap F ℂ i=Complex.I) {p : ℕ} (hp:p.Prime)
    (h2:p≠2) {a:GaussianInt} (ha:a.norm.natAbs=p) (r:ℕ)
    (P:CurvePoints (E (n:F)) L) (hk:cm (n:F) i hi (a^r) P=0)
    [FiniteDimensional F (coordField (E (n:F)) P)] :
    ∃ T : CurvePoints (E (n:F)) (algebraicClosure F ℂ),
      cm (n:F) i hi (a^r) T=0 ∧ addOrderOf T=p^r ∧
      IsAbelianGalois F (coordField (E (n:F)) T) ∧
      FiniteDimensional F (coordField (E (n:F)) T) ∧
      Module.finrank F (coordField (E (n:F)) T)≤(p^r).totient ∧
      Nonempty ((coordField (E (n:F)) P) →ₐ[F] (coordField (E (n:F)) T)) := by
  classical
  let W := E (n:F)
  let A := algebraicClosure F ℂ
  let D := coordField W P
  haveI : FiniteDimensional F D := inferInstanceAs (FiniteDimensional F (coordField (E (n:F)) P))
  let e : D→ₐ[F] ℂ := IsAlgClosed.lift
  let f : D→ₐ[F] A := e.codRestrict (algebraicClosure F ℂ).toSubalgebra (fun d =>
    mem_algebraicClosure_iff.mpr ((isAlgebraic_algHom_iff e e.injective).mpr (Algebra.IsAlgebraic.isAlgebraic d)))
  obtain ⟨Q,hQ⟩ := point_rational W P
  change (Affine.Point.map (W':=W.toAffine) D.val) Q=P at hQ
  have he : coordField W Q=⊤ := by
    apply IntermediateField.map_injective D.val
    rw [coord_map,hQ]
    rw [←AlgHom.fieldRange_eq_map,IntermediateField.fieldRange_val]
  let Q' := (Affine.Point.map (W':=W.toAffine) f) Q
  have hkQ : cm (n:F) i hi (a^r) Q=0 := by
    apply Affine.Point.map_injective (W':=W.toAffine) D.val
    rw [cm_map,hQ,hk,map_zero]
  have hk' : cm (n:F) i hi (a^r) Q'=0 := by dsimp [Q']; rw [←cm_map,hkQ,map_zero]
  obtain ⟨T,hT,ho,hgen,hg,hf,hd⟩ := TunnellCMTorsionDegree.split_field n hn i hi hI hp h2 ha r
  obtain ⟨z,hz⟩ := hgen Q' hk'
  have hsub : coordField W Q' ≤ coordField W T := coord_le W (hz ▸ (rationalPoints W _).zsmul_mem (point_rational W T) z)
  have htop : (⊤:IntermediateField F D).map f = coordField W Q' := by rw [←he,coord_map]
  have hfr : f.fieldRange ≤ coordField W T := (by rw [AlgHom.fieldRange_eq_map,htop]; exact hsub)
  exact ⟨T,hT,ho,hg,hf,hd,⟨f.codRestrict _ (fun d => hfr ⟨d,rfl⟩)⟩⟩
end
end TunnellLocalCMCoordDegree
end

/- TunnellCMCoherentPoints -/
section
namespace TunnellCMCoherentPoints
open Complex LSG.Weierstrass WeierstrassCurve WeierstrassCurve.Affine
open TunnellCoates TunnellKummer TunnellCMCriticalCoefficients TunnellCMAlgebraicKernel
open TunnellCMCriticalIntegers TunnellCMAbsoluteUnit TunnellCMLemniscate TunnellCMToricDivision
open TunnellCMNormDistribution TunnellCMTorsionOrder TunnellCMTorsionField TunnellGaussianEnd
open scoped Classical
noncomputable section
variable (K : Type*) [Field K] [CharZero K] [Algebra K (algebraicClosure ℚ ℂ)] [DecidableEq K]
variable (n : ℕ) (hn : 0<n)
variable {p : ℕ} (hp : p.Prime) (q : GaussianInt) (hq : q.norm.natAbs=p)
include hp hq in
lemma exists_point (r : ℕ) : ∃ P : CurvePoints (E (n:K)) (algebraicClosure ℚ ℂ),
    toric K n hn P=generator n hn (q^r) := by
  have hq0 : q≠0 := by rintro rfl; exact hp.ne_zero (by simpa using hq.symm)
  have ht := TunnellCMCriticalTower.parameter_torsion n hn q hq0 hq r
  obtain ⟨U,hU⟩ := torsion_lift n hn (pow_pos hp.pos r) ht
  let P := (Point.equivOfEq (eq_E K (algebraicClosure ℚ ℂ) n)).symm U
  refine ⟨P,?_⟩
  change (Point.equivOfEq _).symm (mapPoint (algebraicClosure ℚ ℂ) ℂ n ((Point.equivOfEq _) ((Point.equivOfEq _).symm U)))=_
  rw [AddEquiv.apply_symm_apply,hU,uniformize_apply,AddEquiv.symm_apply_apply]
  simp only [generator,TunnellCMCriticalTower.parameter,map_pow]
  rfl
def primitive (r : ℕ) := (exists_point K n hn hp q hq r).choose
lemma toric_primitive (r : ℕ) : toric K n hn (primitive K n hn hp q hq r)=generator n hn (q^r) :=
  (exists_point K n hn hp q hq r).choose_spec
variable [(E (n:K)).IsElliptic] (i : K) (hi : i^2= -1) (hiC : ((algebraMap K (algebraicClosure ℚ ℂ) i:(algebraicClosure ℚ ℂ)):ℂ)=I)
include hiC in
theorem generates (h2 : p≠2) (r : ℕ) : (cm (L := (algebraicClosure ℚ ℂ)) (n:K) i hi) (q^r) ((primitive K n hn hp q hq) r)=0 ∧ addOrderOf ((primitive K n hn hp q hq) r)=p^r ∧
      ∀ P : CurvePoints (E (n:K)) (algebraicClosure ℚ ℂ), (cm (L := (algebraicClosure ℚ ℂ)) (n:K) i hi) (q^r) P=0 → ∃ k : ℤ, k • (primitive K n hn hp q hq) r=P := by
  have q0 : q≠0 := by rintro rfl; exact hp.ne_zero (by simpa using hq.symm)
  have qr := pow_ne_zero r q0
  have hT := toric_primitive K n hn hp q hq r
  have hh (a : GaussianInt) (P : CurvePoints (E (n:K)) (algebraicClosure ℚ ℂ)) : (cm (L := (algebraicClosure ℚ ℂ)) (n:K) i hi) a P=0 ↔ action n hn a (toric K n hn P)=0 := by
    rw [← toric_gaussian K n hn i hi hiC,← map_zero (toric K n hn)]
    exact (toric_inj K n hn).eq_iff.symm
  obtain ⟨hc,hd⟩ := TunnellCMGaussianCRT.prime_power_real hp h2 hq r
  have hz (k : ℤ) : k • (primitive K n hn hp q hq) r=0 ↔ (p:ℤ)^r∣k := by
    rw [← (toric_inj K n hn).eq_iff,map_zsmul,map_zero,hT,← int_action,annihilator n hn qr,hd]
  refine ⟨(hh _ _).mpr (hT ▸ (annihilator n hn qr _).mpr dvd_rfl),Nat.dvd_antisymm ?_ ?_,?_⟩
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero,← natCast_zsmul,hz,Nat.cast_pow]
  · exact_mod_cast (hz (addOrderOf ((primitive K n hn hp q hq) r))).mp (by simp)
  · intro P hP
    obtain ⟨b,hb⟩ := generator_orbit n hn qr _ ((hh _ _).mp hP)
    obtain ⟨k,hk⟩ := hc b
    have he := (annihilator n hn qr _).mpr hk
    rw [add_action,sub_eq_zero,int_action] at he
    exact ⟨k,toric_inj K n hn (by rw [map_zsmul,hT]; exact he.symm.trans hb)⟩
end
end TunnellCMCoherentPoints
end

/- TunnellCMCoherentFields -/
section
namespace TunnellCMCoherentFields
open WeierstrassCurve WeierstrassCurve.Affine TunnellCoates TunnellKummer TunnellCMTorsionField
open TunnellCMCoherentPoints TunnellLocalCMCoordDegree TunnellCMTorsionDegree
open scoped Classical
noncomputable section
variable (K : Type) [Field K] [CharZero K] [Algebra K (algebraicClosure ℚ ℂ)] [DecidableEq K]
variable (n : ℕ) (hn : 0<n) [(E (n:K)).IsElliptic]
variable {p : ℕ} (hp : p.Prime) (q : GaussianInt) (hq : q.norm.natAbs=p)
  (i : K) (hi : i^2= -1) (hiC : ((algebraMap K (algebraicClosure ℚ ℂ) i:(algebraicClosure ℚ ℂ)):ℂ)=Complex.I)
abbrev level (r : ℕ) := coordField (E (n:K)) ((primitive K n hn hp q hq) r)
end
end TunnellCMCoherentFields
end

/- TunnellGeometricPrimaryKernel -/
section
namespace TunnellGeometricPrimaryKernel
open TunnellCoates TunnellKummer TunnellGaussianEnd TunnellCMTorsionField WeierstrassCurve
open scoped Classical
noncomputable section
variable {F M:Type} [Field F] [CharZero F] [Field M] [Algebra F M] [Algebra F ℂ]
lemma same_cyclic {G:Type*} [AddCommGroup G] {X Y:G}
    (hy:Y∈AddSubgroup.zmultiples X) (he:addOrderOf X=addOrderOf Y) (hp:0<addOrderOf X) :
    AddSubgroup.zmultiples Y=AddSubgroup.zmultiples X := by
  haveI:Finite (AddSubgroup.zmultiples X):=Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples]; exact hp.ne')
  apply AddSubgroup.eq_of_le_of_card_ge
  · rintro _ ⟨k,rfl⟩
    exact (AddSubgroup.zmultiples X).zsmul_mem hy k
  · rw [Nat.card_zmultiples,Nat.card_zmultiples,he]
theorem generates (n:ℕ) (hn:0<n) [(E (n:F)).IsElliptic] (j:F) (hj:j^2= -1) (hI:algebraMap F ℂ j=Complex.I)
    {p:ℕ} (hp:p.Prime) (h₂:p≠2) (a:GaussianInt) (ha:a.norm.natAbs=p) (hnorm:a.re^2+a.im^2=(p:ℤ)) (r:ℕ)
    (S:CurvePoints (E (n:F)) M) (hS:cm (n:F) j hj (a^r) S=0) (ho:addOrderOf S=p^r) :
    ∀ P:CurvePoints (E (n:F)) M,cm (n:F) j hj (a^r) P=0 → P∈AddSubgroup.zmultiples S := by
  classical
  let W:=E (n:F)
  let A:=algebraicClosure F M
  let A':=algebraicClosure F ℂ
  let toC:A→ₐ[F]ℂ:=IsAlgClosed.lift
  let toA:A→ₐ[F]A':=toC.codRestrict A'.toSubalgebra (fun z=>mem_algebraicClosure_iff.mpr
    ((isAlgebraic_algHom_iff toC toC.injective).mpr (Algebra.IsAlgebraic.isAlgebraic z)))
  let g:=Affine.Point.map (W':=W.toAffine) A.val
  let f:=Affine.Point.map (W':=W.toAffine) toA
  have gf:=Affine.Point.map_injective (W':=W.toAffine) A.val
  have ff:=Affine.Point.map_injective (W':=W.toAffine) toA
  have hJ (x:CurvePoints W M) : baseI (n:F) j hj (baseI (n:F) j hj x)= -x := by
    haveI:(W.baseChange M).IsElliptic:=inferInstanceAs ((W.map (algebraMap F M)).IsElliptic)
    exact quarter_sq (base_E (n:F)) _ _ x
  have lift (P:CurvePoints W M) (h:cm (n:F) j hj (a^r) P=0) : ∃ Q:CurvePoints W A,g Q=P := by
    have hiter:(endo (baseI (n:F) j hj) a.re a.im)^[r] P=0:=(TunnellLocalCMCoordDegree.endo_iterate _ hJ a r P).trans h
    have horder:=gaussian_kernel_annihilated _ hJ _ _ hnorm r P hiter
    let D:=coordField W P
    haveI : FiniteDimensional F D:=TunnellLocalCMCoordDegree.finite_coord n _ hn (pow_pos hp.pos r) P horder
    have hsub : D≤A := by
      intro z hz
      exact mem_algebraicClosure_iff.mpr ((isAlgebraic_algHom_iff D.val D.val.injective).mpr (Algebra.IsAlgebraic.isAlgebraic (⟨z,hz⟩:D)))
    obtain ⟨Q,hQ⟩:=point_rational W P
    refine ⟨Affine.Point.map (W':=W.toAffine) (IntermediateField.inclusion hsub) Q,?_⟩
    change Affine.Point.map (W':=W.toAffine) A.val (Affine.Point.map (W':=W.toAffine) (IntermediateField.inclusion hsub) Q)=P
    rw [←hQ]
    cases Q <;> rfl
  have kernel (P:CurvePoints W M) (Q:CurvePoints W A) (hQ:g Q=P) (hp':cm (n:F) j hj (a^r) P=0) :
      cm (n:F) j hj (a^r) (f Q)=0 := by
    have h0:cm (n:F) j hj (a^r) Q=0 := by
      apply gf
      rw [cm_map,show Affine.Point.map A.val Q=P from hQ,hp',map_zero]
    change cm _ _ _ _ (Affine.Point.map toA Q)=0
    rw [←cm_map,h0,map_zero]
  obtain ⟨Y,hY⟩:=lift S hS
  obtain ⟨T,_,hT,ht,_,_,_⟩:=TunnellCMTorsionDegree.split_field n hn j hj hI hp h₂ ha r
  obtain ⟨k,hk⟩:=ht _ (kernel S Y hY hS)
  have hYord : addOrderOf (f Y)=p^r:=by
    rw [addOrderOf_injective f ff,←addOrderOf_injective g gf Y,hY,ho]
  have hZ:=same_cyclic (AddSubgroup.mem_zmultiples_iff.mpr ⟨k,hk⟩) (hT.trans hYord.symm) (hT ▸ pow_pos hp.pos r)
  intro P hP
  obtain ⟨Q,hQ⟩:=lift P hP
  obtain ⟨k,hk⟩:=ht _ (kernel P Q hQ hP)
  have hm:f Q∈AddSubgroup.zmultiples (f Y):=hZ ▸ AddSubgroup.mem_zmultiples_iff.mpr ⟨k,hk⟩
  obtain ⟨m,hm⟩:=AddSubgroup.mem_zmultiples_iff.mp hm
  have hsource:m • Y=Q:=ff (by rw [map_zsmul,hm])
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m,by rw [←hQ,←hY,←map_zsmul,hsource]⟩
theorem generates_with [dF:DecidableEq F] [dM:DecidableEq M] (n:ℕ) (hn:0<n) [(E (n:F)).IsElliptic] (j:F) (hj:j^2= -1) (hI:algebraMap F ℂ j=Complex.I)
    {p:ℕ} (hp:p.Prime) (h₂:p≠2) (a:GaussianInt) (ha:a.norm.natAbs=p) (hnorm:a.re^2+a.im^2=(p:ℤ)) (r:ℕ)
    (S:CurvePoints (E (n:F)) M) (hS:cm (n:F) j hj (a^r) S=0) (ho:addOrderOf S=p^r) :
    ∀ P:CurvePoints (E (n:F)) M,cm (n:F) j hj (a^r) P=0 → P∈AddSubgroup.zmultiples S := by
  have eF:dF=Classical.decEq F:=Subsingleton.elim _ _
  have eM:dM=Classical.decEq M:=Subsingleton.elim _ _
  subst dF
  subst dM
  exact generates n hn j hj hI hp h₂ a ha hnorm r S hS ho
end
end TunnellGeometricPrimaryKernel
end

/- TunnellCMAnalyticDivisionField -/
section
namespace TunnellCMAnalyticDivisionField
open Complex LSG.Weierstrass WeierstrassCurve WeierstrassCurve.Affine IntermediateField
open TunnellCoates TunnellKummer TunnellCMTorsionField TunnellCMAlgebraicKernel
open TunnellCMCoherentPoints TunnellCMCoherentFields TunnellCMLemniscate TunnellCMTorsionOrder
open TunnellCMAbsoluteUnit TunnellCMCriticalCoefficients
open scoped Classical
noncomputable section
def analyticLevel (K : Type) [Field K] [Algebra K ℂ] (M : PeriodPair) (q : GaussianInt) (r : ℕ) :
    IntermediateField K (algebraicClosure K ℂ) :=
  let z:=M.ω₁/(q:ℂ)^r
  (adjoin K {M.weierstrassP z,M.derivWeierstrassP z/2}).comap (algebraicClosure K ℂ).val
variable (K : Type) [Field K] [CharZero K] [Algebra K (algebraicClosure ℚ ℂ)] [DecidableEq K]
  [Algebra K ℂ] [IsScalarTower K (algebraicClosure ℚ ℂ) ℂ] (n : ℕ) (hn : 0<n)
theorem analytic_field (P : CurvePoints (E (n:K)) (algebraicClosure ℚ ℂ)) (z : ℂ)
    (h : toric K n hn P=expE (twistPeriods n hn) z) (hz : z∉((twistPeriods n hn)).lattice) :
    (coordField (E (n:K)) P).map (IsScalarTower.toAlgHom K (algebraicClosure ℚ ℂ) ℂ)=
      adjoin K {((twistPeriods n hn)).weierstrassP z, ((twistPeriods n hn)).derivWeierstrassP z/2} := by
  rw [expE_of_notMem (twistPeriods n hn) hz] at h
  cases P with
  | zero =>
    exact ((Point.some_ne_zero _ ) ((map_zero (toric K n hn)).symm.trans h).symm).elim
  | some x y hxy =>
    simp only [toric,realize,mapPoint,TunnellCMGlobalModelUnit.pointMap,AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom,symm_curve,Point.equivOfEq_some,Point.map_some] at h
    have eq:= (Point.some.injEq ..).mp h
    change (adjoin K {x,y}).map _=_
    rw [adjoin_map,Set.image_insert_eq,Set.image_singleton]
    exact congrArg₂ (fun a b : ℂ => adjoin K {a,b}) eq.1 eq.2
variable [(E (n:K)).IsElliptic] (i : K) (hi : i^2= -1) (hiC : ((algebraMap K (algebraicClosure ℚ ℂ) i:(algebraicClosure ℚ ℂ)):ℂ)=I)
variable {p : ℕ} (hp : p.Prime) (h₂ : p≠2) (q : GaussianInt) (hq : q.norm.natAbs=p)
include hi hiC h₂ in
theorem level_field (r : ℕ) :
    let z:=(realPeriod n:ℂ)/(q:ℂ)^(r+1)
    (level K n hn hp q hq (r+1)).map (IsScalarTower.toAlgHom K (algebraicClosure ℚ ℂ) ℂ)=
      adjoin K {((twistPeriods n hn)).weierstrassP z,((twistPeriods n hn)).derivWeierstrassP z/2} := by
  let P:=primitive K n hn hp q hq (r+1)
  let z:=(realPeriod n:ℂ)/(q:ℂ)^(r+1)
  have he : toric K n hn P=expE (twistPeriods n hn) z := by
    simpa only [P,z,generator,map_pow] using toric_primitive K n hn hp q hq (r+1)
  apply analytic_field K n hn P z he
  intro hz
  rw [expE_of_mem (twistPeriods n hn) hz] at he
  have hzP : P=0:=toric_inj K n hn (he.trans (map_zero _).symm)
  have ho : addOrderOf P=p^(r+1):=(generates K n hn hp q hq i hi hiC h₂ (r+1)).2.1
  rw [hzP,addOrderOf_zero] at ho
  exact (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero r)).ne ho
include hn hi hiC hp h₂ hq in
theorem primitive_field {L : Type} [Field L] [Algebra K L] [DecidableEq L] (e : L →ₐ[K] ℂ)
    (hN : q.re^2+q.im^2=(p:ℤ)) (r : ℕ) (P : CurvePoints (E (n:K)) L)
    (hP : cm (n:K) i hi (q^(r+1)) P=0) (ho : addOrderOf P=p^(r+1)) :
    let z:=(realPeriod n:ℂ)/(q:ℂ)^(r+1)
    (coordField (E (n:K)) P).map e=adjoin K {((twistPeriods n hn)).weierstrassP z,((twistPeriods n hn)).derivWeierstrassP z/2} := by
  let Q:=primitive K n hn hp q hq (r+1)
  let g:=IsScalarTower.toAlgHom K (algebraicClosure ℚ ℂ) ℂ
  let X:=Point.map (W':=((E (n:K))).toAffine) e P
  let Y:=Point.map (W':=((E (n:K))).toAffine) g Q
  have hIC : algebraMap K ℂ i=I:=by rw [IsScalarTower.algebraMap_apply K (algebraicClosure ℚ ℂ) ℂ]; exact hiC
  obtain ⟨hQ,hQ',_⟩:=generates K n hn hp q hq i hi hiC h₂ (r+1)
  have hx : cm (n:K) i hi (q^(r+1)) X=0:=by
    dsimp only [X]; rw [←cm_map,hP,map_zero]
  have hy : cm (n:K) i hi (q^(r+1)) Y=0:=by
    dsimp only [Y,Q]; rw [←cm_map,hQ,map_zero]
  have hox : addOrderOf X=p^(r+1):=(addOrderOf_injective _ (Point.map_injective e) P).trans ho
  have hoy : addOrderOf Y=p^(r+1):=(addOrderOf_injective _ (Point.map_injective g) Q).trans hQ'
  have inc (S T : CurvePoints (E (n:K)) ℂ) (hS : cm (n:K) i hi (q^(r+1)) S=0)
      (hT : cm (n:K) i hi (q^(r+1)) T=0) (ord : addOrderOf T=p^(r+1)) :
      coordField (E (n:K)) S≤coordField (E (n:K)) T := by
    obtain ⟨k,hk⟩:=AddSubgroup.mem_zmultiples_iff.mp
      (TunnellGeometricPrimaryKernel.generates_with n hn i hi hIC hp h₂ q hq hN (r+1) T hT ord S hS)
    exact TunnellLocalCMCoordDegree.coord_le (E (n:K)) (hk ▸ (rationalPoints (E (n:K)) (coordField (E (n:K)) T)).zsmul_mem (point_rational (E (n:K)) T) k)
  exact (TunnellLocalCMCoordDegree.coord_map (E (n:K)) e P).trans
    ((le_antisymm (inc X Y hx hy hoy) (inc Y X hy hx hox)).trans
      ((TunnellLocalCMCoordDegree.coord_map (E (n:K)) g Q).symm.trans (level_field K n hn i hi hiC hp h₂ q hq r)))
include hi hiC hp h₂ hq in
theorem actual_level (hN : q.re^2+q.im^2=(p:ℤ)) (r : ℕ) (P : CurvePoints (E (n:K)) (algebraicClosure K ℂ))
    (hP : cm (n:K) i hi (q^(r+1)) P=0) (ho : addOrderOf P=p^(r+1)) :
    coordField (E (n:K)) P=analyticLevel K (twistPeriods n hn) q (r+1) := by
  have h:=primitive_field K n hn i hi hiC hp h₂ q hq (algebraicClosure K ℂ).val hN r P hP ho
  exact (IntermediateField.comap_map _ _).symm.trans (congrArg (comap (algebraicClosure K ℂ).val) h)
end
end TunnellCMAnalyticDivisionField
end

/- TunnellCMGaussianGround -/
section
namespace TunnellCMGaussianGround
open NumberField IntermediateField Polynomial Complex
open scoped Classical Polynomial NumberField
noncomputable section
def f : ℚ[X] := X^2-C (-1)
lemma monic_f : f.Monic := monic_X_pow_sub_C _ (by decide)
lemma irred_f : Irreducible f := X_pow_sub_C_irreducible_of_prime Nat.prime_two (fun y h => by nlinarith [sq_nonneg y])
lemma root_f : aeval I f=0 := by simp [f]
end
end TunnellCMGaussianGround
end

/- TunnellCMConcreteGaussian -/
section
namespace TunnellCMConcreteGaussian
open Complex Polynomial IntermediateField NumberField TunnellCMGaussianGround
open scoped Classical Polynomial NumberField
noncomputable section
abbrev K := ℚ⟮I⟯
def i : K := ⟨I,subset_adjoin ℚ _ (Set.mem_singleton _)⟩
lemma square : i^2= -1 := K.val.injective I_sq
instance : NumberField K := by
  letI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional (show IsIntegral ℚ I from ⟨f,monic_f,root_f⟩)
  exact ⟨⟩
lemma degree : Module.finrank ℚ K=2 := by
  have h:=minpoly.eq_of_irreducible_of_monic irred_f root_f monic_f
  rw [adjoin.finrank ⟨f,monic_f,root_f⟩,←h]
  exact natDegree_X_pow_sub_C
def inclusion : K →ₐ[ℚ] (algebraicClosure ℚ ℂ) :=
  K.val.codRestrict ((algebraicClosure ℚ ℂ)).toSubalgebra (fun x => mem_algebraicClosure_iff'.mpr <|
    (Algebra.IsIntegral.isIntegral (R:=ℚ) x).map K.val)
instance : Algebra K (algebraicClosure ℚ ℂ) := inclusion.toAlgebra
instance : IsScalarTower K (algebraicClosure ℚ ℂ) ℂ := .of_algebraMap_eq' rfl
lemma orientation : ((algebraMap K (algebraicClosure ℚ ℂ) i:(algebraicClosure ℚ ℂ)):ℂ)=I := rfl
end
end TunnellCMConcreteGaussian
end

/- TunnellSplitPadic -/
section
namespace TunnellLocalDivisibility
open Polynomial
theorem split_padic_root {p : ℕ} [Fact p.Prime] (hp : p%4=1) :
    ∃ z : ℤ_[p], z^2 = -1 := by
  have hprime : p.Prime := Fact.out
  obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).2 (by omega)
  have hn : (x.val:ZMod p)^2+1=0 := by rw [ZMod.natCast_zmod_val,sq,←hx]; ring
  have hdiv : p ∣ x.val^2+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hn)
  have hxp : p.Coprime x.val := hprime.coprime_iff_not_dvd.mpr (by
    intro h
    have hzero := (ZMod.natCast_eq_zero_iff x.val p).mpr h
    rw [hzero] at hn
    simpa using hn)
  have h2p : p.Coprime 2 := hprime.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd (by decide : 0<2) h
    have := hprime.two_le
    omega)
  let f : Polynomial ℤ := X^2+1
  have hf (a : ℤ_[p]) : f.aeval a = a^2+1 := by simp [f]
  have hd (a : ℤ_[p]) : f.derivative.aeval a = 2*a := by simp [f,show (2 : Polynomial ℤ) = 1 + 1 by norm_num] <;> norm_num
  have hc : ‖f.aeval (x.val:ℤ_[p])‖ < ‖f.derivative.aeval (x.val:ℤ_[p])‖^2 := by
    rw [hf,hd,← Nat.cast_ofNat (R:=ℤ_[p]) (n:=2),← Nat.cast_mul,
      (PadicInt.norm_natCast_eq_one_iff.mpr (h2p.mul_right hxp)),one_pow]
    exact_mod_cast (PadicInt.norm_natCast_lt_one_iff.mpr hdiv)
  obtain ⟨z,hz,_⟩ := hensels_lemma hc
  exact ⟨z,eq_neg_of_add_eq_zero_left ((hf z).symm.trans hz)⟩
end TunnellLocalDivisibility
end

/- TunnellLocalElliptic -/
section
namespace TunnellLocalDivisibility
open IsDedekindDomain TunnellCoates WeierstrassCurve TunnellLocalCM
noncomputable abbrev place (p : ℕ) [Fact p.Prime] : HeightOneSpectrum ℤ :=
  Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,Fact.out⟩
abbrev Local (p : ℕ) [Fact p.Prime] := (place p).adicCompletion ℚ
end TunnellLocalDivisibility
end

/- TunnellLocalGood -/
section
namespace TunnellLocalDivisibility
open WeierstrassCurve TunnellCoates IsLocalRing IsDedekindDomain
variable {p : ℕ} [Fact p.Prime]
noncomputable def localIntegralEquiv (p:ℕ) [Fact p.Prime] :
    (place p).adicCompletionIntegers ℚ ≃+* ℤ_[p] := by
  letI : Algebra ℤ ((place p).adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  exact (PadicInt.adicCompletionIntegersEquiv ℤ ⟨p,Fact.out⟩).toAlgEquiv.toRingEquiv.symm
end TunnellLocalDivisibility
end

/- TunnellPadicDivisionSeries -/
section
namespace TunnellPadicDivisionSeries
open TunnellLocalDivisibility TunnellCoates PowerSeries IsLocalRing
open scoped Polynomial
variable {p:ℕ} [Fact p.Prime]
noncomputable abbrev IntegerRing (l:ℕ) [Fact l.Prime] := (place l).adicCompletionIntegers ℚ
lemma base_uniformizer :
    maximalIdeal (IntegerRing p) = Ideal.span {(p:(IntegerRing p))} ∧ (p:(IntegerRing p)) ∉ maximalIdeal (IntegerRing p)^2 := by
  let e := localIntegralEquiv p
  constructor
  · ext x
    rw [← Ideal.apply_mem_of_equiv_iff (f:=e),← Ideal.apply_mem_of_equiv_iff (f:=e) (I:=Ideal.span {(p:(IntegerRing p))})]
    simp [IsLocalRing.map_ringEquiv_maximalIdeal,PadicInt.maximalIdeal_eq_span_p,Ideal.map_span]
  · intro h
    have he := Ideal.mem_map_of_mem e h
    rw [map_natCast,Ideal.map_pow,IsLocalRing.map_ringEquiv_maximalIdeal,PadicInt.maximalIdeal_eq_span_p,
      Ideal.span_singleton_pow] at he
    have hv := (PadicInt.mem_span_pow_iff_le_valuation _ (show (p:ℤ_[p])≠0 by exact_mod_cast (Fact.out:p.Prime).ne_zero) _).mp he
    rw [PadicInt.valuation_p] at hv
    omega
end TunnellPadicDivisionSeries
end

/- TunnellOrientedSplit -/
section
namespace TunnellOrientedSplit
open IsLocalRing TunnellLocalDivisibility TunnellPadicDivisionSeries TunnellCoates TunnellGaussianEnd
open WeierstrassCurve
variable {p:ℕ} [Fact p.Prime]
theorem choose_factor {S:Type*} [CommRing S] [IsLocalRing S] (i:S) (hi:i^2= -1)
    (hp:p%4=1) (hp₀:(p:S)∈maximalIdeal S) (hJ₂:(p:S)∉maximalIdeal S^2) :
    ∃ π:GaussianInt, π.norm.natAbs=p ∧ π.re^2+π.im^2=(p:ℤ) ∧
      (π.re:S)+(π.im:S)*i∈maximalIdeal S ∧ IsUnit ((π.re:S)-(π.im:S)*i) := by
  obtain ⟨a,b,hab⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  have hsum : (a:ℤ)^2+(b:ℤ)^2=(p:ℤ) := by exact_mod_cast hab
  have hf : ((a:S)+(b:S)*i)*((a:S)-(b:S)*i)=(p:S) := by
    have e : (a:S)^2+(b:S)^2=(p:S) := by simpa using congrArg (fun k:ℕ => (k:S)) hab
    linear_combination e - (b:S)^2*hi
  have hboth : ¬(((a:S)+(b:S)*i)∈maximalIdeal S ∧ (a:S)-(b:S)*i∈maximalIdeal S) := by
    rintro ⟨h₁,h₂⟩
    apply hJ₂
    rw [←hf,pow_two]
    exact Ideal.mul_mem_mul h₁ h₂
  have h₀ := (inferInstance : (maximalIdeal S).IsPrime).mem_or_mem (show ((a:S)+(b:S)*i)*((a:S)-(b:S)*i)∈ maximalIdeal S by rw [hf]; exact hp₀)
  rcases h₀ with h|h
  · let π : GaussianInt := ⟨a,b⟩
    refine ⟨π,?_,hsum,by simpa only [π,Int.cast_natCast] using h,?_⟩
    · have hh : π.norm=(p:ℤ) := by rw [Zsqrtd.norm_def]; change _=_; dsimp [π]; linear_combination hsum
      simp [hh]
    · by_contra h'
      exact hboth ⟨h,by change ¬ IsUnit _; simpa only [π,Int.cast_natCast] using h'⟩
  · let π : GaussianInt := ⟨a,-b⟩
    have hh : π.re^2+π.im^2=(p:ℤ) := by simpa [π] using hsum
    refine ⟨π,?_,hh,?_,?_⟩
    · have hx : π.norm=(p:ℤ) := by rw [Zsqrtd.norm_def]; dsimp [π]; linear_combination hsum
      simp [hx]
    · simpa [π,sub_eq_add_neg] using h
    · by_contra h'; exact hboth ⟨by simpa [π] using h',h⟩
theorem integral_root (hp:p%4=1) : ∃ i:(IntegerRing p), i^2= -1 := by
  obtain ⟨z,hz⟩ := split_padic_root hp
  let e := localIntegralEquiv p
  exact ⟨e.symm z, (map_pow e.symm z 2).symm.trans ((congrArg e.symm hz).trans
    ((map_neg e.symm 1).trans (congrArg Neg.neg (map_one e.symm))))⟩
theorem factor (hp : p%4=1) :
    ∃ (i:(IntegerRing p)) (π:GaussianInt), i^2= -1 ∧ π.norm.natAbs=p ∧
      π.re^2+π.im^2=(p:ℤ) ∧ (π.re:(IntegerRing p))+(π.im:(IntegerRing p))*i∈maximalIdeal (IntegerRing p) ∧ IsUnit ((π.re:(IntegerRing p))-(π.im:(IntegerRing p))*i) := by
  obtain ⟨i,hi⟩ := integral_root hp
  obtain ⟨hJ,hJ₂⟩ := base_uniformizer (p:=p)
  have hp₀ : (p:(IntegerRing p))∈maximalIdeal (IntegerRing p) := by rw [hJ]; exact Ideal.mem_span_singleton_self _
  obtain ⟨π,h₁,h₂,h₃,h₄⟩ := choose_factor i hi hp hp₀ hJ₂
  exact ⟨i,π,hi,h₁,h₂,h₃,h₄⟩
end TunnellOrientedSplit
end

/- TunnellPreparedRootPlace -/
section
namespace TunnellPreparedRootPlace
open IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Polynomial
open scoped Polynomial
theorem degree_lower {F K N D : Type*} [Field F] [Field K] [Field N] [Field D]
    [Algebra F K] [Algebra F D] [Algebra F N] [Algebra K N] [IsScalarTower F K N]
    [FiniteDimensional F D] (f:D→ₐ[F]N) (z:D) :
    (minpoly K (f z)).natDegree ≤ Module.finrank F D := by
  have hmap := minpoly.dvd_map_of_isScalarTower F K (f z)
  have hI : IsIntegral F z := IsIntegral.of_finite F z
  rw [minpoly.algHom_eq f f.injective] at hmap
  have hm := (minpoly.monic hI).map (algebraMap F K)
  have h₁ := Polynomial.natDegree_le_of_dvd hmap hm.ne_zero
  rw [(minpoly.monic hI).natDegree_map (algebraMap F K)] at h₁
  exact h₁.trans (minpoly.natDegree_le (A:=F) (x:=z))
end TunnellPreparedRootPlace
end

/- TunnellRestrictedPlaces -/
section
namespace TunnellRestrictedPlaces
open NumberField IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open scoped NumberField
noncomputable section
variable {D B M:Type*} [Field D] [NumberField D] [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Field M] [Algebra B M] [IsFractionRing B M]
theorem integral_lift (φ:D→+*M) :
    ∃ ψ:𝓞 D→+*B,∀ x:𝓞 D,algebraMap B M (ψ x)=φ (x:D) := by
  let g:=φ.comp (algebraMap (𝓞 D) D)
  have hl (x:𝓞 D) : ∃ y:B,algebraMap B M y=g x := by
    have h : IsIntegral ℤ (φ (x:D)) := x.property.map φ.toIntAlgHom
    exact IsIntegrallyClosed.isIntegral_iff.mp h.tower_top
  let l (x:𝓞 D) := (hl x).choose
  have e (x:𝓞 D) : algebraMap B M (l x)=g x := (hl x).choose_spec
  have inj := IsFractionRing.injective B M
  let ψ : 𝓞 D→+*B := {
    toFun := l
    map_one' := inj (by rw [map_one,e,map_one])
    map_zero' := inj (by rw [map_zero,e,map_zero])
    map_mul' x y := inj (by rw [map_mul,e,e,e,map_mul])
    map_add' x y := inj (by rw [map_add,e,e,e,map_add]) }
  exact ⟨ψ,e⟩
structure Restriction (φ:D→+*M) where
  v : HeightOneSpectrum (𝓞 D)
  ψ : 𝓞 D→+*B
  compat (x:𝓞 D) : algebraMap B M (ψ x)=φ (x:D)
  prime : v.asIdeal=(maximalIdeal B).comap ψ
  e : ℕ
  pos : 0<e
  valuation (x:D) : v.valuation D x^e=(IsDiscreteValuationRing.maximalIdeal B).valuation M (φ x)
theorem restrict (φ:D→+*M) {p:ℕ} (hp:p≠0) (hpm:(p:B)∈maximalIdeal B) : Nonempty (Restriction (B:=B) φ) := by
  obtain ⟨ψ,hψ⟩ := integral_lift (B:=B) φ
  let w:=IsDiscreteValuationRing.maximalIdeal B
  have hne : w.asIdeal.comap ψ≠⊥ := by
    intro e
    have hh : (p:𝓞 D)∈w.asIdeal.comap ψ := by change ψ (p:𝓞 D)∈maximalIdeal B; rw [map_natCast]; exact hpm
    rw [e,Ideal.mem_bot] at hh
    exact hp (Nat.cast_eq_zero.mp hh)
  let v:=comapOfNeBot ψ w hne
  letI : Algebra (𝓞 D) B := ψ.toAlgebra
  letI : Algebra D M := φ.toAlgebra
  letI : Algebra (𝓞 D) M := (φ.comp (algebraMap (𝓞 D) D)).toAlgebra
  haveI : IsScalarTower (𝓞 D) D M := .of_algebraMap_eq' rfl
  haveI : IsScalarTower (𝓞 D) B M := .of_algebraMap_eq (fun x => (hψ x).symm)
  have hψi : Function.Injective ψ := fun x y e => (IsFractionRing.injective (𝓞 D) D)
    (φ.injective ((hψ x).symm.trans ((congrArg (algebraMap B M) e).trans (hψ y))))
  haveI : Module.IsTorsionFree (𝓞 D) B := Module.isTorsionFree_iff_algebraMap_injective.mpr hψi
  haveI : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let e:=v.asIdeal.ramificationIdx' w.asIdeal
  have he (x:D):v.valuation D x^e=w.valuation M (φ x) := valuation_liesOver M v w x
  have hp₀ : 0<e := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hh := he (p:D)
    rw [hz,pow_zero,map_natCast] at hh
    have hlt : w.valuation M (p:M)<1 := by
      rw [←map_natCast (algebraMap B M) p,valuation_of_algebraMap,intValuation_lt_one_iff_mem]
      exact hpm
    exact hlt.ne hh.symm
  exact ⟨⟨v,ψ,hψ,rfl,e,hp₀,he⟩⟩
theorem uniformizer_restriction (φ:D→+*M) (s:Restriction (B:=B) φ) {p:ℕ} (hp:p≠0)
    (hspan:maximalIdeal B=Ideal.span {(p:B)}) : s.v.valuation D (p:D)=exp (-1:ℤ) := by
  haveI : CharZero M := charZero_of_injective_ringHom φ.injective
  haveI : CharZero B := (algebraMap B M).charZero
  have h := s.valuation (p:D)
  rw [map_natCast φ p,←map_natCast (algebraMap B M) p,valuation_of_algebraMap,
    (IsDiscreteValuationRing.maximalIdeal B).intValuation_singleton (Nat.cast_ne_zero.mpr hp) hspan] at h
  have he := congrArg (WithZero.log : ℤᵐ⁰→ℤ) h
  rw [log_pow,log_exp,Int.nsmul_eq_mul] at he
  have hdiv : (s.e:ℤ)∣-1 := ⟨_,he.symm⟩
  have he₁ : s.e=1 := by
    have hnat := Int.natAbs_dvd_natAbs.mpr hdiv
    simpa using hnat
  rwa [he₁,pow_one] at h
theorem equal_values (φ:D→+*M) (s:Restriction (B:=B) φ) (t:D) (z:B)
    (hz:φ t=algebraMap B M z) {p d:ℕ} (u:Bˣ) (hr:z^d=(p:B)*u) :
    (s.v.valuation D t)^d=s.v.valuation D (p:D) := by
  let w:=IsDiscreteValuationRing.maximalIdeal B
  have hu : w.intValuation (u:B)=1 := by simp [w,IsDiscreteValuationRing.maximalIdeal]
  apply (pow_left_inj₀ zero_le zero_le s.pos.ne').mp
  rw [←pow_mul,Nat.mul_comm,pow_mul,s.valuation,s.valuation,hz,map_natCast φ p,←map_natCast (algebraMap B M) p]
  rw [valuation_of_algebraMap,valuation_of_algebraMap,←map_pow,hr,map_mul,hu,mul_one]
variable {F A K:Type*} [Field F] [NumberField F] [Algebra F D]
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K]
theorem restrict_liesOver (f:F→+*K) (g:D→+*M) (s:Restriction (B:=A) f) (t:Restriction (B:=B) g)
    (μ:K→+*M) (f₀:A→+*B) [IsLocalHom f₀]
    (hc:∀ x:A,algebraMap B M (f₀ x)=μ (algebraMap A K x))
    (he:∀ x:F,g (algebraMap F D x)=μ (f x)) :
    t.v.asIdeal.LiesOver s.v.asIdeal := by
  constructor
  ext x
  rw [s.prime,t.prime]
  change s.ψ x∈maximalIdeal A ↔ t.ψ (algebraMap (𝓞 F) (𝓞 D) x)∈maximalIdeal B
  have eq : t.ψ (algebraMap (𝓞 F) (𝓞 D) x)=f₀ (s.ψ x) := by
    apply IsFractionRing.injective B M
    rw [t.compat,hc,s.compat,←he]
    rfl
  rw [eq]
  change ¬IsUnit _ ↔ ¬IsUnit _
  rw [isUnit_map_iff f₀]
end
end TunnellRestrictedPlaces
end

/- TunnellCMOrientedPlace -/
section
namespace TunnellCMOrientedPlace
open TunnellCMCoefficientCompletion TunnellPadicDivisionSeries TunnellLocalDivisibility IsLocalRing
noncomputable section
theorem base_place {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] (g : K →+* Local p) :
    Nonempty (TunnellRestrictedPlaces.Restriction (B:=IntegerRing p) g) := by
  have h : (p:IntegerRing p)∈maximalIdeal _ := by rw [(base_uniformizer (p:=p)).1]; exact Ideal.mem_span_singleton_self _
  exact TunnellRestrictedPlaces.restrict g (Fact.out : p.Prime).ne_zero h
end
end TunnellCMOrientedPlace
end

/- TunnellGaussianPrimeIdeal -/
section
namespace TunnellGaussianPrimeIdeal
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing
open scoped Classical
noncomputable section
variable {F:Type} [Field F] [NumberField F]
def integralI (j:F) (hj:j^2= -1) : 𝓞 F:=⟨j,IsIntegral.of_pow (n:=2) (by decide) (by rw [hj]; exact isIntegral_one.neg)⟩
theorem norm_factor (hdeg:Module.finrank ℚ F=2) (j:F) (hj:j^2= -1) (a b:ℤ) :
    Algebra.norm ℚ ((a:F)+(b:F)*j)=(a:ℚ)^2+(b:ℚ)^2 := by
  letI:Algebra.IsQuadraticExtension ℚ F:=⟨hdeg⟩
  have hbot:j∉(⊥:IntermediateField ℚ F) := by
    rintro ⟨x,hx⟩
    change algebraMap ℚ F x=j at hx
    have hsq:x^2= -1:= (algebraMap ℚ F).injective (by rw [map_pow,hx,hj,map_neg,map_one])
    nlinarith [sq_nonneg x]
  have hnf:= (IsGalois.mem_bot_iff_fixed j).not.mp hbot
  obtain ⟨g,hg⟩:=not_forall.mp hnf
  have hgj:g j= -j:= (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [←map_pow,hj,map_neg,map_one])).resolve_left hg
  have hg₁:g≠1:=by rintro rfl; exact hg rfl
  have hcard:Fintype.card Gal(F/ℚ)=2:=(Nat.card_eq_fintype_card.symm.trans (IsGalois.card_aut_eq_finrank ℚ F)).trans hdeg
  have hs:({1,g}:Finset Gal(F/ℚ))=Finset.univ:=by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hcard,hg₁.symm]
  apply (algebraMap ℚ F).injective
  rw [Algebra.norm_eq_prod_automorphisms,←hs,Finset.prod_insert (by simpa using hg₁.symm),Finset.prod_singleton]
  simp only [AlgEquiv.one_apply,map_add,map_pow,map_intCast,map_mul,hgj]
  linear_combination -(b:F)^2*hj
theorem absNorm_factor (hdeg:Module.finrank ℚ F=2) (j:F) (hj:j^2= -1) (a b:ℤ) {p:ℕ} (hn:a^2+b^2=(p:ℤ)) :
    Ideal.absNorm (Ideal.span ({(a:𝓞 F)+(b:𝓞 F)*integralI j hj}:Set (𝓞 F)))=p := by
  rw [Ideal.absNorm_span_singleton]
  have hh:Algebra.norm ℤ ((a:𝓞 F)+(b:𝓞 F)*integralI j hj)=(p:ℤ) := by
    apply (Int.cast_injective (α:=ℚ))
    rw [Algebra.coe_norm_int]
    change Algebra.norm ℚ ((a:F)+(b:F)*j)=((p:ℤ):ℚ)
    rw [norm_factor hdeg j hj]
    exact_mod_cast hn
  rw [hh,Int.natAbs_natCast]
theorem unique (hdeg:Module.finrank ℚ F=2) (j:F) (hj:j^2= -1) (a b:ℤ) {p:ℕ} (hp:p.Prime) (hn:a^2+b^2=(p:ℤ))
    (v:HeightOneSpectrum (𝓞 F)) (hv:(a:𝓞 F)+(b:𝓞 F)*integralI j hj∈v.asIdeal)
    (u:HeightOneSpectrum (𝓞 F)) (hu:u≠v) : (a:𝓞 F)+(b:𝓞 F)*integralI j hj∉u.asIdeal := by
  let I:=Ideal.span ({(a:𝓞 F)+(b:𝓞 F)*integralI j hj}:Set (𝓞 F))
  have hI:Ideal.absNorm I=p:=absNorm_factor hdeg j hj a b hn
  have hprime:I.IsPrime:=Ideal.isPrime_of_irreducible_absNorm (hI ▸ hp.prime.irreducible)
  have hmax:I.IsMaximal:=hprime.isMaximal (by intro hh; rw [hh,Ideal.absNorm_bot] at hI; exact hp.ne_zero hI.symm)
  intro hh
  exact hu (HeightOneSpectrum.ext ((hmax.eq_of_le u.isMaximal.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hh)).symm.trans
    (hmax.eq_of_le v.isMaximal.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hv))))
end
end TunnellGaussianPrimeIdeal
end

/- TunnellCMConcreteOrientation -/
section
namespace TunnellCMConcreteOrientation
open Complex NumberField IntermediateField IsDedekindDomain IsLocalRing Polynomial
open TunnellCMConcreteGaussian TunnellCoates TunnellLocalDivisibility TunnellPadicDivisionSeries TunnellGaussianPrimeIdeal
open scoped Classical NumberField
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem embedding (j:IntegerRing p) (hj:j^2= -1) :
    ∃ g : K→+*Local p, g i=(j:Local p) := by
  haveI : CharZero (Local p):=charZero_of_injective_ringHom (algebraMap ℚ (Local p)).injective
  have hi : IsIntegral ℚ I:=⟨TunnellCMGaussianGround.f,TunnellCMGaussianGround.monic_f,TunnellCMGaussianGround.root_f⟩
  have hm:=minpoly.eq_of_irreducible_of_monic TunnellCMGaussianGround.irred_f TunnellCMGaussianGround.root_f TunnellCMGaussianGround.monic_f
  have hd : (j:(Local p))^2= -1:=congrArg Subtype.val hj
  let x : {z:(Local p) // z ∈ (minpoly ℚ I).aroots (Local p)}:=⟨j,by
    rw [mem_aroots]
    refine ⟨minpoly.ne_zero hi,?_⟩
    rw [←hm]
    simp [TunnellCMGaussianGround.f,hd]⟩
  exact ⟨((algHomAdjoinIntegralEquiv ℚ hi).symm x).toRingHom,
    algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hi x⟩
theorem norm_equation (q:GaussianInt) (hn:q.norm.natAbs=p) : q.re^2+q.im^2=(p:ℤ) := by
  have e : q.norm=(p:ℤ):=(Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)).symm.trans (congrArg (fun x:ℕ=>(x:ℤ)) hn)
  simpa [Zsqrtd.norm,pow_two] using e
theorem oriented (hmod:p%4=1) (q:GaussianInt) (hn:q.re^2+q.im^2=(p:ℤ)) :
    ∃ (g : K →+* Local p) (v:TunnellRestrictedPlaces.Restriction (B:=IntegerRing p) g) (j:IntegerRing p),
      j^2= -1 ∧ g i=(j:Local p) ∧ (q.re:(IntegerRing p))+(q.im:(IntegerRing p))*j∈maximalIdeal (IntegerRing p) ∧ IsUnit ((q.re:(IntegerRing p))-(q.im:(IntegerRing p))*j) := by
  obtain ⟨j,_,hj,_,_,_,_⟩:=TunnellOrientedSplit.factor hmod
  have e : (q.re:(IntegerRing p))^2+(q.im:(IntegerRing p))^2=(p:(IntegerRing p)):=by simpa using congrArg (fun z:ℤ=>(z:(IntegerRing p))) hn
  obtain ⟨hJ,h₂⟩:=base_uniformizer (p:=p)
  have hpm : (p:(IntegerRing p))∈maximalIdeal (IntegerRing p):=by rw [hJ]; exact Ideal.mem_span_singleton_self _
  have hf : ((q.re:(IntegerRing p))+(q.im:(IntegerRing p))*j)*((q.re:(IntegerRing p))-(q.im:(IntegerRing p))*j)=(p:(IntegerRing p)):=by linear_combination e-(q.im:(IntegerRing p))^2*hj
  have hboth : ¬((q.re:(IntegerRing p))+(q.im:(IntegerRing p))*j∈maximalIdeal (IntegerRing p) ∧ (q.re:(IntegerRing p))-(q.im:(IntegerRing p))*j∈maximalIdeal (IntegerRing p)):=by
    rintro ⟨h₁,h₃⟩
    apply h₂
    rw [←hf,pow_two]
    exact Ideal.mul_mem_mul h₁ h₃
  have choose (y:(IntegerRing p)) (hy:y^2= -1) (h:(q.re:(IntegerRing p))+(q.im:(IntegerRing p))*y∈maximalIdeal (IntegerRing p)) (hu:IsUnit ((q.re:(IntegerRing p))-(q.im:(IntegerRing p))*y)) :
      ∃ (g : K →+* Local p) (v:TunnellRestrictedPlaces.Restriction (B:=IntegerRing p) g) (j:IntegerRing p),
        j^2= -1 ∧ g i=(j:Local p) ∧ (q.re:(IntegerRing p))+(q.im:(IntegerRing p))*j∈maximalIdeal (IntegerRing p) ∧ IsUnit ((q.re:(IntegerRing p))-(q.im:(IntegerRing p))*j) := by
    obtain ⟨g,hg⟩:=embedding y hy
    obtain ⟨v⟩:=TunnellCMOrientedPlace.base_place g
    exact ⟨g,v,y,hy,hg,h,hu⟩
  rcases (inferInstance : (maximalIdeal (IntegerRing p)).IsPrime).mem_or_mem (show ((q.re:(IntegerRing p))+(q.im:(IntegerRing p))*j)*((q.re:(IntegerRing p))-(q.im:(IntegerRing p))*j)∈maximalIdeal (IntegerRing p) by rw [hf]; exact hpm) with hp|hm
  · apply choose j hj hp
    by_contra hu
    exact hboth ⟨hp,hu⟩
  · apply choose (-j) (by simpa using hj) (by simpa [sub_eq_add_neg] using hm)
    by_contra hu
    exact hboth ⟨by simpa [sub_eq_add_neg] using hu,hm⟩
end
end TunnellCMConcreteOrientation
end

/- TunnellPrimitiveCoordField -/
section
namespace TunnellPrimitiveCoordField
open IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WeierstrassCurve WeierstrassCurve.Affine
open TunnellCoates TunnellKummer TunnellCMTorsionField TunnellFormalQuarter TunnellGaussianEnd
open scoped Polynomial
noncomputable section
theorem equal_degrees {F K M:Type} [Field F] [Field K] [Field M] [CharZero F] [Algebra F ℂ]
    [Algebra F K] [Algebra F M] [Algebra K M] [IsScalarTower F K M] [DecidableEq F] [DecidableEq M]
    (n:ℕ) (hn:0<n) [(E (n:F)).IsElliptic] (i:F) (hi:i^2= -1) (hI:algebraMap F ℂ i=Complex.I)
    {p:ℕ} (hp:p.Prime) (h₂:p≠2) {a:GaussianInt} (ha:a.norm.natAbs=p) (r:ℕ)
    (P:CurvePoints (E (n:F)) M) (hk:cm (n:F) i hi (a^r) P=0) (hord:p^r • P=0)
    (t:M) (ht:t∈coordField (E (n:F)) P) (hd:(minpoly K t).natDegree=(p^r).totient) :
    Module.finrank F (coordField (E (n:F)) P)=(p^r).totient ∧
    ∃ T : CurvePoints (E (n:F)) (algebraicClosure F ℂ),
      cm (n:F) i hi (a^r) T=0 ∧ addOrderOf T=p^r ∧
      IsAbelianGalois F (coordField (E (n:F)) T) ∧
      Module.finrank F (coordField (E (n:F)) T)=(p^r).totient ∧
      Nonempty (coordField (E (n:F)) P ≃ₐ[F] coordField (E (n:F)) T) := by
  classical
  have hfin := TunnellLocalCMCoordDegree.finite_coord n (p^r) hn (pow_pos hp.pos _) P hord
  obtain ⟨T,hT,ho,hg,hf,hd',⟨f⟩⟩ := TunnellLocalCMCoordDegree.embeds_division_field n hn i hi hI hp h₂ ha r P hk
  let D := coordField (E (n:F)) P
  let z:D := ⟨t,ht⟩
  have hle : (p^r).totient≤Module.finrank F D := by
    rw [←hd]
    exact TunnellPreparedRootPlace.degree_lower (K:=K) D.val z
  have htD := LinearMap.finrank_le_finrank_of_injective (f:=f.toLinearMap) f.injective
  have h1 := le_antisymm (htD.trans hd') hle
  have h2 := le_antisymm hd' (hle.trans htD)
  refine ⟨h1,T,hT,ho,hg,h2,⟨AlgEquiv.ofBijective f ⟨f.injective,?_⟩⟩⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=f.toLinearMap) (h1.trans h2.symm)).mp f.injective
end
end TunnellPrimitiveCoordField
end

/- TunnellGlobalTotalRamification -/
section
namespace TunnellGlobalTotalRamification
open NumberField IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open scoped NumberField
noncomputable section
variable {F D:Type*} [Field F] [NumberField F] [Field D] [NumberField D] [Algebra F D]
    [FiniteDimensional F D] [IsGalois F D]
theorem total (v:HeightOneSpectrum (𝓞 F)) (w:HeightOneSpectrum (𝓞 D))
    [w.asIdeal.LiesOver v.asIdeal] {p d:ℕ} (hbase:v.valuation F (p:F)=exp (-1:ℤ))
    (hd:Module.finrank F D=d) (t:D) (ht:(w.valuation D t)^d=w.valuation D (p:D)) :
    w.asIdeal.ramificationIdx (𝓞 F)=d ∧ w.asIdeal.inertiaDeg (𝓞 F)=1 ∧
      ∀ w':HeightOneSpectrum (𝓞 D),w'.asIdeal.LiesOver v.asIdeal → w'=w := by
  let G:=Gal(D/F)
  letI : IsGaloisGroup G (𝓞 F) (𝓞 D) := IsGaloisGroup.of_isFractionRing _ _ _ F D
  let e:=w.asIdeal.ramificationIdx (𝓞 F)
  have he : v.asIdeal.ramificationIdx' w.asIdeal=e := Ideal.ramificationIdx'_eq_ramificationIdx _ _ v.ne_bot
  have h:=valuation_liesOver D v w (p:F)
  rw [hbase,map_natCast (algebraMap F D) p,he,←ht] at h
  have hh:=congrArg (WithZero.log : ℤᵐ⁰→ℤ) h
  rw [log_pow,log_pow,log_exp,Int.nsmul_eq_mul,Int.nsmul_eq_mul] at hh
  have hdiv : d∣e := Int.natCast_dvd_natCast.mp ⟨-log (w.valuation D t),by linarith⟩
  have hcard:=Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 D) G
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal G,Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal G,
    show Nat.card G=Module.finrank F D from IsGalois.card_aut_eq_finrank F D,hd] at hcard
  change _*(e*_)=d at hcard
  have heq : e=d := Nat.dvd_antisymm (by rw [←hcard]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _) hdiv
  rw [heq] at hcard
  have hd₀ : 0<d := hd ▸ Module.finrank_pos
  have hprod : (v.asIdeal.primesOver (𝓞 D)).ncard*w.asIdeal.inertiaDeg (𝓞 F)=1 := by
    apply Nat.eq_of_mul_eq_mul_left hd₀
    simpa only [mul_one,mul_left_comm,mul_assoc] using hcard
  have hc := Nat.eq_one_of_mul_eq_one_right hprod
  have hf := Nat.eq_one_of_mul_eq_one_left hprod
  obtain ⟨q,hq⟩ := Set.ncard_eq_one.mp hc
  have hmem : w.asIdeal∈v.asIdeal.primesOver (𝓞 D) := ⟨inferInstance,inferInstance⟩
  rw [hq,Set.mem_singleton_iff] at hmem
  refine ⟨heq,hf,fun w' h' => ?_⟩
  have hmem' : w'.asIdeal∈v.asIdeal.primesOver (𝓞 D) := ⟨inferInstance,h'⟩
  rw [hq,Set.mem_singleton_iff] at hmem'
  exact HeightOneSpectrum.ext (hmem'.trans hmem.symm)
end
end TunnellGlobalTotalRamification
end

/- TunnellCompletionUniformizer -/
section
namespace TunnellCompletionUniformizer
open IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero NumberField
open scoped NumberField
noncomputable section
variable {F D R K:Type} [Field F] [NumberField F] [Field D] [NumberField D] [Algebra F D]
    [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
theorem uniformizer (v:HeightOneSpectrum (𝓞 F)) (w:HeightOneSpectrum (𝓞 D))
    [w.asIdeal.LiesOver v.asIdeal] {p d:ℕ} (hbase:v.valuation F (p:F)=exp (-1:ℤ))
    (hd:w.asIdeal.ramificationIdx (𝓞 F)=d) (t:D) (ht:(w.valuation D t)^d=w.valuation D (p:D)) :
    ∃ z:w.adicCompletionIntegers D,(z:w.adicCompletion D)=algebraMap D _ t ∧
      maximalIdeal (w.adicCompletionIntegers D)=Ideal.span {z} ∧
      ∃ u:(w.adicCompletionIntegers D)ˣ,(u:w.adicCompletionIntegers D)*z^d=(p:w.adicCompletionIntegers D) := by
  let O:=w.adicCompletionIntegers D
  let M:=w.adicCompletion D
  have e:=valuation_liesOver D v w (p:F)
  rw [map_natCast (algebraMap F D) p,hbase,Ideal.ramificationIdx'_eq_ramificationIdx _ _ v.ne_bot,hd] at e
  have hd₀ : d≠0 := hd ▸ (w.asIdeal.ramificationIdx_pos (𝓞 F)).ne'
  have htv : w.valuation D t=exp (-1:ℤ) := (pow_left_inj₀ zero_le zero_le hd₀).mp (ht.trans e.symm)
  have htM : Valued.v (algebraMap D M t)=exp (-1:ℤ) := (w.valuedAdicCompletion_eq_valuation' t).trans htv
  let z:O:=⟨algebraMap D M t,by
    change Valued.v (algebraMap D M t)≤1
    rw [htM]; exact exp_le_exp.mpr (by decide : (-1:ℤ)≤0)⟩
  have hspan : Ideal.span {z}=maximalIdeal O := by
    simpa only [pow_one] using w.span_singleton_eq_maximalIdeal_pow (x:=z) (e:=1) htM
  let y:M:=(p:M)/(z:M)^d
  have hnon : (z:M)≠0 := (Valuation.ne_zero_iff _).mp (htM.trans_ne exp_ne_zero)
  have hpM : Valued.v (p:M)=Valued.v (z:M)^d := by
    rw [←map_natCast (algebraMap D M) p]
    exact (w.valuedAdicCompletion_eq_valuation' (p:D)).trans (ht.symm.trans (congrArg (·^d) (w.valuedAdicCompletion_eq_valuation' t).symm))
  have hy : Valued.v y=1 := by
    rw [show y=(p:M)/(z:M)^d from rfl,map_div₀,map_pow,hpM,div_self (pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr hnon))]
  have hyn:y≠0 := fun h => by rw [h,map_zero] at hy; exact zero_ne_one hy
  let u:Oˣ :=
    { val:=⟨y,hy.le⟩
      inv:=⟨y⁻¹,by change Valued.v y⁻¹≤1; rw [map_inv₀,hy,inv_one]⟩
      val_inv:=Subtype.ext (mul_inv_cancel₀ hyn)
      inv_val:=Subtype.ext (inv_mul_cancel₀ hyn) }
  refine ⟨z,rfl,hspan.symm,u,Subtype.ext ?_⟩
  change (p:M)/(z:M)^d*(z:M)^d=_
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hnon)]
  exact (map_natCast (algebraMap O M) p).symm
end
end TunnellCompletionUniformizer
end

/- TunnellResiduePrime -/
section
namespace TunnellResiduePrime
open NumberField IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TunnellPadicDivisionSeries TunnellLocalDivisibility
open scoped NumberField
noncomputable section
variable {F:Type} [Field F] [NumberField F] {p:ℕ} [Fact p.Prime]
theorem base (g:F→+*(Local p)) (s:TunnellRestrictedPlaces.Restriction (B:=(IntegerRing p)) g) :
    Nonempty ((𝓞 F ⧸ s.v.asIdeal)≃+*ZMod p) := by
  let e:ResidueField (IntegerRing p)≃+*ZMod p := (ResidueField.mapEquiv (localIntegralEquiv p)).trans PadicInt.residueField
  let f:𝓞 F ⧸ s.v.asIdeal →+* ResidueField (IntegerRing p) := Ideal.quotientMap (maximalIdeal (IntegerRing p)) s.ψ s.prime.le
  let h:=e.toRingHom.comp f
  have hi : Function.Injective h := e.injective.comp (Ideal.quotientMap_injective' s.prime.symm.le)
  have hs : Function.Surjective h := by
    intro x
    exact ⟨(x.val:𝓞 F ⧸ s.v.asIdeal),(map_natCast h _).trans (ZMod.natCast_zmod_val _)⟩
  exact ⟨RingEquiv.ofBijective h ⟨hi,hs⟩⟩
theorem above {D:Type} [Field D] [NumberField D] [Algebra F D] (v:HeightOneSpectrum (𝓞 F)) (w:HeightOneSpectrum (𝓞 D))
    [w.asIdeal.LiesOver v.asIdeal] (hf:w.asIdeal.inertiaDeg (𝓞 F)=1) (e:(𝓞 F ⧸ v.asIdeal)≃+*ZMod p) :
    Nonempty (ResidueField (w.adicCompletionIntegers D)≃+*ZMod p) := by
  let A₀:=𝓞 F ⧸ v.asIdeal
  let B:=𝓞 D ⧸ w.asIdeal
  letI : Field A₀:=Ideal.Quotient.field v.asIdeal
  letI : Field B:=Ideal.Quotient.field w.asIdeal
  have h : Module.finrank A₀ B=1 := (Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal w.asIdeal).symm.trans hf
  let θ:=RingEquiv.ofBijective (algebraMap A₀ B) (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h)
  exact ⟨(w.residueFieldEquivAdicCompletionIntegers (K:=D)).symm.trans (θ.symm.trans e)⟩
end
end TunnellResiduePrime
end

/- TunnellCMSignedFirst -/
section
namespace TunnellCMSignedFirst
open NumberField IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open WeierstrassCurve WeierstrassCurve.Affine TunnellCoates TunnellKummer TunnellGaussianEnd TunnellCMTorsionField
open TunnellLocalDivisibility TunnellPadicDivisionSeries TunnellPreparedRootPlace TunnellRestrictedPlaces TunnellTameParameter
open scoped NumberField Polynomial Classical
noncomputable section
variable {p:ℕ} [Fact p.Prime]
def Signed {D:Type} [Field D] [NumberField D] (w:HeightOneSpectrum (𝓞 D)) (p:ℕ) : Prop :=
  let O:=w.adicCompletionIntegers D
  Nonempty (ResidueField O≃+*ZMod p) ∧
    ∃ (t:O) (u:Oˣ),maximalIdeal O=Ideal.span {t} ∧ (u:O)*t^(p-1)=(p:O) ∧ residue O (u:O)≠ -1
end
end TunnellCMSignedFirst
end

/- TunnellConjugatePrimeIndex -/
section
namespace TunnellConjugatePrimeIndex
open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField IsLocalRing
open TunnellCoates TunnellKummer TunnellGaussianEnd TunnellGaussianPrimeIdeal
open scoped Classical
noncomputable section
variable {D N:Type} [Field D] [Field N] [NumberField D] [NumberField N] [Algebra D N]
variable (v:HeightOneSpectrum (𝓞 D)) (w:HeightOneSpectrum (𝓞 N)) [w.asIdeal.LiesOver v.asIdeal]
theorem selected_mem {F:Type} [Field F] [NumberField F] {B M:Type} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Field M]
    [Algebra B M] [IsFractionRing B M] (e:F→+*M) (s:TunnellRestrictedPlaces.Restriction (B:=B) e)
    (j:F) (hj:j^2= -1) (i:B) (hi:e j=algebraMap B M i) (a b:ℤ) (hm:(a:B)+(b:B)*i∈maximalIdeal B) :
    (a:𝓞 F)+(b:𝓞 F)*integralI j hj∈s.v.asIdeal := by
  have h : s.ψ (integralI j hj)=i := IsFractionRing.injective B M ((s.compat _).trans hi)
  rw [s.prime]
  change s.ψ _∈maximalIdeal B
  rw [map_add,map_mul,map_intCast,map_intCast,h]
  exact hm
end
end TunnellConjugatePrimeIndex
end

/- TunnellSignedUnitRestriction -/
section
namespace TunnellSignedUnitRestriction
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing WithZero
open TunnellRestrictedPlaces
open scoped Classical NumberField
noncomputable section
theorem sign {D N:Type} [Field D] [NumberField D] [Field N] (R:ValuationSubring N)
    [IsDiscreteValuationRing R] (g:D→+*N) (w:Restriction (B:=R) g) {p d:ℕ} (hp:p≠0)
    (t:D) (s:R) (u:Rˣ) (hg:g t=(s:N)) (hu:(u:R)*s^d=(p:R)) (hs:residue R (u:R)≠ -1)
    (z:w.v.adicCompletionIntegers D) (b:(w.v.adicCompletionIntegers D)ˣ)
    (hz:(z:w.v.adicCompletion D)=algebraMap D _ t) (hb:(b:w.v.adicCompletionIntegers D)*z^d=(p:w.v.adicCompletionIntegers D)) :
    residue _ (b:w.v.adicCompletionIntegers D)≠ -1 := by
  let O:=w.v.adicCompletionIntegers D
  let L:=w.v.adicCompletion D
  haveI:CharZero N:=charZero_of_injective_ringHom g.injective
  haveI:CharZero R:=(algebraMap R N).charZero
  have hn:s^d≠0:=by intro h; rw [h,mul_zero] at hu; exact (Nat.cast_ne_zero.mpr hp) hu.symm
  have hsn:(s:N)^d≠0:=by exact_mod_cast hn
  have htn:t^d≠0:=by intro e; apply hsn; rw [←hg,←map_pow,e,map_zero]
  have hzg:(z:L)^d≠0:=by rw [hz,←map_pow]; exact (map_ne_zero_iff _ (algebraMap D L).injective).mpr htn
  let a:D:=(p:D)/t^d
  have ha:g a=(u:N):=by
    change g ((p:D)/t^d)=(u:N)
    rw [map_div₀,map_natCast,map_pow,hg,div_eq_iff hsn]
    exact_mod_cast hu.symm
  have hb':algebraMap D L a=(b:L):=by
    change algebraMap D L ((p:D)/t^d)=(b:L)
    rw [map_div₀,map_natCast,map_pow,←hz,div_eq_iff hzg]
    exact_mod_cast hb.symm
  have unit:IsUnit ((u:R)+1):=(residue_ne_zero_iff_isUnit _).mp (by rw [map_add,map_one]; exact fun e=>hs (eq_neg_of_add_eq_zero_left e))
  let v:=IsDiscreteValuationRing.maximalIdeal R
  have h₁:v.valuation N (g (a+1))=1:=by
    rw [map_add,map_one,ha]
    change v.valuation N (algebraMap R N ((u:R)+1))=1
    rw [valuation_of_algebraMap]
    obtain ⟨c,hc⟩:=unit
    rw [←hc]
    simp [v,IsDiscreteValuationRing.maximalIdeal]
  have h₂:w.v.valuation D (a+1)=1:=by
    apply (pow_left_inj₀ zero_le zero_le w.pos.ne').mp
    rw [w.valuation,h₁,one_pow]
  have h₃:Valued.v (algebraMap D L (a+1))=1:=(w.v.valuedAdicCompletion_eq_valuation' _).trans h₂
  intro h
  have hm:(b:O)+1∈maximalIdeal O:=(residue_eq_zero_iff _).mp (by rw [map_add,map_one,h,neg_add_cancel])
  have hlt:=Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp (show ¬IsUnit ((b:O)+1) from hm)
  rw [map_add,map_one,hb'] at h₃
  exact h₃.not_lt hlt
end
end TunnellSignedUnitRestriction
end

/- TunnellSignedFirstTransfer -/
section
namespace TunnellSignedFirstTransfer
open Complex NumberField IntermediateField IsDedekindDomain IsLocalRing WeierstrassCurve WeierstrassCurve.Affine
open TunnellCMConcreteGaussian TunnellCMConcreteOrientation TunnellCMAnalyticDivisionField TunnellCMPrimeDifference
open TunnellCoates TunnellKummer TunnellCMTorsionField TunnellGaussianPrimeIdeal TunnellPadicDivisionSeries TunnellLocalDivisibility
open TunnellCMExplicitNormWitness TunnellCMLemniscate
open TunnellRestrictedPlaces TunnellGaussianEnd
open scoped Classical NumberField
noncomputable section
variable (n:ℕ) (hn:0<n)
theorem lies_over (T:IntermediateField K (algebraicClosure K ℂ)) [NumberField T] (q:GaussianInt) {p:ℕ} (hp:p.Prime)
    (hnorm:q.re^2+q.im^2=(p:ℤ)) (v:HeightOneSpectrum (𝓞 K))
    (hv:(q.re:𝓞 K)+(q.im:𝓞 K)*integralI i square∈v.asIdeal)
    (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T) (hz:z∈w.asIdeal) (he:(((z:T):(algebraicClosure K ℂ)):ℂ)=(q:ℂ)) :
    w.asIdeal.LiesOver v.asIdeal := by
  let a:𝓞 K:=(q.re:𝓞 K)+(q.im:𝓞 K)*integralI i square
  have ea:algebraMap (𝓞 K) (𝓞 T) a=z:=by
    apply Subtype.ext
    apply T.val.injective
    apply (algebraicClosure K ℂ).val.injective
    change (algebraMap K ℂ) ((q.re:K)+(q.im:K)*i)=(((z:T):(algebraicClosure K ℂ)):ℂ)
    rw [he,GaussianInt.toComplex_def]
    simp only [map_add,map_mul,map_intCast]
    rfl
  let s:=finitePlaceBelow (K:=K) w
  have hs:a∈s.asIdeal:=by change algebraMap (𝓞 K) (𝓞 T) a∈w.asIdeal; rwa [ea]
  have es:s=v:=by by_contra h; exact unique degree i square _ _ hp hnorm v hv s h hs
  exact ⟨congrArg HeightOneSpectrum.asIdeal es.symm⟩
def FirstArithmetic (p:ℕ) (T:IntermediateField K (algebraicClosure K ℂ)) (q:GaussianInt) : Prop :=
  ∀ hT:NumberField T, letI:=hT
  ∀ (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T), z∈w.asIdeal → (((z:T):(algebraicClosure K ℂ)):ℂ)=(q:ℂ) →
    TunnellCMSignedFirst.Signed w p
set_option maxHeartbeats 1700000 in
def LocalData (p:ℕ) (hp:p.Prime) (q:GaussianInt) : Prop :=
  let v:HeightOneSpectrum ℤ:=Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp⟩
  let Q:Type:=v.adicCompletion ℚ
  let Z:ValuationSubring (v.adicCompletion ℚ):=v.adicCompletionIntegers ℚ
  ∀ j:Z,j^2= -1 → IsUnit ((Int.castRingHom Z) q.re-(Int.castRingHom Z) q.im*j) →
  ∃ (N:Type) (fN:Field N),letI:=fN;
  ∃ R:ValuationSubring N,IsDiscreteValuationRing R ∧ ∃ (g:Q→+*N) (f:Z→+*R),IsLocalHom f ∧
    (∀ z:Z,(f z:N)=g z.val) ∧ ∃ (s:R) (u:Rˣ),s∈maximalIdeal R ∧
    (u:R)*s^(p-1)=(p:R) ∧ residue R (u:R)≠ -1 ∧
    (letI:Algebra Q N:=g.toAlgebra; (minpoly Q (s:N)).natDegree=p-1) ∧
    let E₀:WeierstrassCurve N:=⟨0,0,0,-(n:N)^2,0⟩
    ∃ (x y:N) (h:E₀.toAffine.Nonsingular x y) (l:E₀.toAffine.Nonsingular (-x) ((f j:N)*y)),
    let P:=WeierstrassCurve.Affine.Point.some x y h;
    -x/y=(s:N) ∧ addOrderOf P=p ∧ q.re • P+q.im • (.some (-x) ((f j:N)*y) l)=0
theorem transfer {p:ℕ} (hp:p.Prime) (hmod:p%4=1) (q:GaussianInt) (hq:q.norm.natAbs=p) (loc:LocalData n p hp q):
    FirstArithmetic p (analyticLevel K (twistPeriods n hn) q 1) q := by
  letI : (E (n:K)).IsElliptic:=E_elliptic (by norm_num) (by exact_mod_cast hn.ne')
  letI : Fact p.Prime:=⟨hp⟩
  have hnorm:=norm_equation q hq
  have h₂:p≠2:=by omega
  obtain ⟨g,v,j,hj,hij,hplus,hminus⟩:=oriented hmod q hnorm
  letI : Algebra K (Local p):=g.toAlgebra
  have hIC:algebraMap K ℂ i=I:=rfl
  obtain ⟨N,fN,R,hR,G,f,hf,hfg,s,u,hs,hu,hsig,hdeg,x,y,lh,li,hsxy,horder,hcm⟩:=loc j hj hminus
  letI : Field N := fN
  letI : IsDiscreteValuationRing R := hR
  letI : IsLocalHom f := hf
  letI : Algebra (Local p) N := G.toAlgebra
  letI : Algebra K N := (G.comp g).toAlgebra
  letI : IsScalarTower K (Local p) N := .of_algebraMap_eq' rfl
  haveI : CharZero N:=charZero_of_injective_ringHom (G.comp g).injective
  have H:((E (n:K))).baseChange N=E (n:N):=by rw [base_E,map_natCast]
  have hnons:(((E (n:K))).baseChange N).toAffine.Nonsingular x y:=H ▸ lh
  let L:=Point.some x y lh
  let Y:CurvePoints (E (n:K)) N:=Point.some x y hnons
  let φ:=Point.equivOfEq H
  have hY:φ Y=L:=by simp only [φ,Y,L,Point.equivOfEq_some]
  have hiN:algebraMap K N i=(f j:N):=by
    change G (g i)=(f j:N)
    rw [hij,←hfg]
  have hti:φ (baseI (n:K) i square Y)=Point.some (-x) ((f j:N)*y) li:=by
    obtain ⟨e,eq⟩:∃ e,baseI (n:K) i square Y=Point.some (-x) ((algebraMap K N i)*y) e:=⟨_,rfl⟩
    simp only [eq,φ,Point.equivOfEq_some,hiN]
  have hYcm:cm (n:K) i square (q^1) Y=0:=by
    apply φ.injective
    rw [pow_one]
    change φ (q.re • Y+q.im • baseI (n:K) i square Y)=φ 0
    rw [map_add,map_zsmul,map_zsmul,hY,hti,map_zero]
    exact hcm
  have hYo:addOrderOf Y=p:=((addOrderOf_injective φ.toAddMonoidHom φ.injective Y).symm.trans ((congrArg addOrderOf hY).trans horder))
  let D₀:=coordField (E (n:K)) Y
  have hmem:(s:N)∈D₀:=by
    rw [←hsxy]
    change -x/y∈adjoin K {x,y}
    exact (adjoin K {x,y}).div_mem ((adjoin K {x,y}).neg_mem (subset_adjoin K _ (by simp))) (subset_adjoin K _ (by simp))
  obtain ⟨_,U,hU,ho,hG,hd,⟨e⟩⟩:=TunnellPrimitiveCoordField.equal_degrees n hn i square hIC hp h₂ hq 1 Y hYcm
    (by rw [pow_one,←hYo,addOrderOf_nsmul_eq_zero]) (s:N) hmem (by simpa only [pow_one,Nat.totient_prime hp] using hdeg)
  let D:=coordField (E (n:K)) U
  have hd':Module.finrank K D=p-1:=by simpa [D,Nat.totient_prime hp] using hd
  haveI : FiniteDimensional K D:=FiniteDimensional.of_finrank_pos (hd'.trans_gt (by have:=hp.two_le;omega))
  letI : NumberField D:=NumberField.of_module_finite K D
  letI : IsAbelianGalois K D:=hG
  let b:D→ₐ[K]N:=D₀.val.comp e.symm.toAlgHom
  let t:D:=e ⟨(s:N),hmem⟩
  have hbt:b t=(s:N):=by simp [b,t]
  have hspan: maximalIdeal (IntegerRing p)=Ideal.span {(p:IntegerRing p)}:=(base_uniformizer (p:=p)).1
  have hpm:(p:IntegerRing p)∈maximalIdeal (IntegerRing p):=hspan ▸ Ideal.mem_span_singleton_self _
  have hpR:(p:R)∈maximalIdeal R:=by rw [←map_natCast f p]; exact map_nonunit f _ hpm
  obtain ⟨w⟩:=restrict b.toRingHom hp.ne_zero hpR
  haveI hw:=restrict_liesOver g b.toRingHom v w G f hfg b.commutes
  have hrel:s^(p-1)=(p:R)*(u⁻¹:Rˣ):=by rw [←hu,mul_right_comm]; simp
  have hv:=equal_values b.toRingHom w t s hbt u⁻¹ hrel
  have hbase:=uniformizer_restriction g v hp.ne_zero hspan
  obtain ⟨her,hef,uniq⟩:=TunnellGlobalTotalRamification.total v.v w.v hbase hd' t hv
  obtain ⟨z,hzt,hz,bu,hbu⟩:=TunnellCompletionUniformizer.uniformizer v.v w.v hbase her t hv
  have hbs:=TunnellSignedUnitRestriction.sign R b.toRingHom w hp.ne_zero t s u hbt hu hsig z bu hzt hbu
  obtain ⟨ρ₀⟩:=TunnellResiduePrime.base g v
  obtain ⟨ρ⟩:=TunnellResiduePrime.above v.v w.v hef ρ₀
  have eA : D=analyticLevel K (twistPeriods n hn) q 1:=TunnellCMAnalyticDivisionField.actual_level K n hn i square orientation hp h₂ q hq hnorm 0 U hU ho
  rw [←eA]
  intro hD w' a ha hea
  have hm:=TunnellConjugatePrimeIndex.selected_mem g v i square j hij q.re q.im hplus
  have eq:w'=w.v:=uniq w' (lies_over D q hp hnorm v.v hm w' a ha hea)
  subst w'
  exact ⟨⟨ρ⟩,z,bu,hz,hbu,hbs⟩
end
end TunnellSignedFirstTransfer
end


/- EllipticCurves.Mathlib.Chabauty.MvPowerSeriesPDeriv -/
section
section
open Filter Topology
open scoped MvPowerSeries.WithPiTopology
namespace MvPowerSeries
section subst
variable {σ R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

theorem continuous_subst' {τ : Type*} {a : τ → MvPowerSeries σ R}
    (ha : MvPowerSeries.HasSubst a) :
    Continuous (MvPowerSeries.subst a : MvPowerSeries τ R → MvPowerSeries σ R) := by
  classical
  have hc (e : σ →₀ ℕ) : (Function.support fun d : τ →₀ ℕ ↦
      MvPowerSeries.coeff e (d.prod fun s i ↦ (a s) ^ i)).Finite := by
    have h1 := MvPowerSeries.coeff_subst_finite ha
      ((fun _ ↦ 1) : MvPowerSeries τ R) e
    simpa [Function.HasFiniteSupport, show ∀ d, MvPowerSeries.coeff (R := R) d
      ((fun _ ↦ 1) : MvPowerSeries τ R) = 1 from fun d ↦ rfl] using h1
  refine continuous_pi fun e ↦ ?_
  change Continuous fun f : MvPowerSeries τ R ↦ MvPowerSeries.coeff e (MvPowerSeries.subst a f)
  have heq : (fun f : MvPowerSeries τ R ↦ MvPowerSeries.coeff e (MvPowerSeries.subst a f))
      = fun f ↦ ∑ d ∈ (hc e).toFinset,
          MvPowerSeries.coeff d f * MvPowerSeries.coeff e (d.prod fun s i ↦ (a s) ^ i) := by
    funext f
    rw [MvPowerSeries.coeff_subst ha, finsum_eq_sum_of_support_subset]
    · exact Finset.sum_congr rfl fun d _ ↦ smul_eq_mul _ _
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Set.Finite.coe_toFinset, Function.mem_support]
      exact fun h0 ↦ hd (by rw [h0, smul_zero])
  rw [heq]
  exact continuous_finsetSum _ fun d _ ↦
    (MvPowerSeries.WithPiTopology.continuous_coeff R d).mul continuous_const
end subst
variable {σ R : Type*} [CommRing R]

theorem constantCoeff_subst_of_constantCoeff_zero {τ : Type*}
    {a : τ → MvPowerSeries σ R} (ha : HasSubst a)
    (ha' : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries τ R) :
    constantCoeff (subst a f) = constantCoeff f := by
  classical
  rw [constantCoeff_subst ha, finsum_eq_single _ 0 ?_]
  · simp
  · intro d hd
    obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hd
    rw [Finsupp.prod, map_prod, smul_eq_mul,
      Finset.prod_eq_zero hs (by
        rw [map_pow, ha' s, zero_pow (Nat.pos_of_ne_zero
          (Finsupp.mem_support_iff.mp hs)).ne']), mul_zero]

theorem continuous_pderiv [TopologicalSpace R] [IsTopologicalSemiring R] (s : σ) :
    Continuous (pderiv R s : MvPowerSeries σ R → MvPowerSeries σ R) := by
  refine continuous_pi fun d ↦ ?_
  change Continuous fun h : MvPowerSeries σ R ↦ coeff d (pderiv R s h)
  simp only [coeff_pderiv]
  exact (WithPiTopology.continuous_coeff R _).mul continuous_const
theorem pderiv_subst_coe {τ : Type*} [Fintype τ] {a : τ → MvPowerSeries σ R}
    (ha : HasSubst a) (s : σ) (p : MvPolynomial τ R) :
    pderiv R s (subst a (p : MvPowerSeries τ R))
      = ∑ t : τ, subst a (pderiv R t (p : MvPowerSeries τ R)) * pderiv R s (a t) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hCc : subst a (C c : MvPowerSeries τ R) = C c := by
      rw [← coe_substAlgHom ha]
      exact (substAlgHom ha).commutes c
    have h0 : subst a (0 : MvPowerSeries τ R) = 0 := by
      rw [← MvPowerSeries.coe_substAlgHom ha]
      exact map_zero _
    rw [MvPolynomial.coe_C, hCc, pderiv_C]
    symm
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [pderiv_C, h0, zero_mul]
  | add p q hp hq =>
    push_cast
    rw [MvPowerSeries.subst_add ha, map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_add, MvPowerSeries.subst_add ha]
    ring
  | mul_X p i ih =>
    push_cast
    rw [MvPowerSeries.subst_mul ha, MvPowerSeries.subst_X ha, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, ih]
    have hexp (t : τ) : subst a (pderiv R t ((p : MvPowerSeries τ R) * X i))
        = (if i = t then subst a (p : MvPowerSeries τ R) else 0)
          + a i * subst a (pderiv R t (p : MvPowerSeries τ R)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X, Pi.single_apply,
        MvPowerSeries.subst_add ha, MvPowerSeries.subst_mul ha,
        MvPowerSeries.subst_mul ha, MvPowerSeries.subst_X ha]
      split
      · rw [← MvPowerSeries.coe_substAlgHom ha, map_one, mul_one]
      · rw [← MvPowerSeries.coe_substAlgHom ha, map_zero, mul_zero]
    simp only [hexp, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
 
theorem pderiv_subst {τ : Type*} [Fintype τ] {a : τ → MvPowerSeries σ R}
    (ha : HasSubst a) (s : σ) (f : MvPowerSeries τ R) :
    pderiv R s (subst a f) = ∑ t : τ, subst a (pderiv R t f) * pderiv R s (a t) := by
  let : UniformSpace R := ⊥
  let : DiscreteTopology R := ⟨rfl⟩
  have key := MvPowerSeries.WithPiTopology.denseRange_toMvPowerSeries (σ := τ) (R := R)
  have h1 : Continuous fun f : MvPowerSeries τ R ↦ pderiv R s (subst a f) :=
    (continuous_pderiv s).comp (continuous_subst' ha)
  have h2 : Continuous fun f : MvPowerSeries τ R ↦
      ∑ t : τ, subst a (pderiv R t f) * pderiv R s (a t) :=
    continuous_finsetSum _ fun t _ ↦
      ((continuous_subst' ha).comp (continuous_pderiv t)).mul_const _
  exact congrFun (key.equalizer h1 h2 (funext (pderiv_subst_coe ha s))) f
 
theorem pderiv_comm (s t : σ) (h : MvPowerSeries σ R) :
    pderiv R s (pderiv R t h) = pderiv R t (pderiv R s h) := by
  ext d
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv,
    add_right_comm d (Finsupp.single s 1) (Finsupp.single t 1)]
  rcases eq_or_ne s t with rfl | hst
  · ring
  · have h1 : (d + Finsupp.single s 1 : σ →₀ ℕ) t = d t := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hst), add_zero]
    have h2 : (d + Finsupp.single t 1 : σ →₀ ℕ) s = d s := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hst, add_zero]
    rw [h1, h2]
    ring
 
theorem pderiv_subst_eq_zero {τ : Type*} [Finite τ] {a : τ → MvPowerSeries σ R}
    (ha : HasSubst a) (s : σ) (hz : ∀ t, pderiv R s (a t) = 0) (f : MvPowerSeries τ R) :
    pderiv R s (subst a f) = 0 := by
  cases nonempty_fintype τ
  rw [pderiv_subst ha]
  exact Finset.sum_eq_zero fun t _ ↦ by rw [hz t, mul_zero]
theorem coeff_X_mul_pderiv (s : σ) (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff d (X s * pderiv R s f) = ((d s : ℕ) : R) * coeff d f := by
  classical
  rw [mul_comm, show (X s : MvPowerSeries σ R) = monomial (Finsupp.single s 1) 1 from rfl,
    coeff_mul_monomial]
  rcases eq_or_ne (d s) 0 with h0 | h0
  · rw [if_neg fun hle ↦ by simpa [h0] using Finsupp.single_le_iff.mp hle, h0]
    simp
  · have hle : Finsupp.single s 1 ≤ d :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h0)
    rw [if_pos hle, mul_one, coeff_pderiv, tsub_add_cancel_of_le hle, Finsupp.tsub_apply,
      Finsupp.single_eq_same, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h0)]
    ring

theorem coeff_sum_X_mul_pderiv [Fintype σ] (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff d (∑ s, X s * pderiv R s f) = ((d.degree : ℕ) : R) * coeff d f := by
  rw [map_sum, Finset.sum_congr rfl fun s _ ↦ coeff_X_mul_pderiv s f d, ← Finset.sum_mul,
    Finsupp.degree_eq_sum]
  push_cast
  rfl
theorem coeff_rename_equiv {τ : Type*} (e : σ ≃ τ) (f : MvPowerSeries σ R) (d : τ →₀ ℕ) :
    coeff d (rename (⇑e) f) = coeff (Finsupp.equivMapDomain e.symm d) f := by
  have hemb : Finsupp.embDomain e.toEmbedding = Finsupp.equivMapDomain (M := ℕ) e := by
    funext v
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain]
    rfl
  have hd : Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d) = d := by
    rw [hemb, ← Finsupp.equivMapDomain_trans, Equiv.symm_trans_self,
      Finsupp.equivMapDomain_refl]
  calc coeff d (rename (⇑e) f)
      = coeff (Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d))
          (rename (⇑e) f) := by rw [hd]
    _ = coeff (Finsupp.equivMapDomain e.symm d) f := coeff_embDomain_rename _ _ _
 
theorem rename_pderiv {τ : Type*} (e : σ ≃ τ) (s : σ) (f : MvPowerSeries σ R) :
    rename (⇑e) (pderiv R s f) = pderiv R (e s) (rename (⇑e) f) := by
  ext d
  rw [coeff_pderiv, coeff_rename_equiv, coeff_rename_equiv, coeff_pderiv]
  have h1 : Finsupp.equivMapDomain e.symm (d + Finsupp.single (e s) 1)
      = Finsupp.equivMapDomain e.symm d + Finsupp.single s 1 := by
    ext t
    classical
    simp [Finsupp.single_apply, e.injective.eq_iff]
  have h2 : Finsupp.equivMapDomain e.symm d s = d (e s) := by simp
  rw [h1, h2]
 
theorem map_pderiv {S : Type*} [CommRing S] (f : R →+* S) (s : σ) (g : MvPowerSeries σ R) :
    map f (pderiv R s g) = pderiv S s (map f g) := by
  ext d
  rw [coeff_map, coeff_pderiv, coeff_pderiv, coeff_map, map_mul, map_add, map_natCast, map_one]
end MvPowerSeries
end
end

/- EllipticCurves.Mathlib.Chabauty.AdicTopology -/
section
section
variable {R : Type*} [CommRing R] [TopologicalSpace R] {I : Ideal R}
 
theorem IsAdic.isLinearTopology (hI : IsAdic I) : IsLinearTopology R R :=
  IsLinearTopology.mk_of_hasBasis _ hI.hasBasis_nhds_zero
 
theorem IsAdic.nonarchimedeanRing (hI : IsAdic I) : NonarchimedeanRing R := by
  simp only [IsAdic] at hI
  subst hI
  exact I.nonarchimedean
 
theorem IsAdic.isOpen_pow (hI : IsAdic I) (n : ℕ) :
    IsOpen ((I ^ n : Ideal R) : Set R) := by
  simp only [IsAdic] at hI
  subst hI
  let : TopologicalSpace R := I.adicTopology
  exact (I.openAddSubgroup n).isOpen'
 
theorem IsAdic.isClosed_pow (hI : IsAdic I) (n : ℕ) :
    IsClosed ((I ^ n : Ideal R) : Set R) := by
  have hopen := hI.isOpen_pow n
  simp only [IsAdic] at hI
  subst hI
  let : TopologicalSpace R := I.adicTopology
  have : NonarchimedeanRing R := I.nonarchimedean
  exact AddSubgroup.isClosed_of_isOpen (I ^ n).toAddSubgroup hopen
 
theorem IsAdic.isTopologicallyNilpotent_of_mem (hI : IsAdic I) {a : R} (ha : a ∈ I) :
    IsTopologicallyNilpotent a := by
  suffices ∀ m : ℕ, ∃ n₀, ∀ n, n₀ ≤ n → a ^ n ∈ I ^ m by
    simpa [IsTopologicallyNilpotent, hI.hasBasis_nhds_zero.tendsto_right_iff]
  exact fun m ↦ ⟨m, fun n hn ↦ Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow ha _)⟩
end
end

/- EllipticCurves.Mathlib.Chabauty.PSeries -/
section
section
open PowerSeries IsLocalRing Filter Topology
open scoped PowerSeries.WithPiTopology
namespace ChabautyColeman
namespace PSeries
variable {O : Type*} [CommRing O] [UniformSpace O]

noncomputable def eval (z₀ : O) (h : O⟦X⟧) : O :=
  PowerSeries.eval₂ (RingHom.id O) z₀ h
theorem eval_eq_eval₂ (z₀ : O) (h : O⟦X⟧) : eval z₀ h = PowerSeries.eval₂ (RingHom.id O) z₀ h :=
  rfl
@[simp]
theorem eval_coe (f : Polynomial O) (z₀ : O) : eval z₀ (f : O⟦X⟧) = f.eval z₀ := by
  rw [eval_eq_eval₂, eval₂_coe, Polynomial.eval₂_id]
@[simp]
theorem eval_C (r : O) (z₀ : O) : eval z₀ (C r) = r :=
  eval₂_C _ _ r
@[simp]
theorem eval_X (z₀ : O) : eval z₀ (X : O⟦X⟧) = z₀ :=
  eval₂_X _ _
variable [IsLocalRing O] [Fact (IsAdic (maximalIdeal O))]
instance instIsLinearTopology : IsLinearTopology O O :=
  (Fact.out : IsAdic (maximalIdeal O)).isLinearTopology
instance instNonarchimedeanRing : NonarchimedeanRing O :=
  (Fact.out : IsAdic (maximalIdeal O)).nonarchimedeanRing
theorem isClosed_maximalIdeal : IsClosed ((maximalIdeal O : Ideal O) : Set O) := by
  have := IsAdic.isClosed_pow (I := maximalIdeal O) Fact.out 1
  simpa using this
 
theorem hasEval_of_mem {z₀ : O} (hz₀ : z₀ ∈ maximalIdeal O) : PowerSeries.HasEval z₀ :=
  (Fact.out : IsAdic (maximalIdeal O)).isTopologicallyNilpotent_of_mem hz₀
variable [IsUniformAddGroup O] [CompleteSpace O]
variable [T2Space O]
variable [IsTopologicalRing O]
variable {z₀ : O} (hz₀ : z₀ ∈ maximalIdeal O)
 
noncomputable def evalRingHom (hz₀ : z₀ ∈ maximalIdeal O) : O⟦X⟧ →+* O :=
  PowerSeries.eval₂Hom (φ := RingHom.id O) continuous_id (hasEval_of_mem hz₀)
theorem coe_evalRingHom : ⇑(evalRingHom hz₀) = eval z₀ :=
  coe_eval₂Hom (φ := RingHom.id O) continuous_id (hasEval_of_mem hz₀)
@[simp]
theorem evalRingHom_apply (h : O⟦X⟧) : evalRingHom hz₀ h = eval z₀ h :=
  congrFun (coe_evalRingHom hz₀) h
include hz₀
omit hz₀
variable {k : O⟦X⟧} (hk : constantCoeff k ∈ maximalIdeal O)
end PSeries
end ChabautyColeman
section instantiation
end instantiation
end
end

/- EllipticCurves.Mathlib.Chabauty.MvPSeries -/
section
section
open MvPowerSeries IsLocalRing Filter Topology
open scoped MvPowerSeries.WithPiTopology
namespace ChabautyColeman
namespace MvPSeries
variable {σ : Type*} {O : Type*} [CommRing O] [UniformSpace O]

noncomputable def eval (z₀ : σ → O) (h : MvPowerSeries σ O) : O :=
  MvPowerSeries.eval₂ (RingHom.id O) z₀ h
@[simp]
theorem eval_C (r : O) (z₀ : σ → O) : eval z₀ (C r) = r :=
  eval₂_C _ _ r
@[simp]
theorem eval_X (z₀ : σ → O) (s : σ) : eval z₀ (X s) = z₀ s :=
  eval₂_X _ _ s
@[simp]
theorem eval_zero (z₀ : σ → O) : eval z₀ (0 : MvPowerSeries σ O) = 0 := by
  rw [show (0 : MvPowerSeries σ O) = C 0 from (map_zero _).symm, eval_C]
section substContinuity
variable [IsTopologicalRing O]
lemma continuous_substAlgHom {τ : Type*} {a : τ → MvPowerSeries σ O}
    (ha : MvPowerSeries.HasSubst a) :
    Continuous (MvPowerSeries.substAlgHom (R := O) (S := O) ha) := by
  rw [MvPowerSeries.coe_substAlgHom]
  exact MvPowerSeries.continuous_subst' ha
end substContinuity
variable [IsLocalRing O] [Fact (IsAdic (maximalIdeal O))]

theorem hasEval_of_mem [Finite σ] {z₀ : σ → O} (hz₀ : ∀ i, z₀ i ∈ maximalIdeal O) :
    MvPowerSeries.HasEval z₀ where
  hpow i := (Fact.out : IsAdic (maximalIdeal O)).isTopologicallyNilpotent_of_mem (hz₀ i)
  tendsto_zero := by
    rw [Filter.cofinite_eq_bot]
    exact tendsto_bot
variable [IsUniformAddGroup O] [CompleteSpace O]
variable [T2Space O] [IsTopologicalRing O]
variable {τ : Type*}
variable {z₀ : σ → O} (hz₀ : MvPowerSeries.HasEval z₀)
include hz₀ in
 
theorem hasSum_eval (h : MvPowerSeries σ O) :
    HasSum (fun d : σ →₀ ℕ ↦ coeff d h * d.prod fun s e ↦ z₀ s ^ e) (eval z₀ h) :=
  hasSum_eval₂ continuous_id hz₀ h
 
noncomputable def evalRingHom (hz₀ : MvPowerSeries.HasEval z₀) : MvPowerSeries σ O →+* O :=
  MvPowerSeries.eval₂Hom (φ := RingHom.id O) continuous_id hz₀
theorem coe_evalRingHom : ⇑(evalRingHom hz₀) = eval z₀ :=
  coe_eval₂Hom (φ := RingHom.id O) continuous_id hz₀
@[simp]
theorem evalRingHom_apply (h : MvPowerSeries σ O) : evalRingHom hz₀ h = eval z₀ h :=
  congrFun (coe_evalRingHom hz₀) h
include hz₀
theorem eval_sub (h₁ h₂ : MvPowerSeries σ O) :
    eval z₀ (h₁ - h₂) = eval z₀ h₁ - eval z₀ h₂ := by
  simpa using map_sub (evalRingHom hz₀) h₁ h₂
include hz₀ in

theorem eval_sub_constantCoeff_mem (hmem : ∀ i, z₀ i ∈ maximalIdeal O)
    (h : MvPowerSeries σ O) :
    eval z₀ h - constantCoeff h ∈ maximalIdeal O := by
  classical
  have htot := hasSum_eval hz₀ h
  have hupd := htot.update 0 0
  have hval : ∀ d : σ →₀ ℕ, Function.update
      (fun d : σ →₀ ℕ ↦ coeff d h * d.prod fun s e ↦ z₀ s ^ e) 0 0 d
        ∈ maximalIdeal O := by
    intro d
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · rw [Function.update_of_ne hd]
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
      rw [Finsupp.prod, ← Finset.prod_erase_mul _ _ hi]
      refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ ?_ _ ?_))
      · exact hmem i
      · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hmemsum : (∑' d, Function.update
      (fun d : σ →₀ ℕ ↦ coeff d h * d.prod fun s e ↦ z₀ s ^ e) 0 0 d)
        ∈ maximalIdeal O :=
    tsum_mem PSeries.isClosed_maximalIdeal hval
  rw [hupd.tsum_eq] at hmemsum
  simpa [Finsupp.prod_zero_index, zero_sub, neg_add_eq_sub] using hmemsum
include hz₀ in

theorem eval_mem_maximalIdeal (hmem : ∀ i, z₀ i ∈ maximalIdeal O)
    (h : MvPowerSeries σ O) (hcc : constantCoeff h ∈ maximalIdeal O) :
    eval z₀ h ∈ maximalIdeal O := by
  have := Ideal.add_mem _ (eval_sub_constantCoeff_mem hz₀ hmem h) hcc
  simpa using this
section algHomCompat
variable {τ : Type*} {ψ : MvPowerSeries τ O →ₐ[O] MvPowerSeries σ O} (hψ : Continuous ψ)
include hψ

theorem eval_algHom (h : MvPowerSeries τ O) :
    eval z₀ (ψ h) = eval (fun s ↦ eval z₀ (ψ (MvPowerSeries.X s))) h := by
  have hcont : Continuous ((MvPowerSeries.aeval hz₀).comp ψ) := by
    rw [AlgHom.coe_comp]
    exact (MvPowerSeries.continuous_aeval hz₀).comp hψ
  have happ := congrFun (congrArg DFunLike.coe (MvPowerSeries.aeval_unique hcont)) h
  have hXs : (fun s ↦ ((MvPowerSeries.aeval hz₀).comp ψ) (MvPowerSeries.X s))
      = fun s ↦ eval z₀ (ψ (MvPowerSeries.X s)) := by
    funext s
    rw [AlgHom.comp_apply]
    exact congrFun (MvPowerSeries.coe_aeval hz₀) _
  have h1 : ((MvPowerSeries.aeval hz₀).comp ψ) h = eval z₀ (ψ h) := by
    rw [AlgHom.comp_apply]
    exact congrFun (MvPowerSeries.coe_aeval hz₀) _
  have h2 : (MvPowerSeries.aeval (MvPowerSeries.HasEval.X.map hcont)) h
      = eval (fun s ↦ eval z₀ (ψ (MvPowerSeries.X s))) h := by
    rw [← hXs]
    exact congrFun (MvPowerSeries.coe_aeval _) h
  rw [← h1, ← happ, h2]
end algHomCompat
section subst
variable {τ : Type*} {a : τ → MvPowerSeries σ O} (ha : MvPowerSeries.HasSubst a)
include ha
 
theorem eval_subst (h : MvPowerSeries τ O) :
    eval z₀ (MvPowerSeries.subst a h) = eval (fun s ↦ eval z₀ (a s)) h := by
  have := eval_algHom hz₀ (continuous_substAlgHom ha) h
  simpa [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_X ha] using this
end subst
end MvPSeries
end ChabautyColeman
end
end

/- EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Basic -/
section
section
open MvPowerSeries IsLocalRing Filter Topology
open scoped MvPowerSeries.WithPiTopology
namespace ChabautyColeman
section families
variable {O : Type*} [CommRing O] {ι : Type*}

noncomputable def assocLeftFam (F : ι → MvPowerSeries (ι ⊕ ι) O) :
    ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O :=
  Sum.elim
    (fun j ↦ MvPowerSeries.subst
      (Sum.elim (fun a ↦ X (Sum.inl a)) fun b ↦ X (Sum.inr (Sum.inl b))) (F j))
    fun j ↦ X (Sum.inr (Sum.inr j))

noncomputable def assocRightFam (F : ι → MvPowerSeries (ι ⊕ ι) O) :
    ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O :=
  Sum.elim
    (fun j ↦ X (Sum.inl j))
    fun j ↦ MvPowerSeries.subst
      (Sum.elim (fun a ↦ X (Sum.inr (Sum.inl a))) fun b ↦ X (Sum.inr (Sum.inr b))) (F j)
end families
variable (O : Type*) [CommRing O] (ι : Type*)

structure FormalGroupLaw where
   
  F : ι → MvPowerSeries (ι ⊕ ι) O
  zero_constantCoeff : ∀ i, constantCoeff (F i) = 0
  add_zero' : ∀ i, MvPowerSeries.subst
    (Sum.elim MvPowerSeries.X fun _ ↦ 0 : ι ⊕ ι → MvPowerSeries ι O) (F i)
    = MvPowerSeries.X i
  zero_add' : ∀ i, MvPowerSeries.subst
    (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → MvPowerSeries ι O) (F i)
    = MvPowerSeries.X i
  comm' : ∀ i, MvPowerSeries.subst (fun s ↦ MvPowerSeries.X s.swap) (F i) = F i
  assoc' : ∀ i, MvPowerSeries.subst (assocLeftFam F) (F i)
    = MvPowerSeries.subst (assocRightFam F) (F i)
namespace FormalGroupLaw
variable {O ι} (Φ : FormalGroupLaw O ι)
section hasSubst
variable [Finite ι]
lemma hasSubst_unitR :
    MvPowerSeries.HasSubst
      (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
lemma hasSubst_unitL :
    MvPowerSeries.HasSubst
      (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → MvPowerSeries ι O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
lemma hasSubst_swap :
    MvPowerSeries.HasSubst
      (fun s : ι ⊕ ι ↦ (MvPowerSeries.X s.swap : MvPowerSeries (ι ⊕ ι) O)) :=
  hasSubst_of_constantCoeff_zero fun s ↦ by simp
lemma hasSubst_emb12 :
    MvPowerSeries.HasSubst
      (Sum.elim (fun a : ι ↦ X (Sum.inl a)) (fun b : ι ↦ X (Sum.inr (Sum.inl b)))
        : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
lemma hasSubst_emb23 :
    MvPowerSeries.HasSubst
      (Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a)))
        (fun b : ι ↦ X (Sum.inr (Sum.inr b)))
        : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) :=
  hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
lemma hasSubst_assocLeft :
    MvPowerSeries.HasSubst (assocLeftFam Φ.F) := by
  refine hasSubst_of_constantCoeff_zero ?_
  rintro (j | j)
  · exact constantCoeff_subst_eq_zero (hasSubst_emb12 (O := O) (ι := ι))
      (by rintro (a | b) <;> simp) (Φ.zero_constantCoeff j)
  · simp [assocLeftFam]
lemma hasSubst_assocRight :
    MvPowerSeries.HasSubst (assocRightFam Φ.F) := by
  refine hasSubst_of_constantCoeff_zero ?_
  rintro (j | j)
  · simp [assocRightFam]
  · exact constantCoeff_subst_eq_zero (hasSubst_emb23 (O := O) (ι := ι))
      (by rintro (a | b) <;> simp) (Φ.zero_constantCoeff j)
end hasSubst
section diffMatrix

noncomputable def diffMatrix : Matrix ι ι (MvPowerSeries ι O) :=
  Matrix.of fun i j ↦ MvPowerSeries.subst
    (Sum.elim MvPowerSeries.X fun _ ↦ 0 : ι ⊕ ι → MvPowerSeries ι O)
    (MvPowerSeries.pderiv O (Sum.inr j) (Φ.F i))
variable [DecidableEq ι]
 
theorem diffMatrix_map_constantCoeff [Finite ι] :
    Φ.diffMatrix.map (constantCoeff (R := O)) = 1 := by
  cases nonempty_fintype ι
  ext i j
  rw [Matrix.map_apply, Matrix.one_apply]
  have hch := MvPowerSeries.pderiv_subst (hasSubst_unitL (O := O) (ι := ι)) j (Φ.F i)
  rw [Φ.zero_add' i, MvPowerSeries.pderiv_X] at hch
  have hsum : ∑ t : ι ⊕ ι,
      MvPowerSeries.subst (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → _)
        (MvPowerSeries.pderiv O t (Φ.F i))
      * MvPowerSeries.pderiv O j
        ((Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → MvPowerSeries ι O) t)
      = MvPowerSeries.subst (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → _)
        (MvPowerSeries.pderiv O (Sum.inr j) (Φ.F i)) := by
    rw [Fintype.sum_sum_type]
    simp [MvPowerSeries.pderiv_X, Pi.single_apply, mul_ite, Finset.sum_ite_eq']
  rw [hsum] at hch
  have h1 : constantCoeff (Φ.diffMatrix i j)
      = constantCoeff (MvPowerSeries.pderiv O (Sum.inr j) (Φ.F i)) :=
    MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero hasSubst_unitR
      (by rintro (a | a) <;> simp) _
  have h2 : constantCoeff (MvPowerSeries.subst
        (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → MvPowerSeries ι O)
        (MvPowerSeries.pderiv O (Sum.inr j) (Φ.F i)))
      = constantCoeff (MvPowerSeries.pderiv O (Sum.inr j) (Φ.F i)) :=
    MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero hasSubst_unitL
      (by rintro (a | a) <;> simp) _
  rw [h1, ← h2, ← hch]
  simp [Pi.single_apply]
 
theorem isUnit_diffMatrix [Fintype ι] : IsUnit Φ.diffMatrix := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : constantCoeff Φ.diffMatrix.det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Φ.diffMatrix_map_constantCoeff,
      Matrix.det_one]
  rw [MvPowerSeries.isUnit_iff_constantCoeff, hdet]
  exact isUnit_one
 
theorem diffMatrixInv_map_constantCoeff [Fintype ι] :
    Φ.diffMatrix⁻¹.map (constantCoeff (R := O)) = 1 := by
  have hNM : Φ.diffMatrix⁻¹ * Φ.diffMatrix = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp Φ.isUnit_diffMatrix)
  have hmap := congrArg
    (fun A : Matrix ι ι (MvPowerSeries ι O) ↦ A.map (constantCoeff (R := O))) hNM
  simp only [Matrix.map_mul, Matrix.map_one (constantCoeff (R := O)) (map_zero _)
    (map_one _)] at hmap
  rw [Φ.diffMatrix_map_constantCoeff, mul_one] at hmap
  exact hmap
end diffMatrix
section baseChange
variable {O' : Type*} [CommRing O'] [Finite ι]

noncomputable def map (f : O →+* O') (Φ : FormalGroupLaw O ι) : FormalGroupLaw O' ι where
  F i := MvPowerSeries.map f (Φ.F i)
  zero_constantCoeff i := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      Φ.zero_constantCoeff i, map_zero]
  add_zero' i := by
    have h := congrArg (MvPowerSeries.map f) (Φ.add_zero' i)
    rw [MvPowerSeries.map_subst (hasSubst_unitR), MvPowerSeries.map_X] at h
    rw [← h]
    congr 1
    funext s
    rcases s with j | j <;> simp
  zero_add' i := by
    have h := congrArg (MvPowerSeries.map f) (Φ.zero_add' i)
    rw [MvPowerSeries.map_subst (hasSubst_unitL), MvPowerSeries.map_X] at h
    rw [← h]
    congr 1
    funext s
    rcases s with j | j <;> simp
  comm' i := by
    have h := congrArg (MvPowerSeries.map f) (Φ.comm' i)
    rw [MvPowerSeries.map_subst (hasSubst_swap)] at h
    rw [← h]
    congr 1
    funext s
    simp
  assoc' i := by
    have hL : (fun s ↦ MvPowerSeries.map f (assocLeftFam Φ.F s))
        = assocLeftFam (fun j ↦ MvPowerSeries.map f (Φ.F j)) := by
      funext s
      rcases s with j | j
      · change MvPowerSeries.map f (MvPowerSeries.subst _ (Φ.F j)) = _
        rw [MvPowerSeries.map_subst (hasSubst_emb12 (O := O) (ι := ι))]
        congr 1
        funext s'; rcases s' with a | b <;> simp
      · simp [assocLeftFam]
    have hR : (fun s ↦ MvPowerSeries.map f (assocRightFam Φ.F s))
        = assocRightFam (fun j ↦ MvPowerSeries.map f (Φ.F j)) := by
      funext s
      rcases s with j | j
      · simp [assocRightFam]
      · change MvPowerSeries.map f (MvPowerSeries.subst _ (Φ.F j)) = _
        rw [MvPowerSeries.map_subst (hasSubst_emb23 (O := O) (ι := ι))]
        congr 1
        funext s'; rcases s' with a | b <;> simp
    have h := congrArg (MvPowerSeries.map f) (Φ.assoc' i)
    rw [MvPowerSeries.map_subst (hasSubst_assocLeft Φ),
      MvPowerSeries.map_subst (hasSubst_assocRight Φ), hL, hR] at h
    exact h
 
theorem diffMatrix_map (f : O →+* O') :
    (Φ.map f).diffMatrix = Φ.diffMatrix.map (MvPowerSeries.map f) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.map_apply]
  have hfam : (fun s ↦ MvPowerSeries.map f ((Sum.elim MvPowerSeries.X (fun _ ↦ 0)
        : ι ⊕ ι → MvPowerSeries ι O) s))
      = (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O') := by
    funext s; rcases s with a | a <;> simp
  calc (Φ.map f).diffMatrix i j
      = MvPowerSeries.subst (Sum.elim MvPowerSeries.X (fun _ ↦ 0)
            : ι ⊕ ι → MvPowerSeries ι O')
          (MvPowerSeries.map f (pderiv O (Sum.inr j) (Φ.F i))) := by
        rw [MvPowerSeries.map_pderiv]; rfl
    _ = MvPowerSeries.map f (MvPowerSeries.subst
          (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
          (pderiv O (Sum.inr j) (Φ.F i))) := by
        rw [MvPowerSeries.map_subst hasSubst_unitR, hfam]
    _ = MvPowerSeries.map f (Φ.diffMatrix i j) := rfl
variable [Fintype ι] [DecidableEq ι]

theorem diffMatrixInv_map (f : O →+* O') :
    (Φ.map f).diffMatrix⁻¹ = Φ.diffMatrix⁻¹.map (MvPowerSeries.map f) := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp Φ.isUnit_diffMatrix
  refine Matrix.inv_eq_left_inv ?_
  rw [diffMatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
    Matrix.nonsing_inv_mul _ hunit, map_one]
end baseChange
end FormalGroupLaw
end ChabautyColeman
end
end

/- EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Invariance -/
section
section
open MvPowerSeries IsLocalRing Filter Topology
open scoped MvPowerSeries.WithPiTopology
namespace ChabautyColeman
namespace FormalGroupLaw
variable {O : Type*} [CommRing O] {ι : Type*} (Φ : FormalGroupLaw O ι)
lemma eq_zero_of_transpose_mul_mul {R : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {M B : Matrix ι ι R} (hM : IsUnit M.det) (h : M.transpose * B * M = 0) :
    B = 0 := by
  calc B = M.transpose⁻¹ * M.transpose * B * (M * M⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_transpose _ hM),
          Matrix.mul_nonsing_inv _ hM, one_mul, mul_one]
    _ = M.transpose⁻¹ * (M.transpose * B * M) * M⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, mul_zero, zero_mul]
section invariance
open MvPowerSeries
lemma subst_zero' {τ : Type*} {a : τ → MvPowerSeries (ι ⊕ ι) O}
    (ha : MvPowerSeries.HasSubst a) :
    MvPowerSeries.subst a (0 : MvPowerSeries τ O) = 0 := by
  rw [← coe_substAlgHom ha]
  exact map_zero _
lemma subst_unitR_pderiv_F (a k : ι) :
    MvPowerSeries.subst (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
        (pderiv O (Sum.inr k) (Φ.F a))
      = Φ.diffMatrix a k := rfl
lemma rename_sumComm_F (j : ι) :
    rename (⇑(Equiv.sumComm ι ι)) (Φ.F j) = Φ.F j := by
  rw [rename_eq_subst]
  exact Φ.comm' j
variable [Finite ι]
lemma hasSubst_F : MvPowerSeries.HasSubst fun j : ι ↦ Φ.F j :=
  hasSubst_of_constantCoeff_zero fun j ↦ Φ.zero_constantCoeff j
lemma hasSubst_Yemb :
    MvPowerSeries.HasSubst fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O) :=
  hasSubst_of_constantCoeff_zero fun s ↦ by simp
lemma hasSubst_C0 :
    MvPowerSeries.HasSubst
      (Sum.elim (fun a : ι ↦ X (Sum.inl a))
        (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0)
        : ι ⊕ ι ⊕ ι → MvPowerSeries (ι ⊕ ι) O) := by
  refine hasSubst_of_constantCoeff_zero ?_
  rintro (a | b | c) <;> simp
lemma subst_C0_assocLeft (h : MvPowerSeries (ι ⊕ ι) O) :
    MvPowerSeries.subst
        (Sum.elim (fun a : ι ↦ X (Sum.inl a))
          (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0))
        (MvPowerSeries.subst (assocLeftFam Φ.F) h)
      = MvPowerSeries.subst (Sum.elim (fun j : ι ↦ Φ.F j) fun _ ↦ 0) h := by
  rw [subst_comp_subst_apply (hasSubst_assocLeft Φ) hasSubst_C0]
  congr 1
  funext t
  rcases t with j | j
  · change MvPowerSeries.subst _ (MvPowerSeries.subst _ (Φ.F j)) = _
    rw [subst_comp_subst_apply hasSubst_emb12 hasSubst_C0]
    have hfam : (fun s : ι ⊕ ι ↦ MvPowerSeries.subst
          (Sum.elim (fun a : ι ↦ X (Sum.inl a))
            (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0))
          ((Sum.elim (fun a : ι ↦ X (Sum.inl a)) fun b : ι ↦ X (Sum.inr (Sum.inl b))
            : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) s))
        = fun s : ι ⊕ ι ↦ (X s : MvPowerSeries (ι ⊕ ι) O) := by
      funext s
      rcases s with a | b <;>
        simp [MvPowerSeries.subst_X hasSubst_C0]
    rw [hfam, subst_self]
    rfl
  · change MvPowerSeries.subst _ (X (Sum.inr (Sum.inr j)) : MvPowerSeries (ι ⊕ ι ⊕ ι) O) = _
    rw [MvPowerSeries.subst_X hasSubst_C0]
    rfl
lemma subst_F_diffMatrix (i k : ι) :
    MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix i k)
      = MvPowerSeries.subst (Sum.elim (fun j : ι ↦ Φ.F j) fun _ ↦ 0)
          (pderiv O (Sum.inr k) (Φ.F i)) := by
  change MvPowerSeries.subst _ (MvPowerSeries.subst _ (pderiv O (Sum.inr k) (Φ.F i))) = _
  rw [subst_comp_subst_apply hasSubst_unitR (hasSubst_F Φ)]
  congr 1
  funext t
  rcases t with a | a
  · change MvPowerSeries.subst _ (X a : MvPowerSeries ι O) = _
    rw [MvPowerSeries.subst_X (hasSubst_F Φ)]
    rfl
  · change MvPowerSeries.subst _ (0 : MvPowerSeries ι O) = _
    rw [subst_zero' (hasSubst_F Φ)]
    rfl
lemma subst_F_Yzero (j : ι) :
    MvPowerSeries.subst
        (Sum.elim (fun a : ι ↦ (X (Sum.inr a) : MvPowerSeries (ι ⊕ ι) O)) fun _ ↦ 0)
        (Φ.F j)
      = X (Sum.inr j) := by
  have hax := congrArg
    (MvPowerSeries.subst fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
    (Φ.add_zero' j)
  rw [MvPowerSeries.subst_X hasSubst_Yemb, subst_comp_subst_apply hasSubst_unitR hasSubst_Yemb]
    at hax
  rw [← hax]
  congr 1
  funext t
  rcases t with a | a <;>
    simp [MvPowerSeries.subst_X hasSubst_Yemb, subst_zero' hasSubst_Yemb]
lemma subst_C0_assocRight (h : MvPowerSeries (ι ⊕ ι) O) :
    MvPowerSeries.subst
        (Sum.elim (fun a : ι ↦ X (Sum.inl a))
          (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0))
        (MvPowerSeries.subst (assocRightFam Φ.F) h)
      = h := by
  rw [subst_comp_subst_apply (hasSubst_assocRight Φ) hasSubst_C0]
  have hfam : (fun t : ι ⊕ ι ↦ MvPowerSeries.subst
        (Sum.elim (fun a : ι ↦ X (Sum.inl a))
          (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0))
        (assocRightFam Φ.F t))
      = fun t : ι ⊕ ι ↦ (X t : MvPowerSeries (ι ⊕ ι) O) := by
    funext t
    rcases t with j | j
    · change MvPowerSeries.subst _ (X (Sum.inl j) : MvPowerSeries (ι ⊕ ι ⊕ ι) O) = _
      rw [MvPowerSeries.subst_X hasSubst_C0]
      rfl
    · change MvPowerSeries.subst _ (MvPowerSeries.subst _ (Φ.F j)) = _
      rw [subst_comp_subst_apply hasSubst_emb23 hasSubst_C0]
      have hfam2 : (fun s : ι ⊕ ι ↦ MvPowerSeries.subst
            (Sum.elim (fun a : ι ↦ X (Sum.inl a))
              (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0))
            ((Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a)))
              fun b : ι ↦ X (Sum.inr (Sum.inr b))
              : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) s))
          = (Sum.elim (fun a : ι ↦ (X (Sum.inr a) : MvPowerSeries (ι ⊕ ι) O)) fun _ ↦ 0) := by
        funext s
        rcases s with a | b <;> simp [MvPowerSeries.subst_X hasSubst_C0]
      rw [hfam2, subst_F_Yzero]
  rw [hfam, subst_self]
  rfl
lemma subst_C0_emb23_pderiv (j k : ι) :
    MvPowerSeries.subst
        (Sum.elim (fun a : ι ↦ X (Sum.inl a))
          (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0))
        (MvPowerSeries.subst
          (Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a))) fun b : ι ↦ X (Sum.inr (Sum.inr b))
            : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O)
          (pderiv O (Sum.inr k) (Φ.F j)))
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
          (Φ.diffMatrix j k) := by
  rw [subst_comp_subst_apply hasSubst_emb23 hasSubst_C0]
  change _ = MvPowerSeries.subst _ (MvPowerSeries.subst _ (pderiv O (Sum.inr k) (Φ.F j)))
  rw [subst_comp_subst_apply hasSubst_unitR hasSubst_Yemb]
  congr 1
  funext t
  rcases t with a | a
  · change MvPowerSeries.subst _ (X (Sum.inr (Sum.inl a)) : MvPowerSeries (ι ⊕ ι ⊕ ι) O)
      = MvPowerSeries.subst _ (X a : MvPowerSeries ι O)
    rw [MvPowerSeries.subst_X hasSubst_C0, MvPowerSeries.subst_X hasSubst_Yemb]
    rfl
  · change MvPowerSeries.subst _ (X (Sum.inr (Sum.inr a)) : MvPowerSeries (ι ⊕ ι ⊕ ι) O)
      = MvPowerSeries.subst _ (0 : MvPowerSeries ι O)
    rw [MvPowerSeries.subst_X hasSubst_C0, subst_zero' hasSubst_Yemb]
    rfl
lemma subst_unitR_Yemb (h : MvPowerSeries ι O) :
    MvPowerSeries.subst (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
        (MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O)) h)
      = C (constantCoeff h) := by
  rw [subst_comp_subst_apply (hasSubst_Yemb) (hasSubst_unitR)]
  have hfam : (fun s : ι ↦ MvPowerSeries.subst
        (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
        (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
      = (0 : ι → MvPowerSeries ι O) := by
    funext s
    rw [MvPowerSeries.subst_X (hasSubst_unitR)]
    rfl
  rw [hfam, subst_zero_eq_C_constantCoeff]
  rw [Algebra.algebraMap_self, MvPowerSeries.map_id]
  rfl
lemma subst_unitR_F (h : MvPowerSeries ι O) :
    MvPowerSeries.subst (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
        (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) h)
      = h := by
  rw [subst_comp_subst_apply (hasSubst_F Φ) (hasSubst_unitR)]
  have hfam : (fun j : ι ↦ MvPowerSeries.subst
        (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O) (Φ.F j))
      = MvPowerSeries.X :=
    funext fun j ↦ Φ.add_zero' j
  rw [hfam, subst_self]
  rfl
lemma coeff_F_symm (i k l : ι) :
    coeff (Finsupp.single (Sum.inl l) 1 + Finsupp.single (Sum.inr k) 1) (Φ.F i)
      = coeff (Finsupp.single (Sum.inl k) 1 + Finsupp.single (Sum.inr l) 1) (Φ.F i) := by
  have hren : rename (Sum.swap : ι ⊕ ι → ι ⊕ ι) (Φ.F i) = Φ.F i := by
    rw [rename_eq_subst]
    exact Φ.comm' i
  have hemb := coeff_embDomain_rename (⟨Sum.swap, Sum.swap_leftInverse.injective⟩ : ι ⊕ ι ↪ ι ⊕ ι)
    (Φ.F i) (Finsupp.single (Sum.inr l) 1 + Finsupp.single (Sum.inl k) 1)
  rw [Finsupp.embDomain_add, Finsupp.embDomain_single, Finsupp.embDomain_single] at hemb
  change coeff (Finsupp.single (Sum.inl l) 1 + Finsupp.single (Sum.inr k) 1)
    (rename Sum.swap (Φ.F i)) = _ at hemb
  rw [hren] at hemb
  rw [hemb, add_comm]
lemma pderiv_substLeft (i : ι) (k : ι) :
    pderiv O (Sum.inr (Sum.inr k)) (MvPowerSeries.subst (assocLeftFam Φ.F) (Φ.F i))
      = MvPowerSeries.subst (assocLeftFam Φ.F) (pderiv O (Sum.inr k) (Φ.F i)) := by
  classical
  cases nonempty_fintype ι
  rw [pderiv_subst (hasSubst_assocLeft Φ)]
  rw [Fintype.sum_sum_type]
  have hinl (j : ι) : pderiv O (Sum.inr (Sum.inr k)) (assocLeftFam Φ.F (Sum.inl j)) = 0 := by
    refine pderiv_subst_eq_zero hasSubst_emb12 _ ?_ _
    rintro (a | b) <;> simp
  have hinr (j : ι) : pderiv O (Sum.inr (Sum.inr k)) (assocLeftFam Φ.F (Sum.inr j))
      = if j = k then 1 else 0 := by
    change pderiv O (Sum.inr (Sum.inr k)) (X (Sum.inr (Sum.inr j))
      : MvPowerSeries (ι ⊕ ι ⊕ ι) O) = _
    simp [pderiv_X, Pi.single_apply]
  simp only [hinl, hinr, mul_zero, mul_ite, mul_one, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_ite_eq' Finset.univ k
    fun j ↦ MvPowerSeries.subst (assocLeftFam Φ.F) (pderiv O (Sum.inr j) (Φ.F i)),
    if_pos (Finset.mem_univ k)]
lemma pderiv_emb23 (j k : ι) :
    pderiv O (Sum.inr (Sum.inr k)) (MvPowerSeries.subst
        (Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a))) fun b : ι ↦ X (Sum.inr (Sum.inr b))
          : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O)
        (Φ.F j))
      = MvPowerSeries.subst
          (Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a))) fun b : ι ↦ X (Sum.inr (Sum.inr b))
            : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O)
          (pderiv O (Sum.inr k) (Φ.F j)) := by
  classical
  cases nonempty_fintype ι
  rw [pderiv_subst hasSubst_emb23, Fintype.sum_sum_type]
  have hinl (a : ι) : pderiv O (Sum.inr (Sum.inr k))
      (X (Sum.inr (Sum.inl a)) : MvPowerSeries (ι ⊕ ι ⊕ ι) O) = 0 := by
    simp
  have hinr (b : ι) : pderiv O (Sum.inr (Sum.inr k))
      (X (Sum.inr (Sum.inr b)) : MvPowerSeries (ι ⊕ ι ⊕ ι) O) = if b = k then 1 else 0 := by
    simp [pderiv_X, Pi.single_apply]
  simp only [Sum.elim_inl, Sum.elim_inr, hinl, hinr, mul_zero, mul_ite, mul_one,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_ite_eq' Finset.univ k
    fun b ↦ MvPowerSeries.subst
      (Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a))) fun b : ι ↦ X (Sum.inr (Sum.inr b))
        : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O)
      (pderiv O (Sum.inr b) (Φ.F j)),
    if_pos (Finset.mem_univ k)]
lemma pderiv_Yemb (l : ι) (h : MvPowerSeries ι O) :
    pderiv O (Sum.inr l) (MvPowerSeries.subst
        (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O)) h)
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
          (pderiv O l h) := by
  classical
  cases nonempty_fintype ι
  rw [pderiv_subst (hasSubst_Yemb)]
  have hx (t : ι) : pderiv O (Sum.inr l) (X (Sum.inr t) : MvPowerSeries (ι ⊕ ι) O)
      = if t = l then 1 else 0 := by
    simp [pderiv_X, Pi.single_apply]
  simp only [hx, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ l
    fun t ↦ MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
      (pderiv O t h),
    if_pos (Finset.mem_univ l)]
lemma pderiv_unitR (l : ι) (h : MvPowerSeries (ι ⊕ ι) O) :
    pderiv O l (MvPowerSeries.subst
        (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O) h)
      = MvPowerSeries.subst (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
          (pderiv O (Sum.inl l) h) := by
  classical
  cases nonempty_fintype ι
  rw [pderiv_subst (hasSubst_unitR), Fintype.sum_sum_type]
  have hinl (a : ι) : pderiv O l ((Sum.elim MvPowerSeries.X (fun _ ↦ 0)
      : ι ⊕ ι → MvPowerSeries ι O) (Sum.inl a)) = if a = l then 1 else 0 := by
    change pderiv O l (MvPowerSeries.X a : MvPowerSeries ι O) = _
    simp [pderiv_X, Pi.single_apply]
  have hinr (b : ι) : pderiv O l ((Sum.elim MvPowerSeries.X (fun _ ↦ 0)
      : ι ⊕ ι → MvPowerSeries ι O) (Sum.inr b)) = 0 := by
    change pderiv O l (0 : MvPowerSeries ι O) = 0
    exact map_zero _
  simp only [hinl, hinr, mul_ite, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_ite_eq' Finset.univ l
    fun a ↦ MvPowerSeries.subst
      (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
      (pderiv O (Sum.inl a) h),
    if_pos (Finset.mem_univ l)]
lemma constantCoeff_pderiv_diffMatrix (i k l : ι) :
    constantCoeff (pderiv O l (Φ.diffMatrix i k))
      = coeff (Finsupp.single (Sum.inl l) 1 + Finsupp.single (Sum.inr k) 1) (Φ.F i) := by
  classical
  rw [show Φ.diffMatrix i k = MvPowerSeries.subst
      (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O)
      (pderiv O (Sum.inr k) (Φ.F i)) from rfl,
    pderiv_unitR,
    MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero (hasSubst_unitR)
      (by rintro (a | a) <;> simp),
    ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, coeff_pderiv]
  simp
lemma hasSubst_Xemb :
    MvPowerSeries.HasSubst fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O) :=
  hasSubst_of_constantCoeff_zero fun s ↦ by simp
lemma rename_sumComm_subst_F (h : MvPowerSeries ι O) :
    rename (⇑(Equiv.sumComm ι ι)) (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) h)
      = MvPowerSeries.subst (fun j : ι ↦ Φ.F j) h := by
  rw [rename_eq_subst, subst_comp_subst_apply (hasSubst_F Φ) (HasSubst.X_comp _)]
  congr 1
  funext j
  exact (rename_eq_subst _ _).symm.trans (rename_sumComm_F Φ j)
lemma rename_sumComm_Yemb (h : MvPowerSeries ι O) :
    rename (⇑(Equiv.sumComm ι ι)) (MvPowerSeries.subst
        (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O)) h)
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O)) h := by
  rw [rename_eq_subst, subst_comp_subst_apply hasSubst_Yemb (HasSubst.X_comp _)]
  congr 1
  funext s
  rw [MvPowerSeries.subst_X (HasSubst.X_comp _)]
  rfl
lemma pderiv_Xemb (l : ι) (h : MvPowerSeries ι O) :
    pderiv O (Sum.inl l) (MvPowerSeries.subst
        (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O)) h)
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O))
          (pderiv O l h) := by
  classical
  cases nonempty_fintype ι
  rw [pderiv_subst (hasSubst_Xemb)]
  have hx (t : ι) : pderiv O (Sum.inl l) (X (Sum.inl t) : MvPowerSeries (ι ⊕ ι) O)
      = if t = l then 1 else 0 := by
    simp [pderiv_X, Pi.single_apply]
  simp only [hx, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ l
    fun t ↦ MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O))
      (pderiv O t h),
    if_pos (Finset.mem_univ l)]
variable [Fintype ι]
lemma pderiv_substRight (i k : ι) :
    pderiv O (Sum.inr (Sum.inr k)) (MvPowerSeries.subst (assocRightFam Φ.F) (Φ.F i))
      = ∑ j, MvPowerSeries.subst (assocRightFam Φ.F) (pderiv O (Sum.inr j) (Φ.F i))
          * MvPowerSeries.subst
              (Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a)))
                fun b : ι ↦ X (Sum.inr (Sum.inr b))
                : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O)
              (pderiv O (Sum.inr k) (Φ.F j)) := by
  classical
  rw [pderiv_subst (hasSubst_assocRight Φ), Fintype.sum_sum_type]
  have hinl (j : ι) : pderiv O (Sum.inr (Sum.inr k)) (assocRightFam Φ.F (Sum.inl j)) = 0 := by
    change pderiv O (Sum.inr (Sum.inr k)) (X (Sum.inl j) : MvPowerSeries (ι ⊕ ι ⊕ ι) O) = 0
    simp
  simp only [hinl, mul_zero, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  exact pderiv_emb23 Φ j k

theorem diffMatrix_subst_F (i k : ι) :
    MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix i k)
      = ∑ j, pderiv O (Sum.inr j) (Φ.F i)
          * MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
              (Φ.diffMatrix j k) := by
  have hax := congrArg
    (MvPowerSeries.subst
      (Sum.elim (fun a : ι ↦ X (Sum.inl a))
        (Sum.elim (fun b : ι ↦ X (Sum.inr b)) fun _ ↦ 0)
        : ι ⊕ ι ⊕ ι → MvPowerSeries (ι ⊕ ι) O))
    (congrArg (pderiv O (Sum.inr (Sum.inr k))) (Φ.assoc' i))
  rw [pderiv_substLeft, pderiv_substRight, subst_C0_assocLeft] at hax
  rw [← coe_substAlgHom hasSubst_C0, map_sum] at hax
  rw [subst_F_diffMatrix, hax]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, coe_substAlgHom hasSubst_C0, subst_C0_assocRight, subst_C0_emb23_pderiv]
variable [DecidableEq ι]

theorem diffMatrixInv_subst_F (i k : ι) :
    ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
        * pderiv O (Sum.inr k) (Φ.F a)
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
          (Φ.diffMatrix⁻¹ i k) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp Φ.isUnit_diffMatrix
  set SF := (substAlgHom (R := O) (hasSubst_F Φ)).mapMatrix (m := ι) with hSF
  set SY := (substAlgHom (R := O) (hasSubst_Yemb (O := O) (ι := ι))).mapMatrix (m := ι)
    with hSY
  set D : Matrix ι ι (MvPowerSeries (ι ⊕ ι) O) :=
    Matrix.of fun i j ↦ pderiv O (Sum.inr j) (Φ.F i) with hD
  have h1 : SF Φ.diffMatrix⁻¹ * SF Φ.diffMatrix = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ hdet, map_one]
  have h2 : SY Φ.diffMatrix * SY Φ.diffMatrix⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ hdet, map_one]
  have hMF : SF Φ.diffMatrix = D * SY Φ.diffMatrix := by
    refine Matrix.ext fun i k ↦ ?_
    simp only [hSF, hSY, hD, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply,
      Matrix.of_apply, coe_substAlgHom]
    exact Φ.diffMatrix_subst_F i k
  have key : SF Φ.diffMatrix⁻¹ * D = SY Φ.diffMatrix⁻¹ := by
    calc SF Φ.diffMatrix⁻¹ * D
        = SF Φ.diffMatrix⁻¹ * D * (SY Φ.diffMatrix * SY Φ.diffMatrix⁻¹) := by
          rw [h2, mul_one]
      _ = SF Φ.diffMatrix⁻¹ * (D * SY Φ.diffMatrix) * SY Φ.diffMatrix⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = SF Φ.diffMatrix⁻¹ * SF Φ.diffMatrix * SY Φ.diffMatrix⁻¹ := by rw [← hMF]
      _ = SY Φ.diffMatrix⁻¹ := by rw [h1, one_mul]
  have hik := congrFun (congrFun key i) k
  simpa only [hSF, hSY, hD, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply,
    Matrix.of_apply, coe_substAlgHom] using hik
lemma pderiv_inr_expand (i k l : ι) :
    pderiv O (Sum.inr l) (∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
        * pderiv O (Sum.inr k) (Φ.F a))
      = (∑ a, ∑ b, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (pderiv O b (Φ.diffMatrix⁻¹ i a))
            * pderiv O (Sum.inr l) (Φ.F b) * pderiv O (Sum.inr k) (Φ.F a))
        + ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
            * pderiv O (Sum.inr l) (pderiv O (Sum.inr k) (Φ.F a)) := by
  rw [map_sum]
  have hterm (a : ι) : pderiv O (Sum.inr l)
      (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
        * pderiv O (Sum.inr k) (Φ.F a))
      = (∑ b, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (pderiv O b (Φ.diffMatrix⁻¹ i a))
            * pderiv O (Sum.inr l) (Φ.F b) * pderiv O (Sum.inr k) (Φ.F a))
        + MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
            * pderiv O (Sum.inr l) (pderiv O (Sum.inr k) (Φ.F a)) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      mul_comm (pderiv O (Sum.inr k) (Φ.F a)), pderiv_subst (hasSubst_F Φ),
      Finset.sum_mul, add_comm]
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_add_distrib]
lemma subst_Yemb_pderiv_sub (i k l : ι) :
    MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) O))
        (pderiv O l (Φ.diffMatrix⁻¹ i k) - pderiv O k (Φ.diffMatrix⁻¹ i l))
      = ∑ a, ∑ b,
          MvPowerSeries.subst (fun j : ι ↦ Φ.F j)
              (pderiv O b (Φ.diffMatrix⁻¹ i a) - pderiv O a (Φ.diffMatrix⁻¹ i b))
            * pderiv O (Sum.inr k) (Φ.F a) * pderiv O (Sum.inr l) (Φ.F b) := by
  have hkl := congrArg (pderiv O (Sum.inr l)) (diffMatrixInv_subst_F Φ i k)
  have hlk := congrArg (pderiv O (Sum.inr k)) (diffMatrixInv_subst_F Φ i l)
  rw [pderiv_inr_expand, pderiv_Yemb] at hkl hlk
  rw [← coe_substAlgHom (hasSubst_Yemb), map_sub,
    coe_substAlgHom (hasSubst_Yemb), ← hkl, ← hlk]
  have hsecond : ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
        * pderiv O (Sum.inr l) (pderiv O (Sum.inr k) (Φ.F a))
      = ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
        * pderiv O (Sum.inr k) (pderiv O (Sum.inr l) (Φ.F a)) :=
    Finset.sum_congr rfl fun a _ ↦ by rw [pderiv_comm]
  rw [hsecond, add_sub_add_right_eq_sub]
  have hT2 : ∑ a, ∑ b, MvPowerSeries.subst (fun j : ι ↦ Φ.F j)
        (pderiv O b (Φ.diffMatrix⁻¹ i a))
        * pderiv O (Sum.inr k) (Φ.F b) * pderiv O (Sum.inr l) (Φ.F a)
      = ∑ a, ∑ b, MvPowerSeries.subst (fun j : ι ↦ Φ.F j)
        (pderiv O a (Φ.diffMatrix⁻¹ i b))
        * pderiv O (Sum.inr k) (Φ.F a) * pderiv O (Sum.inr l) (Φ.F b) :=
    Finset.sum_comm
  rw [hT2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hS : MvPowerSeries.subst (fun j : ι ↦ Φ.F j)
      (pderiv O b (Φ.diffMatrix⁻¹ i a) - pderiv O a (Φ.diffMatrix⁻¹ i b))
      = MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (pderiv O b (Φ.diffMatrix⁻¹ i a))
        - MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (pderiv O a (Φ.diffMatrix⁻¹ i b)) := by
    rw [← coe_substAlgHom (hasSubst_F Φ), map_sub]
  rw [hS]
  ring
lemma closedness_C_eq (i k l : ι) :
    C (constantCoeff (pderiv O l (Φ.diffMatrix⁻¹ i k) - pderiv O k (Φ.diffMatrix⁻¹ i l)))
      = ∑ a, ∑ b, (pderiv O b (Φ.diffMatrix⁻¹ i a) - pderiv O a (Φ.diffMatrix⁻¹ i b))
          * Φ.diffMatrix a k * Φ.diffMatrix b l := by
  have h := congrArg (MvPowerSeries.subst
    (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O))
    (subst_Yemb_pderiv_sub Φ i k l)
  rw [subst_unitR_Yemb] at h
  rw [h, ← coe_substAlgHom (hasSubst_unitR), map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_mul, map_mul, coe_substAlgHom (hasSubst_unitR), subst_unitR_F Φ,
    subst_unitR_pderiv_F Φ, subst_unitR_pderiv_F Φ]
lemma constantCoeff_pderiv_diffMatrixInv (i k l : ι) :
    constantCoeff (pderiv O l (Φ.diffMatrix⁻¹ i k))
      = - constantCoeff (pderiv O l (Φ.diffMatrix i k)) := by
  have hNM : Φ.diffMatrix⁻¹ * Φ.diffMatrix = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp Φ.isUnit_diffMatrix)
  have hik := congrFun (congrFun hNM i) k
  rw [Matrix.mul_apply, Matrix.one_apply] at hik
  have h := congrArg (fun g ↦ constantCoeff (pderiv O l g)) hik
  have hN (j : ι) : constantCoeff (Φ.diffMatrix⁻¹ i j) = if i = j then 1 else 0 := by
    have hc := congrFun (congrFun (diffMatrixInv_map_constantCoeff Φ) i) j
    rwa [Matrix.map_apply, Matrix.one_apply] at hc
  have hM (j : ι) : constantCoeff (Φ.diffMatrix j k) = if j = k then 1 else 0 := by
    have hc := congrFun (congrFun Φ.diffMatrix_map_constantCoeff j) k
    rwa [Matrix.map_apply, Matrix.one_apply] at hc
  have hrhs : constantCoeff (pderiv O l (if i = k then (1 : MvPowerSeries ι O) else 0)) = 0 := by
    split <;> simp
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, hN, hM, hrhs, ite_mul,
    one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  linear_combination h
lemma closedness_sum_eq_zero (i k l : ι) :
    ∑ a, ∑ b, (pderiv O b (Φ.diffMatrix⁻¹ i a) - pderiv O a (Φ.diffMatrix⁻¹ i b))
        * Φ.diffMatrix a k * Φ.diffMatrix b l
      = 0 := by
  rw [← closedness_C_eq Φ i k l, map_sub, constantCoeff_pderiv_diffMatrixInv Φ,
    constantCoeff_pderiv_diffMatrixInv Φ, constantCoeff_pderiv_diffMatrix Φ,
    constantCoeff_pderiv_diffMatrix Φ, coeff_F_symm Φ, neg_sub_neg, sub_self, map_zero]

theorem pderiv_diffMatrixInv_symm (i k l : ι) :
    pderiv O l (Φ.diffMatrix⁻¹ i k) = pderiv O k (Φ.diffMatrix⁻¹ i l) := by
  set A : Matrix ι ι (MvPowerSeries ι O) :=
    Matrix.of fun a b ↦ pderiv O b (Φ.diffMatrix⁻¹ i a) - pderiv O a (Φ.diffMatrix⁻¹ i b)
    with hA
  have hMAM : Φ.diffMatrix.transpose * A * Φ.diffMatrix = 0 := by
    refine Matrix.ext fun k l ↦ ?_
    calc (Φ.diffMatrix.transpose * A * Φ.diffMatrix) k l
        = ∑ a, ∑ b, A a b * Φ.diffMatrix a k * Φ.diffMatrix b l := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      _ = 0 := by
          simp only [hA, Matrix.of_apply]
          exact closedness_sum_eq_zero Φ i k l
  have h := congrFun (congrFun (eq_zero_of_transpose_mul_mul
    ((Matrix.isUnit_iff_isUnit_det _).mp Φ.isUnit_diffMatrix) hMAM) k) l
  simp only [hA, Matrix.of_apply, Matrix.zero_apply] at h
  exact sub_eq_zero.mp (by simpa using h)
lemma diffMatrixInv_subst_F_inl (i k : ι) :
    ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
        * pderiv O (Sum.inl k) (Φ.F a)
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) O))
          (Φ.diffMatrix⁻¹ i k) := by
  have h := congrArg (rename (⇑(Equiv.sumComm ι ι))) (diffMatrixInv_subst_F Φ i k)
  rw [map_sum, rename_sumComm_Yemb] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, rename_sumComm_subst_F, rename_pderiv, rename_sumComm_F]
  rfl
end invariance
end FormalGroupLaw
end ChabautyColeman
end
end

/- EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Points -/
section
section
open MvPowerSeries IsLocalRing Filter Topology
open scoped MvPowerSeries.WithPiTopology
namespace ChabautyColeman
namespace FormalGroupLaw
variable {O : Type*} [CommRing O] {ι : Type*} (Φ : FormalGroupLaw O ι)
variable [IsLocalRing O]

def Points (_Φ : FormalGroupLaw O ι) := ι → maximalIdeal O
instance : Zero Φ.Points := ⟨fun _ ↦ 0⟩
@[simp]
lemma zero_apply_coe (i : ι) : ((0 : Φ.Points) i : O) = 0 := rfl

def pairFam (z w : Φ.Points) : ι ⊕ ι → O :=
  Sum.elim (fun j ↦ (z j : O)) fun j ↦ (w j : O)
lemma pairFam_mem (z w : Φ.Points) (s : ι ⊕ ι) :
    pairFam Φ z w s ∈ maximalIdeal O := by
  rcases s with j | j
  · exact (z j).2
  · exact (w j).2
section points
variable [UniformSpace O] [Fact (IsAdic (maximalIdeal O))] [Finite ι]
lemma hasEval_coe (z : Φ.Points) :
    MvPowerSeries.HasEval fun j : ι ↦ (z j : O) :=
  MvPSeries.hasEval_of_mem fun j ↦ (z j).2
lemma hasEval_pairFam (z w : Φ.Points) :
    MvPowerSeries.HasEval (pairFam Φ z w) :=
  MvPSeries.hasEval_of_mem (pairFam_mem Φ z w)
variable [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
noncomputable instance : Add Φ.Points :=
  ⟨fun z w i ↦ ⟨MvPSeries.eval (pairFam Φ z w) (Φ.F i),
    MvPSeries.eval_mem_maximalIdeal (hasEval_pairFam Φ z w) (pairFam_mem Φ z w) (Φ.F i)
      (by rw [Φ.zero_constantCoeff i]; exact zero_mem _)⟩⟩
@[simp]
lemma add_apply_coe (z w : Φ.Points) (i : ι) :
    ((z + w) i : O) = MvPSeries.eval (pairFam Φ z w) (Φ.F i) := rfl
noncomputable instance : AddCommMonoid Φ.Points where
  add := (· + ·)
  zero := 0
  nsmul := nsmulRec
  add_zero z := by
    funext i
    refine Subtype.ext ?_
    have hax := congrArg (MvPSeries.eval fun j : ι ↦ (z j : O)) (Φ.add_zero' i)
    rw [MvPSeries.eval_subst (hasEval_coe Φ z) hasSubst_unitR, MvPSeries.eval_X] at hax
    have hfam : (fun s : ι ⊕ ι ↦ MvPSeries.eval (fun j : ι ↦ (z j : O))
          ((Sum.elim MvPowerSeries.X (fun _ ↦ 0) : ι ⊕ ι → MvPowerSeries ι O) s))
        = pairFam Φ z 0 := by
      funext s
      rcases s with j | j <;> simp [pairFam]
    rw [hfam] at hax
    rw [add_apply_coe]
    exact hax
  zero_add z := by
    funext i
    refine Subtype.ext ?_
    have hax := congrArg (MvPSeries.eval fun j : ι ↦ (z j : O)) (Φ.zero_add' i)
    rw [MvPSeries.eval_subst (hasEval_coe Φ z) hasSubst_unitL, MvPSeries.eval_X] at hax
    have hfam : (fun s : ι ⊕ ι ↦ MvPSeries.eval (fun j : ι ↦ (z j : O))
          ((Sum.elim (fun _ ↦ 0) MvPowerSeries.X : ι ⊕ ι → MvPowerSeries ι O) s))
        = pairFam Φ 0 z := by
      funext s
      rcases s with j | j <;> simp [pairFam]
    rw [hfam] at hax
    rw [add_apply_coe]
    exact hax
  add_comm z w := by
    funext i
    refine Subtype.ext ?_
    have hax := congrArg (MvPSeries.eval (pairFam Φ z w)) (Φ.comm' i)
    rw [MvPSeries.eval_subst (hasEval_pairFam Φ z w) hasSubst_swap] at hax
    have hfam : (fun s : ι ⊕ ι ↦ MvPSeries.eval (pairFam Φ z w)
          (MvPowerSeries.X s.swap : MvPowerSeries (ι ⊕ ι) O))
        = pairFam Φ w z := by
      funext s
      rcases s with j | j <;> simp [pairFam]
    rw [hfam] at hax
    rw [add_apply_coe, add_apply_coe]
    exact hax.symm
  add_assoc z w u := by
    funext i
    refine Subtype.ext ?_
    set p3 : ι ⊕ ι ⊕ ι → O :=
      Sum.elim (fun j ↦ (z j : O)) (Sum.elim (fun j ↦ (w j : O)) fun j ↦ (u j : O))
      with hp3def
    have hp3mem (s : ι ⊕ ι ⊕ ι) : p3 s ∈ maximalIdeal O := by
      rcases s with j | j | j
      · exact (z j).2
      · exact (w j).2
      · exact (u j).2
    have hp3 : MvPowerSeries.HasEval p3 := MvPSeries.hasEval_of_mem hp3mem
    have hax := congrArg (MvPSeries.eval p3) (Φ.assoc' i)
    rw [MvPSeries.eval_subst hp3 (hasSubst_assocLeft Φ),
      MvPSeries.eval_subst hp3 (hasSubst_assocRight Φ)] at hax
    have hleft : (fun s : ι ⊕ ι ↦ MvPSeries.eval p3 (assocLeftFam Φ.F s))
        = pairFam Φ (z + w) u := by
      funext s
      rcases s with j | j
      · have h1 : MvPSeries.eval p3 (assocLeftFam Φ.F (Sum.inl j))
            = MvPSeries.eval (fun s' ↦ MvPSeries.eval p3
              ((Sum.elim (fun a : ι ↦ X (Sum.inl a))
                (fun b : ι ↦ X (Sum.inr (Sum.inl b)))
                : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) s')) (Φ.F j) :=
          MvPSeries.eval_subst hp3 hasSubst_emb12 (Φ.F j)
        have h2 : (fun s' : ι ⊕ ι ↦ MvPSeries.eval p3
              ((Sum.elim (fun a : ι ↦ X (Sum.inl a))
                (fun b : ι ↦ X (Sum.inr (Sum.inl b)))
                : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) s'))
            = pairFam Φ z w := by
          funext s'
          rcases s' with a | b <;> simp [pairFam, hp3def]
        rw [h2] at h1
        have h3 : pairFam Φ (z + w) u (Sum.inl j) = ((z + w) j : O) := rfl
        rw [h1, h3, add_apply_coe]
      · simp [assocLeftFam, pairFam, hp3def]
    have hright : (fun s : ι ⊕ ι ↦ MvPSeries.eval p3 (assocRightFam Φ.F s))
        = pairFam Φ z (w + u) := by
      funext s
      rcases s with j | j
      · simp [assocRightFam, pairFam, hp3def]
      · have h1 : MvPSeries.eval p3 (assocRightFam Φ.F (Sum.inr j))
            = MvPSeries.eval (fun s' ↦ MvPSeries.eval p3
              ((Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a)))
                (fun b : ι ↦ X (Sum.inr (Sum.inr b)))
                : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) s')) (Φ.F j) :=
          MvPSeries.eval_subst hp3 hasSubst_emb23 (Φ.F j)
        have h2 : (fun s' : ι ⊕ ι ↦ MvPSeries.eval p3
              ((Sum.elim (fun a : ι ↦ X (Sum.inr (Sum.inl a)))
                (fun b : ι ↦ X (Sum.inr (Sum.inr b)))
                : ι ⊕ ι → MvPowerSeries (ι ⊕ ι ⊕ ι) O) s'))
            = pairFam Φ w u := by
          funext s'
          rcases s' with a | b <;> simp [pairFam, hp3def]
        rw [h2] at h1
        have h3 : pairFam Φ z (w + u) (Sum.inr j) = ((w + u) j : O) := rfl
        rw [h1, h3, add_apply_coe]
    rw [hleft, hright] at hax
    rw [add_apply_coe, add_apply_coe]
    exact hax
end points
end FormalGroupLaw
end ChabautyColeman
end
end

/- EllipticCurves.Mathlib.Chabauty.LocalRing -/
section
section
open IsLocalRing

theorem isUnit_natCast_of_not_dvd {O : Type*} [CommRing O] [IsLocalRing O] {p : ℕ}
    (hp : p.Prime) (hpmem : (p : O) ∈ maximalIdeal O) {n : ℕ} (hn : ¬ p ∣ n) :
    IsUnit (n : O) := by
  by_contra hu
  have hmem : (n : O) ∈ maximalIdeal O := hu
  obtain ⟨a, b, hab⟩ := (hp.coprime_iff_not_dvd.mpr hn).symm.cast (R := O)
  have h1 : (1 : O) ∈ maximalIdeal O := by
    rw [← hab]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hmem) (Ideal.mul_mem_left _ _ hpmem)
  exact (maximalIdeal.isMaximal O).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
end
end

/- EllipticCurves.Mathlib.Chabauty.FormalGroupLaw.Log -/
section
section
open MvPowerSeries IsLocalRing Filter Topology
open scoped MvPowerSeries.WithPiTopology
namespace ChabautyColeman
section euler
variable {ι K : Type*} [Field K]

noncomputable def eulerAntideriv (g : MvPowerSeries ι K) : MvPowerSeries ι K :=
  fun d ↦ (d.degree : K)⁻¹ * MvPowerSeries.coeff d g
theorem coeff_eulerAntideriv (g : MvPowerSeries ι K) (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d (eulerAntideriv g)
      = (d.degree : K)⁻¹ * MvPowerSeries.coeff d g := rfl
@[simp]
theorem constantCoeff_eulerAntideriv (g : MvPowerSeries ι K) :
    constantCoeff (eulerAntideriv g) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_eulerAntideriv]
  simp
end euler
namespace FormalGroupLaw
section log
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (Φ : FormalGroupLaw K ι)

noncomputable def log (i : ι) : MvPowerSeries ι K :=
  eulerAntideriv (∑ j, Φ.diffMatrix⁻¹ i j * MvPowerSeries.X j)
@[simp]
theorem constantCoeff_log (i : ι) : constantCoeff (Φ.log i) = 0 :=
  constantCoeff_eulerAntideriv _
lemma pderiv_log_row (i k : ι) :
    pderiv K k (∑ j, Φ.diffMatrix⁻¹ i j * MvPowerSeries.X j)
      = (∑ j, MvPowerSeries.X j * pderiv K j (Φ.diffMatrix⁻¹ i k)) + Φ.diffMatrix⁻¹ i k := by
  rw [map_sum]
  have hterm (j : ι) : pderiv K k (Φ.diffMatrix⁻¹ i j * MvPowerSeries.X j)
      = MvPowerSeries.X j * pderiv K j (Φ.diffMatrix⁻¹ i k)
        + if j = k then Φ.diffMatrix⁻¹ i j else 0 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X,
      Φ.pderiv_diffMatrixInv_symm i j k, add_comm]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ k fun j ↦ Φ.diffMatrix⁻¹ i j,
    if_pos (Finset.mem_univ k)]
variable [CharZero K]

theorem pderiv_log (i k : ι) :
    pderiv K k (Φ.log i) = Φ.diffMatrix⁻¹ i k := by
  ext d
  have hdeg : (d + Finsupp.single k 1).degree = d.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  have hn : ((d.degree + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr d.degree.succ_ne_zero
  have hkey := congrArg (coeff (R := K) d) (pderiv_log_row Φ i k)
  rw [map_add, coeff_pderiv, coeff_sum_X_mul_pderiv] at hkey
  rw [coeff_pderiv, log, coeff_eulerAntideriv, hdeg, mul_assoc, hkey,
    show ((d.degree : ℕ) : K) * coeff d (Φ.diffMatrix⁻¹ i k) + coeff d (Φ.diffMatrix⁻¹ i k)
        = ((d.degree + 1 : ℕ) : K) * coeff d (Φ.diffMatrix⁻¹ i k) by push_cast; ring,
    inv_mul_cancel_left₀ hn]
lemma pderiv_inr_log_subst (i k : ι) :
    pderiv K (Sum.inr k) (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.log i))
      = pderiv K (Sum.inr k)
          (MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) K))
              (Φ.log i)
            + MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) K))
              (Φ.log i)) := by
  have hsum : pderiv K (Sum.inr k) (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.log i))
      = ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
          * pderiv K (Sum.inr k) (Φ.F a) := by
    rw [pderiv_subst (hasSubst_F Φ)]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Φ.pderiv_log i a]
  rw [map_add, hsum, diffMatrixInv_subst_F Φ i k, pderiv_Yemb, Φ.pderiv_log i k,
    pderiv_subst_eq_zero hasSubst_Xemb (Sum.inr k) (fun _ ↦ by simp) (Φ.log i), zero_add]
lemma pderiv_inl_log_subst (i k : ι) :
    pderiv K (Sum.inl k) (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.log i))
      = pderiv K (Sum.inl k)
          (MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) K))
              (Φ.log i)
            + MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) K))
              (Φ.log i)) := by
  have hsum : pderiv K (Sum.inl k) (MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.log i))
      = ∑ a, MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.diffMatrix⁻¹ i a)
          * pderiv K (Sum.inl k) (Φ.F a) := by
    rw [pderiv_subst (hasSubst_F Φ)]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Φ.pderiv_log i a]
  rw [map_add, hsum, diffMatrixInv_subst_F_inl Φ i k, pderiv_Xemb, Φ.pderiv_log i k,
    pderiv_subst_eq_zero hasSubst_Yemb (Sum.inl k) (fun _ ↦ by simp) (Φ.log i), add_zero]

theorem log_subst_F (i : ι) :
    MvPowerSeries.subst (fun j : ι ↦ Φ.F j) (Φ.log i)
      = MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inl s) : MvPowerSeries (ι ⊕ ι) K))
          (Φ.log i)
        + MvPowerSeries.subst (fun s : ι ↦ (X (Sum.inr s) : MvPowerSeries (ι ⊕ ι) K))
          (Φ.log i) := by
  refine pderiv.ext (fun s ↦ ?_) ?_
  · rcases s with k | k
    · exact pderiv_inl_log_subst Φ i k
    · exact pderiv_inr_log_subst Φ i k
  · rw [map_add,
      MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero (hasSubst_F Φ)
        (fun j ↦ Φ.zero_constantCoeff j),
      MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero (hasSubst_Xemb)
        (fun s ↦ by simp),
      MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero hasSubst_Yemb
        (fun s ↦ by simp),
      constantCoeff_log]
    ring
end log
section logBaseChange
variable {O K : Type*} [CommRing O] [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (Φ : FormalGroupLaw O ι)
variable [IsLocalRing O] {p : ℕ}
end logBaseChange
section logConvergence
variable {O K : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (Φ : FormalGroupLaw O ι) {p : ℕ}
end logConvergence
end FormalGroupLaw
end ChabautyColeman
end
end

/- EllipticCurves.Mathlib.Chabauty.LogIso -/
section
section
open MvPowerSeries IsLocalRing Filter Topology ChabautyColeman.MvPSeries
namespace ChabautyColeman.FormalGroupLaw
section Helpers
variable {O : Type*} [CommRing O] {ι : Type*} {K : Type*} [CommRing K]
  {f : O →+* K} {p : ℕ}
theorem map_injective_of_injective (hf : Function.Injective f) :
    Function.Injective (MvPowerSeries.map (σ := ι) f) := fun φ ψ h ↦ by
  ext d; exact hf (by rw [← coeff_map, ← coeff_map, h])
end Helpers
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]
  [IsTopologicalRing O] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] [CharZero K] {f : O →+* K} {p : ℕ}
section ScaledF
variable {O : Type*} [CommRing O] {ι : Type*} (Φ : FormalGroupLaw O ι) (p : ℕ)
end ScaledF
section ScaledFTop
variable {O : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] {ι : Type*} [Finite ι]
  (Φ : FormalGroupLaw O ι) {p : ℕ}
end ScaledFTop
section Descent
variable {O : Type*} [CommRing O] {ι : Type*} [Finite ι] {K : Type*} [Field K]
  {f : O →+* K} {p : ℕ} (Φ : FormalGroupLaw O ι)
end Descent
section DescentLog
variable {O : Type*} [CommRing O] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] {f : O →+* K} {p : ℕ} (Φ : FormalGroupLaw O ι)
variable [CharZero K]
end DescentLog
section AddHom
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]
  [IsTopologicalRing O] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] [CharZero K] {f : O →+* K} {p : ℕ}
end AddHom
section ScaledLogDef
variable {O : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] {f : O →+* K} {p : ℕ} (Φ : FormalGroupLaw O ι)
end ScaledLogDef
section ScaledLogEval
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))] [IsUniformAddGroup O] [CompleteSpace O] [T2Space O]
  [IsTopologicalRing O] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] [CharZero K] {f : O →+* K} {p : ℕ} (Φ : FormalGroupLaw O ι)
end ScaledLogEval
end ChabautyColeman.FormalGroupLaw
end
end

/- EllipticCurves.Mathlib.AdicFormalGroupLog -/
section
section
open MvPowerSeries IsLocalRing
namespace IsDedekindDomain.HeightOneSpectrum
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)
 
instance factIsAdic_adicCompletionIntegers :
    Fact (IsAdic (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) :=
  ⟨v.isAdic_maximalIdeal_adicCompletionIntegers⟩
end IsDedekindDomain.HeightOneSpectrum
namespace ChabautyColeman
section Helpers
variable {O : Type*} [CommRing O] {ι : Type*} {K : Type*} [CommRing K] {f : O →+* K} {c : O}
end Helpers
namespace FormalGroupLaw
section ScaledFC
variable {O : Type*} [CommRing O] {ι : Type*} (Φ : FormalGroupLaw O ι) (c : O)
end ScaledFC
section Descent
variable {O : Type*} [CommRing O] {ι : Type*} [Finite ι] {K : Type*} [Field K]
  {f : O →+* K} {c : O} (Φ : FormalGroupLaw O ι)
variable [Fintype ι] [DecidableEq ι] [CharZero K]
end Descent
section MulSeries
variable {O : Type*} [CommRing O] (Φ : FormalGroupLaw O Unit)

noncomputable def mulSeries : ℕ → MvPowerSeries Unit O
  | 0 => 0
  | m + 1 => MvPowerSeries.subst
      (Sum.elim (fun _ : Unit ↦ (X () : MvPowerSeries Unit O)) fun _ : Unit ↦ mulSeries m)
      (Φ.F ())
theorem mulSeries_zero : Φ.mulSeries 0 = 0 := rfl
theorem mulSeries_succ (m : ℕ) : Φ.mulSeries (m + 1) = MvPowerSeries.subst
    (Sum.elim (fun _ : Unit ↦ (X () : MvPowerSeries Unit O)) fun _ : Unit ↦ Φ.mulSeries m)
    (Φ.F ()) := rfl
theorem constantCoeff_mulSeries (m : ℕ) : constantCoeff (Φ.mulSeries m) = 0 := by
  induction m with
  | zero => rw [mulSeries_zero, map_zero]
  | succ m ih =>
    have h0 : ∀ i : Unit ⊕ Unit, constantCoeff (Sum.elim (fun _ : Unit ↦
        (X () : MvPowerSeries Unit O)) (fun _ : Unit ↦ Φ.mulSeries m) i) = 0 := by
      rintro (u | u)
      · exact constantCoeff_X ()
      · exact ih
    rw [mulSeries_succ]
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero h0) h0
      (Φ.zero_constantCoeff ())
theorem hasSubst_mulSeries_pair (m : ℕ) : MvPowerSeries.HasSubst
    (Sum.elim (fun _ : Unit ↦ (X () : MvPowerSeries Unit O)) fun _ : Unit ↦ Φ.mulSeries m) :=
  hasSubst_of_constantCoeff_zero (by
    rintro (u | u)
    · exact constantCoeff_X ()
    · exact Φ.constantCoeff_mulSeries m)
theorem hasSubst_mulSeries (m : ℕ) :
    MvPowerSeries.HasSubst (fun _ : Unit ↦ Φ.mulSeries m) :=
  hasSubst_of_constantCoeff_zero fun _ ↦ Φ.constantCoeff_mulSeries m
theorem map_mulSeries {O' : Type*} [CommRing O'] (f : O →+* O') (m : ℕ) :
    MvPowerSeries.map f (Φ.mulSeries m) = (Φ.map f).mulSeries m := by
  induction m with
  | zero => rw [mulSeries_zero, mulSeries_zero, map_zero]
  | succ m ih =>
    rw [mulSeries_succ, mulSeries_succ, map_subst (Φ.hasSubst_mulSeries_pair m)]
    congr 1
    funext i
    rcases i with u | u
    · exact MvPowerSeries.map_X f _
    · exact ih
end MulSeries
section LogMul
lemma subst_zero_fam {σ R : Type*} [Finite σ] [CommRing R] {f : MvPowerSeries σ R}
    (hf : constantCoeff f = 0) :
    MvPowerSeries.subst (fun _ : σ ↦ (0 : MvPowerSeries σ R)) f = 0 := by
  have h0 : MvPowerSeries.HasSubst (fun _ : σ ↦ (0 : MvPowerSeries σ R)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ map_zero _
  ext d
  rw [coeff_subst h0]
  refine (finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_).trans (map_zero (coeff d)).symm
  rcases eq_or_ne m 0 with rfl | hm
  · rw [coeff_zero_eq_constantCoeff_apply, hf, zero_smul]
  · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm
    rw [Finsupp.prod, Finset.prod_eq_zero hi
      (zero_pow (Finsupp.mem_support_iff.mp hi)), map_zero, smul_zero]
variable {K : Type*} [Field K] [CharZero K] (Φ : FormalGroupLaw K Unit)
 
theorem subst_mulSeries_log (m : ℕ) :
    MvPowerSeries.subst (fun _ : Unit ↦ Φ.mulSeries m) (Φ.log ()) = m • Φ.log () := by
  induction m with
  | zero => rw [mulSeries_zero, zero_smul, subst_zero_fam (Φ.constantCoeff_log ())]
  | succ m ih =>
    have hpair := Φ.hasSubst_mulSeries_pair m
    have hXfam : (fun s : Unit ↦ MvPowerSeries.subst (Sum.elim (fun _ : Unit ↦ X ())
        (fun _ : Unit ↦ Φ.mulSeries m)) (X (Sum.inl s) : MvPowerSeries (Unit ⊕ Unit) K))
        = (X ∘ id : Unit → MvPowerSeries Unit K) :=
      funext fun s ↦ by cases s; rw [subst_X hpair]; rfl
    have hψfam : (fun s : Unit ↦ MvPowerSeries.subst (Sum.elim (fun _ : Unit ↦ X ())
        (fun _ : Unit ↦ Φ.mulSeries m)) (X (Sum.inr s) : MvPowerSeries (Unit ⊕ Unit) K))
        = fun _ : Unit ↦ Φ.mulSeries m :=
      funext fun s ↦ by rw [subst_X hpair]; rfl
    have hinl : MvPowerSeries.HasSubst fun s : Unit ↦ (X (Sum.inl s) :
        MvPowerSeries (Unit ⊕ Unit) K) := hasSubst_of_constantCoeff_zero fun s ↦ by simp
    have hinr : MvPowerSeries.HasSubst fun s : Unit ↦ (X (Sum.inr s) :
        MvPowerSeries (Unit ⊕ Unit) K) := hasSubst_of_constantCoeff_zero fun s ↦ by simp
    calc MvPowerSeries.subst (fun _ : Unit ↦ Φ.mulSeries (m + 1)) (Φ.log ())
        = MvPowerSeries.subst (Sum.elim (fun _ : Unit ↦ X ()) fun _ : Unit ↦ Φ.mulSeries m)
            (MvPowerSeries.subst (fun j : Unit ↦ Φ.F j) (Φ.log ())) := by
          rw [show (fun _ : Unit ↦ Φ.mulSeries (m + 1)) = fun j : Unit ↦ MvPowerSeries.subst
            (Sum.elim (fun _ : Unit ↦ X ()) fun _ : Unit ↦ Φ.mulSeries m) (Φ.F j) from
              funext fun j ↦ by cases j; rw [mulSeries_succ],
            subst_comp_subst_apply (hasSubst_F Φ) hpair]
      _ = MvPowerSeries.subst (Sum.elim (fun _ : Unit ↦ X ()) fun _ : Unit ↦ Φ.mulSeries m)
            (MvPowerSeries.subst (fun s : Unit ↦ (X (Sum.inl s) :
                MvPowerSeries (Unit ⊕ Unit) K)) (Φ.log ()))
          + MvPowerSeries.subst (Sum.elim (fun _ : Unit ↦ X ()) fun _ : Unit ↦ Φ.mulSeries m)
              (MvPowerSeries.subst (fun s : Unit ↦ (X (Sum.inr s) :
                  MvPowerSeries (Unit ⊕ Unit) K)) (Φ.log ())) := by
          rw [Φ.log_subst_F (), ← coe_substAlgHom hpair, map_add, coe_substAlgHom hpair]
      _ = Φ.log () + m • Φ.log () := by
          rw [subst_comp_subst_apply hinl hpair, subst_comp_subst_apply hinr hpair,
            hXfam, hψfam, ← rename_eq_subst, rename_id, ih]
          rfl
      _ = (m + 1) • Φ.log () := (succ_nsmul' _ _).symm
 
theorem subst_mulSeries_diffInv_mul_pderiv (m : ℕ) :
    MvPowerSeries.subst (fun _ : Unit ↦ Φ.mulSeries m) (Φ.diffMatrix⁻¹ () ())
        * pderiv K () (Φ.mulSeries m)
      = m • Φ.diffMatrix⁻¹ () () := by
  have h := congrArg (pderiv K ()) (Φ.subst_mulSeries_log m)
  rw [map_nsmul, pderiv_subst (Φ.hasSubst_mulSeries m), Φ.pderiv_log] at h
  simp only [Finset.univ_unique, Finset.sum_singleton, Φ.pderiv_log] at h
  exact h
end LogMul
end FormalGroupLaw
section AdicScaledLog
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {v : HeightOneSpectrum R}
lemma coe_injective :
    Function.Injective
      (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) :=
  fun _ _ h ↦ Subtype.ext h

theorem exists_valued_eq_exp_neg {x : v.adicCompletionIntegers K}
    (hx : x ∈ maximalIdeal (v.adicCompletionIntegers K)) (hx0 : x ≠ 0) :
    ∃ e : ℕ, 1 ≤ e ∧
      Valued.v ((x : v.adicCompletionIntegers K) : v.adicCompletion K) = exp (-(e : ℤ)) := by
  have hv0 : Valued.v ((x : v.adicCompletionIntegers K) : v.adicCompletion K) ≠ 0 := by
    simpa using hx0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v ((x : v.adicCompletionIntegers K) : v.adicCompletion K)
      = exp m := ⟨_, (exp_log hv0).symm⟩
  have hle := (v.mem_maximalIdeal_pow_iff (K := K) (x := x) (n := 1)).mp (by rwa [pow_one])
  rw [hm, exp_le_exp] at hle
  push_cast at hle
  exact ⟨(-m).toNat, by lia, by rw [hm]; congr 1; lia⟩
section ScaledPackage
variable {e : ℕ} {π : v.adicCompletionIntegers K}
  {Φ : FormalGroupLaw (v.adicCompletionIntegers K) Unit}
  {lhat : MvPowerSeries Unit (v.adicCompletionIntegers K)}
end ScaledPackage
end AdicScaledLog
section EvalLayer
open MvPSeries
variable {O : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O]
  [Fact (IsAdic (maximalIdeal O))]
variable [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
end EvalLayer
section AdicMulSeries
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FormalGroupLaw
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {v : HeightOneSpectrum R}
  (Φ : FormalGroupLaw (v.adicCompletionIntegers K) Unit)
lemma constantCoeff_diffInv :
    constantCoeff (Φ.diffMatrix⁻¹ () ()) = 1 := by
  have h := congrArg (fun A ↦ A () ()) Φ.diffMatrixInv_map_constantCoeff
  simpa using h
variable [CharZero K]
 
lemma subst_mulSeries_diffInv_mul_pderiv_int (m : ℕ) :
    MvPowerSeries.subst (fun _ : Unit ↦ Φ.mulSeries m) (Φ.diffMatrix⁻¹ () ())
        * pderiv (v.adicCompletionIntegers K) () (Φ.mulSeries m)
      = m • Φ.diffMatrix⁻¹ () () := by
  have hchar : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  apply map_injective_of_injective coe_injective
  rw [map_mul, map_subst (Φ.hasSubst_mulSeries m), map_pderiv, map_nsmul,
    show (fun i : Unit ↦ MvPowerSeries.map (algebraMap (v.adicCompletionIntegers K)
        (v.adicCompletion K)) (Φ.mulSeries m))
      = fun _ : Unit ↦ (Φ.map (algebraMap (v.adicCompletionIntegers K)
          (v.adicCompletion K))).mulSeries m from
      funext fun _ ↦ Φ.map_mulSeries _ m,
    Φ.map_mulSeries _ m,
    show MvPowerSeries.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))
        (Φ.diffMatrix⁻¹ () ())
      = (Φ.map (algebraMap (v.adicCompletionIntegers K)
          (v.adicCompletion K))).diffMatrix⁻¹ () () from by
      rw [Φ.diffMatrixInv_map]
      rfl]
  exact (Φ.map _).subst_mulSeries_diffInv_mul_pderiv m
 
lemma coeff_pderiv_mulSeries_mem (m : ℕ) (e : Unit →₀ ℕ) :
    coeff e (pderiv (v.adicCompletionIntegers K) () (Φ.mulSeries m)) ∈
      Ideal.span {(m : v.adicCompletionIntegers K)} := by
  have hU : IsUnit (MvPowerSeries.subst (fun _ : Unit ↦ Φ.mulSeries m)
      (Φ.diffMatrix⁻¹ () ())) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff,
      constantCoeff_subst_of_constantCoeff_zero (Φ.hasSubst_mulSeries m)
        (fun _ ↦ Φ.constantCoeff_mulSeries m), constantCoeff_diffInv Φ]
    exact isUnit_one
  obtain ⟨Uinv, hUinv⟩ := hU.exists_left_inv
  have hψ : pderiv (v.adicCompletionIntegers K) () (Φ.mulSeries m)
      = Uinv * (m • Φ.diffMatrix⁻¹ () ()) := by
    rw [← subst_mulSeries_diffInv_mul_pderiv_int Φ m, ← mul_assoc, hUinv, one_mul]
  rw [hψ, MvPowerSeries.coeff_mul]
  refine Ideal.sum_mem _ fun x hx ↦ ?_
  rw [map_nsmul, nsmul_eq_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
    (Ideal.mem_span_singleton_self _))
 
theorem coeff_single_mulSeries (m : ℕ) :
    coeff (Finsupp.single () 1) (Φ.mulSeries m) = m := by
  have h := congrArg constantCoeff (subst_mulSeries_diffInv_mul_pderiv_int Φ m)
  rw [map_mul, constantCoeff_subst_of_constantCoeff_zero (Φ.hasSubst_mulSeries m)
      (fun _ ↦ Φ.constantCoeff_mulSeries m), constantCoeff_diffInv Φ, one_mul, map_nsmul,
    constantCoeff_diffInv, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv] at h
  simpa using h
 
theorem coeff_mulSeries_mem_span {p : ℕ} (hp : p.Prime)
    (hpmem : (p : v.adicCompletionIntegers K) ∈ maximalIdeal (v.adicCompletionIntegers K))
    {d : Unit →₀ ℕ} (hd : ¬ p ∣ d ()) :
    coeff d (Φ.mulSeries p) ∈ Ideal.span {(p : v.adicCompletionIntegers K)} := by
  have hne : d () ≠ 0 := fun h ↦ hd (h ▸ dvd_zero p)
  have hstep := coeff_pderiv_mulSeries_mem Φ p (d - Finsupp.single () 1)
  rw [coeff_pderiv] at hstep
  have hd1 : (d - Finsupp.single () 1) + Finsupp.single () 1 = d :=
    Finsupp.ext fun i ↦ by
      cases i
      simp [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hne)]
  have hd2 : ((d - Finsupp.single () 1 : Unit →₀ ℕ) () : v.adicCompletionIntegers K) + 1
      = (d () : v.adicCompletionIntegers K) := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hne), Nat.cast_one, sub_add_cancel]
  rw [hd1, hd2] at hstep
  obtain ⟨u, hu⟩ := (isUnit_natCast_of_not_dvd hp hpmem hd).exists_left_inv
  rw [show coeff d (Φ.mulSeries p)
      = coeff d (Φ.mulSeries p) * (d () : v.adicCompletionIntegers K) * u by
    rw [mul_assoc, mul_comm _ u, hu, mul_one]]
  exact Ideal.mul_mem_right _ _ hstep
end AdicMulSeries
end ChabautyColeman
end
end

/- EllipticCurves.WeierstrassFormalGroup.Chord -/
section
section
open ChabautyColeman PowerSeries IsDedekindDomain
namespace WeierstrassCurve
section wSeries
variable {O : Type*} [CommRing O] (W : WeierstrassCurve O)

noncomputable def wStepAt (q v : PowerSeries O) : PowerSeries O :=
  q ^ 3 + C W.a₁ * q * v + C W.a₂ * q ^ 2 * v + C W.a₃ * v ^ 2 + C W.a₄ * q * v ^ 2 +
    C W.a₆ * v ^ 3

noncomputable def wStep (w : PowerSeries O) : PowerSeries O :=
  W.wStepAt X w
lemma wStepAt_contract {q u v : PowerSeries O} (hq : X ∣ q) (hu : X ∣ u) (hv : X ∣ v)
    {k : ℕ} (h : X ^ k ∣ u - v) : X ^ (k + 1) ∣ W.wStepAt q u - W.wStepAt q v := by
  have h2 : X ^ (k + 1) ∣ u ^ 2 - v ^ 2 := by
    have : u ^ 2 - v ^ 2 = (u + v) * (u - v) := by ring
    rw [this, pow_succ, mul_comm (X ^ k)]
    exact mul_dvd_mul (dvd_add hu hv) h
  have h3 : X ^ (k + 1) ∣ u ^ 3 - v ^ 3 := by
    have : u ^ 3 - v ^ 3 = (u ^ 2 + u * v + v ^ 2) * (u - v) := by ring
    rw [this, pow_succ, mul_comm (X ^ k)]
    refine mul_dvd_mul ?_ h
    exact dvd_add (dvd_add ((hu.mul_right u).trans (by rw [pow_two])) (hu.mul_right v))
      ((hv.mul_right v).trans (by rw [pow_two]))
  have hXk : X ^ (k + 1) ∣ q * (u - v) := by
    rw [pow_succ, mul_comm (X ^ k)]
    exact mul_dvd_mul hq h
  have hstep : W.wStepAt q u - W.wStepAt q v = C W.a₁ * (q * (u - v)) +
      C W.a₂ * q * (q * (u - v)) + C W.a₃ * (u ^ 2 - v ^ 2) + C W.a₄ * q * (u ^ 2 - v ^ 2) +
      C W.a₆ * (u ^ 3 - v ^ 3) := by
    simp only [wStepAt]
    ring
  rw [hstep]
  exact dvd_add (dvd_add (dvd_add (dvd_add (hXk.mul_left _) ((hXk.mul_left _)))
    (h2.mul_left _)) (h2.mul_left _)) (h3.mul_left _)

lemma eq_of_wStepAt_fixed {q v v' : PowerSeries O} (hq : X ∣ q) (hv : X ∣ v)
    (hv' : X ∣ v') (h : v = W.wStepAt q v) (h' : v' = W.wStepAt q v') : v = v' := by
  have key (k : ℕ) : X ^ k ∣ v - v' := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := W.wStepAt_contract hq hv hv' ih
      rwa [← h, ← h'] at this
  ext n
  have h0 := X_pow_dvd_iff.mp (key (n + 1)) n (by lia)
  rwa [map_sub, sub_eq_zero] at h0
lemma X_dvd_wStep {w : PowerSeries O} (hw : X ∣ w) : X ∣ W.wStep w := by
  obtain ⟨u, rfl⟩ := hw
  refine ⟨X ^ 2 + C W.a₁ * X * u + C W.a₂ * X ^ 2 * u + C W.a₃ * (X * u ^ 2) +
    C W.a₄ * X * (X * u ^ 2) + C W.a₆ * (X ^ 2 * u ^ 3), ?_⟩
  simp only [wStep, wStepAt]
  ring
lemma wStep_contract {u v : PowerSeries O} (hu : X ∣ u) (hv : X ∣ v) {k : ℕ}
    (h : X ^ k ∣ u - v) : X ^ (k + 1) ∣ W.wStep u - W.wStep v :=
  W.wStepAt_contract dvd_rfl hu hv h
lemma X_dvd_iterate (m : ℕ) : X ∣ (W.wStep)^[m] (0 : PowerSeries O) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply']; exact W.X_dvd_wStep ih
lemma iterate_congr (m d : ℕ) :
    X ^ m ∣ (W.wStep)^[m + d] (0 : PowerSeries O) - (W.wStep)^[m] (0 : PowerSeries O) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + d = (m + d) + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact W.wStep_contract (W.X_dvd_iterate _) (W.X_dvd_iterate _) ih

noncomputable def wSeries : PowerSeries O :=
  PowerSeries.mk fun n ↦ coeff n ((W.wStep)^[n + 1] 0)
lemma coeff_wSeries (n : ℕ) :
    coeff n W.wSeries = coeff n ((W.wStep)^[n + 1] 0) :=
  coeff_mk _ _
lemma X_pow_dvd_wSeries_sub_iterate (m : ℕ) :
    X ^ m ∣ W.wSeries - (W.wStep)^[m] (0 : PowerSeries O) := by
  rw [X_pow_dvd_iff]
  intro k hk
  rw [map_sub, W.coeff_wSeries, sub_eq_zero]
  have h1 := W.iterate_congr (k + 1) (m - (k + 1))
  rw [show k + 1 + (m - (k + 1)) = m by lia] at h1
  have h2 := X_pow_dvd_iff.mp h1 k (by lia)
  rw [map_sub, sub_eq_zero] at h2
  exact h2.symm
lemma X_dvd_wSeries : (X : PowerSeries O) ∣ W.wSeries := by
  have h := W.X_pow_dvd_wSeries_sub_iterate 1
  rw [pow_one] at h
  have h2 := dvd_add h (W.X_dvd_iterate 1)
  rwa [sub_add_cancel] at h2
theorem wSeries_eq_wStep : W.wSeries = W.wStep W.wSeries := by
  have hX : (X : PowerSeries O) ∣ W.wSeries := W.X_dvd_wSeries
  have key (m : ℕ) : X ^ (m + 1) ∣ W.wSeries - W.wStep W.wSeries := by
    have h1 := W.X_pow_dvd_wSeries_sub_iterate (m + 1)
    have h2 : X ^ (m + 1) ∣ (W.wStep)^[m + 1] (0 : PowerSeries O) - W.wStep W.wSeries := by
      rw [Function.iterate_succ_apply']
      exact W.wStep_contract (W.X_dvd_iterate m) hX
        (dvd_sub_comm.mp (W.X_pow_dvd_wSeries_sub_iterate m))
    have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this
  ext n
  have h := X_pow_dvd_iff.mp (key n) n (by lia)
  rwa [map_sub, sub_eq_zero] at h
lemma X_pow_three_dvd_wStep {w : PowerSeries O} (hw : X ^ 3 ∣ w) :
    X ^ 3 ∣ W.wStep w := by
  obtain ⟨u, rfl⟩ := hw
  refine ⟨1 + C W.a₁ * X * u + C W.a₂ * X ^ 2 * u + C W.a₃ * (X ^ 3 * u ^ 2) +
    C W.a₄ * (X ^ 4 * u ^ 2) + C W.a₆ * (X ^ 6 * u ^ 3), ?_⟩
  simp only [wStep, wStepAt]
  ring
theorem X_pow_three_dvd_wSeries : (X : PowerSeries O) ^ 3 ∣ W.wSeries := by
  have h3 : X ^ 3 ∣ (W.wStep)^[3] (0 : PowerSeries O) := by
    have h0 : (X : PowerSeries O) ^ 3 ∣ 0 := dvd_zero _
    exact W.X_pow_three_dvd_wStep (W.X_pow_three_dvd_wStep (W.X_pow_three_dvd_wStep h0))
  have h := dvd_add (W.X_pow_dvd_wSeries_sub_iterate 3) h3
  rwa [sub_add_cancel] at h
@[simp]
theorem constantCoeff_wSeries : constantCoeff W.wSeries = 0 :=
  X_dvd_iff.mp (dvd_trans (dvd_pow_self X three_ne_zero) W.X_pow_three_dvd_wSeries)
theorem coeff_wSeries_of_lt {k : ℕ} (hk : k < 3) : coeff k W.wSeries = 0 :=
  X_pow_dvd_iff.mp W.X_pow_three_dvd_wSeries k hk
@[simp]
theorem coeff_wSeries_three : coeff 3 W.wSeries = 1 := by
  have h4 : X ^ 4 ∣ W.wStep W.wSeries - X ^ 3 := by
    obtain ⟨u, hu⟩ := W.X_pow_three_dvd_wSeries
    refine ⟨C W.a₁ * u + C W.a₂ * (X * u) + C W.a₃ * (X ^ 2 * u ^ 2) +
      C W.a₄ * (X ^ 3 * u ^ 2) + C W.a₆ * (X ^ 5 * u ^ 3), ?_⟩
    rw [hu]
    simp only [wStep, wStepAt]
    ring
  have h0 : coeff 3 (W.wStep W.wSeries - X ^ 3) = 0 := X_pow_dvd_iff.mp h4 3 (by lia)
  rw [map_sub, coeff_X_pow, if_pos rfl, sub_eq_zero] at h0
  rw [W.wSeries_eq_wStep, h0]

theorem wSeries_eq :
    W.wSeries = X ^ 3 + PowerSeries.C W.a₁ * X * W.wSeries +
      PowerSeries.C W.a₂ * X ^ 2 * W.wSeries + PowerSeries.C W.a₃ * W.wSeries ^ 2 +
      PowerSeries.C W.a₄ * X * W.wSeries ^ 2 + PowerSeries.C W.a₆ * W.wSeries ^ 3 :=
  W.wSeries_eq_wStep
 
noncomputable def vSeries : PowerSeries O :=
  (W.X_pow_three_dvd_wSeries).choose
lemma wSeries_eq_X_pow_three_mul : W.wSeries = X ^ 3 * W.vSeries :=
  (W.X_pow_three_dvd_wSeries).choose_spec
@[simp]
lemma constantCoeff_vSeries : constantCoeff W.vSeries = 1 := by
  have h := congrArg (coeff 3) W.wSeries_eq_X_pow_three_mul
  rw [W.coeff_wSeries_three, show (3 : ℕ) = 0 + 3 from rfl,
    PowerSeries.coeff_X_pow_mul] at h
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact h.symm
section Chord
open MvPowerSeries
lemma coeff_rename_single {τ : Type*} [DecidableEq τ] (s : τ) (w : PowerSeries O)
    (d : τ →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.rename (fun _ : Unit ↦ s) w) =
      if d = Finsupp.single s (d s) then PowerSeries.coeff (d s) w else 0 := by
  split_ifs with h
  · have hd : d = Finsupp.embDomain (⟨fun _ ↦ s, fun _ _ _ ↦ rfl⟩ : Unit ↪ τ)
        (Finsupp.single () (d s)) := by
      rw [Finsupp.embDomain_single]
      exact h
    have h1 := coeff_embDomain_rename (⟨fun _ ↦ s, fun _ _ _ ↦ rfl⟩ : Unit ↪ τ) w
      (Finsupp.single () (d s))
    rw [← hd] at h1
    exact h1
  · refine coeff_rename_eq_zero _ _ fun ⟨y, hy⟩ ↦ h ?_
    rw [← hy, Finsupp.unique_single y, Finsupp.mapDomain_single]
    simp
variable (W : WeierstrassCurve O)

noncomputable def slopeSeries : MvPowerSeries (Unit ⊕ Unit) O :=
  fun d ↦ PowerSeries.coeff (d (Sum.inl ()) + d (Sum.inr ()) + 1) W.wSeries
lemma coeff_slopeSeries (d : Unit ⊕ Unit →₀ ℕ) :
    MvPowerSeries.coeff d W.slopeSeries =
      PowerSeries.coeff (d (Sum.inl ()) + d (Sum.inr ()) + 1) W.wSeries :=
  rfl
lemma eq_single_iff (d : Unit ⊕ Unit →₀ ℕ) :
    d = Finsupp.single (Sum.inr ()) (d (Sum.inr ())) ↔ d (Sum.inl ()) = 0 := by
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    ext t
    match t with
    | .inl () => simpa using h
    | .inr () => simp
lemma eq_single_iff' (d : Unit ⊕ Unit →₀ ℕ) :
    d = Finsupp.single (Sum.inl ()) (d (Sum.inl ())) ↔ d (Sum.inr ()) = 0 := by
  constructor
  · intro h
    rw [h]
    simp
  · intro h
    ext t
    match t with
    | .inl () => simp
    | .inr () => simpa using h

theorem slopeSeries_mul_sub :
    W.slopeSeries * (MvPowerSeries.X (Sum.inr ()) - MvPowerSeries.X (Sum.inl ())) =
      MvPowerSeries.rename (fun _ ↦ Sum.inr ()) W.wSeries -
        MvPowerSeries.rename (fun _ ↦ Sum.inl ()) W.wSeries := by
  ext d
  set i := d (Sum.inl ()) with hi
  set j := d (Sum.inr ()) with hj
  rw [mul_sub, map_sub, map_sub,
    show (MvPowerSeries.X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) O) =
      MvPowerSeries.monomial (Finsupp.single (Sum.inr ()) 1) 1 from rfl,
    show (MvPowerSeries.X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) O) =
      MvPowerSeries.monomial (Finsupp.single (Sum.inl ()) 1) 1 from rfl,
    MvPowerSeries.coeff_mul_monomial, MvPowerSeries.coeff_mul_monomial,
    coeff_rename_single, coeff_rename_single]
  have hsubr : 1 ≤ j → (d - Finsupp.single (Sum.inr ()) 1 : Unit ⊕ Unit →₀ ℕ) (Sum.inl ()) +
      (d - Finsupp.single (Sum.inr ()) 1 : Unit ⊕ Unit →₀ ℕ) (Sum.inr ()) + 1 = i + j := by
    intro h
    simp only [Finsupp.tsub_apply, Finsupp.single_apply]
    simp
    lia
  have hsubl : 1 ≤ i → (d - Finsupp.single (Sum.inl ()) 1 : Unit ⊕ Unit →₀ ℕ) (Sum.inl ()) +
      (d - Finsupp.single (Sum.inl ()) 1 : Unit ⊕ Unit →₀ ℕ) (Sum.inr ()) + 1 = i + j := by
    intro h
    simp only [Finsupp.tsub_apply, Finsupp.single_apply]
    simp
    lia
  simp only [mul_one, eq_single_iff, eq_single_iff', Finsupp.single_le_iff, coeff_slopeSeries]
  split_ifs with h1 h2 h3 h4 <;>
    grind

noncomputable def interceptSeries : MvPowerSeries (Unit ⊕ Unit) O :=
  MvPowerSeries.rename (fun _ ↦ Sum.inl ()) W.wSeries -
    W.slopeSeries * MvPowerSeries.X (Sum.inl ())
 
theorem interceptSeries_eq :
    W.interceptSeries = MvPowerSeries.rename (fun _ ↦ Sum.inr ()) W.wSeries -
      W.slopeSeries * MvPowerSeries.X (Sum.inr ()) := by
  have h := W.slopeSeries_mul_sub
  simp only [interceptSeries]
  linear_combination h
@[simp]
lemma constantCoeff_slopeSeries : constantCoeff W.slopeSeries = 0 := by
  have h : constantCoeff W.slopeSeries =
      PowerSeries.coeff ((0 : Unit ⊕ Unit →₀ ℕ) (Sum.inl ()) + (0 : Unit ⊕ Unit →₀ ℕ)
        (Sum.inr ()) + 1) W.wSeries :=
    W.coeff_slopeSeries 0
  rw [h]
  exact W.coeff_wSeries_of_lt (by simp)
lemma constantCoeff_wSeries_mv : MvPowerSeries.constantCoeff W.wSeries = 0 :=
  W.constantCoeff_wSeries
@[simp]
lemma constantCoeff_interceptSeries : constantCoeff W.interceptSeries = 0 := by
  simp [interceptSeries, constantCoeff_rename, W.constantCoeff_wSeries_mv]

noncomputable def thirdRootSeries : MvPowerSeries (Unit ⊕ Unit) O :=
  -MvPowerSeries.X (Sum.inl ()) - MvPowerSeries.X (Sum.inr ()) -
    (MvPowerSeries.C W.a₁ * W.slopeSeries + MvPowerSeries.C W.a₂ * W.interceptSeries +
        MvPowerSeries.C W.a₃ * W.slopeSeries ^ 2 +
        2 * MvPowerSeries.C W.a₄ * W.slopeSeries * W.interceptSeries +
        3 * MvPowerSeries.C W.a₆ * W.slopeSeries ^ 2 * W.interceptSeries) *
      MvPowerSeries.invOfUnit (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
        MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 + MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) 1
@[simp]
lemma constantCoeff_thirdRootSeries : constantCoeff W.thirdRootSeries = 0 := by
  simp [thirdRootSeries]

noncomputable def uSeries : PowerSeries O :=
  1 - PowerSeries.C W.a₁ * PowerSeries.X - PowerSeries.C W.a₃ * W.wSeries
@[simp]
lemma constantCoeff_uSeries : PowerSeries.constantCoeff W.uSeries = 1 := by
  simp [uSeries]
lemma mul_invOfUnit_uSeries : W.uSeries * PowerSeries.invOfUnit W.uSeries 1 = 1 :=
  PowerSeries.mul_invOfUnit _ _ (by simp)
lemma isUnit_uSeries : IsUnit W.uSeries :=
  IsUnit.of_mul_eq_one _ W.mul_invOfUnit_uSeries

noncomputable def inverseSeries : PowerSeries O :=
  -(PowerSeries.X * PowerSeries.invOfUnit W.uSeries 1)
@[simp]
lemma constantCoeff_inverseSeries : PowerSeries.constantCoeff W.inverseSeries = 0 := by
  simp [inverseSeries]
lemma hasSubst_inverseSeries : PowerSeries.HasSubst (W.inverseSeries : PowerSeries O) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' W.constantCoeff_inverseSeries
lemma subst_one_eq (a : PowerSeries O) (ha : PowerSeries.HasSubst a) :
    PowerSeries.subst a (1 : PowerSeries O) = 1 := by
  rw [← PowerSeries.coe_substAlgHom ha, map_one]
lemma subst_inverseSeries_invOfUnit {D : PowerSeries O}
    (hD : PowerSeries.constantCoeff D = 1)
    (hD' : PowerSeries.constantCoeff (PowerSeries.subst W.inverseSeries D) = 1) :
    PowerSeries.subst W.inverseSeries (PowerSeries.invOfUnit D 1) =
      PowerSeries.invOfUnit (PowerSeries.subst W.inverseSeries D) 1 := by
  have h1 : PowerSeries.subst W.inverseSeries D *
      PowerSeries.subst W.inverseSeries (PowerSeries.invOfUnit D 1) = 1 := by
    rw [← PowerSeries.subst_mul W.hasSubst_inverseSeries,
      PowerSeries.mul_invOfUnit _ 1 (by rw [hD]; rfl), subst_one_eq _ W.hasSubst_inverseSeries]
  have h2 : PowerSeries.subst W.inverseSeries D *
      PowerSeries.invOfUnit (PowerSeries.subst W.inverseSeries D) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by rw [hD']; rfl)
  calc PowerSeries.subst W.inverseSeries (PowerSeries.invOfUnit D 1)
      = PowerSeries.subst W.inverseSeries (PowerSeries.invOfUnit D 1) *
        (PowerSeries.subst W.inverseSeries D *
          PowerSeries.invOfUnit (PowerSeries.subst W.inverseSeries D) 1) := by
        rw [h2, mul_one]
    _ = (PowerSeries.subst W.inverseSeries D *
          PowerSeries.subst W.inverseSeries (PowerSeries.invOfUnit D 1)) *
        PowerSeries.invOfUnit (PowerSeries.subst W.inverseSeries D) 1 := by ring
    _ = PowerSeries.invOfUnit (PowerSeries.subst W.inverseSeries D) 1 := by rw [h1, one_mul]
lemma subst_inverseSeries_wStepAt (v : PowerSeries O) :
    PowerSeries.subst W.inverseSeries (W.wStepAt X v) =
      W.wStepAt W.inverseSeries (PowerSeries.subst W.inverseSeries v) := by
  simp only [wStepAt, PowerSeries.subst_add W.hasSubst_inverseSeries,
    PowerSeries.subst_mul W.hasSubst_inverseSeries,
    PowerSeries.subst_pow W.hasSubst_inverseSeries, PowerSeries.subst_C,
    PowerSeries.subst_X W.hasSubst_inverseSeries]
  rfl

theorem subst_inverseSeries_wSeries :
    PowerSeries.subst W.inverseSeries W.wSeries =
      -(W.wSeries * PowerSeries.invOfUnit W.uSeries 1) := by
  refine W.eq_of_wStepAt_fixed (q := W.inverseSeries)
    ⟨-(PowerSeries.invOfUnit W.uSeries 1), by rw [inverseSeries]; ring⟩ ?_ ?_ ?_ ?_
  · 
    rw [PowerSeries.X_dvd_iff]
    exact MvPowerSeries.constantCoeff_subst_eq_zero W.hasSubst_inverseSeries.const
      (fun _ ↦ W.constantCoeff_inverseSeries) W.constantCoeff_wSeries
  · exact ((PowerSeries.X_dvd_iff.mpr W.constantCoeff_wSeries).mul_right _).neg_right
  · 
    conv_lhs => rw [W.wSeries_eq_wStep]
    rw [show W.wStep W.wSeries = W.wStepAt X W.wSeries from rfl,
      W.subst_inverseSeries_wStepAt]
  · 
    refine (W.isUnit_uSeries.pow 3).mul_left_cancel ?_
    have h1 := W.mul_invOfUnit_uSeries
    have h2 := W.wSeries_eq_wStep
    rw [show W.wStep W.wSeries = W.wStepAt X W.wSeries from rfl, wStepAt] at h2
    simp only [wStepAt, inverseSeries, uSeries] at h1 h2 ⊢
    grobner
 
theorem subst_inverseSeries_uSeries :
    PowerSeries.subst W.inverseSeries W.uSeries = PowerSeries.invOfUnit W.uSeries 1 := by
  refine W.isUnit_uSeries.mul_left_cancel ?_
  rw [W.mul_invOfUnit_uSeries]
  simp only [uSeries, PowerSeries.subst_sub W.hasSubst_inverseSeries,
    PowerSeries.subst_mul W.hasSubst_inverseSeries, PowerSeries.subst_C,
    PowerSeries.subst_X W.hasSubst_inverseSeries, subst_one_eq _ W.hasSubst_inverseSeries,
    W.subst_inverseSeries_wSeries]
  have h1 := W.mul_invOfUnit_uSeries
  simp only [uSeries, inverseSeries,
    show (MvPowerSeries.C : O →+* MvPowerSeries Unit O) = PowerSeries.C from rfl] at h1 ⊢
  grobner
 
theorem subst_inverseSeries_self :
    PowerSeries.subst W.inverseSeries W.inverseSeries = PowerSeries.X := by
  have hinv := W.subst_inverseSeries_invOfUnit (D := W.uSeries) (by simp)
    (by rw [W.subst_inverseSeries_uSeries]
        simp [PowerSeries.constantCoeff_invOfUnit])
  have hdouble : PowerSeries.invOfUnit (PowerSeries.invOfUnit W.uSeries 1) 1 = W.uSeries := by
    have h1 : PowerSeries.invOfUnit W.uSeries 1 * W.uSeries = 1 := by
      rw [mul_comm]
      exact W.mul_invOfUnit_uSeries
    have h2 : PowerSeries.invOfUnit W.uSeries 1 *
        PowerSeries.invOfUnit (PowerSeries.invOfUnit W.uSeries 1) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp [PowerSeries.constantCoeff_invOfUnit])
    calc PowerSeries.invOfUnit (PowerSeries.invOfUnit W.uSeries 1) 1
        = (PowerSeries.invOfUnit W.uSeries 1 * W.uSeries) *
          PowerSeries.invOfUnit (PowerSeries.invOfUnit W.uSeries 1) 1 := by rw [h1, one_mul]
      _ = W.uSeries * (PowerSeries.invOfUnit W.uSeries 1 *
          PowerSeries.invOfUnit (PowerSeries.invOfUnit W.uSeries 1) 1) := by ring
      _ = W.uSeries := by rw [h2, mul_one]
  have hexp : PowerSeries.subst W.inverseSeries (-(PowerSeries.X *
      PowerSeries.invOfUnit W.uSeries 1)) = -(W.inverseSeries *
      PowerSeries.subst W.inverseSeries (PowerSeries.invOfUnit W.uSeries 1)) := by
    rw [← PowerSeries.coe_substAlgHom W.hasSubst_inverseSeries, map_neg, map_mul,
      PowerSeries.coe_substAlgHom W.hasSubst_inverseSeries,
      PowerSeries.subst_X W.hasSubst_inverseSeries]
  rw [show PowerSeries.subst W.inverseSeries W.inverseSeries = -(W.inverseSeries *
      PowerSeries.subst W.inverseSeries (PowerSeries.invOfUnit W.uSeries 1)) from hexp,
    hinv, W.subst_inverseSeries_uSeries, hdouble, inverseSeries]
  linear_combination (PowerSeries.X : PowerSeries O) * W.mul_invOfUnit_uSeries

noncomputable def addSeries : MvPowerSeries (Unit ⊕ Unit) O :=
  MvPowerSeries.subst (fun _ : Unit ↦ W.thirdRootSeries) W.inverseSeries
lemma hasSubst_thirdRootSeries :
    MvPowerSeries.HasSubst (fun _ : Unit ↦ W.thirdRootSeries) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ W.constantCoeff_thirdRootSeries
@[simp]
lemma constantCoeff_addSeries :
    MvPowerSeries.constantCoeff W.addSeries = 0 :=
  MvPowerSeries.constantCoeff_subst_eq_zero W.hasSubst_thirdRootSeries
    (fun _ ↦ W.constantCoeff_thirdRootSeries) W.constantCoeff_inverseSeries
lemma rename_swap_slopeSeries :
    MvPowerSeries.rename Sum.swap W.slopeSeries = W.slopeSeries := by
  ext d
  have hd : d = Finsupp.embDomain (Equiv.sumComm Unit Unit).toEmbedding
      (Finsupp.mapDomain Sum.swap d) := by
    ext t
    rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
    have : (⇑(Equiv.sumComm Unit Unit).toEmbedding ∘ Sum.swap) = id := by
      ext s
      match s with
      | .inl () => rfl
      | .inr () => rfl
    rw [this, Finsupp.mapDomain_id]
  calc MvPowerSeries.coeff d (MvPowerSeries.rename Sum.swap W.slopeSeries)
      = MvPowerSeries.coeff (Finsupp.mapDomain Sum.swap d) W.slopeSeries := by
        conv_lhs => rw [hd]
        exact coeff_embDomain_rename _ _ _
    _ = MvPowerSeries.coeff d W.slopeSeries := by
        rw [W.coeff_slopeSeries, W.coeff_slopeSeries]
        have h1 : Finsupp.mapDomain Sum.swap d (Sum.inl ()) = d (Sum.inr ()) := by
          rw [show (Sum.inl () : Unit ⊕ Unit) = (Equiv.sumComm Unit Unit) (Sum.inr ()) from rfl]
          exact Finsupp.mapDomain_equiv_apply (f := Equiv.sumComm Unit Unit) d _ |>.trans (by rfl)
        have h2 : Finsupp.mapDomain Sum.swap d (Sum.inr ()) = d (Sum.inl ()) := by
          rw [show (Sum.inr () : Unit ⊕ Unit) = (Equiv.sumComm Unit Unit) (Sum.inl ()) from rfl]
          exact Finsupp.mapDomain_equiv_apply (f := Equiv.sumComm Unit Unit) d _ |>.trans (by rfl)
        rw [h1, h2, add_comm (d (Sum.inr ()))]
lemma rename_swap_interceptSeries :
    MvPowerSeries.rename Sum.swap W.interceptSeries = W.interceptSeries := by
  rw [interceptSeries, map_sub, map_mul, W.rename_swap_slopeSeries, rename_X, rename_rename]
  exact W.interceptSeries_eq.symm
lemma rename_swap_invOfUnit {D : MvPowerSeries (Unit ⊕ Unit) O}
    (hD : MvPowerSeries.constantCoeff D = 1) :
    MvPowerSeries.rename Sum.swap (MvPowerSeries.invOfUnit D 1) =
      MvPowerSeries.invOfUnit (MvPowerSeries.rename Sum.swap D) 1 := by
  have h1 : MvPowerSeries.rename Sum.swap D *
      MvPowerSeries.rename Sum.swap (MvPowerSeries.invOfUnit D 1) = 1 := by
    rw [← map_mul, MvPowerSeries.mul_invOfUnit D 1 (by rw [hD]; rfl), map_one]
  have h2 : MvPowerSeries.rename Sum.swap D *
      MvPowerSeries.invOfUnit (MvPowerSeries.rename Sum.swap D) 1 =
      1 :=
    MvPowerSeries.mul_invOfUnit _ 1 (by rw [constantCoeff_rename, hD]; rfl)
  calc MvPowerSeries.rename Sum.swap (MvPowerSeries.invOfUnit D 1)
      = MvPowerSeries.rename Sum.swap (MvPowerSeries.invOfUnit D 1) *
        (MvPowerSeries.rename Sum.swap D *
          MvPowerSeries.invOfUnit (MvPowerSeries.rename Sum.swap D) 1) := by rw [h2, mul_one]
    _ = (MvPowerSeries.rename Sum.swap D *
          MvPowerSeries.rename Sum.swap (MvPowerSeries.invOfUnit D 1)) *
        MvPowerSeries.invOfUnit (MvPowerSeries.rename Sum.swap D) 1 := by ring
    _ = MvPowerSeries.invOfUnit (MvPowerSeries.rename Sum.swap D) 1 := by rw [h1, one_mul]
lemma rename_swap_thirdRootSeries :
    MvPowerSeries.rename Sum.swap W.thirdRootSeries = W.thirdRootSeries := by
  have hD : MvPowerSeries.constantCoeff (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
      MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 + MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) =
      1 := by
    simp
  rw [thirdRootSeries]
  simp only [map_sub, map_neg, map_add, map_mul, map_pow, map_one, map_ofNat, rename_X,
    MvPowerSeries.rename_C, W.rename_swap_slopeSeries, W.rename_swap_interceptSeries,
    rename_swap_invOfUnit hD]
  simp only [show Sum.swap (Sum.inl () : Unit ⊕ Unit) = Sum.inr () from rfl,
    show Sum.swap (Sum.inr () : Unit ⊕ Unit) = Sum.inl () from rfl]
  ring
lemma rename_swap_addSeries :
    MvPowerSeries.rename Sum.swap W.addSeries = W.addSeries := by
  rw [addSeries, rename_eq_subst,
    MvPowerSeries.subst_comp_subst_apply W.hasSubst_thirdRootSeries (HasSubst.X_comp _)]
  congr 1
  funext u
  rw [← rename_eq_subst, W.rename_swap_thirdRootSeries]
section AddZero
lemma hasSubst_unitR :
    MvPowerSeries.HasSubst
      (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit O) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
lemma subst_unitR_renameL :
    MvPowerSeries.subst (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      (MvPowerSeries.rename (fun _ ↦ Sum.inl ()) W.wSeries) = W.wSeries := by
  rw [MvPowerSeries.rename_eq_subst,
    MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp _) hasSubst_unitR]
  have hX : (fun u : Unit ↦ MvPowerSeries.subst
      (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      ((MvPowerSeries.X ∘ fun _ ↦ Sum.inl () : Unit → MvPowerSeries (Unit ⊕ Unit) O) u)) =
      MvPowerSeries.X := by
    funext u
    rw [Function.comp_apply, MvPowerSeries.subst_X hasSubst_unitR]
    rfl
  rw [hX, ← MvPowerSeries.map_algebraMap_eq_subst_X]
  have : algebraMap O O = RingHom.id O := rfl
  rw [this]
  exact congrFun (congrArg _ (MvPowerSeries.map_id)) W.wSeries
lemma subst_unitR_renameR :
    MvPowerSeries.subst (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      (MvPowerSeries.rename (fun _ ↦ Sum.inr ()) W.wSeries) = 0 := by
  rw [MvPowerSeries.rename_eq_subst,
    MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp _) hasSubst_unitR]
  have hX : (fun u : Unit ↦ MvPowerSeries.subst
      (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      ((MvPowerSeries.X ∘ fun _ ↦ Sum.inr () : Unit → MvPowerSeries (Unit ⊕ Unit) O) u)) =
      fun _ ↦ 0 := by
    funext u
    rw [Function.comp_apply, MvPowerSeries.subst_X hasSubst_unitR]
    rfl
  rw [hX]
  exact MvPowerSeries.subst_zero_of_constantCoeff_zero W.constantCoeff_wSeries
lemma X_mul_subst_unitR_slopeSeries :
    (PowerSeries.X : PowerSeries O) *
      MvPowerSeries.subst (Sum.elim MvPowerSeries.X fun _ ↦ 0) W.slopeSeries = W.wSeries := by
  have h := congrArg (MvPowerSeries.subst
    (Sum.elim MvPowerSeries.X (fun _ ↦ 0) : Unit ⊕ Unit → MvPowerSeries Unit O))
    W.slopeSeries_mul_sub
  rw [← MvPowerSeries.coe_substAlgHom hasSubst_unitR] at h
  simp only [map_mul, map_sub] at h
  simp only [MvPowerSeries.coe_substAlgHom hasSubst_unitR, W.subst_unitR_renameL,
    W.subst_unitR_renameR, MvPowerSeries.subst_X hasSubst_unitR] at h
  have h1 : (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      (Sum.inr ()) = 0 := rfl
  have h2 : (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      (Sum.inl ()) = PowerSeries.X := rfl
  rw [h1, h2] at h
  linear_combination -h
lemma subst_unitR_interceptSeries :
    MvPowerSeries.subst (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      W.interceptSeries = 0 := by
  rw [interceptSeries, ← MvPowerSeries.coe_substAlgHom hasSubst_unitR, map_sub, map_mul]
  simp only [MvPowerSeries.coe_substAlgHom hasSubst_unitR, W.subst_unitR_renameL,
    MvPowerSeries.subst_X hasSubst_unitR]
  have h2 : (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      (Sum.inl ()) = PowerSeries.X := rfl
  rw [h2]
  linear_combination -W.X_mul_subst_unitR_slopeSeries
lemma ringHom_invOfUnit {O' : Type*} [CommRing O'] {σ' τ' : Type*} {F : Type*}
    [FunLike F (MvPowerSeries σ' O) (MvPowerSeries τ' O')]
    [RingHomClass F (MvPowerSeries σ' O) (MvPowerSeries τ' O')] (φ : F)
    {D : MvPowerSeries σ' O} (hD : MvPowerSeries.constantCoeff D = 1)
    (hD' : MvPowerSeries.constantCoeff (φ D) = 1) :
    φ (MvPowerSeries.invOfUnit D 1) = MvPowerSeries.invOfUnit (φ D) 1 := by
  have h1 : φ D * φ (MvPowerSeries.invOfUnit D 1) = 1 := by
    rw [← map_mul, MvPowerSeries.mul_invOfUnit D 1 (by rw [hD]; rfl), map_one]
  have h2 : φ D * MvPowerSeries.invOfUnit (φ D) 1 = 1 :=
    MvPowerSeries.mul_invOfUnit _ 1 (by rw [hD']; rfl)
  calc φ (MvPowerSeries.invOfUnit D 1)
      = φ (MvPowerSeries.invOfUnit D 1) * (φ D * MvPowerSeries.invOfUnit (φ D) 1) := by
        rw [h2, mul_one]
    _ = (φ D * φ (MvPowerSeries.invOfUnit D 1)) * MvPowerSeries.invOfUnit (φ D) 1 := by ring
    _ = MvPowerSeries.invOfUnit (φ D) 1 := by rw [h1, one_mul]
 
theorem subst_unitR_thirdRootSeries :
    MvPowerSeries.subst (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      W.thirdRootSeries = W.inverseSeries := by
  set L : PowerSeries O :=
    MvPowerSeries.subst (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      W.slopeSeries with hL
  have hXL : PowerSeries.X * L = W.wSeries := W.X_mul_subst_unitR_slopeSeries
  
  have hLfix : L = PowerSeries.X ^ 2 + PowerSeries.C W.a₁ * PowerSeries.X * L +
      PowerSeries.C W.a₂ * PowerSeries.X ^ 2 * L + PowerSeries.C W.a₃ * PowerSeries.X * L ^ 2 +
      PowerSeries.C W.a₄ * PowerSeries.X ^ 2 * L ^ 2 +
      PowerSeries.C W.a₆ * PowerSeries.X ^ 2 * L ^ 3 := by
    refine PowerSeries.X_mul_cancel ?_
    rw [hXL]
    conv_lhs => rw [W.wSeries_eq]
    rw [← hXL]
    ring
  have hL0 : PowerSeries.constantCoeff L = 0 := by
    have := congrArg PowerSeries.constantCoeff hLfix
    simpa [pow_two] using this
  
  set D : MvPowerSeries (Unit ⊕ Unit) O := 1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
    MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 + MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3 with hD
  have hDsub : MvPowerSeries.subst
      (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O) D =
      1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 + PowerSeries.C W.a₆ * L ^ 3 := by
    rw [hD, ← MvPowerSeries.coe_substAlgHom hasSubst_unitR]
    simp only [map_add, map_mul, map_pow, map_one]
    rw [MvPowerSeries.coe_substAlgHom hasSubst_unitR]
    simp only [MvPowerSeries.subst_C,
      show (MvPowerSeries.C : O →+* MvPowerSeries Unit O) = PowerSeries.C from rfl]
    rfl
  have hD1 : MvPowerSeries.constantCoeff D = 1 := by simp [hD]
  have hD1' : PowerSeries.constantCoeff
      (1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 +
        PowerSeries.C W.a₆ * L ^ 3) = 1 := by
    simp [hL0]
  have hInv : MvPowerSeries.subst
      (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      (MvPowerSeries.invOfUnit D 1) =
      MvPowerSeries.invOfUnit (1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 +
        PowerSeries.C W.a₆ * L ^ 3) 1 := by
    have h := ringHom_invOfUnit (O' := O) (MvPowerSeries.substAlgHom hasSubst_unitR) hD1
      (by rw [MvPowerSeries.coe_substAlgHom, hDsub]; exact hD1')
    rwa [MvPowerSeries.coe_substAlgHom, hDsub] at h
  
  have hexp : MvPowerSeries.subst
      (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      W.thirdRootSeries = -PowerSeries.X -
      (PowerSeries.C W.a₁ * L + PowerSeries.C W.a₃ * L ^ 2) *
        MvPowerSeries.invOfUnit (1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 +
          PowerSeries.C W.a₆ * L ^ 3) 1 := by
    rw [thirdRootSeries, ← hD, ← MvPowerSeries.coe_substAlgHom hasSubst_unitR]
    simp only [map_sub, map_neg, map_add, map_mul, map_pow, map_ofNat]
    rw [MvPowerSeries.coe_substAlgHom hasSubst_unitR]
    simp only [MvPowerSeries.subst_C, MvPowerSeries.subst_X hasSubst_unitR, hInv,
      W.subst_unitR_interceptSeries,
      show (MvPowerSeries.C : O →+* MvPowerSeries Unit O) = PowerSeries.C from rfl]
    have h1 : (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
        (Sum.inr ()) = 0 := rfl
    have h2 : (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
        (Sum.inl ()) = PowerSeries.X := rfl
    rw [h1, h2]
    ring
  rw [hexp]
  
  set d : PowerSeries O := MvPowerSeries.invOfUnit (1 + PowerSeries.C W.a₂ * L +
    PowerSeries.C W.a₄ * L ^ 2 + PowerSeries.C W.a₆ * L ^ 3) 1 with hd
  have hUnit2 : (1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 +
      PowerSeries.C W.a₆ * L ^ 3) * d = 1 :=
    MvPowerSeries.mul_invOfUnit _ 1 (by exact_mod_cast hD1')
  have hUnit1 := W.mul_invOfUnit_uSeries
  clear_value L d
  refine (W.isUnit_uSeries.mul (IsUnit.of_mul_eq_one _ hUnit2)).mul_left_cancel ?_
  rw [inverseSeries]
  simp only [uSeries] at hUnit1 ⊢
  rw [← hXL] at hUnit1 ⊢
  linear_combination ((1 + PowerSeries.C W.a₂ * L + PowerSeries.C W.a₄ * L ^ 2 +
      PowerSeries.C W.a₆ * L ^ 3) * PowerSeries.X) * hUnit1 -
    ((1 - PowerSeries.C W.a₁ * PowerSeries.X - PowerSeries.C W.a₃ * (PowerSeries.X * L)) *
      (PowerSeries.C W.a₁ * L + PowerSeries.C W.a₃ * L ^ 2)) * hUnit2 -
    (PowerSeries.C W.a₁ + PowerSeries.C W.a₃ * L) * hLfix

theorem subst_unitR_addSeries :
    MvPowerSeries.subst (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      W.addSeries = PowerSeries.X := by
  rw [addSeries, MvPowerSeries.subst_comp_subst_apply W.hasSubst_thirdRootSeries hasSubst_unitR]
  have h : (fun _ : Unit ↦ MvPowerSeries.subst
      (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O)
      W.thirdRootSeries) = fun _ : Unit ↦ (W.inverseSeries : MvPowerSeries Unit O) := by
    funext u
    exact W.subst_unitR_thirdRootSeries
  rw [h]
  exact W.subst_inverseSeries_self
lemma hasSubst_unitL :
    MvPowerSeries.HasSubst
      (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : Unit ⊕ Unit → MvPowerSeries Unit O) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simp)
 
theorem subst_unitL_addSeries :
    MvPowerSeries.subst (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : Unit ⊕ Unit → MvPowerSeries Unit O)
      W.addSeries = PowerSeries.X := by
  conv_lhs => rw [← W.rename_swap_addSeries]
  rw [MvPowerSeries.rename_eq_subst,
    MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp _) hasSubst_unitL]
  have h : (fun s : Unit ⊕ Unit ↦ MvPowerSeries.subst
      (Sum.elim (fun _ ↦ 0) MvPowerSeries.X : Unit ⊕ Unit → MvPowerSeries Unit O)
      ((MvPowerSeries.X ∘ Sum.swap : Unit ⊕ Unit → MvPowerSeries (Unit ⊕ Unit) O) s)) =
      (Sum.elim MvPowerSeries.X fun _ ↦ 0 : Unit ⊕ Unit → MvPowerSeries Unit O) := by
    funext s
    rw [Function.comp_apply, MvPowerSeries.subst_X hasSubst_unitL]
    match s with
    | .inl () => rfl
    | .inr () => rfl
  rw [h]
  exact W.subst_unitR_addSeries

lemma coeff_single_eq_one_of_subst_eq_X {f : MvPowerSeries (Unit ⊕ Unit) O}
    {s₀ : Unit ⊕ Unit} {fam : Unit ⊕ Unit → MvPowerSeries Unit O}
    (hfam₀ : fam s₀ = MvPowerSeries.X ()) (hfam : ∀ s ≠ s₀, fam s = 0)
    (hsubst : MvPowerSeries.subst fam f = PowerSeries.X) :
    MvPowerSeries.coeff (Finsupp.single s₀ 1) f = 1 := by
  have hS : MvPowerSeries.HasSubst fam := by
    refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ ?_
    rcases eq_or_ne s s₀ with rfl | h
    · rw [hfam₀]
      exact MvPowerSeries.constantCoeff_X ()
    · rw [hfam s h, map_zero]
  have h := congrArg (MvPowerSeries.coeff (Finsupp.single () 1)) hsubst
  rw [MvPowerSeries.coeff_subst hS, show (PowerSeries.X : PowerSeries O) =
    MvPowerSeries.X () from rfl, MvPowerSeries.coeff_X, if_pos rfl] at h
  rw [finsum_eq_single _ (Finsupp.single s₀ 1) (fun d hd ↦ ?_)] at h
  · rwa [Finsupp.prod_single_index (h := fun s e ↦ fam s ^ e) (pow_zero _), hfam₀, pow_one,
      MvPowerSeries.coeff_X, if_pos rfl, smul_eq_mul, mul_one] at h
  · rcases Classical.em (∃ s ≠ s₀, d s ≠ 0) with ⟨s, hs, hds⟩ | hd0
    · rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hds)
        (by rw [hfam s hs, zero_pow hds]), map_zero, smul_zero]
    · push Not at hd0
      have hd' : d = Finsupp.single s₀ (d s₀) := Finsupp.ext fun u ↦ by
        rcases eq_or_ne u s₀ with rfl | hu
        · rw [Finsupp.single_eq_same]
        · simp [hd0 u hu, Ne.symm hu]
      have hne1 : d s₀ ≠ 1 := fun h1 ↦ hd (by rw [hd', h1])
      rw [hd', Finsupp.prod_single_index (h := fun s e ↦ fam s ^ e) (pow_zero _), hfam₀,
        MvPowerSeries.X_pow_eq () (d s₀), MvPowerSeries.coeff_monomial,
        if_neg (by simpa using fun h ↦ absurd h.symm hne1), smul_zero]
 
theorem coeff_single_inl_addSeries :
    MvPowerSeries.coeff (Finsupp.single (Sum.inl ()) 1) W.addSeries = 1 :=
  coeff_single_eq_one_of_subst_eq_X rfl
    (fun s h ↦ by
      rcases s with u | u
      · exact absurd rfl h
      · rfl)
    W.subst_unitR_addSeries
 
theorem coeff_single_inr_addSeries :
    MvPowerSeries.coeff (Finsupp.single (Sum.inr ()) 1) W.addSeries = 1 :=
  coeff_single_eq_one_of_subst_eq_X rfl
    (fun s h ↦ by
      rcases s with u | u
      · rfl
      · exact absurd rfl h)
    W.subst_unitL_addSeries
lemma degree_two_var (d : Unit ⊕ Unit →₀ ℕ) :
    d.degree = d (Sum.inl ()) + d (Sum.inr ()) := by
  conv_lhs => rw [show d = Finsupp.single (Sum.inl ()) (d (Sum.inl ())) +
    Finsupp.single (Sum.inr ()) (d (Sum.inr ())) from Finsupp.ext fun s ↦ by
      rcases s with u | u <;> simp]
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single]

theorem coeff_addSeries_sub_of_degree_lt {d : Unit ⊕ Unit →₀ ℕ} (hd : d.degree < 2) :
    MvPowerSeries.coeff d (W.addSeries - MvPowerSeries.X (Sum.inl ()) -
      MvPowerSeries.X (Sum.inr ())) = 0 := by
  rw [degree_two_var] at hd
  simp only [map_sub, MvPowerSeries.coeff_X]
  have hcase : d (Sum.inl ()) = 0 ∧ d (Sum.inr ()) = 0 ∨
      d (Sum.inl ()) = 1 ∧ d (Sum.inr ()) = 0 ∨
      d (Sum.inl ()) = 0 ∧ d (Sum.inr ()) = 1 := by lia
  have hext : ∀ a b, d (Sum.inl ()) = a → d (Sum.inr ()) = b →
      d = Finsupp.single (Sum.inl ()) a + Finsupp.single (Sum.inr ()) b := fun a b ha hb ↦
    Finsupp.ext fun s ↦ by rcases s with u | u <;> simp [← ha, ← hb]
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [show d = _ from hext _ _ h1 h2] <;>
    simp [show MvPowerSeries.coeff (0 : Unit ⊕ Unit →₀ ℕ) W.addSeries =
        MvPowerSeries.constantCoeff W.addSeries from rfl, W.constantCoeff_addSeries,
      W.coeff_single_inl_addSeries, W.coeff_single_inr_addSeries,
      Finsupp.single_eq_single_iff,
      (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero) :
        (0 : Unit ⊕ Unit →₀ ℕ) ≠ Finsupp.single (Sum.inl ()) 1),
      (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero) :
        (0 : Unit ⊕ Unit →₀ ℕ) ≠ Finsupp.single (Sum.inr ()) 1)]
end AddZero
section Naturality
variable {O' : Type*} [CommRing O'] (φ : O →+* O')
theorem map_wSeries : PowerSeries.map φ W.wSeries = (W.map φ).wSeries := by
  refine (W.map φ).eq_of_wStepAt_fixed (q := X) dvd_rfl ?_ ?_ ?_ ((W.map φ).wSeries_eq_wStep)
  · rw [PowerSeries.X_dvd_iff, show PowerSeries.constantCoeff (PowerSeries.map φ W.wSeries) =
      φ (PowerSeries.constantCoeff W.wSeries) from rfl, W.constantCoeff_wSeries, map_zero]
  · exact PowerSeries.X_dvd_iff.mpr (W.map φ).constantCoeff_wSeries
  · conv_lhs => rw [W.wSeries_eq_wStep]
    simp only [wStep, wStepAt, map_add, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
theorem map_slopeSeries :
    MvPowerSeries.map φ W.slopeSeries = (W.map φ).slopeSeries := by
  ext d
  rw [MvPowerSeries.coeff_map, W.coeff_slopeSeries, (W.map φ).coeff_slopeSeries,
    ← W.map_wSeries φ, PowerSeries.coeff_map]
theorem map_interceptSeries :
    MvPowerSeries.map φ W.interceptSeries = (W.map φ).interceptSeries := by
  simp only [interceptSeries, map_sub, map_mul, ← MvPowerSeries.rename_map,
    MvPowerSeries.map_X, W.map_slopeSeries φ]
  rw [show MvPowerSeries.map φ (W.wSeries : MvPowerSeries Unit O) =
    ((W.map φ).wSeries : MvPowerSeries Unit O') from W.map_wSeries φ]
theorem map_uSeries : PowerSeries.map φ W.uSeries = (W.map φ).uSeries := by
  simp only [uSeries, map_sub, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X,
    W.map_wSeries φ, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
theorem map_thirdRootSeries :
    MvPowerSeries.map φ W.thirdRootSeries = (W.map φ).thirdRootSeries := by
  have hinv : MvPowerSeries.map φ (MvPowerSeries.invOfUnit
      (1 + MvPowerSeries.C W.a₂ * W.slopeSeries + MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 +
        MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) 1) =
      MvPowerSeries.invOfUnit
      (1 + MvPowerSeries.C (W.map φ).a₂ * (W.map φ).slopeSeries +
        MvPowerSeries.C (W.map φ).a₄ * (W.map φ).slopeSeries ^ 2 +
        MvPowerSeries.C (W.map φ).a₆ * (W.map φ).slopeSeries ^ 3) 1 := by
    have h := ringHom_invOfUnit (MvPowerSeries.map φ)
      (D := 1 + MvPowerSeries.C W.a₂ * W.slopeSeries + MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 +
        MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) (by simp) (by simp)
    rw [h]
    congr 1
    simp only [map_add, map_one, map_mul, map_pow, MvPowerSeries.map_C, W.map_slopeSeries φ,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
  simp only [thirdRootSeries, map_sub, map_neg, map_add, map_mul, map_pow, map_ofNat,
    MvPowerSeries.map_X, MvPowerSeries.map_C, W.map_slopeSeries φ, W.map_interceptSeries φ,
    hinv, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
theorem map_inverseSeries :
    PowerSeries.map φ W.inverseSeries = (W.map φ).inverseSeries := by
  simp only [inverseSeries, PowerSeries.invOfUnit]
  have hD' : MvPowerSeries.constantCoeff (PowerSeries.map φ W.uSeries) = 1 := by
    rw [show (PowerSeries.map φ W.uSeries : PowerSeries O') = (W.map φ).uSeries
      from W.map_uSeries φ]
    exact (W.map φ).constantCoeff_uSeries
  have h := ringHom_invOfUnit (PowerSeries.map φ) (σ' := Unit) (τ' := Unit) (D := W.uSeries)
    (by exact W.constantCoeff_uSeries) hD'
  rw [map_neg, map_mul, PowerSeries.map_X, h, W.map_uSeries φ]
theorem map_addSeries :
    MvPowerSeries.map φ W.addSeries = (W.map φ).addSeries := by
  rw [addSeries, MvPowerSeries.map_subst W.hasSubst_thirdRootSeries, addSeries]
  congr 1
  · funext u
    exact W.map_thirdRootSeries φ
  · exact W.map_inverseSeries φ
end Naturality
lemma hasSubst_assocLeftFam_addSeries :
    MvPowerSeries.HasSubst (assocLeftFam (fun _ : Unit ↦ W.addSeries)) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero ?_
  rintro (j | j)
  · exact MvPowerSeries.constantCoeff_subst_eq_zero (FormalGroupLaw.hasSubst_emb12 (O := O))
      (by rintro (j | j) <;> simp) W.constantCoeff_addSeries
  · simp [assocLeftFam]
lemma hasSubst_assocRightFam_addSeries :
    MvPowerSeries.HasSubst (assocRightFam (fun _ : Unit ↦ W.addSeries)) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero ?_
  rintro (j | j)
  · simp [assocRightFam]
  · exact MvPowerSeries.constantCoeff_subst_eq_zero (FormalGroupLaw.hasSubst_emb23 (O := O))
      (by rintro (j | j) <;> simp) W.constantCoeff_addSeries
section Naturality
variable {O' : Type*} [CommRing O'] (φ : O →+* O')
lemma map_assocLeftFam_addSeries :
    (fun s ↦ MvPowerSeries.map φ (assocLeftFam (fun _ : Unit ↦ W.addSeries) s)) =
      assocLeftFam (fun _ : Unit ↦ (W.map φ).addSeries) := by
  funext s
  match s with
  | .inl j =>
    simp only [assocLeftFam, Sum.elim_inl,
      MvPowerSeries.map_subst (FormalGroupLaw.hasSubst_emb12 (O := O)), W.map_addSeries φ]
    congr 1
    funext t
    rcases t with t | t <;> simp [MvPowerSeries.map_X]
  | .inr j => simp [assocLeftFam, MvPowerSeries.map_X]
lemma map_assocRightFam_addSeries :
    (fun s ↦ MvPowerSeries.map φ (assocRightFam (fun _ : Unit ↦ W.addSeries) s)) =
      assocRightFam (fun _ : Unit ↦ (W.map φ).addSeries) := by
  funext s
  match s with
  | .inl j => simp [assocRightFam, MvPowerSeries.map_X]
  | .inr j =>
    simp only [assocRightFam, Sum.elim_inr,
      MvPowerSeries.map_subst (FormalGroupLaw.hasSubst_emb23 (O := O)), W.map_addSeries φ]
    congr 1
    funext t
    rcases t with t | t <;> simp [MvPowerSeries.map_X]
end Naturality
end Chord
end wSeries
end WeierstrassCurve
end
end

/- EllipticCurves.WeierstrassFormalGroup.ThirdPoint -/
section
section
open ChabautyColeman PowerSeries IsDedekindDomain
namespace WeierstrassCurve
section wSeries
variable {O : Type*} [CommRing O] (W : WeierstrassCurve O)
section Chord
open MvPowerSeries
section FieldChord
variable {F : Type*} [Field F] (WF : WeierstrassCurve F)
lemma chord_x_ne {q₁ q₂ w₁ w₂ : F} (hw₁0 : w₁ ≠ 0) (hw₂0 : w₂ ≠ 0)
    (hx : q₁ * w₂ - q₂ * w₁ ≠ 0) : q₁ / w₁ ≠ q₂ / w₂ := by
  intro h
  apply hx
  field_simp at h
  linear_combination h

lemma chord_point_nonsingular {q w : F}
    (hw : w = q ^ 3 + WF.a₁ * q * w + WF.a₂ * q ^ 2 * w + WF.a₃ * w ^ 2 +
      WF.a₄ * q * w ^ 2 + WF.a₆ * w ^ 3)
    (hw0 : w ≠ 0) (hΔ : WF.Δ ≠ 0) :
    WF.toAffine.Nonsingular (q / w) (-1 / w) := by
  refine (WF.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp ?_
  rw [Affine.equation_iff]
  field_simp
  linear_combination hw
variable [DecidableEq F]
lemma chord_addX_addY {q₁ q₂ w₁ w₂ Λ N T₃ wT : F}
    (hw₁ : w₁ = q₁ ^ 3 + WF.a₁ * q₁ * w₁ + WF.a₂ * q₁ ^ 2 * w₁ + WF.a₃ * w₁ ^ 2 +
      WF.a₄ * q₁ * w₁ ^ 2 + WF.a₆ * w₁ ^ 3)
    (hw₂ : w₂ = q₂ ^ 3 + WF.a₁ * q₂ * w₂ + WF.a₂ * q₂ ^ 2 * w₂ + WF.a₃ * w₂ ^ 2 +
      WF.a₄ * q₂ * w₂ ^ 2 + WF.a₆ * w₂ ^ 3)
    (hslope : Λ * (q₂ - q₁) = w₂ - w₁)
    (hN : N = w₁ - Λ * q₁)
    (hT₃ : (1 + WF.a₂ * Λ + WF.a₄ * Λ ^ 2 + WF.a₆ * Λ ^ 3) * (T₃ + q₁ + q₂) =
      -(WF.a₁ * Λ + WF.a₂ * N + WF.a₃ * Λ ^ 2 + 2 * WF.a₄ * Λ * N + 3 * WF.a₆ * Λ ^ 2 * N))
    (hwT : wT = Λ * T₃ + N)
    (hA : (1 + WF.a₂ * Λ + WF.a₄ * Λ ^ 2 + WF.a₆ * Λ ^ 3) ≠ 0)
    (hw₁0 : w₁ ≠ 0) (hw₂0 : w₂ ≠ 0) (hwT0 : wT ≠ 0)
    (hx : q₁ * w₂ - q₂ * w₁ ≠ 0) :
    T₃ / wT = WF.toAffine.addX (q₁ / w₁) (q₂ / w₂)
        (WF.toAffine.slope (q₁ / w₁) (q₂ / w₂) (-1 / w₁) (-1 / w₂)) ∧
      (1 - WF.a₁ * T₃ - WF.a₃ * wT) / wT =
        WF.toAffine.addY (q₁ / w₁) (q₂ / w₂) (-1 / w₁)
          (WF.toAffine.slope (q₁ / w₁) (q₂ / w₂) (-1 / w₁) (-1 / w₂)) := by
  have hxq := chord_x_ne hw₁0 hw₂0 hx
  have hne : q₁ / w₁ - q₂ / w₂ ≠ 0 := sub_ne_zero.mpr hxq
  have hline₁ : w₁ = Λ * q₁ + N := by linear_combination -hN
  have hline₂ : w₂ = Λ * q₂ + N := by linear_combination -hN - hslope
  have hqw : q₁ * w₂ - q₂ * w₁ = N * (q₁ - q₂) := by
    linear_combination q₁ * hline₂ - q₂ * hline₁
  have hN0 : N ≠ 0 := fun h ↦ hx (by rw [hqw, h, zero_mul])
  have hℓ : WF.toAffine.slope (q₁ / w₁) (q₂ / w₂) (-1 / w₁) (-1 / w₂) = Λ / N := by
    rw [Affine.slope_of_X_ne hxq, div_eq_div_iff (sub_ne_zero.mpr hxq) hN0]
    field_simp
    linear_combination (w₂ - Λ * q₂) * hline₁ - w₁ * hline₂ + Λ * q₂ * hline₁
  have hq12 : q₁ - q₂ ≠ 0 := by
    intro h
    apply hx
    rw [hqw, h, mul_zero]
  rw [hℓ]
  set AA := 1 + WF.a₂ * Λ + WF.a₄ * Λ ^ 2 + WF.a₆ * Λ ^ 3 with hAA2
  have hCub₁ : -N + AA*q₁^3 + WF.a₃*N^2 + WF.a₆*N^3 - Λ*q₁ + Λ*WF.a₁*q₁^2 + N*WF.a₁*q₁
    + N*WF.a₂*q₁^2 + WF.a₃*Λ^2*q₁^2 + WF.a₄*q₁*N^2 + 2*Λ*N*WF.a₃*q₁ + 2*Λ*N*WF.a₄*q₁^2
    + 3*Λ*WF.a₆*q₁*N^2 + 3*N*WF.a₆*Λ^2*q₁^2 = 0 := by
    linear_combination -hw₁ + (1 + w₁*(-WF.a₃ - N*WF.a₆ - WF.a₄*q₁ - Λ*WF.a₆*q₁) - N*WF.a₃
      - WF.a₁*q₁ - WF.a₂*q₁^2 - WF.a₆*N^2 - WF.a₆*w₁^2 - Λ*WF.a₃*q₁ - Λ*WF.a₄*q₁^2 - N*WF.a₄*q₁
      - WF.a₆*Λ^2*q₁^2 - 2*Λ*N*WF.a₆*q₁) * hline₁ + (q₁^3) * hAA2
  have hCub₂ : -N + AA*q₂^3 + WF.a₃*N^2 + WF.a₆*N^3 - Λ*q₂ + Λ*WF.a₁*q₂^2 + N*WF.a₁*q₂
    + N*WF.a₂*q₂^2 + WF.a₃*Λ^2*q₂^2 + WF.a₄*q₂*N^2 + 2*Λ*N*WF.a₃*q₂ + 2*Λ*N*WF.a₄*q₂^2
    + 3*Λ*WF.a₆*q₂*N^2 + 3*N*WF.a₆*Λ^2*q₂^2 = 0 := by
    linear_combination -hw₂ + (1 + w₂*(-WF.a₃ - N*WF.a₆ - WF.a₄*q₂ - Λ*WF.a₆*q₂) - N*WF.a₃
      - WF.a₁*q₂ - WF.a₂*q₂^2 - WF.a₆*N^2 - WF.a₆*w₂^2 - Λ*WF.a₃*q₂ - Λ*WF.a₄*q₂^2 - N*WF.a₄*q₂
      - WF.a₆*Λ^2*q₂^2 - 2*Λ*N*WF.a₆*q₂) * hline₂ + (q₂^3) * hAA2
  clear_value AA
  constructor
  · rw [Affine.addX]
    field_simp
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hA) hq12) ?_
    linear_combination (AA^3*(w₂*N^2*q₁^2 - w₁*N^2*q₂^2 + q₁*q₂*w₁*N^2 + q₂*w₁*w₂*Λ^2
      - q₁*q₂*w₂*N^2 - q₁*w₁*w₂*Λ^2 + WF.a₂*q₁*w₁*w₂*N^2 - WF.a₂*q₂*w₁*w₂*N^2
      + Λ*N*WF.a₁*q₂*w₁*w₂ - Λ*N*WF.a₁*q₁*w₁*w₂)) * hwT +
    (AA^3*(-N^3*q₂^2 + q₁*q₂*N^3 + N*q₂*w₂*Λ^2 + T₃*q₁*w₂*N^2 + T₃*q₂*w₂*Λ^3 + WF.a₂*q₁*w₂*N^3
      - Λ*T₃*N^2*q₂^2 - N*q₁*w₂*Λ^2 - T₃*q₁*w₂*Λ^3 - T₃*q₂*w₂*N^2 - WF.a₂*q₂*w₂*N^3
      + Λ*T₃*q₁*q₂*N^2 + Λ*WF.a₁*q₂*w₂*N^2 - Λ*WF.a₁*q₁*w₂*N^2 + Λ*T₃*WF.a₂*q₁*w₂*N^2
      + N*T₃*WF.a₁*q₂*w₂*Λ^2 - Λ*T₃*WF.a₂*q₂*w₂*N^2 - N*T₃*WF.a₁*q₁*w₂*Λ^2)) * hline₁ +
    (AA^3*(N^3*q₁^2 + T₃*q₁*N^3 + WF.a₂*q₁*N^4 + q₂*Λ^2*N^2 - N*Λ^3*q₁^2 - T₃*q₂*N^3
      - T₃*Λ^4*q₁^2 - WF.a₂*q₂*N^4 - q₁*q₂*N^3 - q₁*Λ^2*N^2 + Λ*WF.a₁*q₂*N^3 + Λ*WF.a₂*N^3*q₁^2
      + N*T₃*q₂*Λ^3 + N*q₁*q₂*Λ^3 + T₃*q₁*q₂*Λ^4 - Λ*WF.a₁*q₁*N^3 - N*T₃*q₁*Λ^3
      - WF.a₁*Λ^2*N^2*q₁^2 + 2*Λ*T₃*N^2*q₁^2 + Λ*T₃*WF.a₂*q₁*N^3 + T₃*WF.a₁*q₂*Λ^2*N^2
      + T₃*WF.a₂*Λ^2*N^2*q₁^2 + WF.a₁*q₁*q₂*Λ^2*N^2 - Λ*T₃*WF.a₂*q₂*N^3 - Λ*WF.a₂*q₁*q₂*N^3
      - N*T₃*WF.a₁*Λ^3*q₁^2 - T₃*WF.a₁*q₁*Λ^2*N^2 - 2*Λ*T₃*q₁*q₂*N^2 + N*T₃*WF.a₁*q₁*q₂*Λ^3
      - T₃*WF.a₂*q₁*q₂*Λ^2*N^2)) * hline₂ +
    (AA^2*(q₁*N^4 - q₂*N^4 + N*Λ^4*q₂^2 + q₁*Λ^5*q₂^2 + q₂*Λ^3*N^2 - N*Λ^4*q₁^2 - q₁*Λ^3*N^2
      - q₂*Λ^5*q₁^2 - 2*Λ*N^3*q₂^2 + 2*Λ*N^3*q₁^2 + Λ*WF.a₂*q₁*N^4 + WF.a₁*q₂*Λ^2*N^3
      + WF.a₁*Λ^3*N^2*q₂^2 + WF.a₂*Λ^2*N^3*q₁^2 - Λ*WF.a₂*q₂*N^4 - WF.a₁*q₁*Λ^2*N^3
      - WF.a₁*Λ^3*N^2*q₁^2 - WF.a₂*Λ^2*N^3*q₂^2 - 3*q₁*Λ^2*N^2*q₂^2 + 3*q₂*Λ^2*N^2*q₁^2
      + N*WF.a₁*q₁*Λ^4*q₂^2 + WF.a₂*q₂*Λ^3*N^2*q₁^2 - N*WF.a₁*q₂*Λ^4*q₁^2
      - WF.a₂*q₁*Λ^3*N^2*q₂^2)) * hT₃ +
    (AA*(AA*N*Λ^4 + AA*q₂*Λ^5 - 2*AA*Λ*N^3 + AA*WF.a₁*Λ^3*N^2 - AA*WF.a₂*Λ^2*N^3
      - 3*AA*q₂*Λ^2*N^2 + AA*N*WF.a₁*q₂*Λ^4 - AA*WF.a₂*q₂*Λ^3*N^2)) * hCub₁ +
    (-N*AA^2*Λ^4 - q₁*AA^2*Λ^5 + 2*Λ*AA^2*N^3 + WF.a₂*AA^2*Λ^2*N^3 - WF.a₁*AA^2*Λ^3*N^2
      + 3*q₁*AA^2*Λ^2*N^2 + WF.a₂*q₁*AA^2*Λ^3*N^2 - N*WF.a₁*q₁*AA^2*Λ^4) * hCub₂ +
    (AA^2*(WF.a₂*q₁*N^5 + q₂*Λ^2*N^3 - WF.a₂*q₂*N^5 - q₁*Λ^2*N^3 + Λ*WF.a₁*q₂*N^4
      - Λ*WF.a₁*q₁*N^4)) * hAA2
  · rw [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY]
    field_simp
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hA) hq12) ?_
    linear_combination (AA^3*(q₂*w₂*N^3 - q₁*w₂*N^3 + Λ*w₁*N^2*q₂^2 + WF.a₁*w₁*N^3*q₂^2
      + q₁*w₁*w₂*Λ^3 - WF.a₁*w₂*N^3*q₁^2 - q₂*w₁*w₂*Λ^3 - 2*Λ*w₂*N^2*q₁^2 + WF.a₁*q₁*q₂*w₂*N^3
      - Λ*q₁*q₂*w₁*N^2 - WF.a₁*q₁*q₂*w₁*N^3 + 2*Λ*q₁*q₂*w₂*N^2 + Λ*WF.a₂*q₂*w₁*w₂*N^2
      + Λ*q₁*w₁*w₂*N^2*WF.a₁^2 + WF.a₁*WF.a₂*q₂*w₁*w₂*N^3 - Λ*WF.a₂*q₁*w₁*w₂*N^2
      - Λ*q₂*w₁*w₂*N^2*WF.a₁^2 - WF.a₁*WF.a₂*q₁*w₁*w₂*N^3 - 2*N*WF.a₁*q₂*w₁*w₂*Λ^2
      + 2*N*WF.a₁*q₁*w₁*w₂*Λ^2)) * hwT +
    (AA^3*(Λ*N^3*q₂^2 + WF.a₁*N^4*q₂^2 + q₁*w₂*N^3 - q₂*w₂*N^3 + N*q₁*w₂*Λ^3 + T₃*q₁*w₂*Λ^4
      + T₃*Λ^2*N^2*q₂^2 - Λ*q₁*q₂*N^3 - N*q₂*w₂*Λ^3 - T₃*q₂*w₂*Λ^4 - WF.a₁*q₁*q₂*N^4
      + Λ*T₃*WF.a₁*N^3*q₂^2 + Λ*WF.a₂*q₂*w₂*N^3 + Λ*q₁*w₂*N^3*WF.a₁^2 + T₃*WF.a₁*q₂*w₂*N^3
      + WF.a₁*WF.a₂*q₂*w₂*N^4 - Λ*WF.a₂*q₁*w₂*N^3 - Λ*q₂*w₂*N^3*WF.a₁^2 - T₃*WF.a₁*q₁*w₂*N^3
      - T₃*q₁*q₂*Λ^2*N^2 - WF.a₁*WF.a₂*q₁*w₂*N^4 - 2*WF.a₁*q₂*w₂*Λ^2*N^2 + 2*WF.a₁*q₁*w₂*Λ^2*N^2
      + T₃*WF.a₂*q₂*w₂*Λ^2*N^2 + T₃*q₁*w₂*Λ^2*N^2*WF.a₁^2 - Λ*T₃*WF.a₁*q₁*q₂*N^3
      - T₃*WF.a₂*q₁*w₂*Λ^2*N^2 - T₃*q₂*w₂*Λ^2*N^2*WF.a₁^2 - 2*N*T₃*WF.a₁*q₂*w₂*Λ^3
      + 2*N*T₃*WF.a₁*q₁*w₂*Λ^3 + Λ*T₃*WF.a₁*WF.a₂*q₂*w₂*N^3
      - Λ*T₃*WF.a₁*WF.a₂*q₁*w₂*N^3)) * hline₁ +
    (AA^3*(N*Λ^4*q₁^2 + T₃*Λ^5*q₁^2 + q₁*Λ^3*N^2 - Λ*N^3*q₁^2 - WF.a₁*N^4*q₁^2 - q₂*Λ^3*N^2
      + Λ*T₃*q₂*N^3 + Λ*WF.a₂*q₂*N^4 + Λ*q₁*q₂*N^3 + Λ*q₁*N^4*WF.a₁^2 + N*T₃*q₁*Λ^4
      + T₃*WF.a₁*q₂*N^4 + WF.a₁*WF.a₂*q₂*N^5 + WF.a₁*q₁*q₂*N^4 + Λ^2*N^3*WF.a₁^2*q₁^2
      - Λ*T₃*q₁*N^3 - Λ*WF.a₂*q₁*N^4 - Λ*q₂*N^4*WF.a₁^2 - N*T₃*q₂*Λ^4 - N*q₁*q₂*Λ^4
      - T₃*WF.a₁*q₁*N^4 - T₃*q₁*q₂*Λ^5 - WF.a₁*WF.a₂*q₁*N^5 - WF.a₂*Λ^2*N^3*q₁^2
      - 2*T₃*Λ^2*N^2*q₁^2 - 2*WF.a₁*q₂*Λ^2*N^3 + 2*WF.a₁*q₁*Λ^2*N^3 + 2*WF.a₁*Λ^3*N^2*q₁^2
      + T₃*WF.a₂*q₂*Λ^2*N^3 + T₃*q₁*Λ^2*N^3*WF.a₁^2 + T₃*Λ^3*N^2*WF.a₁^2*q₁^2
      + WF.a₂*q₁*q₂*Λ^2*N^3 - Λ*WF.a₁*WF.a₂*N^4*q₁^2 - T₃*WF.a₂*q₁*Λ^2*N^3
      - T₃*WF.a₂*Λ^3*N^2*q₁^2 - T₃*q₂*Λ^2*N^3*WF.a₁^2 - q₁*q₂*Λ^2*N^3*WF.a₁^2
      - 2*Λ*T₃*WF.a₁*N^3*q₁^2 - 2*T₃*WF.a₁*q₂*Λ^3*N^2 - 2*WF.a₁*q₁*q₂*Λ^3*N^2
      + 2*N*T₃*WF.a₁*Λ^4*q₁^2 + 2*T₃*WF.a₁*q₁*Λ^3*N^2 + 2*T₃*q₁*q₂*Λ^2*N^2
      + Λ*T₃*WF.a₁*WF.a₂*q₂*N^4 + Λ*WF.a₁*WF.a₂*q₁*q₂*N^4 + T₃*WF.a₂*q₁*q₂*Λ^3*N^2
      - Λ*T₃*WF.a₁*WF.a₂*q₁*N^4 - T₃*WF.a₁*WF.a₂*Λ^2*N^3*q₁^2 - T₃*q₁*q₂*Λ^3*N^2*WF.a₁^2
      - 2*N*T₃*WF.a₁*q₁*q₂*Λ^4 + 2*Λ*T₃*WF.a₁*q₁*q₂*N^3 + T₃*WF.a₁*WF.a₂*q₁*q₂*Λ^2*N^3)) * hline₂ +
    (AA^2*(Λ*q₂*N^4 + N*Λ^5*q₁^2 + WF.a₁*q₂*N^5 + q₁*Λ^4*N^2 + q₂*Λ^6*q₁^2 - Λ*q₁*N^4
      - N*Λ^5*q₂^2 - WF.a₁*q₁*N^5 - q₁*Λ^6*q₂^2 - q₂*Λ^4*N^2 - 2*Λ^2*N^3*q₁^2 + 2*Λ^2*N^3*q₂^2
      + WF.a₂*q₂*Λ^2*N^4 + WF.a₂*Λ^3*N^3*q₂^2 + q₁*Λ^2*N^4*WF.a₁^2 + Λ^3*N^3*WF.a₁^2*q₁^2
      - WF.a₂*q₁*Λ^2*N^4 - WF.a₂*Λ^3*N^3*q₁^2 - q₂*Λ^2*N^4*WF.a₁^2 - Λ^3*N^3*WF.a₁^2*q₂^2
      - 3*q₂*Λ^3*N^2*q₁^2 - 2*Λ*WF.a₁*N^4*q₁^2 - 2*WF.a₁*q₂*Λ^3*N^3 - 2*WF.a₁*Λ^4*N^2*q₂^2
      + 2*Λ*WF.a₁*N^4*q₂^2 + 2*WF.a₁*q₁*Λ^3*N^3 + 2*WF.a₁*Λ^4*N^2*q₁^2 + 3*q₁*Λ^3*N^2*q₂^2
      + Λ*WF.a₁*WF.a₂*q₂*N^5 + WF.a₁*WF.a₂*Λ^2*N^4*q₂^2 + WF.a₂*q₁*Λ^4*N^2*q₂^2
      + q₂*Λ^4*N^2*WF.a₁^2*q₁^2 - Λ*WF.a₁*WF.a₂*q₁*N^5 - WF.a₁*WF.a₂*Λ^2*N^4*q₁^2
      - WF.a₂*q₂*Λ^4*N^2*q₁^2 - q₁*Λ^4*N^2*WF.a₁^2*q₂^2 - 3*WF.a₁*q₂*Λ^2*N^3*q₁^2
      - 2*N*WF.a₁*q₁*Λ^5*q₂^2 + 2*N*WF.a₁*q₂*Λ^5*q₁^2 + 3*WF.a₁*q₁*Λ^2*N^3*q₂^2
      + WF.a₁*WF.a₂*q₁*Λ^3*N^3*q₂^2 - WF.a₁*WF.a₂*q₂*Λ^3*N^3*q₁^2)) * hT₃ +
    (AA*(-AA*N*Λ^5 - AA*q₂*Λ^6 + 2*AA*Λ^2*N^3 + AA*WF.a₂*Λ^3*N^3 - AA*Λ^3*N^3*WF.a₁^2
      - 2*AA*WF.a₁*Λ^4*N^2 + 2*AA*Λ*WF.a₁*N^4 + 3*AA*q₂*Λ^3*N^2 + AA*WF.a₁*WF.a₂*Λ^2*N^4
      + AA*WF.a₂*q₂*Λ^4*N^2 - AA*q₂*Λ^4*N^2*WF.a₁^2 - 2*AA*N*WF.a₁*q₂*Λ^5
      + 3*AA*WF.a₁*q₂*Λ^2*N^3 + AA*WF.a₁*WF.a₂*q₂*Λ^3*N^3)) * hCub₁ +
    (N*AA^2*Λ^5 + q₁*AA^2*Λ^6 - 2*AA^2*Λ^2*N^3 + AA^2*Λ^3*N^3*WF.a₁^2 - WF.a₂*AA^2*Λ^3*N^3
      - 3*q₁*AA^2*Λ^3*N^2 - 2*Λ*WF.a₁*AA^2*N^4 + 2*WF.a₁*AA^2*Λ^4*N^2 + q₁*AA^2*Λ^4*N^2*WF.a₁^2
      - WF.a₁*WF.a₂*AA^2*Λ^2*N^4 - WF.a₂*q₁*AA^2*Λ^4*N^2 - 3*WF.a₁*q₁*AA^2*Λ^2*N^3
      + 2*N*WF.a₁*q₁*AA^2*Λ^5 - WF.a₁*WF.a₂*q₁*AA^2*Λ^3*N^3) * hCub₂ +
    (AA^2*(q₁*Λ^3*N^3 - q₂*Λ^3*N^3 + Λ*WF.a₂*q₂*N^5 + Λ*q₁*N^5*WF.a₁^2 + WF.a₁*WF.a₂*q₂*N^6
      - Λ*WF.a₂*q₁*N^5 - Λ*q₂*N^5*WF.a₁^2 - WF.a₁*WF.a₂*q₁*N^6 - 2*WF.a₁*q₂*Λ^2*N^4
      + 2*WF.a₁*q₁*Λ^2*N^4)) * hAA2
 
lemma chord_point_add {q₁ q₂ w₁ w₂ Λ N T₃ wT : F}
    (hw₁ : w₁ = q₁ ^ 3 + WF.a₁ * q₁ * w₁ + WF.a₂ * q₁ ^ 2 * w₁ + WF.a₃ * w₁ ^ 2 +
      WF.a₄ * q₁ * w₁ ^ 2 + WF.a₆ * w₁ ^ 3)
    (hw₂ : w₂ = q₂ ^ 3 + WF.a₁ * q₂ * w₂ + WF.a₂ * q₂ ^ 2 * w₂ + WF.a₃ * w₂ ^ 2 +
      WF.a₄ * q₂ * w₂ ^ 2 + WF.a₆ * w₂ ^ 3)
    (hslope : Λ * (q₂ - q₁) = w₂ - w₁)
    (hN : N = w₁ - Λ * q₁)
    (hT₃ : (1 + WF.a₂ * Λ + WF.a₄ * Λ ^ 2 + WF.a₆ * Λ ^ 3) * (T₃ + q₁ + q₂) =
      -(WF.a₁ * Λ + WF.a₂ * N + WF.a₃ * Λ ^ 2 + 2 * WF.a₄ * Λ * N + 3 * WF.a₆ * Λ ^ 2 * N))
    (hwT : wT = Λ * T₃ + N)
    (hA : (1 + WF.a₂ * Λ + WF.a₄ * Λ ^ 2 + WF.a₆ * Λ ^ 3) ≠ 0)
    (hw₁0 : w₁ ≠ 0) (hw₂0 : w₂ ≠ 0) (hwT0 : wT ≠ 0)
    (hx : q₁ * w₂ - q₂ * w₁ ≠ 0)
    (h₁ : WF.toAffine.Nonsingular (q₁ / w₁) (-1 / w₁))
    (h₂ : WF.toAffine.Nonsingular (q₂ / w₂) (-1 / w₂)) :
    ∃ h₃ : WF.toAffine.Nonsingular (T₃ / wT) ((1 - WF.a₁ * T₃ - WF.a₃ * wT) / wT),
      Affine.Point.some _ _ h₁ + Affine.Point.some _ _ h₂ = Affine.Point.some _ _ h₃ := by
  obtain ⟨hX, hY⟩ := chord_addX_addY WF hw₁ hw₂ hslope hN hT₃ hwT hA hw₁0 hw₂0 hwT0 hx
  have hxq := chord_x_ne hw₁0 hw₂0 hx
  have hxy : ¬(q₁ / w₁ = q₂ / w₂ ∧ -1 / w₁ = WF.toAffine.negY (q₂ / w₂) (-1 / w₂)) :=
    fun h ↦ hxq h.1
  refine ⟨hX ▸ hY ▸ Affine.nonsingular_add h₁ h₂ hxy, ?_⟩
  rw [Affine.Point.add_some hxy]
  simp only [Affine.Point.some.injEq]
  exact ⟨hX.symm, hY.symm⟩
end FieldChord
section OnLine
def LowVanish {σ : Type*} (k : ℕ) (f : MvPowerSeries σ O) : Prop :=
  ∀ d : σ →₀ ℕ, Finsupp.degree d < k → MvPowerSeries.coeff d f = 0
lemma lowVanish_zero {σ : Type*} (f : MvPowerSeries σ O) : LowVanish 0 f :=
  fun _ hd ↦ absurd hd (by lia)
lemma LowVanish.of_eq {σ : Type*} {k l : ℕ} {f : MvPowerSeries σ O}
    (hf : LowVanish k f) (h : k = l) : LowVanish l f := h ▸ hf
lemma LowVanish.mono {σ : Type*} {k l : ℕ} {f : MvPowerSeries σ O}
    (hf : LowVanish l f) (h : k ≤ l) : LowVanish k f :=
  fun d hd ↦ hf d (lt_of_lt_of_le hd h)
lemma LowVanish.add {σ : Type*} {k : ℕ} {f g : MvPowerSeries σ O}
    (hf : LowVanish k f) (hg : LowVanish k g) : LowVanish k (f + g) := fun d hd ↦ by
  rw [map_add, hf d hd, hg d hd, add_zero]
lemma LowVanish.mul {σ : Type*} {k l : ℕ} {f g : MvPowerSeries σ O}
    (hf : LowVanish k f) (hg : LowVanish l g) : LowVanish (k + l) (f * g) := by
  intro d hd
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rcases lt_or_ge (Finsupp.degree p.1) k with h1 | h1
  · rw [hf _ h1, zero_mul]
  · have hpd : p.1 + p.2 = d := by simpa using hp
    have hdeg : Finsupp.degree p.1 + Finsupp.degree p.2 = Finsupp.degree d := by
      rw [← hpd, map_add]
    rw [hg _ (by lia), mul_zero]
lemma lowVanish_one {σ : Type*} {f : MvPowerSeries σ O}
    (hf : MvPowerSeries.constantCoeff f = 0) : LowVanish 1 f := by
  intro d hd
  have hd0 : d = 0 := by
    ext s
    have := Finsupp.le_degree s d
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    lia
  rw [hd0]
  exact hf
lemma eq_of_lowVanish {σ : Type*} {f g : MvPowerSeries σ O}
    (h : ∀ k, LowVanish k (f - g)) : f = g := by
  ext d
  have := h (Finsupp.degree d + 1) d (by lia)
  rwa [map_sub, sub_eq_zero] at this
variable {σ : Type*}

noncomputable def mvWStepAt (q v : MvPowerSeries σ O) : MvPowerSeries σ O :=
  q ^ 3 + MvPowerSeries.C W.a₁ * q * v + MvPowerSeries.C W.a₂ * q ^ 2 * v +
    MvPowerSeries.C W.a₃ * v ^ 2 + MvPowerSeries.C W.a₄ * q * v ^ 2 +
    MvPowerSeries.C W.a₆ * v ^ 3
lemma mvWStepAt_contract {q u v : MvPowerSeries σ O} (hq : LowVanish 1 q)
    (hu : LowVanish 1 u) (hv : LowVanish 1 v) {k : ℕ} (h : LowVanish k (u - v)) :
    LowVanish (k + 1) (W.mvWStepAt q u - W.mvWStepAt q v) := by
  have hC : ∀ a : O, LowVanish 0 (MvPowerSeries.C a : MvPowerSeries σ O) := fun a ↦
    lowVanish_zero _
  have h2 : LowVanish (k + 1) (u ^ 2 - v ^ 2) := by
    have he : u ^ 2 - v ^ 2 = (u + v) * (u - v) := by ring
    rw [he]
    exact ((hu.add hv).mul h).of_eq (by lia)
  have h3 : LowVanish (k + 1) (u ^ 3 - v ^ 3) := by
    have he : u ^ 3 - v ^ 3 = (u * u + u * v + v * v) * (u - v) := by ring
    rw [he]
    exact ((((hu.mul hu).mono one_le_two).add ((hu.mul hv).mono one_le_two)).add
      ((hv.mul hv).mono one_le_two)).mul h |>.of_eq (by lia)
  have hq1 : LowVanish (k + 1) (q * (u - v)) := (hq.mul h).of_eq (by lia)
  have hstep : W.mvWStepAt q u - W.mvWStepAt q v = MvPowerSeries.C W.a₁ * (q * (u - v)) +
      MvPowerSeries.C W.a₂ * q * (q * (u - v)) + MvPowerSeries.C W.a₃ * (u ^ 2 - v ^ 2) +
      MvPowerSeries.C W.a₄ * q * (u ^ 2 - v ^ 2) + MvPowerSeries.C W.a₆ * (u ^ 3 - v ^ 3) := by
    simp only [mvWStepAt]
    ring
  rw [hstep]
  refine ((((((hC W.a₁).mul hq1).of_eq (by lia)).add ?_).add ?_).add ?_).add ?_
  · exact (((hC W.a₂).mul hq).mul hq1).mono (by lia)
  · exact ((hC W.a₃).mul h2).of_eq (by lia)
  · exact (((hC W.a₄).mul hq).mul h2).mono (by lia)
  · exact ((hC W.a₆).mul h3).of_eq (by lia)
lemma eq_of_mvWStepAt_fixed {q v v' : MvPowerSeries σ O} (hq : LowVanish 1 q)
    (hv : LowVanish 1 v) (hv' : LowVanish 1 v') (h : v = W.mvWStepAt q v)
    (h' : v' = W.mvWStepAt q v') : v = v' := by
  refine eq_of_lowVanish fun k ↦ ?_
  induction k with
  | zero => exact lowVanish_zero _
  | succ k ih =>
    have := W.mvWStepAt_contract hq hv hv' ih
    rwa [← h, ← h'] at this
section Pair
variable {σ' : Type*} {q₁ q₂ : MvPowerSeries σ' O}
lemma hasSubst_pair (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.HasSubst
      (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂) : Unit ⊕ Unit → MvPowerSeries σ' O) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (by rintro (j | j) <;> simpa)
lemma hasSubst_single {q : MvPowerSeries σ' O}
    (hq : MvPowerSeries.constantCoeff q = 0) :
    MvPowerSeries.HasSubst (fun _ : Unit ↦ q) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ hq
lemma subst_pair_rename (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) (c : Unit → Unit ⊕ Unit) (f : PowerSeries O) :
    MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) (MvPowerSeries.rename c f) =
      MvPowerSeries.subst (fun _ : Unit ↦ Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂) (c ())) f := by
  rw [MvPowerSeries.rename_eq_subst,
    MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp _)
      (hasSubst_pair h₁ h₂)]
  congr 1
  funext u
  rw [Function.comp_apply, MvPowerSeries.subst_X (hasSubst_pair h₁ h₂)]
 
lemma subst_wSeries_fix {q : MvPowerSeries σ' O}
    (hq : MvPowerSeries.constantCoeff q = 0) :
    MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries =
      W.mvWStepAt q (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) := by
  conv_lhs => rw [W.wSeries_eq_wStep]
  rw [show W.wStep W.wSeries = W.wStepAt X W.wSeries from rfl]
  rw [wStepAt, ← MvPowerSeries.coe_substAlgHom (hasSubst_single hq)]
  simp only [map_add, map_mul, map_pow]
  rw [MvPowerSeries.coe_substAlgHom (hasSubst_single hq)]
  simp only [show (PowerSeries.C : O →+* O⟦X⟧) = MvPowerSeries.C from rfl,
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl,
    MvPowerSeries.subst_C, MvPowerSeries.subst_X (hasSubst_single hq), mvWStepAt]
lemma pair_slope_identity (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries * (q₂ - q₁) =
      MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.wSeries -
        MvPowerSeries.subst (fun _ : Unit ↦ q₁) W.wSeries := by
  have h := congrArg (MvPowerSeries.substAlgHom (hasSubst_pair h₁ h₂)) W.slopeSeries_mul_sub
  simp only [map_mul, map_sub] at h
  simp only [MvPowerSeries.coe_substAlgHom (hasSubst_pair h₁ h₂),
    subst_pair_rename h₁ h₂, MvPowerSeries.subst_X (hasSubst_pair h₁ h₂),
    Sum.elim_inl, Sum.elim_inr] at h
  exact h
lemma pair_intercept_identity₁ (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries =
      MvPowerSeries.subst (fun _ : Unit ↦ q₁) W.wSeries -
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries * q₁ := by
  have h := congrArg (MvPowerSeries.substAlgHom (hasSubst_pair h₁ h₂))
    (show W.interceptSeries = MvPowerSeries.rename (fun _ ↦ Sum.inl ()) W.wSeries -
      W.slopeSeries * MvPowerSeries.X (Sum.inl ()) from rfl)
  simp only [map_sub, map_mul] at h
  simp only [MvPowerSeries.coe_substAlgHom (hasSubst_pair h₁ h₂),
    subst_pair_rename h₁ h₂, MvPowerSeries.subst_X (hasSubst_pair h₁ h₂),
    Sum.elim_inl] at h
  exact h
lemma pair_intercept_identity₂ (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries =
      MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.wSeries -
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries * q₂ := by
  have h := congrArg (MvPowerSeries.substAlgHom (hasSubst_pair h₁ h₂)) W.interceptSeries_eq
  simp only [map_sub, map_mul] at h
  simp only [MvPowerSeries.coe_substAlgHom (hasSubst_pair h₁ h₂),
    subst_pair_rename h₁ h₂, MvPowerSeries.subst_X (hasSubst_pair h₁ h₂),
    Sum.elim_inr] at h
  exact h
lemma pair_thirdRoot_constantCoeff (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.constantCoeff
      (MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries) = 0 :=
  MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_pair h₁ h₂)
    (by rintro (j | j) <;> simpa) W.constantCoeff_thirdRootSeries
lemma pair_F_comp (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.addSeries =
      MvPowerSeries.subst (fun _ : Unit ↦
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
        W.inverseSeries := by
  rw [addSeries, MvPowerSeries.subst_comp_subst_apply W.hasSubst_thirdRootSeries
    (hasSubst_pair h₁ h₂)]
lemma pair_u_mul (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.subst (fun _ : Unit ↦
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
        W.uSeries *
      MvPowerSeries.subst (fun _ : Unit ↦
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
        (PowerSeries.invOfUnit W.uSeries 1) = 1 := by
  have h := congrArg (MvPowerSeries.substAlgHom
    (hasSubst_single (W.pair_thirdRoot_constantCoeff h₁ h₂))) W.mul_invOfUnit_uSeries
  simp only [map_mul, map_one] at h
  simpa only [MvPowerSeries.coe_substAlgHom
    (hasSubst_single (W.pair_thirdRoot_constantCoeff h₁ h₂))] using h
lemma pair_F_eq (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.addSeries =
      -(MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries *
        MvPowerSeries.subst (fun _ : Unit ↦
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
          (PowerSeries.invOfUnit W.uSeries 1)) := by
  rw [W.pair_F_comp h₁ h₂,
    show W.inverseSeries = -(PowerSeries.X * PowerSeries.invOfUnit W.uSeries 1) from rfl,
    ← MvPowerSeries.coe_substAlgHom (hasSubst_single (W.pair_thirdRoot_constantCoeff h₁ h₂))]
  simp only [map_neg, map_mul]
  rw [MvPowerSeries.coe_substAlgHom (hasSubst_single (W.pair_thirdRoot_constantCoeff h₁ h₂)),
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl,
    MvPowerSeries.subst_X (hasSubst_single (W.pair_thirdRoot_constantCoeff h₁ h₂))]
lemma pair_wF (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.subst (fun _ : Unit ↦
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.addSeries) W.wSeries =
      -(MvPowerSeries.subst (fun _ : Unit ↦
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
          W.wSeries *
        MvPowerSeries.subst (fun _ : Unit ↦
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
          (PowerSeries.invOfUnit W.uSeries 1)) := by
  have hT := W.pair_thirdRoot_constantCoeff h₁ h₂
  have hcomp : MvPowerSeries.subst (fun _ : Unit ↦
      MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.addSeries) W.wSeries =
      MvPowerSeries.subst (fun _ : Unit ↦
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
        (MvPowerSeries.subst (fun _ : Unit ↦ W.inverseSeries) W.wSeries) := by
    rw [MvPowerSeries.subst_comp_subst_apply
      (hasSubst_single W.constantCoeff_inverseSeries) (hasSubst_single hT),
      show (fun _ : Unit ↦ MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂))
          W.addSeries) = fun _ : Unit ↦ MvPowerSeries.subst (fun _ : Unit ↦
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
          W.inverseSeries
        from funext fun _ ↦ W.pair_F_comp h₁ h₂]
  rw [hcomp, show MvPowerSeries.subst (fun _ : Unit ↦ W.inverseSeries) W.wSeries =
      PowerSeries.subst W.inverseSeries W.wSeries from rfl, W.subst_inverseSeries_wSeries,
    ← MvPowerSeries.coe_substAlgHom (hasSubst_single hT)]
  simp only [map_neg, map_mul]
lemma pair_u_eq (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.subst (fun _ : Unit ↦
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
        W.uSeries =
      1 - MvPowerSeries.C W.a₁ *
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries -
        MvPowerSeries.C W.a₃ * MvPowerSeries.subst (fun _ : Unit ↦
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
          W.wSeries := by
  have hT := W.pair_thirdRoot_constantCoeff h₁ h₂
  rw [uSeries, ← MvPowerSeries.coe_substAlgHom (hasSubst_single hT)]
  simp only [map_sub, map_one, map_mul]
  rw [MvPowerSeries.coe_substAlgHom (hasSubst_single hT)]
  simp only [show (PowerSeries.C : O →+* O⟦X⟧) = MvPowerSeries.C from rfl,
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl,
    MvPowerSeries.subst_C, MvPowerSeries.subst_X (hasSubst_single hT)]
lemma pair_A_mul (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    (1 + MvPowerSeries.C W.a₂ *
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries +
      MvPowerSeries.C W.a₄ *
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries ^ 2 +
      MvPowerSeries.C W.a₆ *
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries ^ 3) *
      MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂))
        (MvPowerSeries.invOfUnit (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
          MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 +
          MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) 1) = 1 := by
  have h := congrArg (MvPowerSeries.substAlgHom (hasSubst_pair h₁ h₂))
    (MvPowerSeries.mul_invOfUnit (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
      MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 +
      MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) 1 (by simp))
  simp only [map_mul, map_add, map_one, map_pow] at h
  simp only [MvPowerSeries.coe_substAlgHom (hasSubst_pair h₁ h₂)] at h
  rwa [show MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂))
      ((MvPowerSeries.C W.a₂ : MvPowerSeries (Unit ⊕ Unit) O)) = MvPowerSeries.C W.a₂
      from MvPowerSeries.subst_C _,
    show MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂))
      ((MvPowerSeries.C W.a₄ : MvPowerSeries (Unit ⊕ Unit) O)) = MvPowerSeries.C W.a₄
      from MvPowerSeries.subst_C _,
    show MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂))
      ((MvPowerSeries.C W.a₆ : MvPowerSeries (Unit ⊕ Unit) O)) = MvPowerSeries.C W.a₆
      from MvPowerSeries.subst_C _] at h
 
lemma pair_T₃_relation (h₁ : MvPowerSeries.constantCoeff q₁ = 0)
    (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    (1 + MvPowerSeries.C W.a₂ *
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries +
      MvPowerSeries.C W.a₄ *
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries ^ 2 +
      MvPowerSeries.C W.a₆ *
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries ^ 3) *
      (MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries + q₁ + q₂) =
      -(MvPowerSeries.C W.a₁ *
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries +
        MvPowerSeries.C W.a₂ *
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries +
        MvPowerSeries.C W.a₃ *
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries ^ 2 +
        2 * MvPowerSeries.C W.a₄ *
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries *
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries +
        3 * MvPowerSeries.C W.a₆ *
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries ^ 2 *
          MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries) := by
  have hexp := congrArg (MvPowerSeries.substAlgHom (hasSubst_pair h₁ h₂))
    (show W.thirdRootSeries = -MvPowerSeries.X (Sum.inl ()) - MvPowerSeries.X (Sum.inr ()) -
      (MvPowerSeries.C W.a₁ * W.slopeSeries + MvPowerSeries.C W.a₂ * W.interceptSeries +
        MvPowerSeries.C W.a₃ * W.slopeSeries ^ 2 +
        2 * MvPowerSeries.C W.a₄ * W.slopeSeries * W.interceptSeries +
        3 * MvPowerSeries.C W.a₆ * W.slopeSeries ^ 2 * W.interceptSeries) *
      MvPowerSeries.invOfUnit (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
        MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 +
        MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) 1 from rfl)
  simp only [map_sub, map_neg, map_mul, map_add, map_pow, map_ofNat] at hexp
  simp only [MvPowerSeries.coe_substAlgHom (hasSubst_pair h₁ h₂),
    MvPowerSeries.subst_X (hasSubst_pair h₁ h₂), MvPowerSeries.subst_C, Sum.elim_inl,
    Sum.elim_inr] at hexp
  have hAd := W.pair_A_mul h₁ h₂
  set Λp := MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries
  set Np := MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries
  set Tp := MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries
  set dp := MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂))
    (MvPowerSeries.invOfUnit (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
      MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 +
      MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) 1)
  clear_value Λp Np Tp dp
  linear_combination (1 + MvPowerSeries.C W.a₂ * Λp + MvPowerSeries.C W.a₄ * Λp ^ 2 +
      MvPowerSeries.C W.a₆ * Λp ^ 3) * hexp -
    (MvPowerSeries.C W.a₁ * Λp + MvPowerSeries.C W.a₂ * Np + MvPowerSeries.C W.a₃ * Λp ^ 2 +
      2 * MvPowerSeries.C W.a₄ * Λp * Np + 3 * MvPowerSeries.C W.a₆ * Λp ^ 2 * Np) * hAd
end Pair
section SingleIota
variable {σ' : Type*} {q : MvPowerSeries σ' O}
lemma single_u_mul (hq : MvPowerSeries.constantCoeff q = 0) :
    MvPowerSeries.subst (fun _ : Unit ↦ q) W.uSeries *
      MvPowerSeries.subst (fun _ : Unit ↦ q) (PowerSeries.invOfUnit W.uSeries 1) = 1 := by
  have h := congrArg (MvPowerSeries.substAlgHom (hasSubst_single hq)) W.mul_invOfUnit_uSeries
  simp only [map_mul, map_one] at h
  simpa only [MvPowerSeries.coe_substAlgHom (hasSubst_single hq)] using h
lemma single_u_eq (hq : MvPowerSeries.constantCoeff q = 0) :
    MvPowerSeries.subst (fun _ : Unit ↦ q) W.uSeries =
      1 - MvPowerSeries.C W.a₁ * q -
        MvPowerSeries.C W.a₃ * MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries := by
  rw [uSeries, ← MvPowerSeries.coe_substAlgHom (hasSubst_single hq)]
  simp only [map_sub, map_one, map_mul]
  rw [MvPowerSeries.coe_substAlgHom (hasSubst_single hq)]
  simp only [show (PowerSeries.C : O →+* O⟦X⟧) = MvPowerSeries.C from rfl,
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl,
    MvPowerSeries.subst_C, MvPowerSeries.subst_X (hasSubst_single hq)]
lemma single_iota_eq (hq : MvPowerSeries.constantCoeff q = 0) :
    MvPowerSeries.subst (fun _ : Unit ↦ q) W.inverseSeries =
      -(q * MvPowerSeries.subst (fun _ : Unit ↦ q) (PowerSeries.invOfUnit W.uSeries 1)) := by
  rw [show W.inverseSeries = -(PowerSeries.X * PowerSeries.invOfUnit W.uSeries 1) from rfl,
    ← MvPowerSeries.coe_substAlgHom (hasSubst_single hq)]
  simp only [map_neg, map_mul]
  rw [MvPowerSeries.coe_substAlgHom (hasSubst_single hq),
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl,
    MvPowerSeries.subst_X (hasSubst_single hq)]
lemma single_wIota (hq : MvPowerSeries.constantCoeff q = 0) :
    MvPowerSeries.subst
      (fun _ : Unit ↦ MvPowerSeries.subst (fun _ : Unit ↦ q) W.inverseSeries) W.wSeries =
      -(MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries *
        MvPowerSeries.subst (fun _ : Unit ↦ q) (PowerSeries.invOfUnit W.uSeries 1)) := by
  have hcomp : MvPowerSeries.subst
      (fun _ : Unit ↦ MvPowerSeries.subst (fun _ : Unit ↦ q) W.inverseSeries) W.wSeries =
      MvPowerSeries.subst (fun _ : Unit ↦ q)
        (MvPowerSeries.subst (fun _ : Unit ↦ W.inverseSeries) W.wSeries) := by
    rw [MvPowerSeries.subst_comp_subst_apply
      (hasSubst_single W.constantCoeff_inverseSeries) (hasSubst_single hq)]
  rw [hcomp, show MvPowerSeries.subst (fun _ : Unit ↦ W.inverseSeries) W.wSeries =
      PowerSeries.subst W.inverseSeries W.wSeries from rfl, W.subst_inverseSeries_wSeries,
    ← MvPowerSeries.coe_substAlgHom (hasSubst_single hq)]
  simp only [map_neg, map_mul]

lemma pair_X_inverse_intercept_mul :
    MvPowerSeries.subst
        (Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O)) fun _ ↦ W.inverseSeries)
        W.interceptSeries * (W.inverseSeries - MvPowerSeries.X ()) = 0 := by
  have h₁ : MvPowerSeries.constantCoeff (MvPowerSeries.X () : MvPowerSeries Unit O) = 0 :=
    MvPowerSeries.constantCoeff_X ()
  have h₂ : MvPowerSeries.constantCoeff (W.inverseSeries : MvPowerSeries Unit O) = 0 :=
    W.constantCoeff_inverseSeries
  have hi₁ := W.pair_intercept_identity₁ h₁ h₂
  have hi₂ := W.pair_intercept_identity₂ h₁ h₂
  have hidw : MvPowerSeries.subst (fun _ : Unit ↦ (MvPowerSeries.X () : MvPowerSeries Unit O))
      W.wSeries = W.wSeries := congrFun MvPowerSeries.subst_self _
  have hw : MvPowerSeries.subst (fun _ : Unit ↦ (W.inverseSeries : MvPowerSeries Unit O))
      W.wSeries = -(W.wSeries * PowerSeries.invOfUnit W.uSeries 1) := by
    rw [show MvPowerSeries.subst (fun _ : Unit ↦ (W.inverseSeries : MvPowerSeries Unit O))
        W.wSeries = PowerSeries.subst W.inverseSeries W.wSeries from rfl,
      W.subst_inverseSeries_wSeries]
  have hd : W.inverseSeries =
      -(MvPowerSeries.X () * PowerSeries.invOfUnit W.uSeries 1) := rfl
  rw [hidw] at hi₁
  rw [hw] at hi₂
  linear_combination W.inverseSeries * hi₁ - MvPowerSeries.X () * hi₂ +
    (W.wSeries : MvPowerSeries Unit O) * hd
end SingleIota
lemma line_left :
    W.slopeSeries * MvPowerSeries.X (Sum.inl ()) + W.interceptSeries =
      MvPowerSeries.rename (fun _ ↦ Sum.inl ()) W.wSeries := by
  rw [interceptSeries]
  ring
lemma line_right :
    W.slopeSeries * MvPowerSeries.X (Sum.inr ()) + W.interceptSeries =
      MvPowerSeries.rename (fun _ ↦ Sum.inr ()) W.wSeries := by
  rw [interceptSeries_eq]
  ring
lemma wsAt_rename (c : Unit → Unit ⊕ Unit) :
    MvPowerSeries.rename c W.wSeries =
      W.mvWStepAt (MvPowerSeries.X (c ())) (MvPowerSeries.rename c W.wSeries) := by
  conv_lhs => rw [W.wSeries_eq_wStep]
  simp only [wStep, wStepAt, mvWStepAt, map_add, map_mul, map_pow,
    show (PowerSeries.C : O →+* O⟦X⟧) = MvPowerSeries.C from rfl, MvPowerSeries.rename_C,
    show MvPowerSeries.rename c (PowerSeries.X : PowerSeries O) =
      MvPowerSeries.X (c ()) from MvPowerSeries.rename_X c ()]
 
lemma subst_pair_X_eq_rename {σ' : Type*} (s₁ s₂ : σ')
    (f : MvPowerSeries (Unit ⊕ Unit) O) :
    MvPowerSeries.subst
      (Sum.elim (fun _ ↦ (MvPowerSeries.X s₁ : MvPowerSeries σ' O)) fun _ ↦ MvPowerSeries.X s₂)
      f = MvPowerSeries.rename (Sum.elim (fun _ ↦ s₁) fun _ ↦ s₂) f := by
  rw [MvPowerSeries.rename_eq_subst]
  congr 1
  funext s
  rcases s with u | u <;> rfl
end OnLine
end Chord
end wSeries
end WeierstrassCurve
end
end

/- EllipticCurves.WeierstrassFormalGroup.GroupLaw -/
section
section
open ChabautyColeman PowerSeries IsDedekindDomain
namespace WeierstrassCurve
section wSeries
variable {O : Type*} [CommRing O] (W : WeierstrassCurve O)
section Chord
open MvPowerSeries
section OnLine
variable {σ : Type*}
section Domain
variable [IsDomain O]
lemma X_inl_ne_X_inr :
    (MvPowerSeries.X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) O) ≠
      MvPowerSeries.X (Sum.inr ()) := by
  intro h
  have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single (Sum.inl ()) 1)) h
  simp [MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff] at h1
set_option maxRecDepth 4000 in
 
lemma line_at_thirdRoot :
    W.slopeSeries * W.thirdRootSeries + W.interceptSeries =
      W.mvWStepAt W.thirdRootSeries
        (W.slopeSeries * W.thirdRootSeries + W.interceptSeries) := by
  have hC1 : W.slopeSeries * MvPowerSeries.X (Sum.inl ()) + W.interceptSeries =
      W.mvWStepAt (MvPowerSeries.X (Sum.inl ()))
        (W.slopeSeries * MvPowerSeries.X (Sum.inl ()) + W.interceptSeries) := by
    rw [W.line_left]
    exact W.wsAt_rename _
  have hC2 : W.slopeSeries * MvPowerSeries.X (Sum.inr ()) + W.interceptSeries =
      W.mvWStepAt (MvPowerSeries.X (Sum.inr ()))
        (W.slopeSeries * MvPowerSeries.X (Sum.inr ()) + W.interceptSeries) := by
    rw [W.line_right]
    exact W.wsAt_rename _
  have hAd : (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
      MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 + MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) *
      MvPowerSeries.invOfUnit (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
        MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 +
        MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) 1 = 1 :=
    MvPowerSeries.mul_invOfUnit _ 1 (by simp)
  simp only [mvWStepAt, thirdRootSeries] at hC1 ⊢
  set Λ := W.slopeSeries
  set N := W.interceptSeries
  set t₁ := (MvPowerSeries.X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) O)
  set t₂ := (MvPowerSeries.X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) O)
  set d := MvPowerSeries.invOfUnit (1 + MvPowerSeries.C W.a₂ * Λ +
    MvPowerSeries.C W.a₄ * Λ ^ 2 + MvPowerSeries.C W.a₆ * Λ ^ 3) 1
  
  have hsub : (t₁ - t₂) * (-(1 + MvPowerSeries.C W.a₂ * Λ + MvPowerSeries.C W.a₄ * Λ ^ 2 +
      MvPowerSeries.C W.a₆ * Λ ^ 3) * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) -
      (MvPowerSeries.C W.a₁ * Λ + MvPowerSeries.C W.a₂ * N + MvPowerSeries.C W.a₃ * Λ ^ 2 +
        2 * MvPowerSeries.C W.a₄ * Λ * N + 3 * MvPowerSeries.C W.a₆ * Λ ^ 2 * N) *
        (t₁ + t₂) +
      (Λ - (MvPowerSeries.C W.a₁ * N + 2 * MvPowerSeries.C W.a₃ * Λ * N +
        MvPowerSeries.C W.a₄ * N ^ 2 + 3 * MvPowerSeries.C W.a₆ * Λ * N ^ 2))) = 0 := by
    simp only [mvWStepAt] at hC1 hC2
    linear_combination hC1 - hC2
  have hE1 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr X_inl_ne_X_inr)
  clear_value Λ N t₁ t₂ d
  set B := MvPowerSeries.C W.a₁ * Λ + MvPowerSeries.C W.a₂ * N + MvPowerSeries.C W.a₃ * Λ ^ 2 +
    2 * MvPowerSeries.C W.a₄ * Λ * N + 3 * MvPowerSeries.C W.a₆ * Λ ^ 2 * N with hB
  set T := -t₁ - t₂ - B * d with hT
  clear_value B T
  linear_combination hC1 + (T - t₁) * hE1 + ((T - t₁) * (T - t₂) * B) * hAd -
    ((T - t₁) * (T - t₂) * (1 + MvPowerSeries.C W.a₂ * Λ + MvPowerSeries.C W.a₄ * Λ ^ 2 +
      MvPowerSeries.C W.a₆ * Λ ^ 3)) * hT + (T ^ 2 - t₁ ^ 2) * hB

theorem subst_thirdRootSeries_wSeries :
    MvPowerSeries.subst (fun _ : Unit ↦ W.thirdRootSeries) W.wSeries =
      W.slopeSeries * W.thirdRootSeries + W.interceptSeries := by
  have hfix : MvPowerSeries.subst (fun _ : Unit ↦ W.thirdRootSeries) W.wSeries =
      W.mvWStepAt W.thirdRootSeries
        (MvPowerSeries.subst (fun _ : Unit ↦ W.thirdRootSeries) W.wSeries) := by
    conv_lhs => rw [W.wSeries_eq_wStep]
    rw [show W.wStep W.wSeries = W.wStepAt X W.wSeries from rfl]
    rw [wStepAt, ← MvPowerSeries.coe_substAlgHom W.hasSubst_thirdRootSeries]
    simp only [map_add, map_mul, map_pow]
    rw [MvPowerSeries.coe_substAlgHom W.hasSubst_thirdRootSeries]
    simp only [show (PowerSeries.C : O →+* O⟦X⟧) = MvPowerSeries.C from rfl,
      show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl,
      MvPowerSeries.subst_C, MvPowerSeries.subst_X W.hasSubst_thirdRootSeries, mvWStepAt]
  refine W.eq_of_mvWStepAt_fixed (q := W.thirdRootSeries)
    (lowVanish_one W.constantCoeff_thirdRootSeries) ?_ ?_ hfix W.line_at_thirdRoot
  · exact lowVanish_one (MvPowerSeries.constantCoeff_subst_eq_zero W.hasSubst_thirdRootSeries
      (fun _ ↦ W.constantCoeff_thirdRootSeries) W.constantCoeff_wSeries)
  · exact lowVanish_one (by simp)
 
lemma pair_online {σ' : Type*} {q₁ q₂ : MvPowerSeries σ' O}
    (h₁ : MvPowerSeries.constantCoeff q₁ = 0) (h₂ : MvPowerSeries.constantCoeff q₂ = 0) :
    MvPowerSeries.subst (fun _ : Unit ↦
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries)
        W.wSeries =
      MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries *
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries +
        MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries := by
  have h := congrArg (MvPowerSeries.substAlgHom (hasSubst_pair h₁ h₂))
    W.subst_thirdRootSeries_wSeries
  simp only [map_add, map_mul] at h
  simp only [MvPowerSeries.coe_substAlgHom (hasSubst_pair h₁ h₂)] at h
  rwa [MvPowerSeries.subst_comp_subst_apply W.hasSubst_thirdRootSeries
    (hasSubst_pair h₁ h₂)] at h
variable {σ' : Type*}
 
lemma subst_wSeries_ne_zero {q : MvPowerSeries σ' O}
    (hq : MvPowerSeries.constantCoeff q = 0) (hq0 : q ≠ 0) :
    MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries ≠ 0 := by
  have hs := hasSubst_single hq
  have hexp : MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries =
      q ^ 3 * MvPowerSeries.subst (fun _ : Unit ↦ q) W.vSeries := by
    conv_lhs => rw [W.wSeries_eq_X_pow_three_mul]
    rw [← MvPowerSeries.coe_substAlgHom hs, map_mul, map_pow,
      MvPowerSeries.coe_substAlgHom hs,
      show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl,
      MvPowerSeries.subst_X hs]
  rw [hexp]
  refine mul_ne_zero (pow_ne_zero 3 hq0) fun h ↦ ?_
  have hc := congrArg MvPowerSeries.constantCoeff h
  rw [map_zero, MvPowerSeries.constantCoeff_subst hs, finsum_eq_single _ (0 : Unit →₀ ℕ)
    (fun d hd ↦ ?_)] at hc
  · rw [show MvPowerSeries.coeff (0 : Unit →₀ ℕ) W.vSeries =
      PowerSeries.constantCoeff W.vSeries from rfl, W.constantCoeff_vSeries] at hc
    simp at hc
  · rcases Finsupp.ne_iff.mp hd with ⟨u, hu⟩
    have hu' : d u ≠ 0 := by simpa using hu
    rw [smul_eq_mul, Finsupp.prod, map_prod]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hu') ?_)
    rw [map_pow, hq, zero_pow hu']
 
lemma interceptSeries_ne_zero : W.interceptSeries ≠ 0 := by
  intro h
  have h1 := congrArg (MvPowerSeries.coeff
    (Finsupp.single (Sum.inl ()) 2 + Finsupp.single (Sum.inr ()) 1)) h
  rw [map_zero, interceptSeries, map_sub, coeff_rename_single,
    if_neg (by rw [eq_single_iff']; simp),
    show (MvPowerSeries.X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) O) =
      MvPowerSeries.monomial (Finsupp.single (Sum.inl ()) 1) 1 from rfl,
    MvPowerSeries.coeff_mul_monomial, if_pos (by
      refine Finsupp.le_def.mpr fun s ↦ ?_
      rcases s with u | u <;> simp),
    W.coeff_slopeSeries] at h1
  have h2 : ((Finsupp.single (Sum.inl ()) 2 + Finsupp.single (Sum.inr ()) 1 -
      Finsupp.single (Sum.inl ()) 1 : Unit ⊕ Unit →₀ ℕ)) (Sum.inl ()) = 1 := by
    simp
  have h3 : ((Finsupp.single (Sum.inl ()) 2 + Finsupp.single (Sum.inr ()) 1 -
      Finsupp.single (Sum.inl ()) 1 : Unit ⊕ Unit →₀ ℕ)) (Sum.inr ()) = 1 := by
    simp
  rw [h2, h3, W.coeff_wSeries_three, mul_one] at h1
  simp at h1
lemma X_pair_intercept_ne_zero {σ' : Type*} {s₁ s₂ : σ'} (h : s₁ ≠ s₂) :
    MvPowerSeries.subst
      (Sum.elim (fun _ ↦ (MvPowerSeries.X s₁ : MvPowerSeries σ' O)) fun _ ↦ MvPowerSeries.X s₂)
      W.interceptSeries ≠ 0 := by
  rw [subst_pair_X_eq_rename]
  intro h0
  refine W.interceptSeries_ne_zero (MvPowerSeries.rename_injective
    (⟨Sum.elim (fun _ ↦ s₁) fun _ ↦ s₂, ?_⟩ : Unit ⊕ Unit ↪ σ') ?_)
  · rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hv
    · rfl
    · exact absurd hv h
    · exact absurd hv.symm h
    · rfl
  · rw [map_zero]
    exact h0

lemma pair_X_inverse_intercept_eq_zero
    (hne : W.inverseSeries ≠ (MvPowerSeries.X () : MvPowerSeries Unit O)) :
    MvPowerSeries.subst
        (Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O)) fun _ ↦ W.inverseSeries)
        W.interceptSeries = 0 :=
  (mul_eq_zero.mp W.pair_X_inverse_intercept_mul).resolve_right (sub_ne_zero.mpr hne)

lemma pair_X_inverse_thirdRoot_eq_zero
    (hne : W.inverseSeries ≠ (MvPowerSeries.X () : MvPowerSeries Unit O))
    (h2 : (2 : O) ≠ 0) :
    MvPowerSeries.subst
        (Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O)) fun _ ↦ W.inverseSeries)
        W.thirdRootSeries = 0 := by
  have h₁ : MvPowerSeries.constantCoeff (MvPowerSeries.X () : MvPowerSeries Unit O) = 0 :=
    MvPowerSeries.constantCoeff_X ()
  have h₂ : MvPowerSeries.constantCoeff (W.inverseSeries : MvPowerSeries Unit O) = 0 :=
    W.constantCoeff_inverseSeries
  have hNp := W.pair_X_inverse_intercept_eq_zero hne
  have hOL := W.pair_online h₁ h₂
  have hTc := W.pair_thirdRoot_constantCoeff h₁ h₂
  have hfix := W.subst_wSeries_fix hTc
  have hrel := W.pair_T₃_relation h₁ h₂
  have hslope := W.pair_slope_identity h₁ h₂
  have hidw : MvPowerSeries.subst (fun _ : Unit ↦ (MvPowerSeries.X () : MvPowerSeries Unit O))
      W.wSeries = W.wSeries := congrFun MvPowerSeries.subst_self _
  have hw : MvPowerSeries.subst (fun _ : Unit ↦ (W.inverseSeries : MvPowerSeries Unit O))
      W.wSeries = -(W.wSeries * PowerSeries.invOfUnit W.uSeries 1) := by
    rw [show MvPowerSeries.subst (fun _ : Unit ↦ (W.inverseSeries : MvPowerSeries Unit O))
        W.wSeries = PowerSeries.subst W.inverseSeries W.wSeries from rfl,
      W.subst_inverseSeries_wSeries]
  rw [hidw, hw] at hslope
  simp only [mvWStepAt] at hfix
  set d := PowerSeries.invOfUnit W.uSeries 1 with hddef
  set Λp := MvPowerSeries.subst
    (Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O)) fun _ ↦ W.inverseSeries)
    W.slopeSeries
  set Tp := MvPowerSeries.subst
    (Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O)) fun _ ↦ W.inverseSeries)
    W.thirdRootSeries
  set wT := MvPowerSeries.subst (fun _ : Unit ↦ Tp) W.wSeries
  rw [hNp, add_zero] at hOL
  
  have hTP : Tp * (Λp - Tp ^ 2 - MvPowerSeries.C W.a₁ * Λp * Tp -
      MvPowerSeries.C W.a₂ * Λp * Tp ^ 2 - MvPowerSeries.C W.a₃ * Λp ^ 2 * Tp -
      MvPowerSeries.C W.a₄ * Λp ^ 2 * Tp ^ 2 - MvPowerSeries.C W.a₆ * Λp ^ 3 * Tp ^ 2) = 0 := by
    linear_combination hfix - (1 - MvPowerSeries.C W.a₁ * Tp - MvPowerSeries.C W.a₂ * Tp ^ 2 -
      MvPowerSeries.C W.a₃ * (Λp * Tp + wT) - MvPowerSeries.C W.a₄ * Tp * (Λp * Tp + wT) -
      MvPowerSeries.C W.a₆ * (Λp ^ 2 * Tp ^ 2 + Λp * Tp * wT + wT ^ 2)) * hOL
  refine (mul_eq_zero.mp hTP).resolve_right fun hbranch ↦ ?_
  
  rw [hNp] at hrel
  have hcontr : W.wSeries * (d + 1) =
      (1 + MvPowerSeries.C W.a₂ * Λp + MvPowerSeries.C W.a₄ * Λp ^ 2 +
        MvPowerSeries.C W.a₆ * Λp ^ 3) * Tp *
        (MvPowerSeries.X () + W.inverseSeries) * (W.inverseSeries - MvPowerSeries.X ()) := by
    linear_combination hslope - (W.inverseSeries - MvPowerSeries.X ()) * hbranch -
      (W.inverseSeries - MvPowerSeries.X ()) * Tp * hrel
  have hd : W.inverseSeries =
      -(MvPowerSeries.X () * d) := rfl
  have hdvd : (MvPowerSeries.X () : MvPowerSeries Unit O) ^ 4 ∣
      (1 + MvPowerSeries.C W.a₂ * Λp + MvPowerSeries.C W.a₄ * Λp ^ 2 +
        MvPowerSeries.C W.a₆ * Λp ^ 3) * Tp *
        (MvPowerSeries.X () + W.inverseSeries) * (W.inverseSeries - MvPowerSeries.X ()) := by
    have d1 : (MvPowerSeries.X () : MvPowerSeries Unit O) ∣ Tp :=
      PowerSeries.X_dvd_iff.mpr hTc
    have d2 : (MvPowerSeries.X () : MvPowerSeries Unit O) ^ 2 ∣
        (MvPowerSeries.X () + W.inverseSeries) := by
      have h1d : (MvPowerSeries.X () : MvPowerSeries Unit O) ∣ (1 - d) :=
        PowerSeries.X_dvd_iff.mpr (by simp [hddef])
      obtain ⟨c, hc⟩ := h1d
      exact ⟨c, by rw [hd]; linear_combination MvPowerSeries.X () * hc⟩
    have d3 : (MvPowerSeries.X () : MvPowerSeries Unit O) ∣
        (W.inverseSeries - MvPowerSeries.X ()) :=
      PowerSeries.X_dvd_iff.mpr
        (by simp [show (MvPowerSeries.X () : MvPowerSeries Unit O) = PowerSeries.X from rfl])
    rw [show (MvPowerSeries.X () : MvPowerSeries Unit O) ^ 4 =
      MvPowerSeries.X () * MvPowerSeries.X () ^ 2 * MvPowerSeries.X () by ring]
    exact mul_dvd_mul (mul_dvd_mul (Dvd.dvd.mul_left d1 _) d2) d3
  have h3 := congrArg (PowerSeries.coeff 3) hcontr
  rw [PowerSeries.X_pow_dvd_iff.mp hdvd 3 (by lia), W.wSeries_eq_X_pow_three_mul,
    mul_assoc, show (3 : ℕ) = 0 + 3 from rfl, PowerSeries.coeff_X_pow_mul] at h3
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, W.constantCoeff_vSeries,
    map_add, map_one, one_mul, hddef, PowerSeries.constantCoeff_invOfUnit] at h3
  simp only [inv_one, Units.val_one] at h3
  exact h2 (by linear_combination h3)

lemma pair_X_inverse_addSeries_eq_zero
    (hne : W.inverseSeries ≠ (MvPowerSeries.X () : MvPowerSeries Unit O))
    (h2 : (2 : O) ≠ 0) :
    MvPowerSeries.subst
        (Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O)) fun _ ↦ W.inverseSeries)
        W.addSeries = 0 := by
  rw [W.pair_F_eq (MvPowerSeries.constantCoeff_X ()) W.constantCoeff_inverseSeries,
    W.pair_X_inverse_thirdRoot_eq_zero hne h2, zero_mul, neg_zero]
end Domain
section Assembly
variable {σ' : Type*} {KK : Type*} [Field KK] [Algebra (MvPowerSeries σ' O) KK]
 
noncomputable def fracCurve (W : WeierstrassCurve O) (σ' : Type*) (KK : Type*)
    [Field KK] [Algebra (MvPowerSeries σ' O) KK] : WeierstrassCurve KK :=
  W.map ((algebraMap (MvPowerSeries σ' O) KK).comp MvPowerSeries.C)
lemma rho_weierstrass {q : MvPowerSeries σ' O}
    (hq : MvPowerSeries.constantCoeff q = 0) :
    algebraMap (MvPowerSeries σ' O) KK
        (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) =
      algebraMap (MvPowerSeries σ' O) KK q ^ 3 +
        (fracCurve W σ' KK).a₁ * algebraMap (MvPowerSeries σ' O) KK q *
          algebraMap (MvPowerSeries σ' O) KK
            (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) +
        (fracCurve W σ' KK).a₂ * algebraMap (MvPowerSeries σ' O) KK q ^ 2 *
          algebraMap (MvPowerSeries σ' O) KK
            (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) +
        (fracCurve W σ' KK).a₃ * algebraMap (MvPowerSeries σ' O) KK
            (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) ^ 2 +
        (fracCurve W σ' KK).a₄ * algebraMap (MvPowerSeries σ' O) KK q *
          algebraMap (MvPowerSeries σ' O) KK
            (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) ^ 2 +
        (fracCurve W σ' KK).a₆ * algebraMap (MvPowerSeries σ' O) KK
            (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) ^ 3 := by
  have h := congrArg (algebraMap (MvPowerSeries σ' O) KK) (W.subst_wSeries_fix hq)
  simp only [mvWStepAt, map_add, map_mul, map_pow] at h
  exact h
variable [IsDomain O] [IsFractionRing (MvPowerSeries σ' O) KK]
 
noncomputable def thetaPoint
    (hΔ : (fracCurve W σ' KK).Δ ≠ 0) {q : MvPowerSeries σ' O}
    (hq : MvPowerSeries.constantCoeff q = 0) (hq0 : q ≠ 0) :
    (fracCurve W σ' KK).toAffine.Point :=
  Affine.Point.some _ _ (chord_point_nonsingular (fracCurve W σ' KK)
    (W.rho_weierstrass hq)
    (fun h ↦ W.subst_wSeries_ne_zero hq hq0 ((IsFractionRing.injective (MvPowerSeries σ' O) KK)
      (by rw [h, map_zero])))
    hΔ)
variable [DecidableEq KK] in
 
lemma thetaPoint_add (hΔ : (fracCurve W σ' KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ' O}
    (h₁ : MvPowerSeries.constantCoeff q₁ = 0) (h₂ : MvPowerSeries.constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) (hq₁₂ : q₁ ≠ q₂)
    (hN : MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries ≠ 0)
    (hF : MvPowerSeries.constantCoeff
      (MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.addSeries) = 0)
    (hF0 : MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.addSeries ≠ 0) :
    W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 = W.thetaPoint hΔ hF hF0 := by
  classical
  set ρ := algebraMap (MvPowerSeries σ' O) KK with hρ
  have hinj : Function.Injective ρ := IsFractionRing.injective (MvPowerSeries σ' O) KK
  set Λp := MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.slopeSeries with hΛp
  set Np := MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries with hNp
  set Tp := MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.thirdRootSeries with hTp
  set w₁ := MvPowerSeries.subst (fun _ : Unit ↦ q₁) W.wSeries with hw₁'
  set w₂ := MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.wSeries with hw₂'
  set wT := MvPowerSeries.subst (fun _ : Unit ↦ Tp) W.wSeries with hwT'
  
  have hslope : ρ Λp * (ρ q₂ - ρ q₁) = ρ w₂ - ρ w₁ := by
    rw [← map_sub, ← map_sub, ← map_mul]
    exact congrArg ρ (W.pair_slope_identity h₁ h₂)
  have hNint : ρ Np = ρ w₁ - ρ Λp * ρ q₁ := by
    rw [← map_mul, ← map_sub]
    exact congrArg ρ (W.pair_intercept_identity₁ h₁ h₂)
  have hT₃ : (1 + (fracCurve W σ' KK).a₂ * ρ Λp + (fracCurve W σ' KK).a₄ * ρ Λp ^ 2 +
      (fracCurve W σ' KK).a₆ * ρ Λp ^ 3) * (ρ Tp + ρ q₁ + ρ q₂) =
      -((fracCurve W σ' KK).a₁ * ρ Λp + (fracCurve W σ' KK).a₂ * ρ Np +
        (fracCurve W σ' KK).a₃ * ρ Λp ^ 2 +
        2 * (fracCurve W σ' KK).a₄ * ρ Λp * ρ Np +
        3 * (fracCurve W σ' KK).a₆ * ρ Λp ^ 2 * ρ Np) := by
    have h := congrArg ρ (W.pair_T₃_relation h₁ h₂)
    simp only [map_add, map_mul, map_neg, map_pow, map_one, map_ofNat] at h
    exact h
  have hwT : ρ wT = ρ Λp * ρ Tp + ρ Np := by
    have h := congrArg ρ (W.pair_online h₁ h₂)
    simp only [map_add, map_mul] at h
    exact h
  have hA : (1 + (fracCurve W σ' KK).a₂ * ρ Λp + (fracCurve W σ' KK).a₄ * ρ Λp ^ 2 +
      (fracCurve W σ' KK).a₆ * ρ Λp ^ 3) ≠ 0 := by
    intro h
    have h0 : ρ (1 + MvPowerSeries.C W.a₂ * Λp + MvPowerSeries.C W.a₄ * Λp ^ 2 +
        MvPowerSeries.C W.a₆ * Λp ^ 3) = 0 := by
      simp only [map_add, map_mul, map_pow, map_one]
      exact h
    have h1 : (1 : MvPowerSeries σ' O) + MvPowerSeries.C W.a₂ * Λp +
        MvPowerSeries.C W.a₄ * Λp ^ 2 + MvPowerSeries.C W.a₆ * Λp ^ 3 = 0 :=
      hinj (by rw [h0, map_zero])
    have h2 := congrArg MvPowerSeries.constantCoeff h1
    have hΛ0 : MvPowerSeries.constantCoeff Λp = 0 :=
      MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_pair h₁ h₂)
        (by rintro (j | j) <;> simpa) W.constantCoeff_slopeSeries
    simp [hΛ0] at h2
  have hTp0 : Tp ≠ 0 := by
    intro h
    apply hN
    have honline := W.pair_online h₁ h₂
    rw [← hTp, h] at honline
    rw [show (fun _ : Unit ↦ (0 : MvPowerSeries σ' O)) = 0 from rfl,
      MvPowerSeries.subst_zero_of_constantCoeff_zero W.constantCoeff_wSeries] at honline
    rw [← hNp, ← hΛp] at honline
    linear_combination -honline
  have hw₁0 : ρ w₁ ≠ 0 := fun h ↦ W.subst_wSeries_ne_zero h₁ hq₁0 (hinj (by rw [h, map_zero]))
  have hw₂0 : ρ w₂ ≠ 0 := fun h ↦ W.subst_wSeries_ne_zero h₂ hq₂0 (hinj (by rw [h, map_zero]))
  have hTc : MvPowerSeries.constantCoeff Tp = 0 := W.pair_thirdRoot_constantCoeff h₁ h₂
  have hwT0 : ρ wT ≠ 0 := fun h ↦ W.subst_wSeries_ne_zero hTc hTp0 (hinj (by rw [h, map_zero]))
  have hqw : q₁ * w₂ - q₂ * w₁ = Np * (q₁ - q₂) := by
    have i₁ := W.pair_intercept_identity₁ h₁ h₂
    have i₂ := W.pair_intercept_identity₂ h₁ h₂
    rw [← hNp, ← hΛp, ← hw₁'] at i₁
    rw [← hNp, ← hΛp, ← hw₂'] at i₂
    linear_combination q₂ * i₁ - q₁ * i₂
  have hx : ρ q₁ * ρ w₂ - ρ q₂ * ρ w₁ ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]
    intro h
    have := hinj (by rw [h, map_zero] : ρ (q₁ * w₂ - q₂ * w₁) = ρ 0)
    rw [hqw] at this
    exact (mul_ne_zero hN (sub_ne_zero.mpr hq₁₂)) this
  
  have hwq₁ := W.rho_weierstrass (KK := KK) h₁
  have hwq₂ := W.rho_weierstrass (KK := KK) h₂
  
  obtain ⟨h₃, hadd⟩ := chord_point_add (fracCurve W σ' KK) hwq₁ hwq₂ hslope hNint hT₃ hwT hA
    hw₁0 hw₂0 hwT0 hx
    (chord_point_nonsingular (fracCurve W σ' KK) hwq₁ hw₁0 hΔ)
    (chord_point_nonsingular (fracCurve W σ' KK) hwq₂ hw₂0 hΔ)
  refine Eq.trans (show W.thetaPoint hΔ h₁ hq₁0 + W.thetaPoint hΔ h₂ hq₂0 =
    Affine.Point.some _ _ h₃ from hadd) ?_
  
  set sp := MvPowerSeries.subst (fun _ : Unit ↦ Tp)
    (PowerSeries.invOfUnit W.uSeries 1) with hsp'
  have hu : ρ (MvPowerSeries.subst (fun _ : Unit ↦ Tp) W.uSeries) * ρ sp = 1 := by
    rw [← map_mul, ← map_one ρ]
    exact congrArg ρ (W.pair_u_mul h₁ h₂)
  have hueq : ρ (MvPowerSeries.subst (fun _ : Unit ↦ Tp) W.uSeries) =
      1 - (fracCurve W σ' KK).a₁ * ρ Tp - (fracCurve W σ' KK).a₃ * ρ wT := by
    have h := congrArg ρ (W.pair_u_eq h₁ h₂)
    simp only [map_sub, map_mul, map_one] at h
    exact h
  have hsp0 : ρ sp ≠ 0 := by
    intro h
    rw [h, mul_zero] at hu
    exact one_ne_zero hu.symm
  have hFeq : ρ (MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.addSeries) =
      -(ρ Tp * ρ sp) := by
    have h := congrArg ρ (W.pair_F_eq h₁ h₂)
    simp only [map_neg, map_mul] at h
    exact h
  have hwFeq : ρ (MvPowerSeries.subst (fun _ : Unit ↦
      MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.addSeries) W.wSeries) =
      -(ρ wT * ρ sp) := by
    have h := congrArg ρ (W.pair_wF h₁ h₂)
    simp only [map_neg, map_mul] at h
    exact h
  rw [thetaPoint]
  simp only [Affine.Point.some.injEq]
  constructor
  · rw [hFeq, hwFeq]
    field_simp
  · rw [hwFeq, div_eq_div_iff hwT0 (neg_ne_zero.mpr (mul_ne_zero hwT0 hsp0))]
    linear_combination (-(ρ wT)) * hu + (ρ wT * ρ sp) * hueq
 
lemma thetaPoint_neg (hΔ : (fracCurve W σ' KK).Δ ≠ 0)
    {q : MvPowerSeries σ' O} (hq : MvPowerSeries.constantCoeff q = 0) (hq0 : q ≠ 0)
    (hi : MvPowerSeries.constantCoeff
      (MvPowerSeries.subst (fun _ : Unit ↦ q) W.inverseSeries) = 0)
    (hi0 : MvPowerSeries.subst (fun _ : Unit ↦ q) W.inverseSeries ≠ 0) :
    W.thetaPoint hΔ hi hi0 = -W.thetaPoint hΔ hq hq0 := by
  classical
  set ρ := algebraMap (MvPowerSeries σ' O) KK with hρ
  have hu : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q) W.uSeries) *
      ρ (MvPowerSeries.subst (fun _ : Unit ↦ q) (PowerSeries.invOfUnit W.uSeries 1)) = 1 := by
    rw [← map_mul, ← map_one ρ]
    exact congrArg ρ (W.single_u_mul hq)
  have hsp0 : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q)
      (PowerSeries.invOfUnit W.uSeries 1)) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hu
    exact one_ne_zero hu.symm
  have hIeq : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q) W.inverseSeries) =
      -(ρ q * ρ (MvPowerSeries.subst (fun _ : Unit ↦ q)
        (PowerSeries.invOfUnit W.uSeries 1))) := by
    have h := congrArg ρ (W.single_iota_eq hq)
    simpa only [map_neg, map_mul] using h
  have hwIeq : ρ (MvPowerSeries.subst (fun _ : Unit ↦
      MvPowerSeries.subst (fun _ : Unit ↦ q) W.inverseSeries) W.wSeries) =
      -(ρ (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) *
        ρ (MvPowerSeries.subst (fun _ : Unit ↦ q)
          (PowerSeries.invOfUnit W.uSeries 1))) := by
    have h := congrArg ρ (W.single_wIota hq)
    simpa only [map_neg, map_mul] using h
  have hueq : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q) W.uSeries) =
      1 - (fracCurve W σ' KK).a₁ * ρ q -
        (fracCurve W σ' KK).a₃ * ρ (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) := by
    have h := congrArg ρ (W.single_u_eq hq)
    simp only [map_sub, map_mul, map_one] at h
    exact h
  have hw0 : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q) W.wSeries) ≠ 0 := fun h ↦
    W.subst_wSeries_ne_zero hq hq0
      ((IsFractionRing.injective (MvPowerSeries σ' O) KK) (by rw [h, map_zero]))
  simp only [thetaPoint, Affine.Point.neg_some, Affine.Point.some.injEq]
  simp only [← hρ]
  constructor
  · rw [hIeq, hwIeq]
    field_simp
  · rw [hwIeq, Affine.negY]
    field_simp
    linear_combination
      ρ (MvPowerSeries.subst (fun _ : Unit ↦ q) (PowerSeries.invOfUnit W.uSeries 1)) * hueq -
      hu
 
lemma thetaPoint_inj (hΔ : (fracCurve W σ' KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ' O}
    (h₁ : MvPowerSeries.constantCoeff q₁ = 0) (h₂ : MvPowerSeries.constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0)
    (h : W.thetaPoint hΔ h₁ hq₁0 = W.thetaPoint hΔ h₂ hq₂0) : q₁ = q₂ := by
  classical
  set ρ := algebraMap (MvPowerSeries σ' O) KK with hρ
  have hinj : Function.Injective ρ := IsFractionRing.injective (MvPowerSeries σ' O) KK
  simp only [thetaPoint, Affine.Point.some.injEq] at h
  simp only [← hρ] at h
  have hw₁0 : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q₁) W.wSeries) ≠ 0 := fun hh ↦
    W.subst_wSeries_ne_zero h₁ hq₁0 (hinj (by rw [hh, map_zero]))
  have hw₂0 : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.wSeries) ≠ 0 := fun hh ↦
    W.subst_wSeries_ne_zero h₂ hq₂0 (hinj (by rw [hh, map_zero]))
  have hw : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q₁) W.wSeries) =
      ρ (MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.wSeries) := by
    have h2 := h.2
    field_simp at h2
    linear_combination h2
  refine hinj ?_
  have h1 := h.1
  rw [div_eq_div_iff hw₁0 hw₂0, hw] at h1
  exact mul_right_cancel₀ hw₂0 h1

lemma pair_intercept_ne_zero_of_ne (hΔ : (fracCurve W σ' KK).Δ ≠ 0)
    {q₁ q₂ : MvPowerSeries σ' O}
    (h₁ : MvPowerSeries.constantCoeff q₁ = 0) (h₂ : MvPowerSeries.constantCoeff q₂ = 0)
    (hq₁0 : q₁ ≠ 0) (hq₂0 : q₂ ≠ 0) (hne₁ : q₁ ≠ q₂)
    (hne₂ : q₁ ≠ MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.inverseSeries) :
    MvPowerSeries.subst (Sum.elim (fun _ ↦ q₁) (fun _ ↦ q₂)) W.interceptSeries ≠ 0 := by
  classical
  intro h0
  set ρ := algebraMap (MvPowerSeries σ' O) KK with hρ
  have hinj : Function.Injective ρ := IsFractionRing.injective (MvPowerSeries σ' O) KK
  
  have hqw : q₁ * MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.wSeries -
      q₂ * MvPowerSeries.subst (fun _ : Unit ↦ q₁) W.wSeries = 0 := by
    have i₁ := W.pair_intercept_identity₁ h₁ h₂
    have i₂ := W.pair_intercept_identity₂ h₁ h₂
    rw [h0] at i₁ i₂
    linear_combination q₂ * i₁ - q₁ * i₂
  have hw₁0 : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q₁) W.wSeries) ≠ 0 := fun hh ↦
    W.subst_wSeries_ne_zero h₁ hq₁0 (hinj (by rw [hh, map_zero]))
  have hw₂0 : ρ (MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.wSeries) ≠ 0 := fun hh ↦
    W.subst_wSeries_ne_zero h₂ hq₂0 (hinj (by rw [hh, map_zero]))
  have hx : ρ q₁ / ρ (MvPowerSeries.subst (fun _ : Unit ↦ q₁) W.wSeries) =
      ρ q₂ / ρ (MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.wSeries) := by
    rw [div_eq_div_iff hw₁0 hw₂0, ← map_mul, ← map_mul]
    exact congrArg ρ (by linear_combination hqw)
  
  have hcase := (Affine.Point.X_eq_iff
    (h₁ := (chord_point_nonsingular (fracCurve W σ' KK) (W.rho_weierstrass h₁) hw₁0 hΔ))
    (h₂ := (chord_point_nonsingular (fracCurve W σ' KK) (W.rho_weierstrass h₂) hw₂0 hΔ))).mp hx
  
  have hs0 : MvPowerSeries.subst (fun _ : Unit ↦ q₂)
      (PowerSeries.invOfUnit W.uSeries 1) ≠ 0 := by
    intro hh
    have := W.single_u_mul h₂
    rw [hh, mul_zero] at this
    exact one_ne_zero this.symm
  have hi : MvPowerSeries.constantCoeff
      (MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.inverseSeries) = 0 :=
    MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_single h₂) (fun _ ↦ h₂)
      W.constantCoeff_inverseSeries
  have hi0 : MvPowerSeries.subst (fun _ : Unit ↦ q₂) W.inverseSeries ≠ 0 := by
    rw [W.single_iota_eq h₂]
    exact neg_ne_zero.mpr (mul_ne_zero hq₂0 hs0)
  rcases hcase with hc | hc
  · exact hne₁ (W.thetaPoint_inj hΔ h₁ h₂ hq₁0 hq₂0 hc)
  · have hc' : W.thetaPoint hΔ h₁ hq₁0 = -W.thetaPoint hΔ h₂ hq₂0 := hc
    rw [← W.thetaPoint_neg hΔ h₂ hq₂0 hi hi0] at hc'
    exact hne₂ (W.thetaPoint_inj hΔ h₁ hi hq₁0 hi0 hc')
end Assembly
section Universal
 
noncomputable def universal : WeierstrassCurve (MvPolynomial (Fin 5) ℤ) :=
  ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4⟩
 
theorem exists_map_universal (W : WeierstrassCurve O) :
    ∃ φ : MvPolynomial (Fin 5) ℤ →+* O, universal.map φ = W := by
  refine ⟨(MvPolynomial.aeval ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]).toRingHom, ?_⟩
  ext <;> simp [universal, WeierstrassCurve.map]
lemma universal_Δ_ne_zero : universal.Δ ≠ 0 := by
  intro h
  have h2 := congrArg (MvPolynomial.aeval (R := ℤ) ![0, 0, 0, -1, 0]).toRingHom h
  rw [map_zero, ← WeierstrassCurve.map_Δ] at h2
  norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, universal, WeierstrassCurve.map] at h2
  revert h2
  decide

lemma X_ne_X {σ'' : Type*} {O' : Type*} [CommRing O'] [Nontrivial O'] {s t : σ''}
    (h : s ≠ t) : (MvPowerSeries.X s : MvPowerSeries σ'' O') ≠ MvPowerSeries.X t := by
  classical
  intro h0
  have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single s 1)) h0
  simp [MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff, h] at h1
lemma X_ne_zero' {σ'' : Type*} {O' : Type*} [CommRing O'] [Nontrivial O'] (s : σ'') :
    (MvPowerSeries.X s : MvPowerSeries σ'' O') ≠ 0 := by
  classical
  intro h0
  have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single s 1)) h0
  simp [MvPowerSeries.coeff_X] at h1
theorem assoc_addSeries_universal :
    MvPowerSeries.subst (assocLeftFam (fun _ : Unit ↦ universal.addSeries))
      universal.addSeries =
    MvPowerSeries.subst (assocRightFam (fun _ : Unit ↦ universal.addSeries))
      universal.addSeries := by
  classical
  set KK := FractionRing (MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ))
    with hKK
  
  have hΔ : (fracCurve universal (Unit ⊕ Unit ⊕ Unit) KK).Δ ≠ 0 := by
    rw [fracCurve, WeierstrassCurve.map_Δ]
    intro h
    exact universal_Δ_ne_zero (MvPowerSeries.C_injective
      (IsFractionRing.injective (MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ))
        KK (by rw [RingHom.comp_apply] at h; simp [h])))
  
  have hc₁ : MvPowerSeries.constantCoeff (MvPowerSeries.X (Sum.inl ()) :
      MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ)) = 0 :=
    MvPowerSeries.constantCoeff_X _
  have hc₂ : MvPowerSeries.constantCoeff (MvPowerSeries.X (Sum.inr (Sum.inl ())) :
      MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ)) = 0 :=
    MvPowerSeries.constantCoeff_X _
  have hc₃ : MvPowerSeries.constantCoeff (MvPowerSeries.X (Sum.inr (Sum.inr ())) :
      MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ)) = 0 :=
    MvPowerSeries.constantCoeff_X _
  have h10 := X_ne_zero' (O' := MvPolynomial (Fin 5) ℤ) (Sum.inl () : Unit ⊕ Unit ⊕ Unit)
  have h20 := X_ne_zero' (O' := MvPolynomial (Fin 5) ℤ)
    (Sum.inr (Sum.inl ()) : Unit ⊕ Unit ⊕ Unit)
  have h30 := X_ne_zero' (O' := MvPolynomial (Fin 5) ℤ)
    (Sum.inr (Sum.inr ()) : Unit ⊕ Unit ⊕ Unit)
  
  set F₁₂ := MvPowerSeries.subst (Sum.elim (fun _ ↦ (MvPowerSeries.X (Sum.inl ()) :
      MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ)))
      (fun _ ↦ MvPowerSeries.X (Sum.inr (Sum.inl ())))) universal.addSeries with hF₁₂'
  set F₂₃ := MvPowerSeries.subst (Sum.elim (fun _ ↦ (MvPowerSeries.X (Sum.inr (Sum.inl ())) :
      MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ)))
      (fun _ ↦ MvPowerSeries.X (Sum.inr (Sum.inr ())))) universal.addSeries with hF₂₃'
  have hF₁₂c : MvPowerSeries.constantCoeff F₁₂ = 0 :=
    MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_pair hc₁ hc₂)
      (by rintro (j | j) <;> simp [MvPowerSeries.constantCoeff_X])
      universal.constantCoeff_addSeries
  have hF₂₃c : MvPowerSeries.constantCoeff F₂₃ = 0 :=
    MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_pair hc₂ hc₃)
      (by rintro (j | j) <;> simp [MvPowerSeries.constantCoeff_X])
      universal.constantCoeff_addSeries
  
  have hχ : MvPowerSeries.HasSubst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0) : Unit ⊕ Unit ⊕ Unit →
      MvPowerSeries Unit (MvPolynomial (Fin 5) ℤ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (by
      rintro (j | j)
      · exact PowerSeries.constantCoeff_X
      · simp)
  
  have hχF₁₂ : MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0)) F₁₂ = PowerSeries.X := by
    rw [hF₁₂', MvPowerSeries.subst_comp_subst_apply (hasSubst_pair hc₁ hc₂) hχ,
      show (fun s : Unit ⊕ Unit ↦ MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X :
          PowerSeries (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))
          (Sum.elim (fun _ ↦ (MvPowerSeries.X (Sum.inl ()) :
            MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ)))
            (fun _ ↦ MvPowerSeries.X (Sum.inr (Sum.inl ()))) s)) =
        (Sum.elim MvPowerSeries.X (fun _ ↦ 0) :
          Unit ⊕ Unit → MvPowerSeries Unit (MvPolynomial (Fin 5) ℤ)) from funext fun s ↦ by
        rcases s with u | u <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
          rw [MvPowerSeries.subst_X hχ] <;> rfl]
    exact universal.subst_unitR_addSeries
  have hχF₂₃ : MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0)) F₂₃ = 0 := by
    rw [hF₂₃', MvPowerSeries.subst_comp_subst_apply (hasSubst_pair hc₂ hc₃) hχ,
      show (fun s : Unit ⊕ Unit ↦ MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X :
          PowerSeries (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))
          (Sum.elim (fun _ ↦ (MvPowerSeries.X (Sum.inr (Sum.inl ())) :
            MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ)))
            (fun _ ↦ MvPowerSeries.X (Sum.inr (Sum.inr ()))) s)) =
        (0 : Unit ⊕ Unit → MvPowerSeries Unit (MvPolynomial (Fin 5) ℤ)) from funext fun s ↦ by
        rcases s with u | u <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
          rw [MvPowerSeries.subst_X hχ] <;> rfl]
    exact MvPowerSeries.subst_zero_of_constantCoeff_zero universal.constantCoeff_addSeries
  
  have hχι : ∀ q : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ),
      MvPowerSeries.constantCoeff q = 0 →
      MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
        (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0)) q = 0 →
      MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
        (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))
        (MvPowerSeries.subst (fun _ : Unit ↦ q) universal.inverseSeries) = 0 := by
    intro q hqc hq0
    rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_single hqc) hχ,
      show (fun _ : Unit ↦ MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X :
          PowerSeries (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0)) q) =
        (0 : Unit → MvPowerSeries Unit (MvPolynomial (Fin 5) ℤ)) from funext fun _ ↦ hq0]
    exact MvPowerSeries.subst_zero_of_constantCoeff_zero universal.constantCoeff_inverseSeries
  have hχu₃ : MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))
      (MvPowerSeries.X (Sum.inr (Sum.inr ())) :
        MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ)) = 0 := by
    rw [MvPowerSeries.subst_X hχ]
    rfl
  have hχu₁ : MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))
      (MvPowerSeries.X (Sum.inl ()) :
        MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ)) = PowerSeries.X := by
    rw [MvPowerSeries.subst_X hχ]
    rfl
  
  have hXPS : (PowerSeries.X : PowerSeries (MvPolynomial (Fin 5) ℤ)) ≠ 0 := by
    intro h
    have h1 := congrArg (PowerSeries.coeff 1) h
    simp at h1
  have hF₁₂0 : F₁₂ ≠ 0 := by
    intro h
    rw [h, ← MvPowerSeries.coe_substAlgHom hχ, map_zero] at hχF₁₂
    exact hXPS hχF₁₂.symm
  have hFne : universal.addSeries ≠ 0 := by
    intro h
    have h2 := universal.subst_unitR_addSeries
    rw [h, ← MvPowerSeries.coe_substAlgHom hasSubst_unitR, map_zero] at h2
    exact hXPS h2.symm
  have hF₂₃0 : F₂₃ ≠ 0 := by
    rw [hF₂₃', subst_pair_X_eq_rename]
    intro h
    refine hFne (MvPowerSeries.rename_injective (⟨Sum.elim (fun _ ↦ Sum.inr (Sum.inl ()))
      (fun _ ↦ Sum.inr (Sum.inr ())), ?_⟩ : Unit ⊕ Unit ↪ Unit ⊕ Unit ⊕ Unit) ?_)
    · rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hv
      · rfl
      · exact absurd hv (by simp)
      · exact absurd hv (by simp)
      · rfl
    · rw [map_zero]
      exact h
  
  have hne_a : F₁₂ ≠ MvPowerSeries.X (Sum.inr (Sum.inr ())) := by
    intro h
    have h2 := congrArg (MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))) h
    rw [hχF₁₂, hχu₃] at h2
    exact hXPS h2
  have hne_b : F₁₂ ≠ MvPowerSeries.subst (fun _ : Unit ↦ (MvPowerSeries.X (Sum.inr (Sum.inr ()))
      : MvPowerSeries (Unit ⊕ Unit ⊕ Unit) (MvPolynomial (Fin 5) ℤ)))
      universal.inverseSeries := by
    intro h
    have h2 := congrArg (MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))) h
    rw [hχF₁₂, hχι _ hc₃ hχu₃] at h2
    exact hXPS h2
  have hne_c : MvPowerSeries.X (Sum.inl ()) ≠ F₂₃ := by
    intro h
    have h2 := congrArg (MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))) h
    rw [hχu₁, hχF₂₃] at h2
    exact hXPS h2
  have hne_d : MvPowerSeries.X (Sum.inl ()) ≠ MvPowerSeries.subst (fun _ : Unit ↦ F₂₃)
      universal.inverseSeries := by
    intro h
    have h2 := congrArg (MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))) h
    rw [hχu₁, hχι _ hF₂₃c hχF₂₃] at h2
    exact hXPS h2
  
  have hN₁₂ := universal.X_pair_intercept_ne_zero
    (s₁ := (Sum.inl () : Unit ⊕ Unit ⊕ Unit)) (s₂ := Sum.inr (Sum.inl ())) (by simp)
  have hN₂₃ := universal.X_pair_intercept_ne_zero
    (s₁ := (Sum.inr (Sum.inl ()) : Unit ⊕ Unit ⊕ Unit)) (s₂ := Sum.inr (Sum.inr ()))
    (by simp)
  have hNL := universal.pair_intercept_ne_zero_of_ne (KK := KK) hΔ hF₁₂c hc₃ hF₁₂0 h30
    hne_a hne_b
  have hNR := universal.pair_intercept_ne_zero_of_ne (KK := KK) hΔ hc₁ hF₂₃c h10 hF₂₃0
    hne_c hne_d
  
  have hLc : MvPowerSeries.constantCoeff (MvPowerSeries.subst
      (Sum.elim (fun _ ↦ F₁₂) (fun _ ↦ MvPowerSeries.X (Sum.inr (Sum.inr ()))))
      universal.addSeries) = 0 :=
    MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_pair hF₁₂c hc₃)
      (by rintro (j | j) <;> simp [hF₁₂c, MvPowerSeries.constantCoeff_X])
      universal.constantCoeff_addSeries
  have hRc : MvPowerSeries.constantCoeff (MvPowerSeries.subst
      (Sum.elim (fun _ ↦ MvPowerSeries.X (Sum.inl ())) (fun _ ↦ F₂₃))
      universal.addSeries) = 0 :=
    MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_pair hc₁ hF₂₃c)
      (by rintro (j | j) <;> simp [hF₂₃c, MvPowerSeries.constantCoeff_X])
      universal.constantCoeff_addSeries
  have hL0 : MvPowerSeries.subst
      (Sum.elim (fun _ ↦ F₁₂) (fun _ ↦ MvPowerSeries.X (Sum.inr (Sum.inr ()))))
      universal.addSeries ≠ 0 := by
    intro h
    have h2 := congrArg (MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))) h
    rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_pair hF₁₂c hc₃) hχ,
      show (fun s : Unit ⊕ Unit ↦ MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X :
          PowerSeries (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))
          (Sum.elim (fun _ ↦ F₁₂) (fun _ ↦ MvPowerSeries.X (Sum.inr (Sum.inr ()))) s)) =
        (Sum.elim MvPowerSeries.X (fun _ ↦ 0) :
          Unit ⊕ Unit → MvPowerSeries Unit (MvPolynomial (Fin 5) ℤ)) from funext fun s ↦ by
        rcases s with u | u
        · simp only [Sum.elim_inl]
          exact hχF₁₂
        · simp only [Sum.elim_inr]
          exact hχu₃,
      universal.subst_unitR_addSeries, ← MvPowerSeries.coe_substAlgHom hχ, map_zero] at h2
    exact hXPS h2
  have hR0 : MvPowerSeries.subst
      (Sum.elim (fun _ ↦ MvPowerSeries.X (Sum.inl ())) (fun _ ↦ F₂₃))
      universal.addSeries ≠ 0 := by
    intro h
    have h2 := congrArg (MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X : PowerSeries
      (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))) h
    rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_pair hc₁ hF₂₃c) hχ,
      show (fun s : Unit ⊕ Unit ↦ MvPowerSeries.subst (Sum.elim (fun _ ↦ (PowerSeries.X :
          PowerSeries (MvPolynomial (Fin 5) ℤ))) (fun _ ↦ 0))
          (Sum.elim (fun _ ↦ MvPowerSeries.X (Sum.inl ())) (fun _ ↦ F₂₃) s)) =
        (Sum.elim MvPowerSeries.X (fun _ ↦ 0) :
          Unit ⊕ Unit → MvPowerSeries Unit (MvPolynomial (Fin 5) ℤ)) from funext fun s ↦ by
        rcases s with u | u
        · simp only [Sum.elim_inl]
          exact hχu₁
        · simp only [Sum.elim_inr]
          exact hχF₂₃,
      universal.subst_unitR_addSeries, ← MvPowerSeries.coe_substAlgHom hχ, map_zero] at h2
    exact hXPS h2
  
  have e₁₂ := universal.thetaPoint_add (KK := KK) hΔ hc₁ hc₂ h10 h20
    (X_ne_X (by simp)) hN₁₂ hF₁₂c hF₁₂0
  have e₂₃ := universal.thetaPoint_add (KK := KK) hΔ hc₂ hc₃ h20 h30
    (X_ne_X (by simp)) hN₂₃ hF₂₃c hF₂₃0
  have eL := universal.thetaPoint_add (KK := KK) hΔ hF₁₂c hc₃ hF₁₂0 h30 hne_a hNL hLc hL0
  have eR := universal.thetaPoint_add (KK := KK) hΔ hc₁ hF₂₃c h10 hF₂₃0 hne_c hNR hRc hR0
  have hpts : universal.thetaPoint hΔ hLc hL0 = universal.thetaPoint hΔ hRc hR0 := by
    rw [← eL, ← e₁₂, ← eR, ← e₂₃, add_assoc]
  have hkey := universal.thetaPoint_inj hΔ hLc hRc hL0 hR0 hpts
  exact hkey

theorem assoc_addSeries (W : WeierstrassCurve O) :
    MvPowerSeries.subst (assocLeftFam (fun _ : Unit ↦ W.addSeries)) W.addSeries =
      MvPowerSeries.subst (assocRightFam (fun _ : Unit ↦ W.addSeries)) W.addSeries := by
  obtain ⟨φ, rfl⟩ := exists_map_universal W
  have h := congrArg (MvPowerSeries.map φ) assoc_addSeries_universal
  rw [MvPowerSeries.map_subst universal.hasSubst_assocLeftFam_addSeries,
    MvPowerSeries.map_subst universal.hasSubst_assocRightFam_addSeries,
    universal.map_assocLeftFam_addSeries φ, universal.map_assocRightFam_addSeries φ,
    universal.map_addSeries φ] at h
  exact h
lemma universal_inverseSeries_ne_X :
    universal.inverseSeries ≠
      (MvPowerSeries.X () : MvPowerSeries Unit (MvPolynomial (Fin 5) ℤ)) := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  rw [show universal.inverseSeries =
      -(PowerSeries.X * PowerSeries.invOfUnit universal.uSeries 1) from rfl, map_neg,
    show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit,
    show (MvPowerSeries.X () : MvPowerSeries Unit (MvPolynomial (Fin 5) ℤ)) = PowerSeries.X
      from rfl, PowerSeries.coeff_one_X, inv_one, Units.val_one] at h1
  have h2 := congrArg (MvPolynomial.eval (0 : Fin 5 → ℤ)) h1
  rw [map_neg, map_one] at h2
  exact absurd h2 (by decide)

theorem subst_inverseSeries_addSeries (W : WeierstrassCurve O) :
    MvPowerSeries.subst
        (Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O)) fun _ ↦ W.inverseSeries)
        W.addSeries = 0 := by
  obtain ⟨φ, rfl⟩ := exists_map_universal W
  have h := congrArg (MvPowerSeries.map φ) (universal.pair_X_inverse_addSeries_eq_zero
    universal_inverseSeries_ne_X (by norm_num))
  rw [map_zero, MvPowerSeries.map_subst (hasSubst_pair (MvPowerSeries.constantCoeff_X ())
    universal.constantCoeff_inverseSeries), universal.map_addSeries φ] at h
  rw [show (fun s ↦ MvPowerSeries.map φ ((Sum.elim (fun _ ↦ (MvPowerSeries.X () :
      MvPowerSeries Unit (MvPolynomial (Fin 5) ℤ))) fun _ ↦ universal.inverseSeries) s)) =
      Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O))
        fun _ ↦ (universal.map φ).inverseSeries from funext fun s ↦ by
      rcases s with u | u
      · exact MvPowerSeries.map_X φ ()
      · exact universal.map_inverseSeries φ] at h
  exact h
end Universal
end OnLine
end Chord

noncomputable def formalGroupLaw (W : WeierstrassCurve O) : FormalGroupLaw O Unit where
  F := fun _ ↦ W.addSeries
  zero_constantCoeff := fun _ ↦ W.constantCoeff_addSeries
  add_zero' := fun _ ↦ W.subst_unitR_addSeries
  zero_add' := fun _ ↦ W.subst_unitL_addSeries
  assoc' := fun _ ↦ W.assoc_addSeries
  comm' := fun _ ↦ by
    rw [show (fun s : Unit ⊕ Unit ↦ (MvPowerSeries.X s.swap : MvPowerSeries (Unit ⊕ Unit) O))
        = (MvPowerSeries.X ∘ Sum.swap) from rfl, ← MvPowerSeries.rename_eq_subst]
    exact W.rename_swap_addSeries
end wSeries
end WeierstrassCurve
end
end

/- EllipticCurves.WeierstrassFormalGroup.Eval -/
section
section
open ChabautyColeman IsLocalRing MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
namespace WeierstrassCurve
variable {O : Type*} [CommRing O] [IsLocalRing O]
 
theorem _root_.IsLocalRing.isUnit_of_sub_one_mem_maximalIdeal {u : O}
    (h : u - 1 ∈ maximalIdeal O) : IsUnit u :=
  sub_sub_cancel 1 u ▸ isUnit_one_sub_self_of_mem_nonunits _ (by simpa using neg_mem h)
variable (W : WeierstrassCurve O)

def wPoly (t r : O) : O :=
  t ^ 3 + W.a₁ * t * r + W.a₂ * t ^ 2 * r + W.a₃ * r ^ 2 + W.a₄ * t * r ^ 2 + W.a₆ * r ^ 3

theorem eq_of_wPoly_fixed {t r r' : O} (ht : t ∈ maximalIdeal O) (hr : r ∈ maximalIdeal O)
    (hr' : r' ∈ maximalIdeal O) (h : r = W.wPoly t r) (h' : r' = W.wPoly t r') : r = r' := by
  have hm : W.a₁ * t + W.a₂ * t ^ 2 + W.a₃ * (r + r') + W.a₄ * t * (r + r') +
      W.a₆ * (r ^ 2 + r * r' + r' ^ 2) ∈ maximalIdeal O := by
    refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_
    · exact Ideal.mul_mem_left _ _ ht
    · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ ht 2 two_pos)
    · exact Ideal.mul_mem_left _ _ (add_mem hr hr')
    · exact Ideal.mul_mem_left _ _ (add_mem hr hr')
    · exact Ideal.mul_mem_left _ _ (add_mem (add_mem (Ideal.pow_mem_of_mem _ hr 2 two_pos)
        (Ideal.mul_mem_right _ _ hr)) (Ideal.pow_mem_of_mem _ hr' 2 two_pos))
  have hkey : (1 - (W.a₁ * t + W.a₂ * t ^ 2 + W.a₃ * (r + r') +
      W.a₄ * t * (r + r') + W.a₆ * (r ^ 2 + r * r' + r' ^ 2))) * (r - r') = 0 := by
    simp only [wPoly] at h h'
    linear_combination h - h'
  have hu : IsUnit (1 - (W.a₁ * t + W.a₂ * t ^ 2 + W.a₃ * (r + r') +
      W.a₄ * t * (r + r') + W.a₆ * (r ^ 2 + r * r' + r' ^ 2))) :=
    IsLocalRing.isUnit_of_sub_one_mem_maximalIdeal (by simpa using neg_mem hm)
  exact sub_eq_zero.mp (hu.mul_right_eq_zero.mp hkey)

lemma isUnit_chordCoeff {Λ : O} (hΛ : Λ ∈ maximalIdeal O) :
    IsUnit (1 + W.a₂ * Λ + W.a₄ * Λ ^ 2 + W.a₆ * Λ ^ 3) := by
  refine IsLocalRing.isUnit_of_sub_one_mem_maximalIdeal ?_
  rw [show 1 + W.a₂ * Λ + W.a₄ * Λ ^ 2 + W.a₆ * Λ ^ 3 - 1 =
    W.a₂ * Λ + W.a₄ * Λ ^ 2 + W.a₆ * Λ ^ 3 by ring]
  exact add_mem (add_mem (Ideal.mul_mem_left _ _ hΛ)
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hΛ 2 two_pos)))
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hΛ 3 (by lia)))
variable [UniformSpace O] [Fact (IsAdic (maximalIdeal O))]
omit W in
lemma hasEval_pairElim {t₁ t₂ : O} (h₁ : t₁ ∈ maximalIdeal O)
    (h₂ : t₂ ∈ maximalIdeal O) :
    MvPowerSeries.HasEval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂ : Unit ⊕ Unit → O) :=
  MvPSeries.hasEval_of_mem (by rintro (j | j) <;> assumption)
variable [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
omit W in

theorem _root_.ChabautyColeman.MvPSeries.eval_mem_maximalIdeal_pow
    {σ : Type*} [Finite σ] {z₀ : σ → O} (hz₀ : MvPowerSeries.HasEval z₀) {k : ℕ}
    (hmem : ∀ i, z₀ i ∈ maximalIdeal O ^ k) (h : MvPowerSeries σ O)
    (hcc : MvPowerSeries.constantCoeff h ∈ maximalIdeal O ^ k) :
    MvPSeries.eval z₀ h ∈ maximalIdeal O ^ k := by
  classical
  have htot := MvPSeries.hasSum_eval hz₀ h
  have hval : ∀ d : σ →₀ ℕ,
      MvPowerSeries.coeff d h * d.prod (fun s e ↦ z₀ s ^ e) ∈ maximalIdeal O ^ k := by
    intro d
    rcases eq_or_ne d 0 with rfl | hd
    · simpa using hcc
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
      rw [Finsupp.prod, ← Finset.prod_erase_mul _ _ hi]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
        (Ideal.pow_mem_of_mem _ (hmem i) _
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))))
  have hsum := tsum_mem (IsAdic.isClosed_pow (I := maximalIdeal O) Fact.out k) hval
  rwa [htot.tsum_eq] at hsum
omit W in

theorem _root_.ChabautyColeman.MvPSeries.eval_mem_maximalIdeal_pow_mul
    {σ : Type*} [Finite σ] {z₀ : σ → O} (hz₀ : MvPowerSeries.HasEval z₀) {j c : ℕ}
    (hmem : ∀ i, z₀ i ∈ maximalIdeal O ^ j) (h : MvPowerSeries σ O)
    (hcoeff : ∀ d : σ →₀ ℕ, d.degree < c → MvPowerSeries.coeff d h = 0) :
    MvPSeries.eval z₀ h ∈ maximalIdeal O ^ (c * j) := by
  classical
  have htot := MvPSeries.hasSum_eval hz₀ h
  have hval : ∀ d : σ →₀ ℕ,
      MvPowerSeries.coeff d h * d.prod (fun s e ↦ z₀ s ^ e) ∈ maximalIdeal O ^ (c * j) := by
    intro d
    rcases lt_or_ge d.degree c with hlt | hge
    · rw [hcoeff d hlt, zero_mul]
      exact zero_mem _
    
    have key : ∀ t : Finset σ, (∏ s ∈ t, z₀ s ^ d s) ∈ maximalIdeal O ^ (j * ∑ s ∈ t, d s) := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | insert s t hs ih =>
        rw [Finset.prod_insert hs, Finset.sum_insert hs, Nat.mul_add, pow_add]
        exact Ideal.mul_mem_mul (pow_mul (maximalIdeal O) j (d s) ▸
          Ideal.pow_mem_pow (hmem s) (d s)) ih
    refine Ideal.mul_mem_left _ _ (SetLike.le_def.mp
      (Ideal.pow_le_pow_right (by calc c * j ≤ d.degree * j := by gcongr
        _ = j * d.degree := mul_comm _ _)) ?_)
    have hdeg : d.degree = ∑ s ∈ d.support, d s := rfl
    rw [Finsupp.prod, hdeg]
    exact key d.support
  have hsum := tsum_mem (IsAdic.isClosed_pow (I := maximalIdeal O) Fact.out (c * j)) hval
  rwa [htot.tsum_eq] at hsum
 
noncomputable def wEval (t : O) : O := MvPSeries.eval (fun _ : Unit ↦ t) W.wSeries
 
noncomputable def vEval (t : O) : O := MvPSeries.eval (fun _ : Unit ↦ t) W.vSeries
variable {t : O} (ht : t ∈ maximalIdeal O)
include ht
theorem wEval_mem : W.wEval t ∈ maximalIdeal O :=
  MvPSeries.eval_mem_maximalIdeal (MvPSeries.hasEval_of_mem fun _ ↦ ht) (fun _ ↦ ht)
    W.wSeries (by rw [W.constantCoeff_wSeries_mv]; exact zero_mem _)
 
theorem wEval_eq : W.wEval t = W.wPoly t (W.wEval t) := by
  have hE : MvPowerSeries.HasEval fun _ : Unit ↦ t := MvPSeries.hasEval_of_mem fun _ ↦ ht
  have h := congrArg (MvPSeries.evalRingHom hE) W.wSeries_eq
  simp only [map_add, map_mul, map_pow, MvPSeries.evalRingHom_apply] at h
  rw [show (PowerSeries.C : O →+* PowerSeries O) = MvPowerSeries.C from rfl,
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl] at h
  simp only [MvPSeries.eval_C, MvPSeries.eval_X] at h
  exact h.trans (by rw [wPoly, wEval])
 
theorem wEval_eq_cube_mul : W.wEval t = t ^ 3 * W.vEval t := by
  have hE : MvPowerSeries.HasEval fun _ : Unit ↦ t := MvPSeries.hasEval_of_mem fun _ ↦ ht
  have h := congrArg (MvPSeries.evalRingHom hE) W.wSeries_eq_X_pow_three_mul
  simp only [map_mul, map_pow, MvPSeries.evalRingHom_apply,
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl,
    MvPSeries.eval_X] at h
  exact h
theorem vEval_sub_one_mem : W.vEval t - 1 ∈ maximalIdeal O := by
  have h := MvPSeries.eval_sub_constantCoeff_mem (MvPSeries.hasEval_of_mem fun _ ↦ ht)
    (fun _ ↦ ht) W.vSeries
  rwa [show MvPowerSeries.constantCoeff W.vSeries = PowerSeries.constantCoeff W.vSeries
    from rfl, W.constantCoeff_vSeries] at h
theorem isUnit_vEval : IsUnit (W.vEval t) :=
  IsLocalRing.isUnit_of_sub_one_mem_maximalIdeal (W.vEval_sub_one_mem ht)
omit ht in
theorem wEval_ne_zero [IsDomain O] (ht : t ∈ maximalIdeal O) (ht0 : t ≠ 0) :
    W.wEval t ≠ 0 := by
  rw [W.wEval_eq_cube_mul ht]
  exact mul_ne_zero (pow_ne_zero 3 ht0) (W.isUnit_vEval ht).ne_zero
omit ht
 
noncomputable def uEval (t : O) : O := MvPSeries.eval (fun _ : Unit ↦ t) W.uSeries
 
noncomputable def duEval (t : O) : O :=
  MvPSeries.eval (fun _ : Unit ↦ t) (PowerSeries.invOfUnit W.uSeries 1)
 
noncomputable def iotaEval (t : O) : O := MvPSeries.eval (fun _ : Unit ↦ t) W.inverseSeries
include ht
theorem uEval_eq : W.uEval t = 1 - W.a₁ * t - W.a₃ * W.wEval t := by
  have hE : MvPowerSeries.HasEval fun _ : Unit ↦ t := MvPSeries.hasEval_of_mem fun _ ↦ ht
  have h := congrArg (MvPSeries.evalRingHom hE) (show W.uSeries =
    1 - PowerSeries.C W.a₁ * PowerSeries.X - PowerSeries.C W.a₃ * W.wSeries from rfl)
  simp only [map_sub, map_one, map_mul, MvPSeries.evalRingHom_apply] at h
  rw [show (PowerSeries.C : O →+* PowerSeries O) = MvPowerSeries.C from rfl,
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl] at h
  simp only [MvPSeries.eval_C, MvPSeries.eval_X] at h
  exact h
theorem uEval_mul_duEval : W.uEval t * W.duEval t = 1 := by
  have hE : MvPowerSeries.HasEval fun _ : Unit ↦ t := MvPSeries.hasEval_of_mem fun _ ↦ ht
  have h := congrArg (MvPSeries.evalRingHom hE) W.mul_invOfUnit_uSeries
  simp only [map_mul, map_one, MvPSeries.evalRingHom_apply] at h
  exact h
theorem isUnit_duEval : IsUnit (W.duEval t) :=
  IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact W.uEval_mul_duEval ht)
theorem iotaEval_eq : W.iotaEval t = -(t * W.duEval t) := by
  have hE : MvPowerSeries.HasEval fun _ : Unit ↦ t := MvPSeries.hasEval_of_mem fun _ ↦ ht
  have h := congrArg (MvPSeries.evalRingHom hE) (show W.inverseSeries =
    -(PowerSeries.X * PowerSeries.invOfUnit W.uSeries 1) from rfl)
  simp only [map_neg, map_mul, MvPSeries.evalRingHom_apply] at h
  rw [show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl] at h
  simp only [MvPSeries.eval_X] at h
  exact h
theorem iotaEval_mem : W.iotaEval t ∈ maximalIdeal O :=
  MvPSeries.eval_mem_maximalIdeal (MvPSeries.hasEval_of_mem fun _ ↦ ht) (fun _ ↦ ht)
    W.inverseSeries (by
      rw [show MvPowerSeries.constantCoeff W.inverseSeries =
        PowerSeries.constantCoeff W.inverseSeries from rfl, W.constantCoeff_inverseSeries]
      exact zero_mem _)
theorem iotaEval_ne_zero [IsDomain O] (ht0 : t ≠ 0) : W.iotaEval t ≠ 0 := by
  rw [W.iotaEval_eq ht]
  exact neg_ne_zero.mpr (mul_ne_zero ht0 (W.isUnit_duEval ht).ne_zero)
 
theorem eq_two_of_iotaEval_self [NoZeroDivisors O] (ht0 : t ≠ 0) (h : t = W.iotaEval t) :
    W.a₁ * t + W.a₃ * W.wEval t = 2 := by
  have hd := W.iotaEval_eq ht
  rw [← h] at hd
  have hdu : W.duEval t = -1 := by
    have hkey : t * (1 + W.duEval t) = 0 := by linear_combination hd
    rcases mul_eq_zero.mp hkey with h' | h'
    · exact absurd h' ht0
    · linear_combination h'
  have hu1 : W.uEval t = -1 := by
    have h' := W.uEval_mul_duEval ht
    rw [hdu] at h'
    linear_combination -h'
  have h' := W.uEval_eq ht
  rw [hu1] at h'
  linear_combination h'
omit W in
 
theorem eval_subst_single {f : PowerSeries O} (hf : PowerSeries.constantCoeff f = 0)
    (g : PowerSeries O) :
    MvPSeries.eval (fun _ : Unit ↦ t) (PowerSeries.subst f g) =
      MvPSeries.eval (fun _ : Unit ↦ MvPSeries.eval (fun _ : Unit ↦ t) f) g :=
  MvPSeries.eval_subst (MvPSeries.hasEval_of_mem fun _ ↦ ht)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ hf) g
theorem wEval_iotaEval : W.wEval (W.iotaEval t) = -(W.wEval t * W.duEval t) := by
  have hE : MvPowerSeries.HasEval fun _ : Unit ↦ t := MvPSeries.hasEval_of_mem fun _ ↦ ht
  have h := congrArg (MvPSeries.evalRingHom hE) W.subst_inverseSeries_wSeries
  rw [map_neg, map_mul] at h
  simp only [MvPSeries.evalRingHom_apply] at h
  rw [eval_subst_single ht W.constantCoeff_inverseSeries] at h
  exact h
theorem iotaEval_iotaEval : W.iotaEval (W.iotaEval t) = t := by
  have hE : MvPowerSeries.HasEval fun _ : Unit ↦ t := MvPSeries.hasEval_of_mem fun _ ↦ ht
  have h := congrArg (MvPSeries.evalRingHom hE) W.subst_inverseSeries_self
  simp only [MvPSeries.evalRingHom_apply] at h
  rw [eval_subst_single ht W.constantCoeff_inverseSeries] at h
  rw [show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl,
    MvPSeries.eval_X] at h
  exact h
omit ht
 
noncomputable def slopeEval (t₁ t₂ : O) : O :=
  MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.slopeSeries
 
noncomputable def interceptEval (t₁ t₂ : O) : O :=
  MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.interceptSeries
 
noncomputable def thirdRootEval (t₁ t₂ : O) : O :=
  MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.thirdRootSeries
 
noncomputable def addEval (t₁ t₂ : O) : O :=
  MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.addSeries
variable {t₁ t₂ : O} (h₁ : t₁ ∈ maximalIdeal O) (h₂ : t₂ ∈ maximalIdeal O)
include h₁ h₂
omit W in
 
lemma eval_pair_subst_single {q : MvPowerSeries (Unit ⊕ Unit) O}
    (hq : MvPowerSeries.constantCoeff q = 0) (g : PowerSeries O) :
    MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
        (MvPowerSeries.subst (fun _ : Unit ↦ q) g) =
      MvPSeries.eval (fun _ : Unit ↦
        MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) q) g :=
  MvPSeries.eval_subst (hasEval_pairElim h₁ h₂)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ hq) g
omit W in
 
lemma eval_pair_rename (c : Unit → Unit ⊕ Unit) (g : PowerSeries O) :
    MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) (MvPowerSeries.rename c g) =
      MvPSeries.eval (fun _ : Unit ↦ Sum.elim (fun _ ↦ t₁) (fun _ ↦ t₂) (c ())) g := by
  rw [MvPowerSeries.rename_eq_subst]
  rw [MvPSeries.eval_subst (hasEval_pairElim h₁ h₂) (MvPowerSeries.HasSubst.X_comp c) g]
  congr 1
  funext s
  rw [Function.comp_apply, MvPSeries.eval_X]
 
theorem slopeEval_mul_sub :
    W.slopeEval t₁ t₂ * (t₂ - t₁) = W.wEval t₂ - W.wEval t₁ := by
  have h := congrArg (MvPSeries.evalRingHom (hasEval_pairElim h₁ h₂)) W.slopeSeries_mul_sub
  simp only [map_mul, map_sub, MvPSeries.evalRingHom_apply, MvPSeries.eval_X] at h
  rw [eval_pair_rename h₁ h₂, eval_pair_rename h₁ h₂] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  exact h
 
theorem interceptEval_eq :
    W.interceptEval t₁ t₂ = W.wEval t₁ - W.slopeEval t₁ t₂ * t₁ := by
  have h := congrArg (MvPSeries.evalRingHom (hasEval_pairElim h₁ h₂))
    (show W.interceptSeries = MvPowerSeries.rename (fun _ ↦ Sum.inl ()) W.wSeries -
      W.slopeSeries * MvPowerSeries.X (Sum.inl ()) from rfl)
  simp only [map_sub, map_mul, MvPSeries.evalRingHom_apply, MvPSeries.eval_X] at h
  rw [eval_pair_rename h₁ h₂] at h
  simp only [Sum.elim_inl] at h
  exact h
theorem slopeEval_mem : W.slopeEval t₁ t₂ ∈ maximalIdeal O :=
  MvPSeries.eval_mem_maximalIdeal (hasEval_pairElim h₁ h₂)
    (by rintro (j | j) <;> assumption) W.slopeSeries
    (by rw [show MvPowerSeries.constantCoeff W.slopeSeries = 0 from
      W.constantCoeff_slopeSeries]; exact zero_mem _)
theorem thirdRootEval_mem : W.thirdRootEval t₁ t₂ ∈ maximalIdeal O :=
  MvPSeries.eval_mem_maximalIdeal (hasEval_pairElim h₁ h₂)
    (by rintro (j | j) <;> assumption) W.thirdRootSeries
    (by rw [W.constantCoeff_thirdRootSeries]; exact zero_mem _)

theorem thirdRootEval_relation :
    (1 + W.a₂ * W.slopeEval t₁ t₂ + W.a₄ * W.slopeEval t₁ t₂ ^ 2 +
        W.a₆ * W.slopeEval t₁ t₂ ^ 3) * (W.thirdRootEval t₁ t₂ + t₁ + t₂) =
      -(W.a₁ * W.slopeEval t₁ t₂ + W.a₂ * W.interceptEval t₁ t₂ +
        W.a₃ * W.slopeEval t₁ t₂ ^ 2 +
        2 * W.a₄ * W.slopeEval t₁ t₂ * W.interceptEval t₁ t₂ +
        3 * W.a₆ * W.slopeEval t₁ t₂ ^ 2 * W.interceptEval t₁ t₂) := by
  have hE := hasEval_pairElim (t₁ := t₁) (t₂ := t₂) h₁ h₂
  have hT := congrArg (MvPSeries.evalRingHom hE) (show W.thirdRootSeries =
    -MvPowerSeries.X (Sum.inl ()) - MvPowerSeries.X (Sum.inr ()) -
      (MvPowerSeries.C W.a₁ * W.slopeSeries + MvPowerSeries.C W.a₂ * W.interceptSeries +
        MvPowerSeries.C W.a₃ * W.slopeSeries ^ 2 +
        2 * MvPowerSeries.C W.a₄ * W.slopeSeries * W.interceptSeries +
        3 * MvPowerSeries.C W.a₆ * W.slopeSeries ^ 2 * W.interceptSeries) *
      MvPowerSeries.invOfUnit (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
        MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 +
        MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) 1 from rfl)
  have hD := congrArg (MvPSeries.evalRingHom hE)
    (MvPowerSeries.mul_invOfUnit (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
      MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 +
      MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) 1
      (by simp [show MvPowerSeries.constantCoeff W.slopeSeries = 0 from
        W.constantCoeff_slopeSeries]))
  simp only [map_sub, map_neg, map_add, map_mul, map_pow, map_one, map_ofNat,
    MvPSeries.evalRingHom_apply, MvPSeries.eval_X, MvPSeries.eval_C, Sum.elim_inl,
    Sum.elim_inr] at hT hD
  simp only [show MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.slopeSeries =
      W.slopeEval t₁ t₂ from rfl,
    show MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.interceptSeries =
      W.interceptEval t₁ t₂ from rfl,
    show MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂) W.thirdRootSeries =
      W.thirdRootEval t₁ t₂ from rfl] at hT hD
  set Λ := W.slopeEval t₁ t₂
  set N := W.interceptEval t₁ t₂
  set T := W.thirdRootEval t₁ t₂
  set d := MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
    (MvPowerSeries.invOfUnit (1 + MvPowerSeries.C W.a₂ * W.slopeSeries +
      MvPowerSeries.C W.a₄ * W.slopeSeries ^ 2 +
      MvPowerSeries.C W.a₆ * W.slopeSeries ^ 3) 1)
  clear_value Λ N T d
  linear_combination (1 + W.a₂ * Λ + W.a₄ * Λ ^ 2 + W.a₆ * Λ ^ 3) * hT -
    (W.a₁ * Λ + W.a₂ * N + W.a₃ * Λ ^ 2 + 2 * W.a₄ * Λ * N + 3 * W.a₆ * Λ ^ 2 * N) * hD
 
theorem wEval_thirdRootEval [IsDomain O] :
    W.wEval (W.thirdRootEval t₁ t₂) =
      W.slopeEval t₁ t₂ * W.thirdRootEval t₁ t₂ + W.interceptEval t₁ t₂ := by
  have h := congrArg (MvPSeries.evalRingHom (hasEval_pairElim h₁ h₂))
    W.subst_thirdRootSeries_wSeries
  simp only [map_add, map_mul, MvPSeries.evalRingHom_apply] at h
  rw [eval_pair_subst_single h₁ h₂ W.constantCoeff_thirdRootSeries] at h
  exact h
 
theorem addEval_eq : W.addEval t₁ t₂ = W.iotaEval (W.thirdRootEval t₁ t₂) := by
  have h := congrArg (MvPSeries.evalRingHom (hasEval_pairElim h₁ h₂))
    (show W.addSeries =
      MvPowerSeries.subst (fun _ : Unit ↦ W.thirdRootSeries) W.inverseSeries from rfl)
  simp only [MvPSeries.evalRingHom_apply] at h
  rw [eval_pair_subst_single h₁ h₂ W.constantCoeff_thirdRootSeries] at h
  exact h
omit h₁ h₂ in

theorem addEval_sub_add_mem {j : ℕ} (hj : j ≠ 0) (h₁ : t₁ ∈ maximalIdeal O ^ j)
    (h₂ : t₂ ∈ maximalIdeal O ^ j) :
    W.addEval t₁ t₂ - (t₁ + t₂) ∈ maximalIdeal O ^ (2 * j) := by
  have h₁' : t₁ ∈ maximalIdeal O := Ideal.pow_le_self hj h₁
  have h₂' : t₂ ∈ maximalIdeal O := Ideal.pow_le_self hj h₂
  have hE := hasEval_pairElim h₁' h₂'
  have heval : W.addEval t₁ t₂ - t₁ - t₂ =
      MvPSeries.eval (Sum.elim (fun _ ↦ t₁) fun _ ↦ t₂)
        (W.addSeries - MvPowerSeries.X (Sum.inl ()) - MvPowerSeries.X (Sum.inr ())) := by
    rw [MvPSeries.eval_sub hE, MvPSeries.eval_sub hE, MvPSeries.eval_X, MvPSeries.eval_X]
    rfl
  rw [show W.addEval t₁ t₂ - (t₁ + t₂) = W.addEval t₁ t₂ - t₁ - t₂ by ring, heval]
  exact MvPSeries.eval_mem_maximalIdeal_pow_mul hE (by rintro (u | u) <;> assumption) _
    (fun d hd ↦ W.coeff_addSeries_sub_of_degree_lt hd)
 
theorem interceptEval_eq' :
    W.interceptEval t₁ t₂ = W.wEval t₂ - W.slopeEval t₁ t₂ * t₂ := by
  have h := congrArg (MvPSeries.evalRingHom (hasEval_pairElim h₁ h₂)) W.interceptSeries_eq
  simp only [map_sub, map_mul, MvPSeries.evalRingHom_apply, MvPSeries.eval_X] at h
  rw [eval_pair_rename h₁ h₂] at h
  simp only [Sum.elim_inr] at h
  exact h
omit h₁ h₂ in
@[simp]
theorem wEval_zero : W.wEval 0 = 0 := by
  rw [W.wEval_eq_cube_mul (zero_mem _)]
  ring
omit h₁ h₂ in
@[simp]
theorem iotaEval_zero : W.iotaEval 0 = 0 := by
  rw [W.iotaEval_eq (zero_mem _)]
  ring

theorem thirdRootEval_ne_zero [IsDomain O] (hx : t₁ * W.wEval t₂ ≠ t₂ * W.wEval t₁) :
    W.thirdRootEval t₁ t₂ ≠ 0 := by
  intro h
  have honl := W.wEval_thirdRootEval h₁ h₂
  rw [h, mul_zero, zero_add, W.wEval_zero] at honl
  refine hx ?_
  have hν : W.interceptEval t₁ t₂ * (t₂ - t₁) = t₂ * W.wEval t₁ - t₁ * W.wEval t₂ := by
    linear_combination t₂ * W.interceptEval_eq h₁ h₂ - t₁ * W.interceptEval_eq' h₁ h₂
  rw [← honl, zero_mul] at hν
  linear_combination hν
omit h₂ in
 
theorem addEval_iotaEval : W.addEval t₁ (W.iotaEval t₁) = 0 := by
  have hE : MvPowerSeries.HasEval fun _ : Unit ↦ t₁ := MvPSeries.hasEval_of_mem fun _ ↦ h₁
  have h := congrArg (MvPSeries.evalRingHom hE) W.subst_inverseSeries_addSeries
  rw [map_zero] at h
  simp only [MvPSeries.evalRingHom_apply] at h
  rw [MvPSeries.eval_subst hE (MvPowerSeries.hasSubst_of_constantCoeff_zero (by
    rintro (j | j)
    · exact MvPowerSeries.constantCoeff_X ()
    · exact W.constantCoeff_inverseSeries))] at h
  rw [show (fun s ↦ MvPSeries.eval (fun _ : Unit ↦ t₁)
      ((Sum.elim (fun _ ↦ (MvPowerSeries.X () : MvPowerSeries Unit O))
        fun _ ↦ W.inverseSeries) s)) =
      (Sum.elim (fun _ ↦ t₁) fun _ ↦ W.iotaEval t₁) from funext fun s ↦ by
    rcases s with u | u
    · exact MvPSeries.eval_X _ _
    · rfl] at h
  exact h
omit h₁ h₂
 
noncomputable def negPoint (z : W.formalGroupLaw.Points) : W.formalGroupLaw.Points :=
  fun _ ↦ ⟨W.iotaEval (z ()), W.iotaEval_mem (z ()).2⟩
@[simp]
theorem negPoint_apply_coe (z : W.formalGroupLaw.Points) :
    ((W.negPoint z) () : O) = W.iotaEval (z ()) := rfl
 
theorem add_apply_coe_eq_addEval (z z' : W.formalGroupLaw.Points) :
    ((z + z') () : O) = W.addEval (z ()) (z' ()) := rfl

theorem nsmul_apply_coe_eq_eval (z : W.formalGroupLaw.Points) (m : ℕ) :
    ((m • z) () : O) = MvPSeries.eval (fun _ : Unit ↦ (z () : O))
      (W.formalGroupLaw.mulSeries m) := by
  induction m with
  | zero =>
    rw [zero_smul, FormalGroupLaw.mulSeries_zero, MvPSeries.eval_zero,
      FormalGroupLaw.zero_apply_coe]
  | succ m ih =>
    have hE : MvPowerSeries.HasEval (fun _ : Unit ↦ (z () : O)) :=
      MvPSeries.hasEval_of_mem fun _ ↦ (z ()).2
    rw [succ_nsmul', add_apply_coe_eq_addEval, ih, FormalGroupLaw.mulSeries_succ,
      MvPSeries.eval_subst hE (W.formalGroupLaw.hasSubst_mulSeries_pair m), addEval]
    congr 1
    funext i
    rcases i with u | u
    · rw [Sum.elim_inl, Sum.elim_inl, MvPSeries.eval_X]
    · rw [Sum.elim_inr, Sum.elim_inr]

theorem nsmul_apply_coe_mem_and_sub_mem {z : W.formalGroupLaw.Points} {k : ℕ} (hk : k ≠ 0)
    (hz : (z () : O) ∈ maximalIdeal O ^ k) (m : ℕ) :
    ((m • z) () : O) ∈ maximalIdeal O ^ k ∧
      ((m • z) () : O) - m • (z () : O) ∈ maximalIdeal O ^ (2 * k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := W.addEval_sub_add_mem hk hz ih.1
    have hle : maximalIdeal O ^ (2 * k) ≤ maximalIdeal O ^ k :=
      Ideal.pow_le_pow_right (by lia)
    constructor
    · rw [succ_nsmul', add_apply_coe_eq_addEval]
      have h2 : W.addEval (z () : O) ((m • z) () : O) =
          ((z () : O) + ((m • z) () : O)) +
            (W.addEval (z () : O) ((m • z) () : O) - ((z () : O) + ((m • z) () : O))) := by
        ring
      rw [h2]
      exact add_mem (add_mem hz ih.1) (hle h1)
    · rw [succ_nsmul', add_apply_coe_eq_addEval, succ_nsmul']
      have h2 : W.addEval (z () : O) ((m • z) () : O) - ((z () : O) + m • (z () : O)) =
          (W.addEval (z () : O) ((m • z) () : O) - ((z () : O) + ((m • z) () : O))) +
            (((m • z) () : O) - m • (z () : O)) := by
        ring
      rw [h2]
      exact add_mem h1 ih.2
 
theorem add_negPoint (z : W.formalGroupLaw.Points) : z + W.negPoint z = 0 := by
  funext i
  refine Subtype.ext ?_
  rw [show ((z + W.negPoint z) i : O) = W.addEval (z ()) (W.iotaEval (z ())) from rfl,
    W.addEval_iotaEval (z ()).2]
  rfl
end WeierstrassCurve
end
end

/- EllipticCurves.WeierstrassFormalGroup.Foundations -/
section
section
open ChabautyColeman IsLocalRing MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
namespace WeierstrassCurve.Affine
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing WithZero
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {v : HeightOneSpectrum R} {W : Affine (v.adicCompletion K)}
  {W₀ : WeierstrassCurve (v.adicCompletionIntegers K)}
  (hW : W₀.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) = W)
  {t : v.adicCompletionIntegers K}
lemma algebraMap_eq_coe (x : v.adicCompletionIntegers K) :
    algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) x =
      (x : v.adicCompletion K) := rfl
lemma valued_coe_le_one (x : v.adicCompletionIntegers K) :
    Valued.v ((x : v.adicCompletionIntegers K) : v.adicCompletion K) ≤ 1 := x.2
 
lemma valued_coe_isUnit {a : v.adicCompletionIntegers K} (ha : IsUnit a) :
    Valued.v ((a : v.adicCompletionIntegers K) : v.adicCompletion K) = 1 :=
  (Valuation.integer.integers (Valued.v)).isUnit_iff_valuation_eq_one.mp ha
 
lemma mem_maximalIdeal_iff {x : v.adicCompletionIntegers K} :
    x ∈ maximalIdeal (v.adicCompletionIntegers K) ↔
      Valued.v ((x : v.adicCompletionIntegers K) : v.adicCompletion K) ≤ exp (-1 : ℤ) := by
  have h := mem_maximalIdeal_pow_iff (K := K) (x := x) (n := 1)
  rwa [pow_one] at h
lemma coe_wEval_ne_zero {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) (h0 : t ≠ 0) :
    ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) ≠ 0 := by
  simp only [ne_eq, ZeroMemClass.coe_eq_zero]
  exact W₀.wEval_ne_zero hm h0
lemma coe_duEval_ne_zero {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ((W₀.duEval t : v.adicCompletionIntegers K) : v.adicCompletion K) ≠ 0 := by
  simp only [ne_eq, ZeroMemClass.coe_eq_zero]
  exact (W₀.isUnit_duEval hm).ne_zero
lemma valued_lhs_eq_rhs {x y : v.adicCompletion K} (hxy : W.Equation x y) :
    Valued.v (y ^ 2 + (W.a₁ * x * y + W.a₃ * y)) =
      Valued.v (x ^ 3 + (W.a₂ * x ^ 2 + (W.a₄ * x + W.a₆))) :=
  congrArg Valued.v (by linear_combination (W.equation_iff x y).mp hxy)
lemma coe_iotaEval_eq {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ((W₀.iotaEval t : v.adicCompletionIntegers K) : v.adicCompletion K) =
      -((t : v.adicCompletion K) *
        ((W₀.duEval t : v.adicCompletionIntegers K) : v.adicCompletion K)) := by
  have h := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.iotaEval_eq hm)
  push_cast at h
  exact h
lemma coe_wEval_iotaEval {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ((W₀.wEval (W₀.iotaEval t) : v.adicCompletionIntegers K) : v.adicCompletion K) =
      -(((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.duEval t : v.adicCompletionIntegers K) : v.adicCompletion K)) := by
  have h := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.wEval_iotaEval hm)
  push_cast at h
  exact h
lemma coe_uEval_mul_duEval {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ((W₀.uEval t : v.adicCompletionIntegers K) : v.adicCompletion K) *
      ((W₀.duEval t : v.adicCompletionIntegers K) : v.adicCompletion K) = 1 := by
  have h := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.uEval_mul_duEval hm)
  push_cast at h
  exact h
section
include hW
lemma coe_a₁ : ((W₀.a₁ : v.adicCompletionIntegers K) : v.adicCompletion K) = W.a₁ := by
  rw [← hW, WeierstrassCurve.map_a₁, algebraMap_eq_coe]
lemma coe_a₂ : ((W₀.a₂ : v.adicCompletionIntegers K) : v.adicCompletion K) = W.a₂ := by
  rw [← hW, WeierstrassCurve.map_a₂, algebraMap_eq_coe]
lemma coe_a₃ : ((W₀.a₃ : v.adicCompletionIntegers K) : v.adicCompletion K) = W.a₃ := by
  rw [← hW, WeierstrassCurve.map_a₃, algebraMap_eq_coe]
lemma coe_a₄ : ((W₀.a₄ : v.adicCompletionIntegers K) : v.adicCompletion K) = W.a₄ := by
  rw [← hW, WeierstrassCurve.map_a₄, algebraMap_eq_coe]
lemma coe_a₆ : ((W₀.a₆ : v.adicCompletionIntegers K) : v.adicCompletion K) = W.a₆ := by
  rw [← hW, WeierstrassCurve.map_a₆, algebraMap_eq_coe]
lemma valued_a₁ : Valued.v W.a₁ ≤ 1 := coe_a₁ hW ▸ valued_coe_le_one W₀.a₁
lemma valued_a₂ : Valued.v W.a₂ ≤ 1 := coe_a₂ hW ▸ valued_coe_le_one W₀.a₂
lemma valued_a₃ : Valued.v W.a₃ ≤ 1 := coe_a₃ hW ▸ valued_coe_le_one W₀.a₃
lemma valued_a₄ : Valued.v W.a₄ ≤ 1 := coe_a₄ hW ▸ valued_coe_le_one W₀.a₄
lemma valued_a₆ : Valued.v W.a₆ ≤ 1 := coe_a₆ hW ▸ valued_coe_le_one W₀.a₆
 
lemma valued_rhs_eq {x : v.adicCompletion K} (hA1 : 1 < Valued.v x) :
    Valued.v (x ^ 3 + (W.a₂ * x ^ 2 + (W.a₄ * x + W.a₆))) = Valued.v x ^ 3 := by
  set A := Valued.v x
  have h1 : Valued.v (W.a₂ * x ^ 2) ≤ A ^ 2 := by
    rw [map_mul, map_pow]
    exact (mul_le_mul' (valued_a₂ hW) le_rfl).trans_eq (one_mul _)
  have h2 : Valued.v (W.a₄ * x) ≤ A ^ 2 := by
    rw [map_mul]
    exact ((mul_le_mul' (valued_a₄ hW) le_rfl).trans_eq (one_mul _)).trans
      (le_self_pow hA1.le (by lia))
  have h3 : Valued.v W.a₆ ≤ A ^ 2 :=
    (valued_a₆ hW).trans (hA1.le.trans (le_self_pow hA1.le (by lia)))
  have hlow : Valued.v (W.a₂ * x ^ 2 + (W.a₄ * x + W.a₆)) < A ^ 3 :=
    lt_of_le_of_lt ((Valued.v.map_add _ _).trans
      (max_le h1 ((Valued.v.map_add _ _).trans (max_le h2 h3))))
      (pow_lt_pow_right₀ hA1 (by lia))
  rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_pow]; exact hlow), map_pow]

lemma valued_lhs_eq {x y : v.adicCompletion K} (hAB : Valued.v x < Valued.v y)
    (hB1 : 1 < Valued.v y) :
    Valued.v (y ^ 2 + (W.a₁ * x * y + W.a₃ * y)) = Valued.v y ^ 2 := by
  set B := Valued.v y
  have h2 : Valued.v (W.a₁ * x * y) < B ^ 2 := by
    rw [map_mul, map_mul]
    calc Valued.v W.a₁ * Valued.v x * B ≤ 1 * Valued.v x * B :=
        mul_le_mul' (mul_le_mul' (valued_a₁ hW) le_rfl) le_rfl
      _ = Valued.v x * B := by rw [one_mul]
      _ < B * B := mul_lt_mul_of_pos_right hAB (zero_lt_one.trans hB1)
      _ = B ^ 2 := (sq B).symm
  have h3 : Valued.v (W.a₃ * y) < B ^ 2 := by
    rw [map_mul]
    calc Valued.v W.a₃ * B ≤ 1 * B := mul_le_mul' (valued_a₃ hW) le_rfl
      _ = B ^ 1 := by rw [one_mul, pow_one]
      _ < B ^ 2 := pow_lt_pow_right₀ hB1 (by lia)
  rw [Valuation.map_add_eq_of_lt_left _
    (by rw [map_pow]; exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt h2 h3)), map_pow]

lemma valued_lhs_le {x y : v.adicCompletion K} {C : ℤᵐ⁰} (hxC : Valued.v x ≤ C)
    (hyC : Valued.v y ≤ C) (h1C : 1 ≤ C) :
    Valued.v (y ^ 2 + (W.a₁ * x * y + W.a₃ * y)) ≤ C ^ 2 := by
  refine le_trans (Valued.v.map_add _ _) (max_le ?_ (le_trans (Valued.v.map_add _ _)
    (max_le ?_ ?_)))
  · rw [map_pow]
    exact pow_le_pow_left' hyC 2
  · rw [map_mul, map_mul]
    calc Valued.v W.a₁ * Valued.v x * Valued.v y ≤ 1 * C * C :=
        mul_le_mul' (mul_le_mul' (valued_a₁ hW) hxC) hyC
      _ = C ^ 2 := by rw [one_mul, sq]
  · rw [map_mul]
    calc Valued.v W.a₃ * Valued.v y ≤ 1 * C := mul_le_mul' (valued_a₃ hW) hyC
      _ = C := one_mul C
      _ ≤ C ^ 2 := le_self_pow h1C (by lia)

lemma valued_of_mem {x y : v.adicCompletion K} (hxy : W.Equation x y)
    (hx : exp (2 : ℤ) ≤ Valued.v x) :
    y ≠ 0 ∧ Valued.v (-x / y) ≤ exp (-1 : ℤ) ∧ Valued.v (-1 / y) ≤ exp (-1 : ℤ) := by
  have hA1 : (1 : ℤᵐ⁰) < Valued.v x :=
    lt_of_lt_of_le (by rw [← exp_zero]; exact exp_lt_exp.mpr (by lia)) hx
  have hval := valued_lhs_eq_rhs hxy
  have hRHS := valued_rhs_eq hW hA1
  
  have hBA : Valued.v x < Valued.v y := by
    by_contra hle
    push Not at hle
    have h := valued_lhs_le hW le_rfl hle hA1.le
    rw [hval, hRHS] at h
    exact absurd h (not_le.mpr (pow_lt_pow_right₀ hA1 (by lia)))
  have hB1 : (1 : ℤᵐ⁰) < Valued.v y := hA1.trans hBA
  have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hB1
  have hBA3 : Valued.v y ^ 2 = Valued.v x ^ 3 := by
    rw [← valued_lhs_eq hW hBA hB1, hval, hRHS]
  
  obtain ⟨a, ha⟩ : ∃ a : ℤ, Valued.v x = exp a :=
    ⟨_, (exp_log (zero_lt_one.trans hA1).ne').symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, Valued.v y = exp b :=
    ⟨_, (exp_log (zero_lt_one.trans hB1).ne').symm⟩
  have h2a : (2 : ℤ) ≤ a := by rwa [ha, exp_le_exp] at hx
  have h23 : 2 * b = 3 * a := by
    rw [ha, hb, ← exp_nsmul, ← exp_nsmul, exp_inj] at hBA3
    push_cast [nsmul_eq_mul] at hBA3
    exact hBA3
  refine ⟨hy0, ?_, ?_⟩
  · rw [map_div₀, Valuation.map_neg, ha, hb, ← exp_sub, exp_le_exp]
    lia
  · rw [map_div₀, Valuation.map_neg, map_one, hb, ← exp_zero, ← exp_sub, exp_le_exp]
    lia
 
lemma coe_wEval_eq {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) =
      (t : v.adicCompletion K) ^ 3 +
        W.a₁ * t * ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) +
        W.a₂ * (t : v.adicCompletion K) ^ 2 *
          ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) +
        W.a₃ * ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) ^ 2 +
        W.a₄ * t * ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) ^ 2 +
        W.a₆ * ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) ^ 3 := by
  have h := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.wEval_eq hm)
  rw [wPoly] at h
  push_cast at h
  rw [coe_a₁ hW, coe_a₂ hW, coe_a₃ hW, coe_a₄ hW, coe_a₆ hW] at h
  exact h
 
lemma coe_uEval_eq {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    ((W₀.uEval t : v.adicCompletionIntegers K) : v.adicCompletion K) =
      1 - W.a₁ * t - W.a₃ *
        ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) := by
  have h := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.uEval_eq hm)
  push_cast at h
  rw [coe_a₁ hW, coe_a₃ hW] at h
  exact h
 
lemma coe_chordCoeff_ne_zero {Λ : v.adicCompletionIntegers K}
    (hΛ : Λ ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    (1 : v.adicCompletion K) +
      W.a₂ * ((Λ : v.adicCompletionIntegers K) : v.adicCompletion K) +
      W.a₄ * ((Λ : v.adicCompletionIntegers K) : v.adicCompletion K) ^ 2 +
      W.a₆ * ((Λ : v.adicCompletionIntegers K) : v.adicCompletion K) ^ 3 ≠ 0 := by
  intro hc
  apply (W₀.isUnit_chordCoeff hΛ).ne_zero
  refine Subtype.coe_injective ?_
  push_cast
  rw [coe_a₂ hW, coe_a₄ hW, coe_a₆ hW]
  exact hc
end
 
lemma valued_iotaEval {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    Valued.v ((W₀.iotaEval t : v.adicCompletionIntegers K) : v.adicCompletion K) =
      Valued.v (t : v.adicCompletion K) := by
  rw [coe_iotaEval_eq hm, Valuation.map_neg, map_mul,
    valued_coe_isUnit (W₀.isUnit_duEval hm), mul_one]
 
lemma valued_coe_wEval {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) :
    Valued.v ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) =
      Valued.v (t : v.adicCompletion K) ^ 3 := by
  have h := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.wEval_eq_cube_mul hm)
  push_cast at h
  rw [h, map_mul, map_pow, valued_coe_isUnit (W₀.isUnit_vEval hm), mul_one]
lemma ne_of_valued_lt {a b : v.adicCompletionIntegers K}
    (h : Valued.v (a : v.adicCompletion K) < Valued.v (b : v.adicCompletion K)) : a ≠ b :=
  fun he ↦ h.ne (by rw [he])
 
lemma ne_iotaEval_self {s : v.adicCompletionIntegers K}
    (hsm : s ∈ maximalIdeal (v.adicCompletionIntegers K)) (hs0 : s ≠ 0)
    (h2 : Valued.v (s : v.adicCompletion K) <
      Valued.v ((2 : v.adicCompletionIntegers K) : v.adicCompletion K)) :
    s ≠ W₀.iotaEval s := by
  intro h
  have hws_le : Valued.v ((W₀.wEval s : v.adicCompletionIntegers K) : v.adicCompletion K) ≤
      Valued.v (s : v.adicCompletion K) := by
    rw [valued_coe_wEval hsm]
    calc Valued.v (s : v.adicCompletion K) ^ 3
        = Valued.v (s : v.adicCompletion K) * Valued.v (s : v.adicCompletion K) ^ 2 :=
          pow_succ' _ 2
      _ ≤ Valued.v (s : v.adicCompletion K) * 1 :=
          mul_le_mul' le_rfl (pow_le_one' (valued_coe_le_one s) 2)
      _ = Valued.v (s : v.adicCompletion K) := mul_one _
  have hcoe2 := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.eq_two_of_iotaEval_self hsm hs0 h)
  push_cast at hcoe2
  have hval2 : Valued.v ((2 : v.adicCompletionIntegers K) : v.adicCompletion K) ≤
      Valued.v (s : v.adicCompletion K) := by
    rw [← hcoe2]
    refine le_trans (Valued.v.map_add _ _) (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul' (valued_coe_le_one _) le_rfl).trans_eq (one_mul _)
    · rw [map_mul]
      calc Valued.v (W₀.a₃ : v.adicCompletion K) *
            Valued.v ((W₀.wEval s : v.adicCompletionIntegers K) : v.adicCompletion K)
          ≤ 1 * Valued.v (s : v.adicCompletion K) :=
            mul_le_mul' (valued_coe_le_one _) hws_le
        _ = Valued.v (s : v.adicCompletion K) := one_mul _
  exact absurd (lt_of_le_of_lt hval2 h2) (lt_irrefl _)

lemma exists_aux_param [CharZero K] {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) (h0 : t ≠ 0) :
    ∃ s : v.adicCompletionIntegers K, s ∈ maximalIdeal (v.adicCompletionIntegers K) ∧
      s ≠ 0 ∧ s ≠ t ∧ s ≠ W₀.iotaEval t ∧ s ≠ W₀.iotaEval s := by
  have hchar : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  have h20 : ((2 : v.adicCompletionIntegers K) : v.adicCompletion K) ≠ 0 := by
    exact_mod_cast (two_ne_zero : (2 : v.adicCompletion K) ≠ 0)
  
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  have hπv : Valued.v ((π : v.adicCompletionIntegers K) : v.adicCompletion K) = exp (-1) := by
    have h := v.valued_irreducible_adicCompletionIntegers hπ
    rwa [algebraMap_eq_coe] at h
  have ht0' : Valued.v (t : v.adicCompletion K) ≠ 0 := by
    simp only [ne_eq, _root_.map_eq_zero, ZeroMemClass.coe_eq_zero]
    exact h0
  obtain ⟨m, htv⟩ : ∃ m : ℤ, Valued.v (t :
      v.adicCompletion K) = exp m := ⟨_, (exp_log ht0').symm⟩
  have hm1 : m ≤ -1 := by
    have h := mem_maximalIdeal_iff.mp hm
    rwa [htv, exp_le_exp] at h
  obtain ⟨c, h2v⟩ : ∃ c : ℤ, Valued.v ((2 : v.adicCompletionIntegers K) :
      v.adicCompletion K) = exp c := ⟨_, (exp_log (by simp [h20])).symm⟩
  have hc0 : c ≤ 0 := by
    have h := valued_coe_le_one (2 : v.adicCompletionIntegers K)
    rwa [h2v, ← exp_zero, exp_le_exp] at h
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, (k : ℤ) = max (-m) (-c) + 1 :=
    ⟨(max (-m) (-c) + 1).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨s, hsdef⟩ : ∃ s : v.adicCompletionIntegers K, s = π ^ k := ⟨_, rfl⟩
  have hsv : Valued.v ((s : v.adicCompletionIntegers K) : v.adicCompletion K) =
      exp (-(k : ℤ)) := by
    rw [hsdef]
    push_cast
    rw [map_pow, hπv, ← exp_nsmul, nsmul_eq_mul]
    congr 1
    ring
  have hks : -(k : ℤ) < m := by omega
  have hkc : -(k : ℤ) < c := by omega
  have hsm : s ∈ maximalIdeal (v.adicCompletionIntegers K) :=
    mem_maximalIdeal_iff.mpr (by rw [hsv, exp_le_exp]; lia)
  have hs0 : s ≠ 0 := by
    rw [hsdef]
    exact pow_ne_zero _ hπ.ne_zero
  refine ⟨s, hsm, hs0, ?_, ?_, ?_⟩
  · exact ne_of_valued_lt (by rw [hsv, htv, exp_lt_exp]; exact hks)
  · refine ne_of_valued_lt ?_
    rw [valued_iotaEval hm, hsv, htv, exp_lt_exp]
    exact hks
  · exact ne_iotaEval_self hsm hs0 (by rw [hsv, h2v, exp_lt_exp]; exact hkc)
lemma ne_of_coe_ne {z z' : W₀.formalGroupLaw.Points}
    (h : (z () : v.adicCompletionIntegers K) ≠ (z' () : v.adicCompletionIntegers K)) :
    z ≠ z' :=
  fun h' ↦ h (congrArg (fun w ↦ (w () : v.adicCompletionIntegers K)) h')

lemma exists_aux_point [CharZero K] {z : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0) :
    ∃ u : W₀.formalGroupLaw.Points, (u () : v.adicCompletionIntegers K) ≠ 0 ∧
      u ≠ z ∧ u ≠ W₀.negPoint z ∧ W₀.negPoint u ≠ z ∧ W₀.negPoint u ≠ W₀.negPoint z ∧
      (u () : v.adicCompletionIntegers K) ≠ W₀.iotaEval (u ()) := by
  obtain ⟨s, hsm, hs0, hst, hsιt, hsιs⟩ := exists_aux_param (z ()).2 h0

  set u : W₀.formalGroupLaw.Points := fun _ ↦ ⟨s, hsm⟩
  refine ⟨u, hs0, ne_of_coe_ne hst, ne_of_coe_ne ?_, ne_of_coe_ne ?_, ne_of_coe_ne ?_, hsιs⟩
  · rw [W₀.negPoint_apply_coe]
    exact hsιt
  · rw [W₀.negPoint_apply_coe]
    exact fun h ↦ hsιt ((W₀.iotaEval_iotaEval hsm).symm.trans (congrArg _ h))
  · rw [W₀.negPoint_apply_coe, W₀.negPoint_apply_coe]
    exact fun h ↦ hst (((W₀.iotaEval_iotaEval hsm).symm.trans (congrArg _ h)).trans
      (W₀.iotaEval_iotaEval (z ()).2))
 
theorem valued_formalPoint_x
    (ht : t ∈ maximalIdeal (v.adicCompletionIntegers K)) (ht0 : t ≠ 0) :
    Valued.v ((t : v.adicCompletion K) / (W₀.wEval t : v.adicCompletion K)) =
      (Valued.v (t : v.adicCompletion K))⁻¹ ^ 2 := by
  have hvE : Valued.v ((W₀.vEval t : v.adicCompletionIntegers K) : v.adicCompletion K) = 1 :=
    valued_coe_isUnit (W₀.isUnit_vEval ht)
  have hw : ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) =
      (t : v.adicCompletion K) ^ 3 * ((W₀.vEval t : v.adicCompletionIntegers K) :
        v.adicCompletion K) := by
    rw [W₀.wEval_eq_cube_mul ht]
    push_cast
    rfl
  have ht0' : Valued.v (t : v.adicCompletion K) ≠ 0 := by
    simp only [ne_eq, _root_.map_eq_zero, ZeroMemClass.coe_eq_zero]
    exact ht0
  rw [map_div₀, hw, map_mul, map_pow, hvE, mul_one, inv_pow, pow_succ',
    div_mul_eq_div_div, div_self ht0', one_div]

lemma add_param_mem_pow {z z' : W₀.formalGroupLaw.Points} {n : ℕ}
    (hz : (z () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1))
    (hz' : (z' () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1)) :
    ((z + z') () : v.adicCompletionIntegers K) ∈
      maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) := by
  rw [W₀.add_apply_coe_eq_addEval]
  refine MvPSeries.eval_mem_maximalIdeal_pow (hasEval_pairElim (z ()).2 (z' ()).2)
    (by rintro (j | j) <;> assumption) W₀.addSeries ?_
  rw [W₀.constantCoeff_addSeries]
  exact zero_mem _
lemma param_pow_iff {t : v.adicCompletionIntegers K}
    (hm : t ∈ maximalIdeal (v.adicCompletionIntegers K)) (h0 : t ≠ 0) (n : ℕ) :
    t ∈ maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) ↔
      exp (2 * (n + 1) : ℤ) ≤ Valued.v ((t : v.adicCompletion K) /
        ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K)) := by
  rw [valued_formalPoint_x hm h0, mem_maximalIdeal_pow_iff]
  have ht0' : Valued.v (t : v.adicCompletion K) ≠ 0 := by
    simp only [ne_eq, _root_.map_eq_zero, ZeroMemClass.coe_eq_zero]
    exact h0
  obtain ⟨m, hmv⟩ : ∃ m : ℤ, Valued.v (t : v.adicCompletion K) = exp m :=
    ⟨_, (exp_log ht0').symm⟩
  rw [hmv, ← exp_neg, ← exp_nsmul, exp_le_exp, exp_le_exp, nsmul_eq_mul]
  push_cast
  constructor <;> intro h <;> lia
end WeierstrassCurve.Affine
end
end

/- EllipticCurves.WeierstrassFormalGroup.Filtration -/
section
section
open ChabautyColeman IsLocalRing MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
namespace WeierstrassCurve.Affine
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing WithZero
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {v : HeightOneSpectrum R} {W : Affine (v.adicCompletion K)}
  {W₀ : WeierstrassCurve (v.adicCompletionIntegers K)}
  (hW : W₀.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) = W)
  {t : v.adicCompletionIntegers K}
variable [W.IsElliptic]
include hW in

theorem formalPoint_nonsingular
    (ht : t ∈ maximalIdeal (v.adicCompletionIntegers K)) (ht0 : t ≠ 0) :
    W.Nonsingular ((t : v.adicCompletion K) / (W₀.wEval t : v.adicCompletion K))
      (-1 / (W₀.wEval t : v.adicCompletion K)) := by
  exact W.chord_point_nonsingular (coe_wEval_eq hW ht) (coe_wEval_ne_zero ht ht0)
    W.isUnit_Δ.ne_zero
variable [DecidableEq (v.adicCompletion K)]

noncomputable def formalPoint (z : W₀.formalGroupLaw.Points) : W.Point :=
  if h0 : (z () : v.adicCompletionIntegers K) = 0 then 0
  else .some _ _ (formalPoint_nonsingular hW (z ()).2 h0)
@[simp]
lemma formalPoint_of_param_eq_zero {z : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) = 0) : formalPoint hW z = 0 :=
  dif_pos h0
lemma formalPoint_of_param_ne_zero {z : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0) :
    formalPoint hW z = .some _ _ (formalPoint_nonsingular hW (z ()).2 h0) :=
  dif_neg h0
 
theorem formalPoint_injective : Function.Injective (formalPoint hW) := by
  intro z z' h
  have key : (z () : v.adicCompletionIntegers K) = z' () := by
    rcases eq_or_ne (z () : v.adicCompletionIntegers K) 0 with h0 | h0 <;>
      rcases eq_or_ne (z' () : v.adicCompletionIntegers K) 0 with h0' | h0'
    · rw [h0, h0']
    · rw [formalPoint_of_param_eq_zero hW h0, formalPoint_of_param_ne_zero hW h0'] at h
      exact absurd h.symm (by simp)
    · rw [formalPoint_of_param_ne_zero hW h0, formalPoint_of_param_eq_zero hW h0'] at h
      exact absurd h (by simp)
    · rw [formalPoint_of_param_ne_zero hW h0, formalPoint_of_param_ne_zero hW h0'] at h
      simp only [Point.some.injEq] at h
      obtain ⟨hX, hY⟩ := h
      have hw0 := coe_wEval_ne_zero (W₀ := W₀) (z ()).2 h0
      have hw0' := coe_wEval_ne_zero (W₀ := W₀) (z' ()).2 h0'
      have hw : ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K) =
          ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) := by
        field_simp at hY
        exact (neg_injective hY).symm
      rw [hw, div_eq_div_iff hw0' hw0'] at hX
      exact_mod_cast mul_right_cancel₀ hw0' hX
  funext i
  exact Subtype.ext key

theorem exists_formalPoint_eq_some {x y : v.adicCompletion K} (h : W.Nonsingular x y)
    (hx : exp (2 : ℤ) ≤ Valued.v x) :
    ∃ z : W₀.formalGroupLaw.Points, formalPoint hW z = .some x y h := by
  obtain ⟨hy0, hs, hr⟩ := valued_of_mem hW h.left hx
  have hexp1 : (exp (-1 : ℤ) : ℤᵐ⁰) ≤ 1 := by
    rw [← exp_zero, exp_le_exp]
    lia
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx
    simp at hx
  set t : v.adicCompletionIntegers K :=
    ⟨-x / y, by rw [mem_adicCompletionIntegers]; exact hs.trans hexp1⟩ with htdef
  set r : v.adicCompletionIntegers K :=
    ⟨-1 / y, by rw [mem_adicCompletionIntegers]; exact hr.trans hexp1⟩ with hrdef
  have htm : t ∈ maximalIdeal (v.adicCompletionIntegers K) := mem_maximalIdeal_iff.mpr hs
  have hrm : r ∈ maximalIdeal (v.adicCompletionIntegers K) := mem_maximalIdeal_iff.mpr hr
  have ht0 : t ≠ 0 := by
    intro hteq
    have h0 : (-x / y : v.adicCompletion K) = 0 := congrArg Subtype.val hteq
    rw [div_eq_zero_iff, neg_eq_zero] at h0
    exact h0.elim hx0 hy0
  
  have hfixK : (-1 / y : v.adicCompletion K) =
      (-x / y) ^ 3 + W.a₁ * (-x / y) * (-1 / y) + W.a₂ * (-x / y) ^ 2 * (-1 / y) +
        W.a₃ * (-1 / y) ^ 2 + W.a₄ * (-x / y) * (-1 / y) ^ 2 + W.a₆ * (-1 / y) ^ 3 := by
    have heq := (W.equation_iff x y).mp h.left
    field_simp
    linear_combination -heq
  have hfixO : r = W₀.wPoly t r := by
    refine Subtype.coe_injective ?_
    rw [wPoly]
    push_cast
    rw [coe_a₁ hW, coe_a₂ hW, coe_a₃ hW, coe_a₄ hW, coe_a₆ hW]
    exact hfixK
  have huniq : W₀.wEval t = r :=
    W₀.eq_of_wPoly_fixed htm (W₀.wEval_mem htm) hrm (W₀.wEval_eq htm) hfixO

  set u : W₀.formalGroupLaw.Points := fun _ ↦ ⟨t, htm⟩
  refine ⟨u, ?_⟩
  rw [formalPoint_of_param_ne_zero hW ht0]
  simp only [Point.some.injEq]
  have hrcoe : ((W₀.wEval t : v.adicCompletionIntegers K) : v.adicCompletion K) = -1 / y := by
    rw [huniq]
  constructor
  · rw [hrcoe]
    show (-x / y) / (-1 / y) = x
    field_simp
  · rw [hrcoe]
    show -1 / (-1 / y) = y
    field_simp
include hW in
 
theorem formalPoint_negPoint (z : W₀.formalGroupLaw.Points) :
    formalPoint hW (W₀.negPoint z) = -formalPoint hW z := by
  rcases eq_or_ne ((z ()) : v.adicCompletionIntegers K) 0 with h0 | h0
  · rw [formalPoint_of_param_eq_zero hW h0, formalPoint_of_param_eq_zero hW
      (by rw [W₀.negPoint_apply_coe, h0, W₀.iotaEval_zero]), neg_zero]
  · have hm := (z ()).2
    have hι0 : W₀.iotaEval (z () : v.adicCompletionIntegers K) ≠ 0 :=
      W₀.iotaEval_ne_zero hm h0
    rw [formalPoint_of_param_ne_zero hW h0,
      formalPoint_of_param_ne_zero hW (by rw [W₀.negPoint_apply_coe]; exact hι0),
      Point.neg_some]
    simp only [Point.some.injEq, W₀.negPoint_apply_coe]
    have hWT0 := coe_wEval_ne_zero (W₀ := W₀) hm h0
    have hDU0 := coe_duEval_ne_zero (W₀ := W₀) hm
    constructor
    · rw [coe_iotaEval_eq hm, coe_wEval_iotaEval hm]
      field_simp
    · rw [coe_wEval_iotaEval hm, Affine.negY]
      field_simp
      linear_combination -coe_uEval_mul_duEval hm +
        ((W₀.duEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K) *
          coe_uEval_eq hW hm
include hW in

lemma paramPoint_add {t₁ t₂ : v.adicCompletionIntegers K}
    (hm : t₁ ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hm' : t₂ ∈ maximalIdeal (v.adicCompletionIntegers K))
    (h0 : t₁ ≠ 0) (h0' : t₂ ≠ 0)
    (hx : ((t₁ : v.adicCompletion K)) *
        ((W₀.wEval t₂ : v.adicCompletionIntegers K) : v.adicCompletion K) ≠
      ((t₂ : v.adicCompletion K)) *
        ((W₀.wEval t₁ : v.adicCompletionIntegers K) : v.adicCompletion K))
    (hT0 : W₀.thirdRootEval t₁ t₂ ≠ 0)
    (hιm : W₀.iotaEval (W₀.thirdRootEval t₁ t₂) ∈ maximalIdeal (v.adicCompletionIntegers K))
    (hι0 : W₀.iotaEval (W₀.thirdRootEval t₁ t₂) ≠ 0) :
    (.some _ _ (formalPoint_nonsingular hW hm h0) : W.Point) +
        .some _ _ (formalPoint_nonsingular hW hm' h0') =
      .some _ _ (formalPoint_nonsingular hW hιm hι0) := by
  have hTm : W₀.thirdRootEval t₁ t₂ ∈ maximalIdeal (v.adicCompletionIntegers K) :=
    W₀.thirdRootEval_mem hm hm'
  
  have hslope := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.slopeEval_mul_sub hm hm')
  have hNc := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.interceptEval_eq hm hm')
  have hT₃c := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.thirdRootEval_relation hm hm')
  have hwTc := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K))
    (W₀.wEval_thirdRootEval hm hm')
  push_cast at hslope hNc hT₃c hwTc
  rw [coe_a₁ hW, coe_a₂ hW, coe_a₃ hW, coe_a₄ hW, coe_a₆ hW] at hT₃c
  have hAc := coe_chordCoeff_ne_zero hW (W₀.slopeEval_mem hm hm')
  have hw₁0 := coe_wEval_ne_zero (W₀ := W₀) hm h0
  have hw₂0 := coe_wEval_ne_zero (W₀ := W₀) hm' h0'
  have hwT0 := coe_wEval_ne_zero (W₀ := W₀) hTm hT0
  obtain ⟨h₃, hsum⟩ := W.chord_point_add (coe_wEval_eq hW hm) (coe_wEval_eq hW hm')
    hslope hNc hT₃c hwTc hAc hw₁0 hw₂0 hwT0 (sub_ne_zero.mpr hx)
    (formalPoint_nonsingular hW hm h0) (formalPoint_nonsingular hW hm' h0')
  rw [hsum]
  simp only [Point.some.injEq]
  
  have hDU0 := coe_duEval_ne_zero (W₀ := W₀) hTm
  constructor
  · rw [coe_iotaEval_eq hTm, coe_wEval_iotaEval hTm]
    field_simp
  · rw [coe_wEval_iotaEval hTm]
    field_simp
    linear_combination coe_uEval_mul_duEval hTm -
      ((W₀.duEval (W₀.thirdRootEval t₁ t₂) : v.adicCompletionIntegers K) :
        v.adicCompletion K) * coe_uEval_eq hW hTm
include hW in

lemma formalPoint_add_of_x_ne {z z' : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0)
    (h0' : (z' () : v.adicCompletionIntegers K) ≠ 0)
    (hx : ((z () : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) ≠
      ((z' () : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K)) :
    formalPoint hW (z + z') = formalPoint hW z + formalPoint hW z' := by
  have hm := (z ()).2
  have hm' := (z' ()).2
  
  have hT0 : W₀.thirdRootEval (z () : v.adicCompletionIntegers K)
      (z' () : v.adicCompletionIntegers K) ≠ 0 :=
    W₀.thirdRootEval_ne_zero hm hm' fun hc ↦ hx (by
      have := congrArg (fun a : v.adicCompletionIntegers K ↦ (a : v.adicCompletion K)) hc
      push_cast at this
      exact this)
  have hTm := W₀.thirdRootEval_mem hm hm'
  have hιm : W₀.iotaEval (W₀.thirdRootEval (z () : v.adicCompletionIntegers K)
      (z' () : v.adicCompletionIntegers K)) ∈ maximalIdeal (v.adicCompletionIntegers K) :=
    W₀.iotaEval_mem hTm
  have hι0 : W₀.iotaEval (W₀.thirdRootEval (z () : v.adicCompletionIntegers K)
      (z' () : v.adicCompletionIntegers K)) ≠ 0 := W₀.iotaEval_ne_zero hTm hT0
  have hpcoe : ((z + z') () : v.adicCompletionIntegers K) =
      W₀.iotaEval (W₀.thirdRootEval (z () : v.adicCompletionIntegers K)
        (z' () : v.adicCompletionIntegers K)) := by
    rw [W₀.add_apply_coe_eq_addEval, W₀.addEval_eq hm hm']
  have hp0 : ((z + z') () : v.adicCompletionIntegers K) ≠ 0 := by
    rw [hpcoe]
    exact hι0
  rw [formalPoint_of_param_ne_zero hW h0, formalPoint_of_param_ne_zero hW h0',
    formalPoint_of_param_ne_zero hW hp0,
    paramPoint_add hW hm hm' h0 h0' hx hT0 hιm hι0]
  simp only [hpcoe]
include hW in

lemma eq_or_eq_negPoint_of_x_cond {z z' : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0)
    (h0' : (z' () : v.adicCompletionIntegers K) ≠ 0)
    (hx : ((z () : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) =
      ((z' () : v.adicCompletionIntegers K) : v.adicCompletion K) *
        ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K)) :
    z' = z ∨ z' = W₀.negPoint z := by
  have hm := (z ()).2
  have hm' := (z' ()).2
  have hWT0 := coe_wEval_ne_zero (W₀ := W₀) hm h0
  have hWT0' := coe_wEval_ne_zero (W₀ := W₀) hm' h0'
  have hns := formalPoint_nonsingular hW hm h0
  have hns' := formalPoint_nonsingular hW hm' h0'
  have hxeq : ((z' () : v.adicCompletionIntegers K) : v.adicCompletion K) /
      ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) =
      ((z () : v.adicCompletionIntegers K) : v.adicCompletion K) /
        ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K) := by
    rw [div_eq_div_iff hWT0' hWT0]
    linear_combination -hx
  rcases W.Y_eq_of_X_eq hns'.left hns.left hxeq with hy | hy
  · left
    refine formalPoint_injective hW ?_
    rw [formalPoint_of_param_ne_zero hW h0', formalPoint_of_param_ne_zero hW h0]
    simp only [Point.some.injEq]
    exact ⟨hxeq, hy⟩
  · right
    refine formalPoint_injective hW ?_
    rw [formalPoint_negPoint hW, formalPoint_of_param_ne_zero hW h0',
      formalPoint_of_param_ne_zero hW h0, Point.neg_some]
    simp only [Point.some.injEq]
    exact ⟨hxeq, hy⟩
include hW in

lemma formalPoint_add_of_ne {z z' : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0)
    (h0' : (z' () : v.adicCompletionIntegers K) ≠ 0)
    (hne : z' ≠ z) (hnneg : z' ≠ W₀.negPoint z) :
    formalPoint hW (z + z') = formalPoint hW z + formalPoint hW z' := by
  refine formalPoint_add_of_x_ne hW h0 h0' fun hx ↦ ?_
  rcases eq_or_eq_negPoint_of_x_cond hW h0 h0' hx with h | h
  · exact hne h
  · exact hnneg h
include hW in

lemma add_param_ne_zero {z w : W₀.formalGroupLaw.Points}
    (hc : formalPoint hW (z + w) = formalPoint hW z + formalPoint hW w)
    (hne : w ≠ W₀.negPoint z) :
    ((z + w) () : v.adicCompletionIntegers K) ≠ 0 := by
  intro h
  rw [formalPoint_of_param_eq_zero hW h] at hc
  refine hne (formalPoint_injective hW ?_)
  rw [formalPoint_negPoint hW]
  exact eq_neg_of_add_eq_zero_right hc.symm
variable [CharZero K]
include hW in

lemma formalPoint_add_self {z : W₀.formalGroupLaw.Points}
    (h0 : (z () : v.adicCompletionIntegers K) ≠ 0)
    (h2t : (z () : v.adicCompletionIntegers K) ≠ W₀.iotaEval (z ())) :
    formalPoint hW (z + z) = formalPoint hW z + formalPoint hW z := by
  obtain ⟨u, hu0, hune, hunneg, hnune, hnunneg, huιu⟩ := exists_aux_point h0
  have hnu0 : ((W₀.negPoint u) () : v.adicCompletionIntegers K) ≠ 0 := by
    rw [W₀.negPoint_apply_coe]
    exact W₀.iotaEval_ne_zero (u ()).2 hu0
  have c1 : formalPoint hW (z + u) = formalPoint hW z + formalPoint hW u :=
    formalPoint_add_of_ne hW h0 hu0 hune hunneg
  have c2 : formalPoint hW (z + W₀.negPoint u) =
      formalPoint hW z + formalPoint hW (W₀.negPoint u) :=
    formalPoint_add_of_ne hW h0 hnu0 hnune hnunneg
  have hcne : z + W₀.negPoint u ≠ z + u := by
    intro h
    have h' := congrArg (formalPoint hW) h
    rw [c1, c2] at h'
    have h3 := congrArg (fun w ↦ (w () : v.adicCompletionIntegers K))
      (formalPoint_injective hW (add_left_cancel h'))
    rw [W₀.negPoint_apply_coe] at h3
    exact huιu h3.symm
  have hcnneg : z + W₀.negPoint u ≠ W₀.negPoint (z + u) := by
    intro h
    have h' := congrArg (formalPoint hW) h
    simp only [c1, c2, formalPoint_negPoint hW, neg_add] at h'
    have h'' := add_right_cancel h'
    rw [← formalPoint_negPoint hW] at h''
    exact h2t (congrArg (fun w ↦ (w () : v.adicCompletionIntegers K))
      (formalPoint_injective hW h''))
  have c3 : formalPoint hW ((z + u) + (z + W₀.negPoint u)) =
      formalPoint hW (z + u) + formalPoint hW (z + W₀.negPoint u) :=
    formalPoint_add_of_ne hW (add_param_ne_zero hW c1 hunneg)
      (add_param_ne_zero hW c2 hnunneg) hcne hcnneg
  have hkey : (z + u) + (z + W₀.negPoint u) = z + z := by
    rw [add_add_add_comm, W₀.add_negPoint, add_zero]
  rw [← hkey, c3, c1, c2, formalPoint_negPoint hW]
  abel
include hW in
 
theorem formalPoint_add (z z' : W₀.formalGroupLaw.Points) :
    formalPoint hW (z + z') = formalPoint hW z + formalPoint hW z' := by
  rcases eq_or_ne (z () : v.adicCompletionIntegers K) 0 with h0 | h0
  · have hz : z = 0 := funext fun _ ↦ Subtype.ext h0
    rw [hz, zero_add, formalPoint_of_param_eq_zero hW (z := 0) (by simp), zero_add]
  rcases eq_or_ne (z' () : v.adicCompletionIntegers K) 0 with h0' | h0'
  · have hz' : z' = 0 := funext fun _ ↦ Subtype.ext h0'
    rw [hz', add_zero, formalPoint_of_param_eq_zero hW (z := 0) (by simp), add_zero]
  rcases eq_or_ne (z' () : v.adicCompletionIntegers K) (W₀.iotaEval (z ())) with hinv | hinv
  · have hz' : z' = W₀.negPoint z := funext fun _ ↦ Subtype.ext hinv
    rw [hz', W₀.add_negPoint, formalPoint_of_param_eq_zero hW (z := 0) (by simp),
      formalPoint_negPoint hW, add_neg_cancel]
  rcases eq_or_ne (z' () : v.adicCompletionIntegers K) (z () : v.adicCompletionIntegers K)
    with heqp | hnep
  · have hz' : z' = z := funext fun _ ↦ Subtype.ext heqp
    rw [hz']
    exact formalPoint_add_self hW h0 fun h ↦ hinv (heqp.trans h)
  · exact formalPoint_add_of_ne hW h0 h0'
      (fun h ↦ hnep (congrArg (fun w ↦ (w () : v.adicCompletionIntegers K)) h))
      (fun h ↦ hinv (congrArg (fun w ↦ (w () : v.adicCompletionIntegers K)) h))

def filtration (hW : W₀.map (algebraMap (v.adicCompletionIntegers K)
    (v.adicCompletion K)) = W) (n : ℕ) : AddSubgroup W.Point where
  carrier := {P | match P with
    | .zero => True
    | .some x _ _ => exp (2 * (n + 1) : ℤ) ≤ Valued.v x}
  zero_mem' := trivial
  neg_mem' {P} hP := by
    match P with
    | .zero => exact hP
    | .some x y h => rw [Set.mem_ofPred_eq, Point.neg_some]; exact hP
  add_mem' {P Q} hP hQ := by
    match P, Q with
    | .zero, Q =>
      rw [show (Point.zero : W.Point) = 0 from rfl, zero_add]
      exact hQ
    | .some x₁ y₁ h₁, .zero =>
      rw [show (Point.zero : W.Point) = 0 from rfl, add_zero]
      exact hP
    | .some x₁ y₁ h₁, .some x₂ y₂ h₂ =>
      rw [Set.mem_ofPred_eq] at hP hQ
      obtain ⟨z, hz⟩ := exists_formalPoint_eq_some hW h₁
        (le_trans (exp_le_exp.mpr (by lia)) hP)
      obtain ⟨z', hz'⟩ := exists_formalPoint_eq_some hW h₂
        (le_trans (exp_le_exp.mpr (by lia)) hQ)
      have h0 : (z () : v.adicCompletionIntegers K) ≠ 0 := by
        intro h
        rw [formalPoint_of_param_eq_zero hW h] at hz
        exact absurd hz (by simp)
      have h0' : (z' () : v.adicCompletionIntegers K) ≠ 0 := by
        intro h
        rw [formalPoint_of_param_eq_zero hW h] at hz'
        exact absurd hz' (by simp)
      have hx₁ : ((z () : v.adicCompletionIntegers K) : v.adicCompletion K) /
          ((W₀.wEval (z ()) : v.adicCompletionIntegers K) : v.adicCompletion K) = x₁ := by
        have hz2 := hz
        rw [formalPoint_of_param_ne_zero hW h0] at hz2
        simp only [Point.some.injEq] at hz2
        exact hz2.1
      have hx₂ : ((z' () : v.adicCompletionIntegers K) : v.adicCompletion K) /
          ((W₀.wEval (z' ()) : v.adicCompletionIntegers K) : v.adicCompletion K) = x₂ := by
        have hz2 := hz'
        rw [formalPoint_of_param_ne_zero hW h0'] at hz2
        simp only [Point.some.injEq] at hz2
        exact hz2.1
      have hzm : (z () : v.adicCompletionIntegers K) ∈
          maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) :=
        (param_pow_iff (z ()).2 h0 n).mpr (by rw [hx₁]; exact hP)
      have hzm' : (z' () : v.adicCompletionIntegers K) ∈
          maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) :=
        (param_pow_iff (z' ()).2 h0' n).mpr (by rw [hx₂]; exact hQ)
      have hsum : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = formalPoint hW (z + z') := by
        rw [formalPoint_add hW, hz, hz']
      have hsm := add_param_mem_pow hzm hzm'
      rcases eq_or_ne (((z + z') ()) : v.adicCompletionIntegers K) 0 with hs0 | hs0
      · rw [Set.mem_ofPred_eq, hsum, formalPoint_of_param_eq_zero hW hs0]
        trivial
      · rw [Set.mem_ofPred_eq, hsum, formalPoint_of_param_ne_zero hW hs0]
        exact (param_pow_iff ((z + z') ()).2 hs0 n).mp hsm
variable {hW : W₀.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) = W}
  {n : ℕ}
@[simp]
lemma some_mem_filtration {x y : v.adicCompletion K} {h : W.Nonsingular x y} :
    (.some x y h : W.Point) ∈ filtration hW n ↔ exp (2 * (n + 1) : ℤ) ≤ Valued.v x := Iff.rfl

theorem mem_pow_iff_formalPoint_mem_filtration (z : W₀.formalGroupLaw.Points) (n : ℕ) :
    (z () : v.adicCompletionIntegers K) ∈
        maximalIdeal (v.adicCompletionIntegers K) ^ (n + 1) ↔
      formalPoint hW z ∈ filtration hW n := by
  rcases eq_or_ne (z () : v.adicCompletionIntegers K) 0 with h0 | h0
  · simp [h0]
  · rw [formalPoint_of_param_ne_zero hW h0, some_mem_filtration]
    exact param_pow_iff (z ()).2 h0 n

theorem formalPoint_surjective {P : W.Point} (hP : P ∈ filtration hW 0) :
    ∃ z : W₀.formalGroupLaw.Points, formalPoint hW z = P := by
  match P with
  | .zero => exact ⟨0, formalPoint_of_param_eq_zero hW (z := 0) (by simp)⟩
  | .some x y h =>
    rw [some_mem_filtration] at hP
    exact exists_formalPoint_eq_some hW h (le_trans (exp_le_exp.mpr (by lia)) hP)
variable [Finite (R ⧸ v.asIdeal)]
end WeierstrassCurve.Affine
namespace WeierstrassCurve.Affine
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R) [DecidableEq (v.adicCompletion K)] [CharZero K]
  [Finite (R ⧸ v.asIdeal)] (W : Affine (v.adicCompletion K)) [W.IsElliptic]
end WeierstrassCurve.Affine
end
end

/- TunnellChordDifferential -/
section
namespace TunnellChordDifferential
open MvPowerSeries ChabautyColeman
open scoped PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O]
abbrev B (O : Type*) [CommRing O] := MvPowerSeries (Unit ⊕ Unit) O
noncomputable abbrev T : B O := X (Sum.inl ())
noncomputable abbrev Y : B O := X (Sum.inr ())
noncomputable def ev : B O →ₐ[O] O⟦X⟧ :=
  substAlgHom (FormalGroupLaw.hasSubst_unitR (ι:=Unit) (O:=O))
lemma ev_T : ev (T : B O) = PowerSeries.X :=
by rw [ev,coe_substAlgHom,subst_X FormalGroupLaw.hasSubst_unitR]; rfl
lemma ev_Y : ev (Y : B O) = 0 :=
by rw [ev,coe_substAlgHom,subst_X FormalGroupLaw.hasSubst_unitR]; rfl
lemma ev_C (a : O) : ev (MvPowerSeries.C a : B O) = PowerSeries.C a :=
  ev.commutes a
lemma ev_left (f:O⟦X⟧) :
    ev (rename (fun _:Unit=>Sum.inl ()) f) = f := by
  rw [ev,coe_substAlgHom]
  rw [rename_eq_subst,subst_comp_subst_apply (.X_comp _) FormalGroupLaw.hasSubst_unitR]
  have hh : (fun u:Unit => subst
      (Sum.elim MvPowerSeries.X (fun _=>0) : Unit ⊕ Unit → O⟦X⟧)
      ((MvPowerSeries.X ∘ fun _:Unit=>Sum.inl () : Unit → B O) u)) = MvPowerSeries.X := by
    funext u
    rw [Function.comp_apply, subst_X FormalGroupLaw.hasSubst_unitR]
    rfl
  rw [hh, ← map_algebraMap_eq_subst_X, Algebra.algebraMap_self, map_id]
  rfl
lemma chord_specialization (n:O) :
    let W := TunnellCoates.E n
    let L := ev W.slopeSeries
    let A := PowerSeries.C (-n^2)
    let M := W.formalGroupLaw.diffMatrix () ()
    L = PowerSeries.X^2*(1 + A*L^2) ∧
      M*(1 + A*L^2) = 1 - A*L^2 := by
  let W := TunnellCoates.E n
  let A : B O := C (-n^2)
  let Λ := W.slopeSeries
  let N := W.interceptSeries
  let F := W.addSeries
  let V := 1 + A*Λ^2
  let d := pderiv O (Sum.inr () : Unit ⊕ Unit)
  have hT : d (T : B O) = 0 := pderiv_X_of_ne (by decide)
  have hY : d (Y : B O) = 1 := pderiv_X_self
  have hA : d A = 0 := pderiv_C
  have heF : ev F = PowerSeries.X := by rw [ev,coe_substAlgHom]; exact W.subst_unitR_addSeries
  have hYw :
      rename (fun _:Unit => Sum.inr ()) W.wSeries =
        Y ^ 3 * rename (fun _:Unit => Sum.inr ()) W.vSeries := by
    rw [W.wSeries_eq_X_pow_three_mul, map_mul, map_pow]
    change _ = _
    rw [show (PowerSeries.X : O⟦X⟧) = MvPowerSeries.X () from rfl,rename_X]
  have hN : N = Y^3 * rename (fun _:Unit => Sum.inr ()) W.vSeries - Λ*Y :=
    W.interceptSeries_eq.trans (by rw [hYw])
  have heN : ev N = 0 := by simp [hN,ev_Y]
  have hdN : ev (d N) = -ev Λ := by
    rw [hN,map_sub,Derivation.leibniz,Derivation.leibniz,Derivation.leibniz_pow,
      hY]
    simp [ev_Y,smul_eq_mul]
  have hL : PowerSeries.X * ev Λ = W.wSeries := by
    have eqN : N = rename (fun _:Unit=>Sum.inl ()) W.wSeries - Λ*T := rfl
    have eq := congrArg ev eqN
    rw [heN,map_sub,map_mul,ev_left,ev_T] at eq
    linear_combination eq
  have hfix : ev Λ = PowerSeries.X^2*(1+PowerSeries.C (-n^2)*(ev Λ)^2) := by
    apply PowerSeries.X_mul_cancel
    rw [hL]
    conv_lhs => rw [W.wSeries_eq]
    rw [← hL]
    simp only [W,TunnellCoates.E,map_zero,zero_mul,zero_add,add_zero]
    ring
  have hu : W.uSeries = 1 := by simp [W,WeierstrassCurve.uSeries,TunnellCoates.E]
  have hi : W.inverseSeries = -PowerSeries.X := by
    have huu := W.mul_invOfUnit_uSeries
    rw [hu,one_mul] at huu
    simp [WeierstrassCurve.inverseSeries,hu,huu]
  have hF : F = -W.thirdRootSeries := by
    change MvPowerSeries.subst (fun _:Unit=> W.thirdRootSeries) W.inverseSeries = _
    rw [hi, ← coe_substAlgHom W.hasSubst_thirdRootSeries,map_neg]
    rw [coe_substAlgHom]
    change -MvPowerSeries.subst (fun _:Unit=>W.thirdRootSeries) (MvPowerSeries.X ()) = _
    rw [subst_X W.hasSubst_thirdRootSeries]
  have hV : V * invOfUnit V 1 = 1 := MvPowerSeries.mul_invOfUnit _ _ (by
    simp [V,A,Λ])
  have hFV : (F-T-Y)*V = 2*A*Λ*N := by
    rw [hF,WeierstrassCurve.thirdRootSeries]
    change _ = _
    simp only [W,TunnellCoates.E,map_zero,zero_mul,mul_zero,add_zero,zero_add] at *
    change (-(-T-Y-(2*A*Λ*N)*invOfUnit V 1)-T-Y)*V = _
    linear_combination 2*A*Λ*N*hV
  have htwo : d (2:B O) = 0 := d.map_natCast 2
  have hdFV := congrArg (fun z : B O => ev (d z)) hFV
  simp only [map_sub, Derivation.leibniz,  hA,hT,hY,
    htwo, smul_eq_mul,map_mul,map_add,map_zero,map_one,heF,ev_T,ev_Y,
    hdN,heN,sub_zero,sub_self,zero_mul,mul_zero,add_zero,zero_add] at hdFV
  have hM : W.formalGroupLaw.diffMatrix () () = ev (d F) := by rw [ev,coe_substAlgHom]; rfl
  refine ⟨hfix,?_⟩
  change W.formalGroupLaw.diffMatrix () () * (1+PowerSeries.C (-n^2)*(ev Λ)^2) = _
  rw [hM]
  have heV : ev V = 1 + PowerSeries.C (-n^2)*(ev Λ)^2 := by simp [V,A,ev_C]
  rw [heV, show ev A = PowerSeries.C (-n^2) from ev_C _] at hdFV
  rw [map_ofNat] at hdFV
  linear_combination hdFV

theorem differential_square (n:O) :
    let D := (TunnellCoates.E n).formalGroupLaw.diffMatrix⁻¹ () ()
    D^2 * (1 + PowerSeries.C (4*n^2) * PowerSeries.X^4) = 1 := by
  let W := TunnellCoates.E n
  let L := ev W.slopeSeries
  let A := PowerSeries.C (-n^2)
  let M := W.formalGroupLaw.diffMatrix () ()
  let D := W.formalGroupLaw.diffMatrix⁻¹ () ()
  let V := 1+A*L^2
  obtain ⟨hl,hm⟩ := chord_specialization n
  change L = PowerSeries.X^2 * V at hl
  change M*V = 1-A*L^2 at hm
  have hL0 : PowerSeries.constantCoeff L=0 := by
    simpa using congrArg PowerSeries.constantCoeff hl
  have hV0 : V ≠ 0 := by
    intro hz
    have hh := congrArg PowerSeries.constantCoeff hz
    simp [V,hL0] at hh
  have hM : M^2=1-4*A*PowerSeries.X^4 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hV0)
    calc
      M^2 * V^2 = (1-A*L^2)^2 := by rw [← mul_pow,hm]
      _ = V^2-4*A*L^2 := by dsimp [V]; ring
      _ = _ := by conv_lhs => arg 2; rw [hl]
                  ring
  have hMD : M*D=1 := by
    have hh := congrArg (fun m => m () ()) (Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp W.formalGroupLaw.isUnit_diffMatrix))
    simpa [M,D,Matrix.mul_apply] using hh
  have hA : -4*A=PowerSeries.C (4*n^2) := by simp [A,map_mul,map_ofNat]
  change D^2 * (1+PowerSeries.C (4*n^2)*PowerSeries.X^4)=1
  rw [←hA,show 1+(-4*A)*PowerSeries.X^4=1-4*A*PowerSeries.X^4 by ring, ←hM,
    ←mul_pow,mul_comm D M,hMD,one_pow]
end TunnellChordDifferential
end

/- TunnellEisensteinRoot -/
section
namespace TunnellEisensteinRoot
open Polynomial IsLocalRing Finset
variable {A B:Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]

theorem root_relation (f:A→+*B) [IsLocalHom f] {π:A}
    (hπ : maximalIdeal A = Ideal.span {π}) {P:A[X]} (hm:P.Monic)
    (he : P.IsEisensteinAt (maximalIdeal A)) (hd:0<P.natDegree)
    (t:B) (ht:P.eval₂ f t=0) :
    t ∈ maximalIdeal B ∧ ∃ (a:Aˣ) (u:Bˣ), P.coeff 0=π*a ∧
      t^P.natDegree=f π*u ∧ residue B (u:B) = -residue B (f (a:A)) := by
  classical
  have hπmem : π ∈ maximalIdeal A := hπ ▸ Ideal.mem_span_singleton_self π
  have hcoeff : ∀ j < P.natDegree, π ∣ P.coeff j := by
    intro j hj
    apply Ideal.mem_span_singleton.mp
    rw [←hπ]; exact he.mem hj
  choose! q hq using hcoeff
  have hq0 : IsUnit (q 0) := by
    by_contra hnon
    have hm₀ : q 0 ∈ maximalIdeal A := hnon
    exact he.notMem (by rw [hq 0 hd,pow_two]; exact Ideal.mul_mem_mul hπmem hm₀)
  let v := -(∑ j ∈ range P.natDegree, f (q j)*t^j)
  have hr : t^P.natDegree = f π * v := by
    rw [eval₂_eq_sum_range,sum_range_succ,hm.coeff_natDegree,map_one,one_mul] at ht
    have hl : (∑ j ∈ range P.natDegree, f (P.coeff j)*t^j) =
        f π * (∑ j ∈ range P.natDegree, f (q j)*t^j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [hq j (mem_range.mp hj),map_mul,mul_assoc]
    rw [hl] at ht
    dsimp [v]
    linear_combination ht
  have htmem : t ∈ maximalIdeal B := by
    apply (inferInstance : (maximalIdeal B).IsPrime).mem_of_pow_mem P.natDegree
    rw [hr]
    exact Ideal.mul_mem_right _ _ (map_nonunit f π hπmem)
  have hr₀ : residue B v = -residue B (f (q 0)) := by
    dsimp [v]
    rw [map_neg,map_sum]
    congr 1
    rw [sum_eq_single 0]
    · simp
    · intro j hj hj₀
      rw [map_mul,map_pow,(residue_eq_zero_iff _).mpr htmem,zero_pow hj₀,mul_zero]
    · simp [hd]
  have hvunit : IsUnit v := by
    rw [← isUnit_map_iff (residue B) v, isUnit_iff_ne_zero,hr₀]
    exact neg_ne_zero.mpr (((hq0.map f).map (residue B)).ne_zero)
  exact ⟨htmem,hq0.unit,hvunit.unit,by simpa using hq 0 hd,by simpa using hr,
    by simpa using hr₀⟩
end TunnellEisensteinRoot
end

/- TunnellFormalEisenstein -/
section
namespace TunnellFormalEisenstein
open IsLocalRing
open scoped PowerSeries Polynomial
variable {O : Type*} [CommRing O] [IsLocalRing O]
  [IsAdicComplete (maximalIdeal O) O]

theorem prepare (g : O⟦X⟧) {d : ℕ}
    (h₀ : PowerSeries.constantCoeff g ∉ maximalIdeal O ^ 2)
    (hbelow : ∀ j < d, PowerSeries.coeff j g ∈ maximalIdeal O)
    (hd : PowerSeries.coeff d g ∉ maximalIdeal O) :
    ∃ (P : O[X]) (U : O⟦X⟧), g.IsWeierstrassFactorization P U ∧
      P.natDegree = d ∧ P.IsEisensteinAt (maximalIdeal O) := by
  have horder : (g.map (residue O)).order = d := by
    apply PowerSeries.order_eq_nat.mpr
    simpa only [Ne, PowerSeries.coeff_map, residue_eq_zero_iff] using And.intro hd hbelow
  have hne : g.map (residue O) ≠ 0 := by
    intro he
    simp [he] at horder
  obtain ⟨P,U,hPU⟩ := PowerSeries.exists_isWeierstrassFactorization hne
  refine ⟨P,U,hPU, by simp [hPU.natDegree_eq_toNat_order_map,horder], ?_⟩
  apply hPU.isDistinguishedAt.monic.isEisensteinAt_of_mem_of_notMem
    (Ideal.IsMaximal.ne_top inferInstance) hPU.isDistinguishedAt.mem
  intro h
  apply h₀
  rw [hPU.eq_mul,map_mul]
  exact Ideal.mul_mem_right _ _ (by simpa using h)
end TunnellFormalEisenstein
end

/- TunnellFormalJet -/
section
namespace TunnellFormalJet
open PowerSeries
variable {O k : Type*} [CommRing O] [IsDomain O] [CharZero O] [CommRing k]

theorem invariant_coefficient (ρ : O →+* k) {p : ℕ} (hp : 0 < p)
    (F D : O⟦X⟧) (hF : constantCoeff F = 0) (hD : constantCoeff D = 1)
    (hbelow : ∀ j < p, ρ (coeff j F) = 0)
    (heq : D.subst F * derivative O F = C (p : O) * D) :
    ρ (coeff p F) = ρ (coeff (p-1) D) := by
  have hsub : HasSubst F := .of_constantCoeff_zero' hF
  let B := (mk (fun j => coeff (j+1) D)).subst F
  have hsplit : D.subst F = F * B + 1 := by
    have hx := congrArg (subst (R := O) F) (eq_X_mul_shift_add_const D)
    rw [subst_add hsub, subst_mul hsub, subst_X hsub, subst_C, hD, map_one] at hx
    exact hx
  have hu : IsUnit (D.subst F : O⟦X⟧) := by
    rw [isUnit_iff_constantCoeff,hsplit,map_add,map_mul,hF]
    simp
  obtain ⟨V₀,hV₀⟩ := hu.exists_left_inv
  let V := V₀ * D
  have hder : derivative O F = C (p : O) * V := by
    calc
      _ = (V₀ * D.subst F) * derivative O F := by rw [hV₀,one_mul]
      _ = _ := by rw [mul_assoc,heq]; dsimp [V]; ring
  have hprod : D.subst F * V = D := by
    dsimp [V]
    rw [← mul_assoc,mul_comm (D.subst F),hV₀,one_mul]
  have hdiff : D - V = F * (B * V) := by rw [← hprod, hsplit]; ring
  have hdiv : X^p ∣ map ρ F :=
    X_pow_dvd_iff.mpr (by simpa only [coeff_map] using hbelow)
  have hdiv' : X^p ∣ map ρ (D - V) := by
    rw [hdiff,map_mul]
    exact dvd_mul_of_dvd_left hdiv _
  have hcoef := X_pow_dvd_iff.mp hdiv' (p-1) (by omega)
  simp only [map_sub, coeff_map, map_sub] at hcoef
  have hd' := congrArg (coeff (R := O) (p-1)) hder
  have hcancel : (coeff p F) * (p : O) = coeff (p-1) V * (p : O) := by
    rw [coeff_derivative, coeff_C_mul, ← Nat.cast_succ, show p-1+1=p by omega] at hd'
    rw [show (p-1).succ=p by omega] at hd'
    exact hd'.trans (mul_comm _ _)
  rw [mul_right_cancel₀ (Nat.cast_ne_zero.mpr hp.ne') hcancel]
  exact (sub_eq_zero.mp hcoef).symm
end TunnellFormalJet
end

/- TunnellFormalGroupHeight -/
section
namespace TunnellFormalGroupHeight
open ChabautyColeman MvPowerSeries IsLocalRing IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum
open scoped PowerSeries
variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] {v : HeightOneSpectrum R}
  [CharZero K]
theorem derivative_identity {O k : Type*} [CommRing O] [Field k] [CharZero k]
    (f : O →+* k) (hf : Function.Injective f) (Φ : FormalGroupLaw O Unit) (p:ℕ) :
    MvPowerSeries.subst (fun _:Unit=>Φ.mulSeries p) (Φ.diffMatrix⁻¹ () ()) *
      pderiv O () (Φ.mulSeries p) = p • Φ.diffMatrix⁻¹ () () := by
  apply FormalGroupLaw.map_injective_of_injective hf
  rw [map_mul,map_subst (Φ.hasSubst_mulSeries p),map_pderiv,map_nsmul,
    show (fun _:Unit => MvPowerSeries.map f (Φ.mulSeries p)) =
      (fun _:Unit => (Φ.map f).mulSeries p) from funext fun _ => Φ.map_mulSeries f p,
    Φ.map_mulSeries f p,
    show MvPowerSeries.map f (Φ.diffMatrix⁻¹ () ()) = (Φ.map f).diffMatrix⁻¹ () () by
      rw [Φ.diffMatrixInv_map]; rfl]
  exact (Φ.map f).subst_mulSeries_diffInv_mul_pderiv p

theorem prime_jet (Φ : FormalGroupLaw (v.adicCompletionIntegers K) Unit)
    {p : ℕ} (hp:p.Prime) (hmem : (p:v.adicCompletionIntegers K) ∈ maximalIdeal _) :
    let ρ := residue (v.adicCompletionIntegers K)
    (∀ j < p, ρ (PowerSeries.coeff j (Φ.mulSeries p)) = 0) ∧
      ρ (PowerSeries.coeff p (Φ.mulSeries p)) =
        ρ (PowerSeries.coeff (p-1) (Φ.diffMatrix⁻¹ () ())) := by
  let O := v.adicCompletionIntegers K
  let ρ := residue O
  haveI : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  have hinj : Function.Injective (algebraMap O (v.adicCompletion K)) :=
    fun _ _ h => Subtype.ext h
  haveI : CharZero O := (algebraMap O (v.adicCompletion K)).charZero
  have hbelow (j:ℕ) (hj:j<p) : ρ (PowerSeries.coeff j (Φ.mulSeries p))=0 := by
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      change ρ (MvPowerSeries.constantCoeff _) = 0
      rw [Φ.constantCoeff_mulSeries,map_zero]
    · apply (residue_eq_zero_iff _).mpr
      have hm := ChabautyColeman.coeff_mulSeries_mem_span Φ hp hmem
        (d:=Finsupp.single () j) (by simpa using Nat.not_dvd_of_pos_of_lt hpos hj)
      exact ((Ideal.span_singleton_le_iff_mem _).mpr hmem) hm
  refine ⟨hbelow,?_⟩
  apply TunnellFormalJet.invariant_coefficient ρ hp.pos _ _ (Φ.constantCoeff_mulSeries p) _ hbelow
  · have h := derivative_identity (algebraMap O (v.adicCompletion K)) hinj Φ p
    simpa only [nsmul_eq_mul, map_natCast, PowerSeries.subst_def, PowerSeries.derivative] using h
  · have h := congrArg (fun M => M () ()) Φ.diffMatrixInv_map_constantCoeff
    rw [PowerSeries.constantCoeff_eq]
    simpa using h
end TunnellFormalGroupHeight
end

/- TunnellFormalPrimitive -/
section
namespace TunnellFormalPrimitive
open PowerSeries IsLocalRing
open scoped Polynomial
lemma const_subst {A:Type*} [CommRing A] (f g:A⟦X⟧)
    (hg:constantCoeff g=0) : constantCoeff (f.subst g) = constantCoeff f := by
  have hs : HasSubst g := .of_constantCoeff_zero' hg
  have h := congrArg (subst (R:=A) g) (eq_X_mul_shift_add_const f)
  rw [subst_add hs,subst_mul hs,subst_X hs,subst_C] at h
  rw [h,map_add,map_mul,hg,zero_mul,zero_add]
  exact MvPowerSeries.constantCoeff_C _
lemma subst_order {k:Type*} [Field k] (f g:k⟦X⟧) (hg:constantCoeff g=0)
    {a b:ℕ} (hf:f.order=a) (hor:g.order=b) :
    PowerSeries.order (f.subst g) = (a*b:ℕ) := by
  have hs : HasSubst g := .of_constantCoeff_zero' hg
  have hfac : X^a*f.divXPowOrder=f := by
    simpa [hf] using (X_pow_order_mul_divXPowOrder (f:=f))
  have hu : PowerSeries.order (f.divXPowOrder.subst g)=0 := by
    by_contra hh
    have hzero := order_ne_zero_iff_constCoeff_eq_zero.mp hh
    rw [const_subst _ _ hg,constantCoeff_divXPowOrder_eq_zero_iff] at hzero
    simp [hzero] at hf
  have h := congrArg (subst (R:=k) g) hfac
  rw [subst_mul hs,subst_pow hs,subst_X hs] at h
  rw [←h,order_mul,order_pow,hor,hu,add_zero,nsmul_eq_mul,Nat.cast_mul]
 
noncomputable def multiple {A:Type*} [CommRing A] (F:A⟦X⟧) : ℕ → A⟦X⟧
  | 0 => X
  | r+1 => F.subst (multiple F r)
lemma multiple_const {A:Type*} [CommRing A] (F:A⟦X⟧) (hz:constantCoeff F=0)
    (r:ℕ) : constantCoeff (multiple F r)=0 := by
  induction r with
  | zero => simp [multiple]
  | succ r ih => exact (const_subst F _ ih).trans hz
 
noncomputable def quotient {A:Type*} [CommRing A] (F:A⟦X⟧) : A⟦X⟧ :=
  mk (fun j => coeff (j+1) F)
 
noncomputable def primitive {A:Type*} [CommRing A] (F:A⟦X⟧) (r:ℕ) : A⟦X⟧ :=
  (quotient F).subst (multiple F r)
theorem factor_multiple {A:Type*} [CommRing A] (F:A⟦X⟧) (hz:constantCoeff F=0) (r:ℕ) :
    multiple F (r+1)=multiple F r * primitive F r := by
  have hF : F=X*quotient F := by simpa [hz,quotient] using eq_X_mul_shift_add_const F
  have hs : HasSubst (multiple F r) := .of_constantCoeff_zero' (multiple_const F hz r)
  change F.subst (multiple F r)=_
  exact (congrArg (subst (R:=A) (multiple F r)) hF).trans (by rw [subst_mul hs,subst_X hs]; rfl)
variable {O:Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]

theorem primitive_eisenstein (F:O⟦X⟧) {p:ℕ} (hp:p.Prime)
    (hz:constantCoeff F=0) (hlin:coeff 1 F∉maximalIdeal O^2)
    (hbelow:∀ j<p,coeff j F∈maximalIdeal O) (hunit:coeff p F∉maximalIdeal O) (r:ℕ) :
    ∃ (P : O[X]) (U : O⟦X⟧), (primitive F r).IsWeierstrassFactorization P U ∧
      P.natDegree = Nat.totient (p^(r+1)) ∧ P.IsEisensteinAt (maximalIdeal O) := by
  let ρ := residue O
  have hF : (map ρ F).order=p := by
    apply order_eq_nat.mpr
    simpa only [ρ,Ne,coeff_map,residue_eq_zero_iff] using And.intro hunit hbelow
  have hG : (map ρ (quotient F)).order=p-1 := by
    apply order_eq_nat.mpr
    simp only [quotient,coeff_map,coeff_mk,ρ,Ne,residue_eq_zero_iff]
    exact ⟨by rwa [show p-1+1=p by have := hp.pos; omega],
      fun j hj => hbelow _ (by omega)⟩
  have hmapzero (j:ℕ) : constantCoeff (map ρ (multiple F j)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,
      multiple_const F hz j,map_zero]
  have hR (j:ℕ) : (map ρ (multiple F j)).order = (p^j:ℕ) := by
    induction j with
    | zero => simp [multiple]
    | succ j ih =>
      change PowerSeries.order (map ρ (F.subst (multiple F j)))=_
      have hs : HasSubst (multiple F j) :=
        .of_constantCoeff_zero' (multiple_const F hz j)
      change PowerSeries.order (MvPowerSeries.map ρ _) = _
      rw [map_subst hs]
      simpa [pow_succ,mul_comm,PowerSeries.map] using subst_order (map ρ F) (map ρ (multiple F j))
        (hmapzero j) hF ih
  have hprim : (map ρ (primitive F r)).order = (Nat.totient (p^(r+1)) : ℕ) := by
    have hs : HasSubst (multiple F r) := .of_constantCoeff_zero' (multiple_const F hz r)
    change PowerSeries.order (MvPowerSeries.map ρ ((quotient F).subst (multiple F r))) = _
    rw [map_subst hs]
    simpa [Nat.totient_prime_pow_succ hp,mul_comm,PowerSeries.map] using subst_order
      (map ρ (quotient F)) (map ρ (multiple F r)) (hmapzero r) hG (hR r)
  obtain ⟨ha,hb⟩ := order_eq_nat.mp hprim
  apply TunnellFormalEisenstein.prepare
  · rw [primitive,const_subst _ _ (multiple_const F hz r)]
    simpa [quotient] using hlin
  · simpa only [coeff_map,ρ,residue_eq_zero_iff] using hb
  · simpa only [Ne,coeff_map,ρ,residue_eq_zero_iff] using ha
end TunnellFormalPrimitive
end

/- TunnellFormalPrimitivePoint -/
section
namespace TunnellFormalPrimitivePoint
open PowerSeries ChabautyColeman IsLocalRing TunnellFormalPrimitive
open scoped Polynomial
variable {O : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O] [Fact (IsAdic (maximalIdeal O))]
    [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
lemma eval_at_zero (F:O⟦X⟧) : PSeries.eval 0 F=constantCoeff F := by
  let e := PSeries.evalRingHom ((maximalIdeal O).zero_mem)
  have h := congrArg e (eq_X_mul_shift_add_const F)
  simp [e,map_add,map_mul] at h
  exact h
lemma multiple_eval (W : WeierstrassCurve O) (p r:ℕ) (Z : W.formalGroupLaw.Points) :
    PSeries.eval (Z () : O) (multiple (W.formalGroupLaw.mulSeries p) r)=
      ((p^r • Z) () : O) := by
  let F : O⟦X⟧ := W.formalGroupLaw.mulSeries p
  induction r with
  | zero => simp [multiple]
  | succ r ih =>
    have hz : constantCoeff (multiple F r)=0 := multiple_const F (W.formalGroupLaw.constantCoeff_mulSeries _) r
    change MvPSeries.eval (fun _:Unit => (Z ():O)) (F.subst (multiple F r))=_
    rw [WeierstrassCurve.eval_subst_single (Z ()).property hz F]
    change PSeries.eval (PSeries.eval (Z ():O) (multiple F r)) F=_
    rw [ih]
    rw [pow_succ, mul_nsmul]
    exact (W.nsmul_apply_coe_eq_eval (p^r • Z) p).symm
theorem order_of_root (W : WeierstrassCurve O) {p : ℕ} [Fact p.Prime] [CharZero O]
    (hl : coeff 1 (W.formalGroupLaw.mulSeries p) ≠ 0)
    (r:ℕ) (Z : W.formalGroupLaw.Points)
    (hroot:PSeries.eval (Z ():O) (primitive (W.formalGroupLaw.mulSeries p) r)=0) :
    addOrderOf Z=p^(r+1) := by
  let F : O⟦X⟧ := W.formalGroupLaw.mulSeries p
  have hz : constantCoeff F=0 := W.formalGroupLaw.constantCoeff_mulSeries p
  have he (Q : W.formalGroupLaw.Points) : (Q ():O)=0 ↔ Q=0 := by
    constructor
    · intro e; funext i; cases i; exact Subtype.ext e
    · rintro rfl; rfl
  apply addOrderOf_eq_prime_pow
  · intro h
    have hr := (he _).mpr h
    change ((p^r • Z) () : O)=0 at hr
    rw [← multiple_eval] at hr
    change PSeries.eval (Z ():O) (multiple F r)=0 at hr
    have hcomp := WeierstrassCurve.eval_subst_single (Z ()).property (multiple_const F hz r) (quotient F)
    change PSeries.eval (Z ():O) (primitive F r) = PSeries.eval (PSeries.eval (Z ():O) (multiple F r)) (quotient F) at hcomp
    rw [hroot,hr,eval_at_zero] at hcomp
    have hcon : constantCoeff (quotient F)=coeff 1 F := by simp [quotient]
    rw [hcon] at hcomp
    exact hl hcomp.symm
  · apply (he _).mp
    rw [←multiple_eval]
    change PSeries.eval (Z ():O) (multiple F (r+1))=0
    rw [←PSeries.evalRingHom_apply (Z ()).property]
    rw [factor_multiple F hz r,map_mul]
    rw [PSeries.evalRingHom_apply (Z ()).property (primitive F r)]
    rw [hroot,mul_zero]
lemma primitive_map {A B:Type*} [CommRing A] [CommRing B] (f:A→+*B) (F:A⟦X⟧)
    (hz:constantCoeff F=0) (r:ℕ) :
    map f (primitive F r)=primitive (map f F) r := by
  have hm (j:ℕ) : map f (multiple F j)=multiple (map f F) j := by
    induction j with
    | zero => simp [multiple]
    | succ j ih =>
      change MvPowerSeries.map f (F.subst (multiple F j))=_
      rw [map_subst (HasSubst.of_constantCoeff_zero' (multiple_const F hz j))]
      change (map f F).subst (map f (multiple F j))=_
      rw [ih]; rfl
  have hq : map f (quotient F)=quotient (map f F) := by ext; simp [quotient]
  change MvPowerSeries.map f ((quotient F).subst (multiple F r))=_
  rw [map_subst (HasSubst.of_constantCoeff_zero' (multiple_const F hz r))]
  change (map f (quotient F)).subst (map f (multiple F r))=_
  rw [hm,hq]; rfl
lemma map_formal_series {A B:Type*} [CommRing A] [CommRing B] (f:A→+*B) (W : WeierstrassCurve A) (p:ℕ) :
    map f (W.formalGroupLaw.mulSeries p)= (W.map f).formalGroupLaw.mulSeries p := by
  have hm : W.formalGroupLaw.map f = (W.map f).formalGroupLaw := by
    have he : (W.formalGroupLaw.map f).F=(W.map f).formalGroupLaw.F := by
      funext i
      exact W.map_addSeries f
    generalize W.formalGroupLaw.map f = Φ at he ⊢
    generalize (W.map f).formalGroupLaw = Ψ at he ⊢
    cases Φ
    cases Ψ
    congr
  exact (W.formalGroupLaw.map_mulSeries f p).trans (congrArg (fun g : FormalGroupLaw B Unit => g.mulSeries p) hm)
theorem root_of_prepared {A:Type*} [CommRing A] [IsLocalRing A] (f:A→+*O)
    (W:WeierstrassCurve A) {p:ℕ} [Fact p.Prime] [CharZero O]
    (hlin : f (coeff 1 (W.formalGroupLaw.mulSeries p)) ≠ 0) (r:ℕ)
    {P:A[X]} {U:A⟦X⟧} (hfac : (primitive (W.formalGroupLaw.mulSeries p) r).IsWeierstrassFactorization P U)
    {t:O} (ht:t∈maximalIdeal O) (hroot:P.eval₂ f t=0) :
    addOrderOf (show (W.map f).formalGroupLaw.Points from fun _ => ⟨t,ht⟩) = p^(r+1) := by
  apply order_of_root
  · rw [←map_formal_series f W,coeff_map]
    exact hlin
  change PSeries.eval t (primitive ((W.map f).formalGroupLaw.mulSeries p) r)=0
  rw [←PSeries.evalRingHom_apply ht]
  change PSeries.evalRingHom ht (primitive ((W.map f).formalGroupLaw.mulSeries p) r)=0
  rw [← map_formal_series f W, ← primitive_map f _ (W.formalGroupLaw.constantCoeff_mulSeries _) r,hfac.eq_mul,map_mul,map_mul]
  have e : PSeries.evalRingHom ht (map f (P: A⟦X⟧))=0 := by
    rw [← Polynomial.polynomial_map_coe, PSeries.evalRingHom_apply,PSeries.eval_coe,Polynomial.eval_map,hroot]
  rw [e,zero_mul]
end TunnellFormalPrimitivePoint
end

/- TunnellFormalQuarter -/
section
namespace TunnellFormalQuarter
open IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WeierstrassCurve WeierstrassCurve.Affine
open TunnellCoates ChabautyColeman
section General
variable {O : Type*} [CommRing O] [IsLocalRing O] [UniformSpace O] [Fact (IsAdic (maximalIdeal O))]
    [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
lemma w_quarter (n i : O) (hi : i^2 = -1) (t : O) (ht : t∈maximalIdeal O) :
    (E n).wEval (i*t) = -i*(E n).wEval t := by
  let w := (E n).wEval t
  have h := (E n).wEval_eq ht
  change w=(E n).wPoly t w at h
  have hm := (maximalIdeal O).mul_mem_left i ht
  apply (E n).eq_of_wPoly_fixed hm ((E n).wEval_mem hm) ((maximalIdeal O).mul_mem_left (-i) ((E n).wEval_mem ht)) ((E n).wEval_eq hm)
  change -i*w=(E n).wPoly (i*t) (-i*w)
  simp only [WeierstrassCurve.wPoly,E,zero_mul,add_zero] at h ⊢
  linear_combination -i * h + (-i * t^3 + n^2*i*t*w^2) * hi
noncomputable def quarterParam (n i : O) (Z : (E n).formalGroupLaw.Points) : (E n).formalGroupLaw.Points :=
  fun _ => ⟨i*(Z ():O), (maximalIdeal O).mul_mem_left _ (Z ()).2⟩
end General
variable {R K:Type*} [CommRing R] [IsDedekindDomain R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    {v : HeightOneSpectrum R} [DecidableEq (v.adicCompletion K)]
lemma base_curve (n : (v.adicCompletionIntegers K)) : (E n).map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) = E (n:(v.adicCompletion K)) := by
  ext <;> simp [E,WeierstrassCurve.map]
noncomputable def toPoint (n : (v.adicCompletionIntegers K)) [(E (n:(v.adicCompletion K))).IsElliptic] : (E n).formalGroupLaw.Points →+ (E (n:(v.adicCompletion K))).toAffine.Point where
  toFun := formalPoint (base_curve n)
  map_zero' := formalPoint_of_param_eq_zero (base_curve n) (z:=0) rfl
  map_add' := formalPoint_add (base_curve n)
lemma quarter_toPoint (n i : (v.adicCompletionIntegers K)) (hi : i^2= -1) [(E (n:(v.adicCompletion K))).IsElliptic] (Z : (E n).formalGroupLaw.Points) :
    toPoint n (quarterParam n i Z) = TunnellLocalCM.gaussianI (n:(v.adicCompletion K)) (i:(v.adicCompletion K)) (by exact_mod_cast hi) (toPoint n Z) := by
  let f := algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
  have hiL : (i:(v.adicCompletion K))^2= -1 := by exact_mod_cast hi
  have hi₀ : i≠0 := by rintro rfl; simpa using hi
  have hi₁ : (i:(v.adicCompletion K))≠0 := by exact_mod_cast hi₀
  change formalPoint (base_curve n) _ = TunnellLocalCM.gaussianI _ _ _ (formalPoint (base_curve n) _)
  by_cases hz : (Z ():(v.adicCompletionIntegers K))=0
  · rw [formalPoint_of_param_eq_zero (base_curve n) hz, map_zero,
        formalPoint_of_param_eq_zero (base_curve n) (z:=quarterParam n i Z) (by change i*(Z ():(v.adicCompletionIntegers K))=0; rw [hz,mul_zero])]
  have hq : (quarterParam n i Z ():(v.adicCompletionIntegers K))≠0 := mul_ne_zero hi₀ hz
  rw [formalPoint_of_param_ne_zero (base_curve n) hz, formalPoint_of_param_ne_zero (base_curve n) hq]
  change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  change (↑(i*(Z ():(v.adicCompletionIntegers K))):(v.adicCompletion K))/((E n).wEval (i*(Z ():(v.adicCompletionIntegers K))):(v.adicCompletion K)) = -(((Z ():(v.adicCompletionIntegers K)):(v.adicCompletion K))/((E n).wEval (Z ():(v.adicCompletionIntegers K)):(v.adicCompletion K))) ∧
    -1/((E n).wEval (i*(Z ():(v.adicCompletionIntegers K))):(v.adicCompletion K))=(i:(v.adicCompletion K))*(-1/((E n).wEval (Z ():(v.adicCompletionIntegers K)):(v.adicCompletion K)))
  rw [w_quarter n i hi _ (Z ()).2]
  push_cast
  have hw : ((E n).wEval (Z ():(v.adicCompletionIntegers K)):(v.adicCompletion K))≠0 := by exact_mod_cast (E n).wEval_ne_zero (Z ()).2 hz
  constructor <;> field_simp <;> ring_nf <;> rw [hiL] <;> ring
end TunnellFormalQuarter
end

/- TunnellFormalPrimaryCM -/
section
namespace TunnellFormalPrimaryCM
open IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WeierstrassCurve WeierstrassCurve.Affine
open TunnellCoates ChabautyColeman TunnellFormalQuarter TunnellGaussianEnd WithZero
variable {R K:Type*} [CommRing R] [IsDedekindDomain R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    {v : HeightOneSpectrum R} [DecidableEq (v.adicCompletion K)]
lemma sum_congr (n i : (v.adicCompletionIntegers K)) (Z : (E n).formalGroupLaw.Points) {k : ℕ} (hk : k≠0)
    (ht:(Z ():(v.adicCompletionIntegers K))∈maximalIdeal (v.adicCompletionIntegers K)^k) (a b:ℕ) :
    (((a • Z + b • quarterParam n i Z) () : (v.adicCompletionIntegers K)) - ((a:(v.adicCompletionIntegers K))+(b:(v.adicCompletionIntegers K))*i)*(Z ():(v.adicCompletionIntegers K))) ∈ maximalIdeal (v.adicCompletionIntegers K)^(2*k) := by
  let J := maximalIdeal (v.adicCompletionIntegers K)^(2*k)
  let t : (v.adicCompletionIntegers K) := Z ()
  have hq : (quarterParam n i Z ():(v.adicCompletionIntegers K))∈maximalIdeal (v.adicCompletionIntegers K)^k := (maximalIdeal (v.adicCompletionIntegers K)^k).mul_mem_left i ht
  obtain ⟨ha,ha'⟩ := (E n).nsmul_apply_coe_mem_and_sub_mem hk ht a
  obtain ⟨hb,hb'⟩ := (E n).nsmul_apply_coe_mem_and_sub_mem hk hq b
  have herr := (E n).addEval_sub_add_mem hk ha hb
  rw [← (E n).add_apply_coe_eq_addEval] at herr
  have e := J.add_mem herr (J.add_mem ha' hb')
  simp only [nsmul_eq_mul] at e
  convert e using 1 <;> change _ = _ <;> dsimp [quarterParam] <;> ring
lemma zsmul_diff {G:Type*} [AddCommGroup G] (x:G) (a:ℤ) :
    a • x = a.toNat • x - (-a).toNat • x := by
  have ha : a=(a.toNat:ℤ)-((-a).toNat:ℤ) := by omega
  calc a • x = ((a.toNat:ℤ)-((-a).toNat:ℤ)) • x := congrArg (· • x) ha
       _ = _ := by rw [sub_zsmul,natCast_zsmul,natCast_zsmul,sub_eq_add_neg]
theorem unit_kernel (n i:(v.adicCompletionIntegers K)) (hi:i^2= -1) [(E (n:(v.adicCompletion K))).IsElliptic]
    (a b:ℤ) (hu : IsUnit ((a:(v.adicCompletionIntegers K))+(b:(v.adicCompletionIntegers K))*i)) (Z : (E n).formalGroupLaw.Points)
    (hz : endo (TunnellLocalCM.gaussianI (n:(v.adicCompletion K)) (i:(v.adicCompletion K)) (by exact_mod_cast hi)) a b (toPoint n Z)=0) : Z=0 := by
  by_contra hn
  have htn : (Z ():(v.adicCompletionIntegers K)) ≠ 0 := fun h => hn (funext fun u => by cases u; exact Subtype.ext h)
  obtain ⟨k,hk,hval⟩ := ChabautyColeman.exists_valued_eq_exp_neg (Z ()).2 htn
  have ht := (v.mem_maximalIdeal_pow_iff (K:=K)).mpr hval.le
  let J := maximalIdeal (v.adicCompletionIntegers K)^(2*k)
  have he : a.toNat • Z + b.toNat • quarterParam n i Z = (-a).toNat • Z + (-b).toNat • quarterParam n i Z := by
    apply formalPoint_injective (base_curve n)
    change (toPoint n) _ = (toPoint n) _
    rw [map_add,map_add,map_nsmul,map_nsmul,map_nsmul,map_nsmul,quarter_toPoint n i hi]
    change a • (toPoint n Z) + b • (TunnellLocalCM.gaussianI (n:(v.adicCompletion K)) (i:(v.adicCompletion K)) _ (toPoint n Z))=0 at hz
    rw [zsmul_diff _ a,zsmul_diff _ b] at hz
    apply sub_eq_zero.mp
    convert hz using 1 <;> abel
  have ha := sum_congr n i Z (by omega : k≠0) ht a.toNat b.toNat
  have hb := sum_congr n i Z (by omega : k≠0) ht (-a).toNat (-b).toNat
  rw [he] at ha
  have hab := J.sub_mem hb ha
  have ed (q:ℤ) : ((q.toNat:ℕ):(v.adicCompletionIntegers K))-(((-q).toNat:ℕ):(v.adicCompletionIntegers K))=(q:(v.adicCompletionIntegers K)) := by
    simpa only [Int.cast_sub,Int.cast_natCast] using congrArg (fun m:ℤ => (m:(v.adicCompletionIntegers K))) (show (q.toNat:ℤ)-((-q).toNat:ℤ)=q by omega)
  have hc : ((a:(v.adicCompletionIntegers K))+(b:(v.adicCompletionIntegers K))*i)*(Z ():(v.adicCompletionIntegers K))∈J := by
    convert hab using 1
    rw [←ed a,←ed b]
    ring
  obtain ⟨u,hu'⟩ := hu.exists_left_inv
  have ht2 : (Z ():(v.adicCompletionIntegers K))∈J := by simpa only [←mul_assoc,hu',one_mul] using J.mul_mem_left u hc
  have hh := (v.mem_maximalIdeal_pow_iff (K:=K)).mp ht2
  rw [hval,exp_le_exp] at hh
  push_cast at hh
  omega
 
theorem primary_of_nsmul (n i:(v.adicCompletionIntegers K)) (hi:i^2= -1) [(E (n:(v.adicCompletion K))).IsElliptic]
    (a b:ℤ) {p:ℕ} (hab : a^2+b^2=(p:ℤ)) (hu : IsUnit ((a:(v.adicCompletionIntegers K))-(b:(v.adicCompletionIntegers K))*i)) (r:ℕ)
    (Z : (E n).formalGroupLaw.Points) (hz : p^r • Z=0) :
    (endo (TunnellLocalCM.gaussianI (n:(v.adicCompletion K)) (i:(v.adicCompletion K)) (by exact_mod_cast hi)) a b)^[r] (toPoint n Z)=0 := by
  let I := TunnellLocalCM.gaussianI (n:(v.adicCompletion K)) (i:(v.adicCompletion K)) (by exact_mod_cast hi)
  let U := filtration (base_curve n) 0
  let f := endo I a b
  let g := endo I a (-b)
  have hI : ∀ T, I (I T) = -T := TunnellLocalCM.gaussianI_square _ _ _
  have inside (z : (E n).formalGroupLaw.Points) : toPoint n z∈U :=
    (mem_pow_iff_formalPoint_mem_filtration (hW:=base_curve n) z 0).mp (by simpa using (z ()).2)
  have stab (T : (E (n:(v.adicCompletion K))).toAffine.Point) (hT:T∈U) : I T∈U := by
    obtain ⟨z,rfl⟩ := formalPoint_surjective (hW:=base_curve n) hT
    exact (quarter_toPoint n i hi z) ▸ inside (quarterParam n i z)
  have stable (c:ℤ) (T : (E (n:(v.adicCompletion K))).toAffine.Point) (hT:T∈U) : endo I a c T∈U :=
    U.add_mem (U.zsmul_mem hT _) (U.zsmul_mem (stab T hT) _)
  have hg0 (T : (E (n:(v.adicCompletion K))).toAffine.Point) (hT:T∈U) (h:g T=0) : T=0 := by
    obtain ⟨z,rfl⟩ := formalPoint_surjective (hW:=base_curve n) hT
    have h₀ := unit_kernel n i hi a (-b) (by simpa [sub_eq_add_neg] using hu) z h
    rw [h₀]; exact map_zero (toPoint n)
  have stable_iter (k:ℕ) : f^[k] (toPoint n Z)∈U := by
    induction k with
    | zero => exact inside Z
    | succ k ih => rw [Function.iterate_succ_apply']; exact stable b _ ih
  have killed (k:ℕ) (T : (E (n:(v.adicCompletion K))).toAffine.Point) (hT:T∈U) (h:g^[k] T=0) : T=0 := by
    induction k generalizing T with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply] at h
      exact hg0 T hT (ih _ (stable (-b) T hT) h)
  have hgf (T : (E (n:(v.adicCompletion K))).toAffine.Point) : g (f T)=p • T := by
    change a • (a • T+b • I T) + (-b) • I (a • T+b • I T)=p • T
    rw [map_add,map_zsmul,map_zsmul,hI,← natCast_zsmul T p,←hab]
    module
  have norm (k:ℕ) (T : (E (n:(v.adicCompletion K))).toAffine.Point) : g^[k] (f^[k] T)=p^k • T := by
    induction k generalizing T with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply,ih,map_nsmul,hgf,smul_smul,pow_succ]
  apply killed r _ (stable_iter r)
  rw [norm,←map_nsmul,hz,map_zero]
end TunnellFormalPrimaryCM
end

/- TunnellHasseInvariant -/
section
namespace TunnellHasseInvariant
open Finset
lemma sum_power {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : 0 < k) :
    ∑ x : ZMod p, x^k = if p-1 ∣ k then -1 else 0 := by
  classical
  let e : (ZMod p)ˣ ↪ ZMod p := ⟨(↑), Units.val_injective⟩
  have he : univ.map e = univ \ {(0 : ZMod p)} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and,
      mem_sdiff, mem_singleton, e] using! isUnit_iff_ne_zero
  calc
    _ = ∑ x ∈ univ \ {(0 : ZMod p)}, x^k := by
      rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton,
        zero_pow hk.ne', add_zero]
    _ = ∑ x : (ZMod p)ˣ, (x : ZMod p)^k := by simp [← he,e]
    _ = _ := by rw [FiniteField.sum_pow_units, ZMod.card]
lemma character_sum {p m : ℕ} [Fact p.Prime] (hp : p = 4*m+1) (n : ZMod p) :
    ∑ x : ZMod p, (quadraticChar (ZMod p) (x^3-n^2*x) : ZMod p) =
      - ((2*m).choose m : ZMod p) * (-n^2)^m := by
  have hprime : p.Prime := Fact.out
  have hm : 0 < m := by have := hprime.two_le; omega
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  let c (j : ℕ) : ZMod p := (-n^2)^(2*m-j) * ((2*m).choose j : ZMod p)
  have hex (x : ZMod p) :
      (quadraticChar (ZMod p) (x^3-n^2*x) : ZMod p) =
        ∑ j ∈ range (2*m+1), x^(2*m+2*j) * c j := by
    rw [quadraticChar_eq_pow_of_char_ne_two' hchar, ZMod.card,
      show p / 2 = 2*m by omega,
      show x^3-n^2*x = x*(x^2 + (-n^2)) by ring, mul_pow, add_pow,
      Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [c, pow_add, pow_mul]
    ring
  simp_rw [hex]
  rw [sum_comm]
  have hs (j : ℕ) (hj : j ∈ range (2*m+1)) :
      ∑ x : ZMod p, x^(2*m+2*j) * c j = if j=m then - c m else 0 := by
    rw [← sum_mul, sum_power _ (by omega)]
    have hd : p-1 ∣ 2*m+2*j ↔ j=m := by
      constructor
      · rintro ⟨k,hk⟩
        have hj' := mem_range.mp hj
        have hpk : p-1 = 4*m := by omega
        rw [hpk] at hk
        have hkpos : k > 0 := by by_contra! h; simp [show k=0 by omega] at hk; omega
        have hklt : k < 2 := by
          by_contra! hg
          have hmul := Nat.mul_le_mul_left (4*m) hg
          omega
        have := show k=1 by omega
        simp [this] at hk
        omega
      · rintro rfl
        exact ⟨1,by omega⟩
    simp only [hd]
    split_ifs with h
    · subst j; ring
    · simp
  rw [sum_congr rfl hs]
  simp [c, show m < 2*m+1 by omega, show 2*m-m=m by omega]
  ring

theorem point_count {p m : ℕ} [Fact p.Prime] (hp : p = 4*m+1) (n : ZMod p) :
    let N := (univ.filter fun xy : ZMod p × ZMod p => xy.2^2 = xy.1^3-n^2*xy.1).card
    (N : ZMod p) = - ((2*m).choose m : ZMod p) * (-n^2)^m := by
  classical
  let f := fun x : ZMod p => x^3-n^2*x
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hf (x : ZMod p) : ((univ.filter fun y : ZMod p => y^2=f x).card : ℤ) =
      quadraticChar (ZMod p) (f x) + 1 := by
    simpa using quadraticChar_card_sqrts hc (f x)
  have hcount : ((univ.filter fun xy : ZMod p × ZMod p => xy.2^2=f xy.1).card : ℤ)
      = (∑ x : ZMod p, quadraticChar (ZMod p) (f x)) + p := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [← Finset.card_filter, Nat.cast_sum, hf, Finset.sum_add_distrib]
    simp
  have hc' := congrArg (Int.castRingHom (ZMod p)) hcount
  push_cast at hc'
  exact (show _ = ∑ x : ZMod p, (quadraticChar (ZMod p) (f x) : ZMod p) by
    simpa [f] using hc').trans (character_sum hp n)
theorem hasse_ne_zero_one {p m : ℕ} [Fact p.Prime] (hp : p = 4*m+1)
    (n : ZMod p) (hn : n ≠ 0) :
    let H := ((2*m).choose m : ZMod p) * (-n^2)^m
    H ≠ 0 ∧ H ≠ 1 := by
  let N := (univ.filter fun xy : ZMod p × ZMod p => xy.2^2=xy.1^3-n^2*xy.1).card
  have hc : (N : ZMod p) = -(((2*m).choose m : ZMod p) * (-n^2)^m) := by
    simpa [N,neg_mul] using point_count hp n
  constructor
  · intro h
    change ((2*m).choose m : ZMod p) * (-n^2)^m = 0 at h
    have hd : p ∣ N := (ZMod.natCast_eq_zero_iff ..).mp (by simpa [h] using hc)
    have ho := TunnellCoates.ordinary_split_good_prime (show p%4=1 by omega) n hn
    apply ho
    exact dvd_sub (dvd_refl _) (by exact_mod_cast hd)
  · intro h
    change ((2*m).choose m : ZMod p) * (-n^2)^m = 1 at h
    apply TunnellCoates.non_anomalous_good_prime (by omega) n hn
    apply (ZMod.natCast_eq_zero_iff ..).mp
    change ((N+1:ℕ) : ZMod p)=0
    push_cast
    rw [hc,h]
    ring
end TunnellHasseInvariant
end

/- TunnellLemniscaticCoefficients -/
section
namespace TunnellLemniscaticCoefficients
open PowerSeries
variable {O:Type*} [CommRing O] [IsDomain O] [CharZero O]
lemma euler_coefficient (D:O⟦X⟧) (j:ℕ) :
    coeff j (X*derivative O D) = (j:O)*coeff j D := by
  cases j with
  | zero => simp
  | succ j => rw [coeff_succ_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]
 
theorem quartic_coefficient (D:O⟦X⟧) (n:O) (hconst : constantCoeff D=1)
    (h : D^2*(1+C (4*n^2)*X^4)=1) (m:ℕ) :
    coeff (4*m) D = (m.centralBinom:O)*(-n^2)^m := by
  have hD : D≠0 := fun hh => by simp [hh] at hconst
  let Z : O⟦X⟧ := X*derivative O D
  have hdiff := congrArg (derivative O) h
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, derivative_C,
    derivative_one, derivative_X, smul_eq_mul, nsmul_eq_mul, zero_add, mul_zero,
    add_zero, mul_one, Nat.reduceSub, pow_one, Nat.cast_ofNat] at hdiff
  have he : Z + C (4*n^2)*(X^4*Z)+C (8*n^2)*(X^4*D)=0 := by
    apply (mul_eq_zero.mp (show (2*D)*(Z+C (4*n^2)*(X^4*Z)+C (8*n^2)*(X^4*D))=0 by
      dsimp [Z]
      simp only [map_mul,map_ofNat,map_pow] at hdiff ⊢
      linear_combination (X:O⟦X⟧)*hdiff)).resolve_left (mul_ne_zero (show (2:O⟦X⟧) ≠ 0 from fun he => by
        have he' := congrArg (constantCoeff (R:=O)) he
        simpa [map_ofNat] using he') hD)
  have hec (j:ℕ) := congrArg (coeff (R:=O) (4*j+4)) he
  simp only [map_add,coeff_C_mul,coeff_X_pow_mul,map_zero] at hec
  have hz (j:ℕ) : coeff j Z=(j:O)*coeff j D := euler_coefficient D j
  induction m with
  | zero => simpa [coeff_zero_eq_constantCoeff] using hconst
  | succ m ih =>
    have hnext := hec m
    rw [hz,hz,ih] at hnext
    rw [show 4*m+4=4*(m+1) by omega] at hnext
    have hbin : ((m:O)+1)*((m+1).centralBinom:O) =
        2*(2*(m:O)+1)*(m.centralBinom:O) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have hc : (4*((m:O)+1))≠0 :=
      mul_ne_zero (by norm_num) (by exact_mod_cast Nat.succ_ne_zero m)
    apply mul_left_cancel₀ hc
    rw [pow_succ]
    push_cast at hnext
    linear_combination hnext + 4*n^2*(-n^2)^m*hbin
end TunnellLemniscaticCoefficients
end

/- TunnellHeightOne -/
section
namespace TunnellHeightOne
open ChabautyColeman IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped PowerSeries
variable {R K:Type*} [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [CharZero K] {v:HeightOneSpectrum R}

theorem split_prime_series {p m : ℕ} [Fact p.Prime] (hp:p=4*m+1)
    (ρ:ResidueField (v.adicCompletionIntegers K) ≃+* ZMod p)
    (n:v.adicCompletionIntegers K) (hn : ρ (residue _ n) ≠ 0) :
    let O := v.adicCompletionIntegers K
    let F := (TunnellCoates.E n).formalGroupLaw.mulSeries p
    let H := ρ (residue O (PowerSeries.coeff p F))
    PowerSeries.constantCoeff F = 0 ∧ PowerSeries.coeff 1 F = (p:O) ∧
      (∀ j < p, PowerSeries.coeff j F ∈ maximalIdeal O) ∧
      H = ((2*m).choose m : ZMod p)*(-(ρ (residue O n))^2)^m ∧ H ≠ 0 ∧ H ≠ 1 := by
  let O := v.adicCompletionIntegers K
  let Φ := (TunnellCoates.E n).formalGroupLaw
  have hco : CharZero (v.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  have : CharZero O := (algebraMap O (v.adicCompletion K)).charZero
  have hmem : (p:O) ∈ maximalIdeal O := by
    apply (residue_eq_zero_iff _).mp
    apply ρ.injective
    simp
  obtain ⟨hbelow,hpF⟩ := TunnellFormalGroupHeight.prime_jet Φ (Fact.out:p.Prime) hmem
  have hD : PowerSeries.constantCoeff (Φ.diffMatrix⁻¹ () ())=1 := by
    rw [PowerSeries.constantCoeff_eq]
    simpa using congrArg (fun M => M () ()) Φ.diffMatrixInv_map_constantCoeff
  have hcoef := TunnellLemniscaticCoefficients.quartic_coefficient (Φ.diffMatrix⁻¹ () ()) n
    hD (TunnellChordDifferential.differential_square n) m
  have hval : ρ (residue O (PowerSeries.coeff p (Φ.mulSeries p))) =
      ((2*m).choose m : ZMod p)*(-(ρ (residue O n))^2)^m := by
    rw [hpF,show p-1=4*m by omega,hcoef]
    simp [Nat.centralBinom,O]
  have hneq := TunnellHasseInvariant.hasse_ne_zero_one hp _ hn
  refine ⟨Φ.constantCoeff_mulSeries _,ChabautyColeman.coeff_single_mulSeries Φ p,
    fun j hj => (residue_eq_zero_iff _).mp (hbelow j hj),hval,?_,?_⟩
  · rw [hval]; exact hneq.1
  · rw [hval]; exact hneq.2
end TunnellHeightOne
end

/- TunnellPadicDivisionSeries (equations) -/
section
namespace TunnellPadicDivisionSeries
open TunnellLocalDivisibility TunnellCoates PowerSeries IsLocalRing
open scoped Polynomial
variable {p:ℕ} [Fact p.Prime]
theorem equations {m n:ℕ} (hp:p=4*m+1) (hn:¬p∣n) (r:ℕ) :
    let F := (E (n:(IntegerRing p))).formalGroupLaw.mulSeries p
    ∃ (P : (IntegerRing p)[X]) (U : (IntegerRing p)⟦X⟧), (TunnellFormalPrimitive.primitive F r).IsWeierstrassFactorization P U ∧
      P.natDegree=Nat.totient (p^(r+1)) ∧ P.IsEisensteinAt (maximalIdeal (IntegerRing p)) ∧
      residue (IntegerRing p) (coeff p F) ≠ 1 := by
  let e := (ResidueField.mapEquiv (localIntegralEquiv p)).trans PadicInt.residueField
  have hnn : e (residue (IntegerRing p) (n:(IntegerRing p))) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hn
  obtain ⟨h₀,h₁,hbelow,_,hH,hH₁⟩ := TunnellHeightOne.split_prime_series hp e (n:(IntegerRing p)) hnn
  have hcomp : IsAdicComplete (maximalIdeal (IntegerRing p)) (IntegerRing p) :=
    (Fact.out : IsAdic (maximalIdeal (IntegerRing p))).isAdicComplete_iff.mpr ⟨inferInstance,inferInstance⟩
  have hu : coeff p ((E (n:(IntegerRing p))).formalGroupLaw.mulSeries p) ∉ maximalIdeal (IntegerRing p) := by
    exact fun h => hH (by rw [(residue_eq_zero_iff _).mpr h,map_zero])
  have hl := (base_uniformizer (p:=p)).2
  obtain ⟨P,U,hf,hd,he⟩ := TunnellFormalPrimitive.primitive_eisenstein _ (Fact.out:p.Prime) h₀
    (h₁ ▸ hl) hbelow hu r
  exact ⟨P,U,hf,hd,he,fun h => hH₁ (by rw [h,map_one])⟩
end TunnellPadicDivisionSeries
end

/- TunnellPreparedRootPlace -/
section
namespace TunnellPreparedRootPlace
open IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Polynomial
open scoped Polynomial
 
structure RootPlace (A K : Type) [CommRing A] [Field K] [Algebra A K] (P:A[X]) where
  S : Type
  L : Type
  [sComm : CommRing S]
  [sDedekind : IsDedekindDomain S]
  [lField : Field L]
  [sAlg : Algebra S L]
  [sFrac : IsFractionRing S L]
  [lChar : CharZero L]
  v : HeightOneSpectrum S
  f : A →+* v.adicCompletionIntegers L
  [fLoc : IsLocalHom f]
  embed : K →+* v.adicCompletion L
  compat (x:A) : (f x:v.adicCompletion L) = embed (algebraMap A K x)
  t : v.adicCompletionIntegers L
  root : P.eval₂ f t = 0
instance sCommInst {A K : Type} [CommRing A] [Field K] [Algebra A K] {P:A[X]} (s:RootPlace A K P) : CommRing s.S := s.sComm
instance sDedekindInst {A K : Type} [CommRing A] [Field K] [Algebra A K] {P:A[X]} (s:RootPlace A K P) : IsDedekindDomain s.S := s.sDedekind
instance lFieldInst {A K : Type} [CommRing A] [Field K] [Algebra A K] {P:A[X]} (s:RootPlace A K P) : Field s.L := s.lField
instance sAlgInst {A K : Type} [CommRing A] [Field K] [Algebra A K] {P:A[X]} (s:RootPlace A K P) : Algebra s.S s.L := s.sAlg
instance sFracInst {A K : Type} [CommRing A] [Field K] [Algebra A K] {P:A[X]} (s:RootPlace A K P) : IsFractionRing s.S s.L := s.sFrac
instance lCharInst {A K : Type} [CommRing A] [Field K] [Algebra A K] {P:A[X]} (s:RootPlace A K P) : CharZero s.L := s.lChar
instance fLocInst {A K : Type} [CommRing A] [Field K] [Algebra A K] {P:A[X]} (s:RootPlace A K P) : IsLocalHom s.f := s.fLoc
theorem exists_root_place {A K : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K] {P:A[X]} (hm:P.Monic)
    (he : P.IsEisensteinAt (maximalIdeal A)) (hd : 0<P.natDegree) :
    Nonempty (RootPlace A K P) := by
  let q := P.map (algebraMap A K)
  have hq : Irreducible q := (hm.irreducible_iff_irreducible_map_fraction_map).mp (he.irreducible inferInstance hm.isPrimitive hd)
  letI : Fact (Irreducible q) := ⟨hq⟩
  let L := AdjoinRoot q
  let S := integralClosure A L
  haveI : FiniteDimensional K L := (hm.map (algebraMap A K)).finite_adjoinRoot
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  haveI : IsFractionRing S L := integralClosure.isFractionRing_of_finite_extension K L
  haveI : IsDedekindDomain S := integralClosure.isDedekindDomain A K L
  haveI : Algebra.IsIntegral A S := IsIntegralClosure.isIntegral_algebra A L
  haveI : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr (by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K))
  haveI : FaithfulSMul A S := (FaithfulSMul.tower_bot A S L)
  obtain ⟨Q,hQ,hQA⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=S) (maximalIdeal A)
  have hdQ : Q ≠ ⊥ := by
    intro eq
    have h := hQA.over
    rw [eq, Ideal.under,←RingHom.ker_eq_comap_bot,(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective A S)] at h
    exact IsDiscreteValuationRing.not_a_field A h
  let v : HeightOneSpectrum S := ⟨Q,hQ.isPrime,hdQ⟩
  let f := (algebraMap S (v.adicCompletionIntegers L)).comp (algebraMap A S)
  have hMax : (maximalIdeal (v.adicCompletionIntegers L)).comap f=maximalIdeal A := by
    rw [show f=(algebraMap S (v.adicCompletionIntegers L)).comp (algebraMap A S) from rfl,←Ideal.comap_comap, v.comap_maximalIdeal_adicCompletionIntegers]
    exact hQA.over.symm
  haveI : IsLocalHom f := ⟨fun a ha => by
    by_contra hn
    have hmem : a∈maximalIdeal A := hn
    rw [←hMax] at hmem
    exact hmem ha⟩
  have hx : P.eval₂ (algebraMap A L) (AdjoinRoot.root q)=0 := by
    rw [IsScalarTower.algebraMap_eq A K L,←eval₂_map]
    change aeval (AdjoinRoot.root q) q=0
    rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  let x:S := ⟨AdjoinRoot.root q,P,hm,hx⟩
  have hs : P.eval₂ (algebraMap A S) x=0 := by
    apply (IsFractionRing.injective S L)
    rw [map_zero,Polynomial.hom_eval₂,←IsScalarTower.algebraMap_eq]
    exact hx
  refine ⟨⟨S,L,v,f,(algebraMap L (v.adicCompletion L)).comp (algebraMap K L),?_,algebraMap S (v.adicCompletionIntegers L) x,?_⟩⟩
  · intro a
    change (algebraMap L (v.adicCompletion L)) ((algebraMap S L) ((algebraMap A S) a)) = _
    rw [←IsScalarTower.algebraMap_apply A S L,IsScalarTower.algebraMap_apply A K L]; rfl
  · rw [show f=(algebraMap S (v.adicCompletionIntegers L)).comp (algebraMap A S) from rfl,←Polynomial.hom_eval₂,hs,map_zero]
theorem root_minpoly {A K:Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] {P:A[X]} (hm:P.Monic)
    (he : P.IsEisensteinAt (maximalIdeal A)) (hd : 0<P.natDegree) (s:RootPlace A K P) :
    letI := s.embed.toAlgebra
    minpoly K (s.t : s.v.adicCompletion s.L) = P.map (algebraMap A K) := by
  letI := s.embed.toAlgebra
  apply Eq.symm
  apply minpoly.eq_of_irreducible_of_monic (hm.irreducible_iff_irreducible_map_fraction_map.mp (he.irreducible inferInstance hm.isPrimitive hd)) _ (hm.map _)
  rw [aeval_def,Polynomial.eval₂_map]
  have hh := congrArg (algebraMap (s.v.adicCompletionIntegers s.L) (s.v.adicCompletion s.L)) s.root
  rw [map_zero,Polynomial.hom_eval₂] at hh
  have hc : (algebraMap K (s.v.adicCompletion s.L)).comp (algebraMap A K)=
      (algebraMap (s.v.adicCompletionIntegers s.L) (s.v.adicCompletion s.L)).comp s.f :=
    RingHom.ext (fun x => (s.compat x).symm)
  rw [hc]; exact hh
end TunnellPreparedRootPlace
end

/- TunnellPrimitiveModel -/
section
namespace TunnellPrimitiveModel
open IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WeierstrassCurve WeierstrassCurve.Affine
open TunnellCoates TunnellKummer TunnellCMTorsionField TunnellFormalQuarter TunnellGaussianEnd
open scoped Polynomial
noncomputable section
variable {R K:Type} [CommRing R] [IsDedekindDomain R] [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    {v : HeightOneSpectrum R} [DecidableEq (v.adicCompletion K)]
theorem on_model (n i:(v.adicCompletionIntegers K)) (hi:i^2= -1) {p:ℕ} (a:GaussianInt) (hnorm:a.re^2+a.im^2=(p:ℤ))
    (hu:IsUnit ((a.re:(v.adicCompletionIntegers K))-(a.im:(v.adicCompletionIntegers K))*i)) (r:ℕ) (Z:(E n).formalGroupLaw.Points) (hz:addOrderOf Z=p^r)
    (W:WeierstrassCurve (v.adicCompletion K)) [W.IsElliptic] (hW:W=E (n:(v.adicCompletion K))) :
    ∃ T : W.toAffine.Point,
      T=formalPoint ((base_curve n).trans hW.symm) Z ∧ addOrderOf T=p^r ∧
      endo (quarter hW (i:(v.adicCompletion K)) (by exact_mod_cast hi)) (a^r).re (a^r).im T=0 := by
  subst W
  have hk : p^r • Z=0 := hz ▸ addOrderOf_nsmul_eq_zero Z
  have he : quarter (n:=(n:(v.adicCompletion K))) rfl (i:(v.adicCompletion K)) (by exact_mod_cast hi)=
      TunnellLocalCM.gaussianI (n:(v.adicCompletion K)) (i:(v.adicCompletion K)) (by exact_mod_cast hi) := by ext T; cases T <;> rfl
  let T := toPoint n Z
  have hI := TunnellLocalCM.gaussianI_square (n:(v.adicCompletion K)) (i:(v.adicCompletion K)) (by exact_mod_cast hi)
  refine ⟨T,rfl,(addOrderOf_injective (toPoint n) (formalPoint_injective (base_curve n)) Z).trans hz,?_⟩
  rw [he,← TunnellLocalCMCoordDegree.endo_iterate _ hI]
  exact TunnellFormalPrimaryCM.primary_of_nsmul n i hi a.re a.im hnorm hu r Z hk
theorem order_in_place {A:Type} [CommRing A] [IsLocalRing A] (f:A→+*(v.adicCompletionIntegers K)) (n:A) {p:ℕ} [Fact p.Prime]
    (hl:f (PowerSeries.coeff 1 ((E n).formalGroupLaw.mulSeries p))≠0)
    (r:ℕ) {P:A[X]} {U:PowerSeries A}
    (hfac:(TunnellFormalPrimitive.primitive ((E n).formalGroupLaw.mulSeries p) r).IsWeierstrassFactorization P U)
    {t:(v.adicCompletionIntegers K)} (ht:t∈maximalIdeal (v.adicCompletionIntegers K)) (hroot:P.eval₂ f t=0) :
    addOrderOf (show (E (f n)).formalGroupLaw.Points from fun _ => ⟨t,ht⟩)=p^(r+1) := by
  haveI : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  haveI : CharZero (v.adicCompletionIntegers K) := (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)).charZero
  have h := TunnellFormalPrimitivePoint.root_of_prepared f (E n) hl r hfac ht hroot
  have hW : (E n).map f=E (f n) := by ext <;> simp [E,WeierstrassCurve.map]
  rwa [hW] at h
end
end TunnellPrimitiveModel
end


/- Signed Hasse invariant -/
section
namespace TunnellPreparedHasse

open PowerSeries IsLocalRing
open scoped Polynomial

variable {A : Type*} {B : Type} [CommRing A] [IsDomain A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B]

private lemma top_coeff {g U : A⟦X⟧} {P : A[X]} (h : g.IsWeierstrassFactorization P U) :
    residue A (coeff P.natDegree g) = residue A (constantCoeff U) := by
  let ρ := residue A
  have hmap : map ρ g = X^P.natDegree * map ρ U := by
    rw [h.eq_mul, map_mul, ← Polynomial.polynomial_map_coe]
    have hρ : P.map ρ = Polynomial.X^P.natDegree := h.isDistinguishedAt.map_eq_X_pow
    rw [hρ]
    simp
  have hc := congrArg (coeff (0+P.natDegree)) hmap
  rw [coeff_X_pow_mul] at hc
  simpa [ρ] using hc

/-- If a height-one primitive polynomial has root t, the residue of π/t^d
equals minus the first nonzero coefficient of its reduced division series. -/
theorem signed_unit (f : A →+* B) [IsLocalHom f] {π : A} (hπ : maximalIdeal A = Ideal.span {π})
    (hπ₀ : π ≠ 0) {g U : A⟦X⟧} {P : A[X]} (h : g.IsWeierstrassFactorization P U)
    (he : P.IsEisensteinAt (maximalIdeal A)) (hd : 0 < P.natDegree)
    (hg : constantCoeff g = π) (t : B) (ht : P.eval₂ f t = 0) :
    t ∈ maximalIdeal B ∧ ∃ u : Bˣ, (u:B) * t^P.natDegree = f π ∧
        residue B (u:B) = -residue B (f (coeff P.natDegree g)) := by
  obtain ⟨hmem,a,v,h₀,hpow,hres⟩ := TunnellEisensteinRoot.root_relation f hπ h.isDistinguishedAt.monic he hd t ht
  have ha : (a:A)*constantCoeff U=1 := by
    apply mul_left_cancel₀ hπ₀
    rw [←mul_assoc,←h₀,mul_one,←hg,h.eq_mul,map_mul]
    simp
  have hprod : residue B (v:B) * (-residue B (f (coeff P.natDegree g)))=1 := by
    rw [hres,neg_mul_neg]
    have hcoe := congrArg (ResidueField.map f) (top_coeff h)
    simp only [ResidueField.map_residue] at hcoe
    rw [hcoe,←map_mul,←map_mul,ha,map_one,map_one]
  refine ⟨hmem,v⁻¹,?_,?_⟩
  · rw [hpow,mul_left_comm]
    simp
  · have hx := congrArg (fun b : ResidueField B => residue B ((v⁻¹:Bˣ):B) * b) hprod
    rw [←mul_assoc,←map_mul,Units.inv_mul, map_one, one_mul,mul_one] at hx
    exact hx.symm


end TunnellPreparedHasse
end

/- First division coefficient -/
section
namespace TunnellFirstPlacePowers
open IsLocalRing PowerSeries TunnellFormalPrimitive TunnellPadicDivisionSeries TunnellCoates
open scoped Polynomial
noncomputable section
variable {p:ℕ} [Fact p.Prime]


theorem first_data (n:ℕ) :
    let F:=((E (n:(IntegerRing p))).formalGroupLaw.mulSeries p)
    constantCoeff (primitive F 0)=(p:(IntegerRing p)) ∧ coeff (p-1) (primitive F 0)=coeff p F := by
  let F:=((E (n:(IntegerRing p))).formalGroupLaw.mulSeries p)
  have hr:primitive F 0=quotient F := by
    change (quotient F).subst (X:(IntegerRing p)⟦X⟧)=_
    rw [←map_algebraMap_eq_subst_X (S:=(IntegerRing p)),Algebra.algebraMap_self,map_id]; rfl
  change constantCoeff (primitive F 0)=(p:(IntegerRing p)) ∧ coeff (p-1) (primitive F 0)=coeff p F
  rw [hr]
  have hp:0<p := (Fact.out:p.Prime).pos
  constructor
  · simpa [quotient,F] using ChabautyColeman.coeff_single_mulSeries (E (n:(IntegerRing p))).formalGroupLaw p
  · simp [quotient,show p-1+1=p by omega]


end
end TunnellFirstPlacePowers
end

/- Formal parameter -/
section
namespace TunnellTameParameter
open IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WeierstrassCurve WeierstrassCurve.Affine
open TunnellKummer
noncomputable section

def parameter {K:Type*} [Field K] {W:WeierstrassCurve K} : W.toAffine.Point→K
  | .zero => 0
  | .some x y _ => -x/y

variable {R K:Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {v:HeightOneSpectrum R} [DecidableEq (v.adicCompletion K)]
variable {W:WeierstrassCurve (v.adicCompletion K)} {W₀:WeierstrassCurve (v.adicCompletionIntegers K)}
    (hW:W₀.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))=W) [W.IsElliptic]

theorem parameter_formal (Z:W₀.formalGroupLaw.Points) :
    parameter (formalPoint hW Z)=((Z ():(v.adicCompletionIntegers K)):(v.adicCompletion K)) := by
  by_cases hz:(Z ():(v.adicCompletionIntegers K))=0
  · rw [formalPoint_of_param_eq_zero hW hz,hz]; rfl
  rw [formalPoint_of_param_ne_zero hW hz]
  have hw : ((W₀.wEval (Z ():(v.adicCompletionIntegers K)):(v.adicCompletionIntegers K)):(v.adicCompletion K))≠0 := by exact_mod_cast W₀.wEval_ne_zero (Z ()).2 hz
  change -(↑(Z ():(v.adicCompletionIntegers K))/(W₀.wEval (Z ():(v.adicCompletionIntegers K)):(v.adicCompletion K)))/(-1/(W₀.wEval (Z ():(v.adicCompletionIntegers K)):(v.adicCompletion K)))=_
  field_simp


end
end TunnellTameParameter
end

/- Signed first division point -/
section
namespace TunnellSignedLocalAffine

open IsLocalRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WeierstrassCurve WeierstrassCurve.Affine
open TunnellCoates TunnellKummer TunnellCMTorsionField TunnellFormalQuarter TunnellGaussianEnd
open TunnellPadicDivisionSeries TunnellLocalDivisibility TunnellPreparedRootPlace
open scoped Polynomial Classical

noncomputable section

set_option maxHeartbeats 1700000 in
def Certificate:Prop :=
  ∀ (n p:ℕ) (hp:p.Prime),0<n → p%4=1 → ¬p∣2*n → ∀ q:GaussianInt,q.norm.natAbs=p →
  let v:HeightOneSpectrum ℤ:=Rat.HeightOneSpectrum.primesEquiv.symm ⟨p,hp⟩
  let Q:Type:=v.adicCompletion ℚ
  let Z:ValuationSubring (v.adicCompletion ℚ):=v.adicCompletionIntegers ℚ
  ∀ j:Z,j^2= -1 → IsUnit ((Int.castRingHom Z) q.re-(Int.castRingHom Z) q.im*j) →
  ∃ (N:Type) (fN:Field N),letI:=fN;
  ∃ R:ValuationSubring N,IsDiscreteValuationRing R ∧ ∃ (g:Q→+*N) (f:Z→+*R),IsLocalHom f ∧
    (∀ z:Z,(f z:N)=g z.val) ∧ ∃ (s:R) (u:Rˣ),s∈maximalIdeal R ∧
    (u:R)*s^(p-1)=(p:R) ∧ residue R (u:R)≠ -1 ∧
    (letI:Algebra Q N:=g.toAlgebra; (minpoly Q (s:N)).natDegree=p-1) ∧
    let W:WeierstrassCurve N:=⟨0,0,0,-(n:N)^2,0⟩
    ∃ (x y:N) (h:W.toAffine.Nonsingular x y) (l:W.toAffine.Nonsingular (-x) ((f j:N)*y)),
    let P:=WeierstrassCurve.Affine.Point.some x y h;
    -x/y=(s:N) ∧ addOrderOf P=p ∧ q.re • P+q.im • (.some (-x) ((f j:N)*y) l)=0

set_option maxHeartbeats 1600000 in
theorem result : Certificate := by
  classical
  refine fun n p hp hn hmod hgood q hq j hj hu => ?_
  letI : Fact p.Prime := ⟨hp⟩
  let r:ℕ:=0
  let A := IntegerRing p
  let K := Local p
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hsplit : p=4*(p/4)+1 := by omega
  obtain ⟨P,U,hfac,hd,he,hH⟩ := equations hsplit (fun h => hgood (dvd_mul_of_dvd_right h 2)) r
  have hd₀ : 0<P.natDegree := by rw [hd]; exact Nat.totient_pos.mpr (pow_pos hp.pos _)
  obtain ⟨s⟩ := exists_root_place (K:=K) hfac.isDistinguishedAt.monic he hd₀
  let B := s.v.adicCompletionIntegers s.L
  let N := s.v.adicCompletion s.L
  letI : Algebra K N := s.embed.toAlgebra
  haveI : CharZero N := charZero_of_injective_algebraMap s.embed.injective
  haveI : CharZero B := (algebraMap B N).charZero
  let nB := s.f (n:A)
  let iB := s.f j
  have hiB : iB^2= -1 := by simpa [iB] using congrArg s.f hj
  obtain ⟨ht,_,u,_,hrelation,_⟩ := TunnellEisensteinRoot.root_relation s.f (base_uniformizer (p:=p)).1
    hfac.isDistinguishedAt.monic he hd₀ s.t s.root
  let Z : (E nB).formalGroupLaw.Points := fun _ => ⟨s.t,ht⟩
  have hlin : s.f (PowerSeries.coeff 1 ((E (n:A)).formalGroupLaw.mulSeries p))≠0 := by
    have co : PowerSeries.coeff 1 ((E (n:A)).formalGroupLaw.mulSeries p)=(p:A) := ChabautyColeman.coeff_single_mulSeries _ _
    rw [co,map_natCast]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  have hz := TunnellPrimitiveModel.order_in_place s.f (n:A) hlin r hfac ht s.root
  change addOrderOf Z=p^(r+1) at hz
  let W := E (n:N)
  have hW : W=E (nB:N) := by simp [W,nB]
  haveI : W.IsElliptic := E_elliptic (by norm_num) (by exact_mod_cast hn.ne')
  have hunit : IsUnit ((q.re:B)-(q.im:B)*iB) := by simpa [iB] using hu.map s.f
  have hnorm : q.re^2+q.im^2=(p:ℤ) := by
    have en : q.norm=(p:ℤ) := (Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)).symm.trans
      (congrArg (fun x:ℕ => (x:ℤ)) hq)
    simpa [Zsqrtd.norm,pow_two] using en
  obtain ⟨Q,hQ,hQo,hQt⟩ := TunnellPrimitiveModel.on_model nB iB hiB q hnorm hunit (r+1) Z hz W hW
  have hdeg : (minpoly K (s.t:N)).natDegree=Nat.totient (p^(r+1)) := by
    rw [root_minpoly hfac.isDistinguishedAt.monic he hd₀ s,hfac.isDistinguishedAt.monic.natDegree_map,hd]
  have hd' : P.natDegree=p-1 :=by simpa [r,Nat.totient_prime hp] using hd
  haveI : CharZero A := (algebraMap A K).charZero
  obtain ⟨_,b,hb,hsig⟩ := TunnellPreparedHasse.signed_unit s.f (base_uniformizer (p:=p)).1
    (Nat.cast_ne_zero.mpr hp.ne_zero) hfac he hd₀ (TunnellFirstPlacePowers.first_data n).1 s.t s.root
  rw [hd',map_natCast] at hb
  have hsign:residue B (b:B)≠ -1:=by
    rw [hd',(TunnellFirstPlacePowers.first_data n).2] at hsig
    intro hbad
    rw [hbad,neg_inj] at hsig
    apply hH
    apply (ResidueField.map s.f).injective
    simpa only [ResidueField.map_residue,map_one] using hsig.symm
  refine ⟨N,inferInstance,B,inferInstance,s.embed,s.f,inferInstance,s.compat,s.t,b,ht,hb,hsign,?_,?_⟩
  · simpa [r,Nat.totient_prime hp] using hdeg
  have hpar:TunnellTameParameter.parameter Q=(s.t:N):=by
    rw [hQ,TunnellTameParameter.parameter_formal]
  have hoQ : addOrderOf Q=p := by simpa [r] using hQo
  have htQ : TunnellGaussianEnd.endo (TunnellGaussianEnd.quarter hW (iB:N) (by exact_mod_cast hiB)) q.re q.im Q=0 := by
    simpa [r] using hQt
  cases Q with
  | zero =>
    have e : (1:ℕ)=p := (addOrderOf_zero (G:=W.toAffine.Point)).symm.trans hoQ
    have := hp.one_lt
    omega
  | some x y k =>
    have l : W.toAffine.Nonsingular (-x) ((iB:N)*y) := by
      apply Affine.equation_iff_nonsingular.mp
      apply (E_equation _ _ _).mpr
      have hiN : (iB:N)^2= -1 := by exact_mod_cast hiB
      rw [mul_pow,hiN,(E_equation _ _ _).mp k.1]
      ring
    refine ⟨x,y,k,l,hpar,hoQ,?_⟩
    exact htQ

end
end TunnellSignedLocalAffine


/-! A normalized pth-power polynomial converts the principal-unit equation into a simple-root application of Hensel's lemma. -/
namespace OMA.NormalizedPrincipalPowers
open IsLocalRing
open scoped Classical
open Polynomial
variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]

private def coef (p:ℕ) (t u:R) (k:ℕ) : R := u*(p.choose k / p : ℕ)*t^(k-1)

private noncomputable def liftPoly (p:ℕ) (t u c:R) : R[X] :=
  X^p + ((∑ k ∈ Finset.range p, C (coef p t u k)*X^k)-C c)

private lemma monic_lift [Nontrivial R] (t u c:R) : (liftPoly p t u c).Monic := by
  apply monic_X_pow_add
  apply (degree_sub_le _ _).trans_lt
  apply max_lt
  · apply (degree_sum_le _ _).trans_lt
    apply (Finset.sup_lt_iff (WithBot.bot_lt_coe p)).mpr
    intro k hk
    exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))
  · exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (Fact.out:p.Prime).pos)

private lemma lift_evaluation (t u c y:R) (hu : u*t^(p-1)=(p:R)) :
    t^p*(liftPoly p t u c).eval y=(1+t*y)^p-(1+t^p*c) := by
  classical
  have hp : p.Prime := Fact.out
  have term (k:ℕ) (hk:k∈Finset.range p) :
      (t*y)^k * (p.choose k:R) = t^p*(coef p t u k*y^k) + if k=0 then 1 else 0 := by
    by_cases h0 : k=0
    · subst k; simp [coef,Nat.div_eq_of_lt hp.one_lt]
    · have hpk := Nat.mul_div_cancel' (hp.dvd_choose_self h0 (Finset.mem_range.mp hk))
      have hc : (p:R)*(p.choose k/p:ℕ)=(p.choose k:R) := by simpa only [Nat.cast_mul] using congrArg ((↑):ℕ→R) hpk
      have he : t^p*t^(k-1)=t^(p-1)*t^k := by
        rw [←pow_add,←pow_add,show p+(k-1)=p-1+k by have := hp.pos; omega]
      simp only [if_neg h0,add_zero,coef,mul_pow]
      linear_combination -t^k*y^k*hc - (p.choose k/p:ℕ)*t^k*y^k*hu - u*(p.choose k/p:ℕ)*y^k*he
  have hh := Finset.sum_congr rfl term
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hh
  simp only [Finset.sum_ite_eq',Finset.mem_range.mpr hp.pos,if_true] at hh
  rw [add_comm 1,add_pow,Finset.sum_range_succ]
  simp only [one_pow,mul_one,zero_le,pow_zero,Nat.choose_self,Nat.cast_one,one_mul] 
  simp only [liftPoly,eval_add,eval_sub,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  rw [hh,mul_pow]; ring

private lemma lift_reduction (ρ:R→+* ZMod p) (t u c:R) (ht : ρ t=0) :
    (liftPoly p t u c).map ρ = X^p + (C (ρ u)*X-C (ρ c)) := by
  classical
  have hp:p.Prime := Fact.out
  simp only [liftPoly,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C]
  congr 2
  rw [Finset.sum_eq_single 1]
  · simp [coef,Nat.div_self hp.pos]
  · intro k hk h1
    by_cases h0:k=0
    · subst k; simp [coef,Nat.div_eq_of_lt hp.one_lt]
    · have : k-1≠0 := by omega
      simp [coef,ht,zero_pow this]
  · simp [Finset.mem_range.mpr hp.one_lt]

open IsLocalRing in
private lemma lift_root [HenselianLocalRing R] (ρ:R→+*ZMod p) (hsur:Function.Surjective ρ)
    (t u c:R) (ht:ρ t=0) (hu : u*t^(p-1)=(p:R)) (hunit:ρ u≠0)
    (y₀:ZMod p) (hy : y₀+ρ u*y₀=ρ c) :
    ∃ y:R, (1+t*y)^p = 1+t^p*c ∧ ρ y=y₀ := by
  have : Nontrivial R := ρ.domain_nontrivial
  let f := liftPoly p t u c
  have hr := lift_reduction ρ t u c ht
  have hiff : HenselianLocalRing R ↔ ∀ {J : Type} [Field J], ∀ (π : R →+* J), Function.Surjective π →
      ∀ q : R[X], q.Monic → ∀ y₀ : J, q.eval₂ π y₀=0 → q.derivative.eval₂ π y₀≠0 →
        ∃ y:R, q.IsRoot y ∧ π y=y₀ :=
    (HenselianLocalRing.TFAE R).out 0 2 rfl rfl
  obtain ⟨y,hyf,hyr⟩ := hiff.mp (show HenselianLocalRing R from inferInstance) (J:=ZMod p) ρ hsur f (monic_lift t u c) y₀ (by
      rw [eval₂_eq_eval_map,show f.map ρ=_ from hr]; simp [ZMod.pow_card]; linear_combination hy) (by
      rw [eval₂_eq_eval_map,←derivative_map,show f.map ρ=_ from hr]
      simpa [derivative_X_pow] using hunit)
  have h := lift_evaluation t u c y hu
  have hef : (liftPoly p t u c).eval y=0 := hyf
  rw [hef,mul_zero] at h
  exact ⟨y,sub_eq_zero.mp h.symm,hyr⟩

/-- The normalized p-th power map is surjective at depth p whenever the
first ramification unit has residue distinct from zero and minus one. -/
theorem pth_root_principal_of_residue [HenselianLocalRing R] (ρ:R→+*ZMod p)
    (hsur:Function.Surjective ρ) (t u:R) (ht:ρ t=0) (hu:u*t^(p-1)=(p:R))
    (hunit:ρ u≠0) (h1:1+ρ u≠0) (c:R) : ∃ y:R, (1+t*y)^p=1+t^p*c := by
  obtain ⟨y,hy,_⟩ := lift_root ρ hsur t u c ht hu hunit (ρ c/(1+ρ u)) (by field_simp)
  exact ⟨y,hy⟩

private theorem powers_of_uniformizer {R:Type} [CommRing R] [IsDomain R] [IsLocalRing R] (p:ℕ) (s t:R)
    (hs:maximalIdeal R=Ideal.span {s}) (ht:maximalIdeal R=Ideal.span {t})
    (h:∀c:R,∃y:R,(1+s*y)^p=1+s^p*c) (c:R) : ∃y:R,(1+t*y)^p=1+t^p*c := by
  obtain ⟨u,hu⟩:=Ideal.span_singleton_eq_span_singleton.mp (hs.symm.trans ht)
  obtain ⟨y,hy⟩:=h ((u:R)^p*c)
  refine ⟨(↑u⁻¹:R)*y,?_⟩
  rw [←hu]
  have he:(s*(u:R))*((↑u⁻¹:R)*y)=s*y:=by
    calc _=s*((u:R)*↑u⁻¹)*y:=by ring
         _=s*y:=by rw [Units.mul_inv,mul_one]
  rw [he,mul_pow,mul_assoc]
  exact hy


theorem surjective (O:Type) [CommRing O] [IsDomain O] [HenselianLocalRing O] (p:ℕ) (hp:p.Prime)
    (fields:Nonempty (ResidueField O≃+*ZMod p)) (s:O) (u:Oˣ) (hs:maximalIdeal O=Ideal.span {s})
    (hu:(u:O)*s^(p-1)=(p:O)) (hr:residue O (u:O)≠ -1) (t:O) (ht:maximalIdeal O=Ideal.span {t}) :
    ∀c:O,∃y:O,(1+t*y)^p=1+t^p*c := by
  letI:Fact p.Prime:=⟨hp⟩
  obtain ⟨ρ⟩:=fields
  let r:=ρ.toRingHom.comp (residue O)
  have hm:s∈maximalIdeal O:=hs ▸ Ideal.mem_span_singleton_self _
  have hz:r s=0:=by change ρ (residue O s)=0; rw [(residue_eq_zero_iff _).mpr hm,map_zero]
  have h₁:1+r (u:O)≠0:=by
    intro eq
    apply hr
    apply ρ.injective
    change 1+ρ (residue O (u:O))=0 at eq
    rw [map_neg,map_one]
    linear_combination eq
  exact powers_of_uniformizer p s t hs ht
    (pth_root_principal_of_residue r (ρ.surjective.comp residue_surjective) s (u:O) hz hu (u.isUnit.map r).ne_zero h₁)

end OMA.NormalizedPrincipalPowers


section
open Set MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing
open TunnellCMLemniscate TunnellCoates
open scoped Classical NumberField

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1.H2 := by
  refine fun n hn M hm₁ hm₂ p hp hmod good q hq hT w z hz he => ?_
  have hm : M = twistPeriods n hn := by
    obtain ⟨s, t, h⟩ := M
    change s = (realPeriod n : ℂ) at hm₁
    change t = I * (realPeriod n : ℂ) at hm₂
    subst s
    subst t
    rfl
  subst M
  have localdata := TunnellSignedLocalAffine.result n p hp hn hmod good q hq
  obtain ⟨ρ, s, u, hs, hu, hr⟩ := TunnellSignedFirstTransfer.transfer n hn hp hmod q hq localdata hT w z hz he
  exact ⟨ρ, OMA.NormalizedPrincipalPowers.surjective _ p hp ρ s u hs hu hr⟩
end
