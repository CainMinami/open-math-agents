-- Adapted from proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.lean of this repository.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1_H3_R1
import Mathlib

namespace TunnellGroupedPart1
open NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 3000000 in
def Statement : Prop :=
∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
  let L := w.adicCompletion F
  ∃ p : HeightOneSpectrum (𝓞 ℚ), ∃ i : p.adicCompletion ℚ →+* L,
    Continuous i ∧ (letI := i.toAlgebra; FiniteDimensional (p.adicCompletion ℚ) L) ∧
    ∀ (d : L ≃+* L), (∀ z : L, Valued.v (d z) = Valued.v z) →
      ∀ z : p.adicCompletion ℚ, d (i z) = i z
end TunnellGroupedPart1

section

namespace TunnellTensorFactors
open scoped TensorProduct WithZero NumberField Classical
open IsDedekindDomain NumberField

theorem actual_eval {D N : Type} [Field D] [NumberField D] [Field N] [NumberField N]
    [Algebra D N] [FiniteDimensional D N]
    (v : HeightOneSpectrum (𝓞 D)) (t : HeightOneSpectrum (𝓞 N))
    (f : v.adicCompletion D →+* t.adicCompletion N) (hf : Continuous f)
    (hc : ∀ c : D, f (algebraMap D _ c) = algebraMap N _ (algebraMap D N c)) :
    letI : Algebra (v.adicCompletion D) (t.adicCompletion N) := f.toAlgebra
    ∃ e : v.adicCompletion D ⊗[D] N →ₐ[v.adicCompletion D] t.adicCompletion N, Function.Surjective e := by
  let K := v.adicCompletion D
  let W := t.adicCompletion N
  letI : NontriviallyNormedField K := Valued.toNontriviallyNormedField K ℤᵐ⁰
  letI : Algebra K W := f.toAlgebra
  letI : Algebra D W := ((algebraMap N W).comp (algebraMap D N)).toAlgebra
  letI : IsScalarTower D K W := IsScalarTower.of_algebraMap_eq fun x => (hc x).symm
  letI : ContinuousSMul K W := continuousSMul_of_algebraMap K W hf
  let j : N →ₐ[D] W := ⟨algebraMap N W,fun _ => rfl⟩
  let e : K ⊗[D] N →ₐ[K] W := Algebra.TensorProduct.lift (Algebra.ofId K W) j (fun _ _ => Commute.all ..)
  refine ⟨e,fun y => ?_⟩
  haveI : FiniteDimensional K e.range := Module.Finite.of_surjective e.rangeRestrict.toLinearMap e.rangeRestrict_surjective
  have h : IsClosed (e.range : Set W) := e.range.toSubmodule.closed_of_finiteDimensional
  apply (t.denseRange_algebraMap N).induction_on (p:=fun y => y ∈ e.range) y h
  intro x
  refine ⟨1 ⊗ₜ[D] x,?_⟩
  simp [e, j]
  rfl

end TunnellTensorFactors

namespace TunnellCompletionRestriction
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open scoped NumberField Uniformity
noncomputable section

private theorem basis {F:Type*} [Field F] [Valued F ℤᵐ⁰] (hs:Function.Surjective (Valued.v (R:=F))) :
    (uniformity F).HasBasis (fun _:ℤ => True) (fun k => {q:F×F | Valued.v (q.2-q.1)<exp k}) := by
  apply (Valued.hasBasis_uniformity F ℤᵐ⁰).to_hasBasis
  · intro u _
    let a:ℤᵐ⁰:=MonoidWithZeroHom.ValueGroup₀.embedding u.val
    have ha:a≠0 := MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero u
    refine ⟨log a,trivial,fun x hx => ?_⟩
    change Valued.v.restrict _<u.val
    rw [Valuation.restrict_lt_iff_lt_embedding]
    change Valued.v _<exp (log a) at hx
    rwa [exp_log ha] at hx
  · intro k _
    obtain ⟨z,hz⟩:=hs (exp k)
    have hn : ((Valued.v (R:=F)).restrict z)≠0 := (Valuation.ne_zero_iff _).mpr (by intro hh; rw [hh,map_zero] at hz; exact exp_ne_zero hz.symm)
    refine ⟨Units.mk0 _ hn,trivial,fun x hx => ?_⟩
    change Valued.v.restrict _<Valued.v.restrict z at hx
    rw [Valuation.restrict_lt_iff,hz] at hx
    exact hx

theorem uniform_inducing {F N:Type*} [Field F] [Field N] [Valued F ℤᵐ⁰] [Valued N ℤᵐ⁰]
    (hs:Function.Surjective (Valued.v (R:=F))) (ht:Function.Surjective (Valued.v (R:=N)))
    (φ:F→+*N) {e:ℕ} (he:0<e) (h:∀x:F,Valued.v (φ x)=Valued.v x^e) : IsUniformInducing φ := by
  apply ((basis hs).isUniformInducing_iff (basis ht)).mpr
  constructor
  · intro j _
    let k:=min j 0
    have hk : k≤0 := min_le_right _ _
    have hkj : (e:ℤ)*k≤j := (show (e:ℤ)*k≤1*k from mul_le_mul_of_nonpos_right (by exact_mod_cast he) hk).trans (by rw [one_mul]; exact min_le_left j 0)
    refine ⟨k,trivial,fun x y hxy => ?_⟩
    change Valued.v (φ y-φ x)<exp j
    change Valued.v (y-x)<exp k at hxy
    rw [←map_sub,h]
    refine (pow_lt_pow_left₀ hxy zero_le he.ne').trans_le ?_
    rw [←exp_nsmul,exp_le_exp,Int.nsmul_eq_mul]; exact hkj
  · intro k _
    refine ⟨(e:ℤ)*k,trivial,fun x y hxy => ?_⟩
    change Valued.v (φ y-φ x)<exp ((e:ℤ)*k) at hxy
    rw [←map_sub,h,←Int.nsmul_eq_mul,exp_nsmul] at hxy
    exact (pow_lt_pow_iff_left₀ zero_le zero_le he.ne').mp hxy

end
end TunnellCompletionRestriction

namespace TunnellArtinRationalBase
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Classical TensorProduct NumberField WithZero

theorem rationalBase : TunnellGroupedPart1.Statement := by
  intro F _ _ w L
  let p : HeightOneSpectrum (𝓞 ℚ) :=
    ⟨w.asIdeal.under (𝓞 ℚ), inferInstance, Ideal.under_ne_bot (𝓞 ℚ) w.ne_bot⟩
  let : w.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  let g := algebraMap (WithVal (p.valuation ℚ)) (WithVal (w.valuation F))
  have hg : UniformContinuous g := uniformContinuous_algebraMap_liesOver (K:=ℚ) (L:=F) p w
  let i := (adicCompletion.equiv F w).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom g hg.continuous).comp (adicCompletion.equiv ℚ p).toRingHom)
  have hi : Continuous i := (adicCompletion.continuous_ofCompletion F w).comp
    (UniformSpace.Completion.continuous_map.comp (adicCompletion.continuous_toCompletion ℚ p))
  have hc (q : ℚ) : i (algebraMap ℚ _ q) = algebraMap F _ (algebraMap ℚ F q) := by
    apply adicCompletion.ext
    change UniformSpace.Completion.mapRingHom g hg.continuous
      (((WithVal.equiv (p.valuation ℚ)).symm q : WithVal _) : (p.valuation ℚ).Completion) = _
    rw [UniformSpace.Completion.mapRingHom_coe]
    rfl
  refine ⟨p,i,hi,?_,?_⟩
  · let : Algebra (p.adicCompletion ℚ) L := i.toAlgebra
    obtain ⟨e,he⟩ := TunnellTensorFactors.actual_eval p w i hi hc
    exact Module.Finite.of_surjective e.toLinearMap he
  · intro d hd z
    have hcont : Continuous d := (TunnellCompletionRestriction.uniform_inducing
      (w.valuedAdicCompletion_surjective F) (w.valuedAdicCompletion_surjective F) d.toRingHom
      (e:=1) Nat.zero_lt_one (fun t => (hd t).trans (pow_one _).symm)).uniformContinuous.continuous
    have eq := (p.denseRange_algebraMap ℚ).equalizer (hcont.comp hi) hi (by
      funext q
      change d (i (algebraMap ℚ _ q)) = i (algebraMap ℚ _ q)
      have rat : i (algebraMap ℚ _ q) = (q : L) := by
        simpa only [Rat.cast_id, RingHom.comp_apply] using (map_ratCast (i.comp (algebraMap ℚ _)) q)
      rw [rat, map_ratCast])
    exact congrFun eq z

end TunnellArtinRationalBase

theorem TunnellGroupedPart1.result : TunnellGroupedPart1.Statement := TunnellArtinRationalBase.rationalBase
end

namespace TunnellGroupedPart2
open NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 3000000 in
def Statement : Prop :=
∀ (p : HeightOneSpectrum (𝓞 ℚ)), let k := p.adicCompletion ℚ
  let Ω := SeparableClosure k
  let A := Rep.ofAlgebraAutOnUnits k Ω
  let G := Gal(Ω/k)
  let S := ClosedSubgroup G
  let U := fun H : S => H.toSubgroup
  letI : Module ℤ A.V := A.hV2
  let B := fun H : S => (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
  let M := fun H J : S => (U J).subgroupOf (U H)
  (∀ (H J : S) [(U H).FiniteIndex], J ≤ H → ∀ [(M H J).Normal] [Fintype (U H ⧸ M H J)]
    [IsMulCommutative (U H ⧸ M H J)], let Q := U H ⧸ M H J
    ∃ f : B H →+ Additive Q, Function.Surjective f ∧
      (∀ a, f a = 0 ↔ ∃ b : B J, ∑ᶠ q : Q, A.ρ q.out.val b.val = a.val) ∧
      ∀ s : G, (U H).map (MulAut.conj s) = U H → (U J).map (MulAut.conj s) = U J →
        ∀ (x y : B H) (a b : U H), y.val = A.ρ s x.val → b.val = s * a.val * s⁻¹ →
        f x = Additive.ofMul (a : Q) → f y = Additive.ofMul (b : Q)) →
  ∀ (L Y : Type) [Field L] [Algebra k L] [FiniteDimensional k L]
    [Field Y] [Algebra L Y] [FiniteDimensional L Y] [IsAbelianGalois L Y]
    [Algebra k Y] [IsScalarTower k L Y],
    ∃ f : Lˣ →* Gal(Y/L), Function.Surjective f ∧
      f.ker = (Units.map (Algebra.norm L (S := Y))).range ∧
      ∀ (d : Gal(L/k)) (s : Gal(Y/k)), (∀ z : L, s (algebraMap L Y z) = algebraMap L Y (d z)) →
        ∀ (u : Lˣ) (z : Y), s (f u z) = f (Units.map d.toMonoidHom u) (s z)
end TunnellGroupedPart2

section

/-! Equivariant field realization of the abstract reciprocity symbol. The fixed-unit equivalence and closed fixing subgroup are adapted from ClassFieldTheory, revision 2e6280f9d2579705a0cc6c76ec68c2b60f9c601a, https://github.com/n-yamaguchi-0729/ClassFieldTheory. -/
/- Portions adapted under the Apache License, Version 2.0 (see upstream source). -/
open scoped Classical
namespace TunnellAbstractNormCoordinates
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G]
abbrev U (H : ClosedSubgroup G) := H.toSubgroup
abbrev M (H J : ClosedSubgroup G) := (U J).subgroupOf (U H)
abbrev B (A : Rep ℤ G) (H : ClosedSubgroup G) :=
  letI : Module ℤ A.V := A.hV2
  (Representation.invariants (A.ρ.comp (U H).subtype)).toAddSubgroup
abbrev N (A : Rep ℤ G) (H J : ClosedSubgroup G) (a : A.V) :=
  ∃ b : B A J, ∑ᶠ q : U H ⧸ M H J, A.ρ q.out.val b.val = a


end
end TunnellAbstractNormCoordinates

namespace RamificationTheory
noncomputable abbrev closedFixingSubgroup
    (k Ω : Type*) [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]
    (K : IntermediateField k Ω) : ClosedSubgroup Gal(Ω/k) :=
  ⟨K.fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed K⟩
end RamificationTheory

namespace LocalClassFieldTheory
open RamificationTheory
noncomputable section

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]

/-- The actual Galois representation on `Ωˣ`, written additively for the
group-cohomology API. -/
abbrev galoisAmbientUnitsRep : Rep ℤ (Gal(Ω / K)) :=
  Rep.ofAlgebraAutOnUnits K Ω

/-- Inclusion of the units of an intermediate field into the units of the
chosen Galois ambient field, in additive notation. -/
def intermediateFieldUnitsToGaloisAmbient
    (E : IntermediateField K Ω) :
    Additive Eˣ →+ Additive Ωˣ :=
  MonoidHom.toAdditive (Units.map E.val.toRingHom)

/-- States the theorem `intermediateFieldUnitsToGaloisAmbient_apply`. -/
@[simp]
theorem intermediateFieldUnitsToGaloisAmbient_apply
    (E : IntermediateField K Ω) (x : Eˣ) :
    intermediateFieldUnitsToGaloisAmbient K Ω E (Additive.ofMul x) =
      Additive.ofMul (Units.map E.val.toRingHom x) :=
  rfl

variable [IsGalois K Ω]

/-- An ambient unit is fixed by `Gal(Ω/E)` exactly when its underlying
field element belongs to `E`. -/
theorem mem_galoisAmbientUnits_fixed_iff
    (E : IntermediateField K Ω)
    (x : Additive Ωˣ) :
    x ∈ TunnellAbstractNormCoordinates.B (galoisAmbientUnitsRep K Ω)
        (closedFixingSubgroup K Ω E) ↔
      ((Additive.toMul x : Ωˣ) : Ω) ∈ E := by
  change
    (show galoisAmbientUnitsRep K Ω from x) ∈
        TunnellAbstractNormCoordinates.B (galoisAmbientUnitsRep K Ω)
          (closedFixingSubgroup K Ω E) ↔
      ((Additive.toMul x : Ωˣ) : Ω) ∈ E
  change (∀ g : (closedFixingSubgroup K Ω E).toSubgroup, (Rep.ofAlgebraAutOnUnits K Ω).ρ g.val x = x) ↔ _
  constructor
  · intro hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup E,
      IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have hσclosed :
        σ ∈ (closedFixingSubgroup K Ω E).toSubgroup := by
      simpa only [closedFixingSubgroup] using hσ
    have hfixed := hx ⟨σ, hσclosed⟩
    have hρ :
        (Rep.ofAlgebraAutOnUnits K Ω).ρ σ x =
          Additive.ofMul
            (Units.mapEquiv σ.toMulEquiv (Additive.toMul x)) :=
      rfl
    rw [hρ] at hfixed
    have hval := congrArg
      (fun z : Additive Ωˣ ↦ ((Additive.toMul z : Ωˣ) : Ω)) hfixed
    convert hval using 1
    rfl
  · intro hx σ
    have hσE : σ.1 ∈ E.fixingSubgroup := by
      simpa only [closedFixingSubgroup] using σ.2
    have hρ :
        (Rep.ofAlgebraAutOnUnits K Ω).ρ
            (σ : Gal(Ω / K)) x =
          Additive.ofMul
            (Units.mapEquiv
              (σ : Gal(Ω / K)).toMulEquiv (Additive.toMul x)) :=
      rfl
    rw [hρ]
    apply Additive.ext
    rw [toMul_ofMul]
    apply Units.ext
    convert (IntermediateField.mem_fixingSubgroup_iff E σ.1).1 hσE _ hx using 1
    rfl

/-- The image of `Eˣ` in `Ωˣ` is precisely the abstract fixed
subgroup `A_E` used in the abstract class-formation framework. -/
theorem intermediateFieldUnitsToGaloisAmbient_range
    (E : IntermediateField K Ω) :
    (intermediateFieldUnitsToGaloisAmbient K Ω E).range =
      TunnellAbstractNormCoordinates.B (galoisAmbientUnitsRep K Ω)
        (closedFixingSubgroup K Ω E) := by
  apply AddSubgroup.ext
  intro x
  constructor
  · rintro ⟨y, rfl⟩
    change
      (show galoisAmbientUnitsRep K Ω from
        intermediateFieldUnitsToGaloisAmbient K Ω E y) ∈
        TunnellAbstractNormCoordinates.B (galoisAmbientUnitsRep K Ω)
          (closedFixingSubgroup K Ω E)
    apply (mem_galoisAmbientUnits_fixed_iff K Ω E _).2
    rw [← ofMul_toMul y, intermediateFieldUnitsToGaloisAmbient_apply,
      toMul_ofMul, Units.coe_map]
    exact (Additive.toMul y : Eˣ).1.property
  · intro hx
    have hxE :
        ((Additive.toMul x : Ωˣ) : Ω) ∈ E :=
      (mem_galoisAmbientUnits_fixed_iff K Ω E x).1 hx
    let y₀ : E :=
      ⟨((Additive.toMul x : Ωˣ) : Ω), hxE⟩
    have hy₀ : y₀ ≠ 0 := by
      intro h
      have h' :
          ((Additive.toMul x : Ωˣ) : Ω) = 0 :=
        congrArg E.val h
      exact (Additive.toMul x : Ωˣ).ne_zero h'
    let y : Eˣ := Units.mk0 y₀ hy₀
    refine ⟨Additive.ofMul y, ?_⟩
    rw [intermediateFieldUnitsToGaloisAmbient_apply]
    apply Additive.ext
    rw [toMul_ofMul]
    apply Units.ext
    rw [Units.coe_map]
    rfl

/-- Canonical additive equivalence `Eˣ ≃ A_E` for the actual ambient-unit
representation. -/
def intermediateFieldUnitsEquivGaloisFixed
    (E : IntermediateField K Ω) :
    Additive Eˣ ≃+ TunnellAbstractNormCoordinates.B (galoisAmbientUnitsRep K Ω)
      (closedFixingSubgroup K Ω E) := by
  let eRange : Additive Eˣ ≃+
      (intermediateFieldUnitsToGaloisAmbient K Ω E).range :=
    AddMonoidHom.ofInjective (by
      intro x y hxy
      apply Additive.toMul.injective
      exact (Units.map_injective E.val.injective) (congrArg Additive.toMul hxy))
  exact eRange.trans
    (AddEquiv.addSubgroupCongr
      (intermediateFieldUnitsToGaloisAmbient_range K Ω E))

/-- States the theorem `intermediateFieldUnitsEquivGaloisFixed_coe`. -/
@[simp]
theorem intermediateFieldUnitsEquivGaloisFixed_coe
    (E : IntermediateField K Ω) (x : Additive Eˣ) :
    (intermediateFieldUnitsEquivGaloisFixed K Ω E x).1 =
        intermediateFieldUnitsToGaloisAmbient K Ω E x :=
  rfl

/-- For an embedded extension `i : L → Ω`, the coefficient group fixed by
`Gal(Ω/i(L))` is canonically the actual unit group `Lˣ`.  This is the form
needed when an abstract finite extension is realized inside a separable
closure. -/
def embeddedFieldUnitsEquivGaloisFixed
    (L : Type) [Field L] [Algebra K L]
    (i : L →ₐ[K] Ω) :
    Additive Lˣ ≃+ TunnellAbstractNormCoordinates.B (galoisAmbientUnitsRep K Ω)
      (closedFixingSubgroup K Ω (AlgHom.fieldRange i)) :=
  (MulEquiv.toAdditive
    (Units.mapEquiv (AlgEquiv.ofInjectiveField i).toMulEquiv)).trans
      (intermediateFieldUnitsEquivGaloisFixed K Ω (AlgHom.fieldRange i))

/-- States the theorem `embeddedFieldUnitsEquivGaloisFixed_coe`. -/
@[simp]
theorem embeddedFieldUnitsEquivGaloisFixed_coe
    (L : Type) [Field L] [Algebra K L]
    (i : L →ₐ[K] Ω) (x : Lˣ) :
    (embeddedFieldUnitsEquivGaloisFixed K Ω L i (Additive.ofMul x)).1 =
      Additive.ofMul (Units.map i.toRingHom.toMonoidHom x) :=
  rfl

end
end LocalClassFieldTheory


namespace TunnellRelativeUnitAction
open RamificationTheory LocalClassFieldTheory
open scoped Classical IsMulCommutative
noncomputable section
variable (k L Y Ω : Type) [Field k] [Field L] [Field Y] [Field Ω]
  [Algebra k L] [Algebra L Y] [Algebra k Y] [IsScalarTower k L Y]
  [Algebra k Ω] [Algebra L Ω] [Algebra Y Ω] [IsScalarTower k L Ω]
  [IsScalarTower k Y Ω] [IsScalarTower L Y Ω] [IsGalois k Ω]

abbrev fix (k L Ω : Type) [Field k] [Field L] [Field Ω] [Algebra k L] [Algebra k Ω]
    [Algebra L Ω] [IsScalarTower k L Ω] [IsGalois k Ω] :=
  closedFixingSubgroup k Ω (IsScalarTower.toAlgHom k L Ω).fieldRange

theorem fix_iff (g : Gal(Ω/k)) : g ∈ fix k L Ω ↔ ∀ t : L, g (algebraMap L Ω t) = algebraMap L Ω t := by
  change g ∈ (IsScalarTower.toAlgHom k L Ω).fieldRange.fixingSubgroup ↔ _
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h t => h _ ⟨t,rfl⟩, fun h y ⟨t,ht⟩ => ht ▸ h t⟩

theorem le : fix k Y Ω ≤ fix k L Ω := by
  intro g hg
  apply (fix_iff k L Ω g).mpr
  intro a
  rw [IsScalarTower.algebraMap_apply L Y Ω]
  exact (fix_iff k Y Ω g).mp hg _

theorem finite_index [FiniteDimensional k L] : (fix k L Ω).toSubgroup.FiniteIndex := by
  let P := (IsScalarTower.toAlgHom k L Ω).fieldRange
  have : FiniteDimensional k P :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom k L Ω).equivFieldRange.toLinearMap
      (IsScalarTower.toAlgHom k L Ω).equivFieldRange.surjective
  constructor
  change P.fixingSubgroup.index ≠ 0
  rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
  exact Module.finrank_pos.ne'

def fixEquiv : (fix k L Ω).toSubgroup ≃* Gal(Ω/L) where
  toFun g := { g.val.toRingEquiv with commutes' := (fix_iff k L Ω g.val).mp g.property }
  invFun g := ⟨g.restrictScalars k,(fix_iff k L Ω _).mpr g.commutes⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable [IsGalois L Y]

def restrict : (fix k L Ω).toSubgroup →* Gal(Y/L) :=
  (AlgEquiv.restrictNormalHom Y).comp (fixEquiv k L Ω).toMonoidHom

theorem restrict_apply (g : (fix k L Ω).toSubgroup) (a : Y) :
    algebraMap Y Ω (restrict k L Y Ω g a) = g.val (algebraMap Y Ω a) :=
  (fixEquiv k L Ω g).restrictNormal_commutes Y a

theorem restrict_surj [Normal L Ω] : Function.Surjective (restrict k L Y Ω) :=
  (AlgEquiv.restrictNormalHom_surjective Ω).comp (fixEquiv k L Ω).surjective

theorem ker :
    (restrict k L Y Ω).ker = (fix k Y Ω).toSubgroup.subgroupOf (fix k L Ω).toSubgroup := by
  ext g
  change restrict k L Y Ω g = 1 ↔ g.val ∈ fix k Y Ω
  rw [fix_iff]
  constructor
  · intro hg a
    rw [← restrict_apply, hg]
    rfl
  · intro hg
    exact AlgEquiv.ext fun a => (algebraMap Y Ω).injective ((restrict_apply k L Y Ω g a).trans (hg a))

end
end TunnellRelativeUnitAction

namespace TunnellRelativeUnitAction
open RamificationTheory LocalClassFieldTheory TunnellAbstractNormCoordinates
open scoped Classical IsMulCommutative
noncomputable section
variable (k L Y Ω : Type) [Field k] [Field L] [Field Y] [Field Ω]
  [Algebra k L] [Algebra L Y] [Algebra k Y] [IsScalarTower k L Y]
  [Algebra k Ω] [Algebra L Ω] [Algebra Y Ω] [IsScalarTower k L Ω]
  [IsScalarTower k Y Ω] [IsScalarTower L Y Ω] [IsGalois k Ω]

abbrev units := embeddedFieldUnitsEquivGaloisFixed k Ω L (IsScalarTower.toAlgHom k L Ω)

variable [IsGalois L Y] [Normal L Ω]
instance normal : (M (fix k L Ω) (fix k Y Ω)).Normal := by
  change ((fix k Y Ω).toSubgroup.subgroupOf (fix k L Ω).toSubgroup).Normal
  rw [← ker k L Y Ω]
  infer_instance

def quotient : U (fix k L Ω) ⧸ M (fix k L Ω) (fix k Y Ω) ≃* Gal(Y/L) :=
  (QuotientGroup.quotientMulEquivOfEq (ker k L Y Ω).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (restrict k L Y Ω) (restrict_surj k L Y Ω))

theorem quotient_mk (g : U (fix k L Ω)) :
    quotient k L Y Ω (QuotientGroup.mk g) = restrict k L Y Ω g := rfl

variable [FiniteDimensional L Y]

instance fin : Fintype (U (fix k L Ω) ⧸ M (fix k L Ω) (fix k Y Ω)) := Fintype.ofEquiv (Gal(Y/L)) (quotient k L Y Ω).symm.toEquiv

theorem sum_norm (y : Yˣ) :
    ∑ᶠ q : (U (fix k L Ω) ⧸ M (fix k L Ω) (fix k Y Ω)), (galoisAmbientUnitsRep k Ω).ρ q.out.val (units k Y Ω (Additive.ofMul y)).val =
    (units k L Ω (Additive.ofMul (Units.map (Algebra.norm L) y))).val := by
  rw [finsum_eq_sum_of_fintype]
  change (∑ q : (U (fix k L Ω) ⧸ M (fix k L Ω) (fix k Y Ω)), Additive.ofMul (Units.map q.out.val.toMonoidHom (Units.map (algebraMap Y Ω).toMonoidHom y))) =
    Additive.ofMul (Units.map (algebraMap L Ω).toMonoidHom (Units.map (Algebra.norm L) y))
  apply (@Additive.toMul Ωˣ).injective
  apply Units.ext
  rw [toMul_sum, Units.coe_prod]
  change (∏ q : (U (fix k L Ω) ⧸ M (fix k L Ω) (fix k Y Ω)), q.out.val (algebraMap Y Ω y.val)) = algebraMap L Ω (Algebra.norm L y.val)
  rw [IsScalarTower.algebraMap_apply L Y Ω, Algebra.norm_eq_prod_automorphisms, map_prod]
  apply Fintype.prod_equiv (quotient k L Y Ω).toEquiv
  intro q
  have h := restrict_apply k L Y Ω q.out y.val
  have hd : restrict k L Y Ω q.out = quotient k L Y Ω q :=
    (quotient_mk k L Y Ω q.out).symm.trans (congrArg (quotient k L Y Ω) (Quotient.out_eq' q))
  exact h.symm.trans (congrArg (fun a : Gal(Y/L) => algebraMap Y Ω (a y.val)) hd)

theorem norm_iff (x : Lˣ) :
    N (galoisAmbientUnitsRep k Ω) (fix k L Ω) (fix k Y Ω) (units k L Ω (Additive.ofMul x)).val ↔
      x ∈ (Units.map (Algebra.norm L (S := Y))).range := by
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨y,rfl⟩ := (units k Y Ω).surjective b
    exact ⟨y.toMul, (units k L Ω).injective (Subtype.ext ((sum_norm k L Y Ω y.toMul).symm.trans hb))⟩
  · rintro ⟨y,rfl⟩
    exact ⟨units k Y Ω (Additive.ofMul y),sum_norm k L Y Ω y⟩

end
end TunnellRelativeUnitAction

namespace TunnellRelativeUnitAction
open TunnellAbstractNormCoordinates
open scoped Classical
noncomputable section
variable (k L Ω : Type) [Field k] [Field L] [Field Ω]
  [Algebra k L] [Algebra k Ω] [Algebra L Ω] [IsScalarTower k L Ω] [IsGalois k Ω]
variable (d : Gal(L/k)) (s : Gal(Ω/k))
  (h : ∀ z : L, s (algebraMap L Ω z) = algebraMap L Ω (d z))
include h

theorem conjugate_mem (g : U (fix k L Ω)) : s * g.val * s⁻¹ ∈ U (fix k L Ω) := by
  apply (fix_iff k L Ω _).mpr
  intro x
  obtain ⟨y,rfl⟩ := d.surjective x
  rw [← h y]
  change s (g.val (s.symm (s (algebraMap L Ω y)))) = _
  rw [s.symm_apply_apply,(fix_iff k L Ω g.val).mp g.property]

theorem conjugate_fix : (U (fix k L Ω)).map (MulAut.conj s) = U (fix k L Ω) := by
  apply le_antisymm
  · rintro _ ⟨g,hg,rfl⟩
    exact conjugate_mem k L Ω d s h ⟨g,hg⟩
  · intro g hg
    have hi (z : L) : s⁻¹ (algebraMap L Ω z) = algebraMap L Ω (d⁻¹ z) := by
      apply s.injective
      change s (s.symm _) = _
      rw [s.apply_symm_apply,h]
      exact congrArg (algebraMap L Ω) (d.apply_symm_apply z).symm
    exact ⟨s⁻¹ * g * s,by simpa using conjugate_mem k L Ω d⁻¹ s⁻¹ hi ⟨g,hg⟩,by simp [mul_assoc]⟩

end
end TunnellRelativeUnitAction

namespace TunnellRelativeArtinRealization
open LocalClassFieldTheory TunnellAbstractNormCoordinates TunnellRelativeUnitAction
open scoped Classical IsMulCommutative
noncomputable section

variable (k L Y Ω : Type) [Field k] [Field L] [Field Y] [Field Ω]
  [Algebra k L] [Algebra L Y] [Algebra k Y] [IsScalarTower k L Y]
  [Algebra k Ω] [Algebra L Ω] [Algebra Y Ω] [IsScalarTower k L Ω]
  [IsScalarTower k Y Ω] [IsScalarTower L Y Ω] [IsGalois k Ω]
  [FiniteDimensional k L] [FiniteDimensional L Y] [IsAbelianGalois L Y] [Normal L Ω]




local instance : (M (fix k L Ω) (fix k Y Ω)).Normal := TunnellRelativeUnitAction.normal k L Y Ω
local instance : IsMulCommutative (U (fix k L Ω) ⧸ M (fix k L Ω) (fix k Y Ω)) := ⟨⟨fun a b => (quotient k L Y Ω).injective
  (by rw [map_mul,map_mul,mul_comm])⟩⟩

theorem realize
    (f : B (galoisAmbientUnitsRep k Ω) (fix k L Ω) →+ Additive (U (fix k L Ω) ⧸ M (fix k L Ω) (fix k Y Ω))) (surj : Function.Surjective f)
    (norm : ∀ a, f a = 0 ↔ N (galoisAmbientUnitsRep k Ω) (fix k L Ω) (fix k Y Ω) a.val)
    (conj : ∀ s : Gal(Ω/k), (U (fix k L Ω)).map (MulAut.conj s) = U (fix k L Ω) → (U (fix k Y Ω)).map (MulAut.conj s) = U (fix k Y Ω) →
      ∀ (x y : B (galoisAmbientUnitsRep k Ω) (fix k L Ω)) (a b : U (fix k L Ω)), y.val = ((galoisAmbientUnitsRep k Ω)).ρ s x.val → b.val = s * a.val * s⁻¹ →
        f x = Additive.ofMul (a : (U (fix k L Ω) ⧸ M (fix k L Ω) (fix k Y Ω))) → f y = Additive.ofMul (b : (U (fix k L Ω) ⧸ M (fix k L Ω) (fix k Y Ω)))) :
    ∃ F : Lˣ →* Gal(Y/L), Function.Surjective F ∧
      F.ker = (Units.map (Algebra.norm L (S := Y))).range ∧
      ∀ (d : Gal(L/k)) (s : Gal(Y/k)),
      (∀ z : L, s (algebraMap L Y z) = algebraMap L Y (d z)) →
      ∀ (u : Lˣ) (z : Y), s (F u z) = F (Units.map d.toMonoidHom u) (s z) := by
  let e := quotient k L Y Ω
  let h := units k L Ω
  let F : Lˣ →* Gal(Y/L) := e.toMonoidHom.comp ((f.comp h.toAddMonoidHom).toMultiplicative)
  refine ⟨F, e.surjective.comp (surj.comp h.surjective), ?_, ?_⟩
  · ext u
    change e (f (h (Additive.ofMul u))).toMul = 1 ↔ _
    rw [e.map_eq_one_iff]
    exact (norm _).trans (norm_iff k L Y Ω u)
  · intro d s hd u z
    let S := s.liftNormal Ω
    have SY (y : Y) : S (algebraMap Y Ω y) = algebraMap Y Ω (s y) := s.liftNormal_commutes Ω y
    have SL (x : L) : S (algebraMap L Ω x) = algebraMap L Ω (d x) := by
      rw [IsScalarTower.algebraMap_apply L Y Ω,SY,hd]
      exact (IsScalarTower.algebraMap_apply L Y Ω _).symm
    let x := h (Additive.ofMul u)
    let y := h (Additive.ofMul (Units.map d.toMonoidHom u))
    let a := (f x).toMul.out
    let b : U (fix k L Ω) := ⟨S * a.val * S⁻¹,conjugate_mem k L Ω d S SL a⟩
    have ha : f x = Additive.ofMul (a : (U (fix k L Ω) ⧸ M (fix k L Ω) (fix k Y Ω))) := (Quotient.out_eq' (f x).toMul).symm
    have hb := conj S (conjugate_fix k L Ω d S SL) (conjugate_fix k Y Ω s S SY) x y a b (by
      apply (@Additive.toMul Ωˣ).injective
      apply Units.ext
      exact (SL u.val).symm) rfl ha
    have ax : F u = restrict k L Y Ω a := by
      change e (f x).toMul = _
      rw [ha]
      rfl
    have by' : F (Units.map d.toMonoidHom u) = restrict k L Y Ω b := by
      change e (f y).toMul = _
      rw [hb]
      rfl
    rw [ax,by']
    apply (algebraMap Y Ω).injective
    rw [← SY,restrict_apply,restrict_apply,← SY]
    change _ = S (a.val (S.symm (S _)))
    rw [S.symm_apply_apply]

end
end TunnellRelativeArtinRealization

open NumberField IsDedekindDomain TunnellRelativeUnitAction TunnellAbstractNormCoordinates
open scoped NumberField Classical IsMulCommutative
theorem TunnellGroupedPart2.result : TunnellGroupedPart2.Statement := by
  intro p
  dsimp only
  intro core L Y _ _ _ _ _ _ _ _ _
  let k := p.adicCompletion ℚ
  let Ω := SeparableClosure k
  let : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ k).injective
  let : FiniteDimensional k Y := Module.Finite.trans L Y
  let i : Y →ₐ[k] Ω := IsSepClosed.lift
  let : Algebra Y Ω := i.toRingHom.toAlgebra
  let : IsScalarTower k Y Ω := .of_algebraMap_eq fun x => (i.commutes x).symm
  let : Algebra L Ω := (i.toRingHom.comp (algebraMap L Y)).toAlgebra
  let : IsScalarTower L Y Ω := .of_algebraMap_eq' rfl
  let : IsScalarTower k L Ω := .of_algebraMap_eq fun x => by
    change algebraMap k Ω x = i (algebraMap L Y (algebraMap k L x))
    rw [← IsScalarTower.algebraMap_apply k L Y,i.commutes]
  let : Normal L Ω := Normal.tower_top_of_normal k L Ω
  let H := fix k L Ω
  let J := fix k Y Ω
  let e := quotient k L Y Ω
  letI : (U H).FiniteIndex := TunnellRelativeUnitAction.finite_index k L Ω
  letI : (M H J).Normal := TunnellRelativeUnitAction.normal k L Y Ω
  letI : Fintype (U H ⧸ M H J) := TunnellRelativeUnitAction.fin k L Y Ω
  letI : IsMulCommutative (U H ⧸ M H J) := ⟨⟨fun a b => e.injective
    (by rw [map_mul,map_mul,mul_comm])⟩⟩
  obtain ⟨f,surj,norm,conj⟩ := core H J (le k L Y Ω)
  exact TunnellRelativeArtinRealization.realize k L Y Ω f surj norm conj
end

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R1_H1_R1_H1_R1_H3_R1.H3 :=
  ⟨TunnellGroupedPart1.result, TunnellGroupedPart2.result⟩
