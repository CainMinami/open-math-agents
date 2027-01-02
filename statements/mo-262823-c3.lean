-- corrects: mo-262823-c2
import Mathlib

/-!
MathOverflow 262823:
https://mathoverflow.net/questions/262823/galois-action-on-units-of-totally-real-cyclic-numberfields

In the prime-degree case allowed by the question, the full unit group
modulo signs is equivariantly isomorphic to a nonzero ideal of the
cyclotomic integers. The chosen Galois generator acts by multiplication
by a primitive root of unity. This describes the integral action on the
whole quotient, extending the finite-index description in mo-262823-c2.
-/

open NumberField

namespace OMA.S_mo_262823_c3

abbrev UnitQuotient (K : Type) [Field K] :=
  Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)

instance {K : Type} [Field K] : Module ℤ (UnitQuotient K) :=
  AddCommGroup.toIntModule (UnitQuotient K)

def unitClass {K : Type} [Field K] (u : (𝓞 K)ˣ) : UnitQuotient K :=
  Additive.ofMul (QuotientGroup.mk u)

def conjugateUnit {K : Type} [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) :
    (𝓞 K)ˣ →* (𝓞 K)ˣ :=
  _root_.Units.map (RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom)

theorem main : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K]
    [IsTotallyReal K] [IsGalois ℚ K] (hdegree : Module.finrank ℚ K = p)
    (σ : K ≃ₐ[ℚ] K) (hσ : orderOf σ = p),
    (∀ u : (𝓞 K)ˣ, u ∈ NumberField.Units.torsion K ↔ u = 1 ∨ u = -1) ∧
    ∃ (ζ : 𝓞 (CyclotomicField p ℚ)) (I : Ideal (𝓞 (CyclotomicField p ℚ))),
      IsPrimitiveRoot (ζ : CyclotomicField p ℚ) p ∧ I ≠ ⊥ ∧
      ∃ e : UnitQuotient K ≃ₗ[ℤ] I,
        ∀ u : (𝓞 K)ˣ,
          (e (unitClass (conjugateUnit σ u)) : 𝓞 (CyclotomicField p ℚ)) =
            ζ * (e (unitClass u) : 𝓞 (CyclotomicField p ℚ)) := by sorry

end OMA.S_mo_262823_c3
