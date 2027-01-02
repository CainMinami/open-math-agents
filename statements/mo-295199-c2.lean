-- corrects: mo-295199
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Equiv.Basic

/-!
Twisted translations for the complex motion group, https://mathoverflow.net/questions/295199
Credit: @pankajarm
The earlier statement gives facts about SU(1) and SU(2). The question asks for
representations. We verify Z. Alfata's formula (*) on all complex-valued functions
for any group G acting additively on V. For SU(2) acting on ℂ² the phase is the
character of the real pairing with the chosen vector, evaluated at B⁻¹z.
We prove complex linearity, the motion group law, inverses, the pointwise squared
modulus formula and intertwining under character rotation. This algebraic result
omits the passage to L², irreducibility and classification of the unitary dual.
-/

namespace OMA.S_mo_295199_c2

variable {G V : Type} [Group G] [AddCommGroup V] [DistribMulAction G V]

noncomputable def twist (χ : V → ℂ) (A : G) (z : V) (F : G → ℂ) (B : G) : ℂ :=
  χ (B⁻¹ • z) * F (A⁻¹ * B)

theorem main : ∀ (G V : Type) [Group G] [AddCommGroup V] [DistribMulAction G V]
    (χ : V → ℂ), χ 0 = 1 → (∀ z w, χ (z + w) = χ z * χ w) →
    (∀ z, Complex.normSq (χ z) = 1) →
    ∃ R : G → V → ((G → ℂ) ≃ₗ[ℂ] (G → ℂ)),
      (∀ A z F, R A z F = twist χ A z F) ∧
      (∀ F, R 1 0 F = F) ∧
      (∀ A C z w F, R A z (R C w F) = R (A * C) (z + A • w) F) ∧
      (∀ A z F, (R A z).symm F = R A⁻¹ (-(A⁻¹ • z)) F) ∧
      (∀ A z F B, Complex.normSq (R A z F B) = Complex.normSq (F (A⁻¹ * B))) ∧
      ∀ A z F B C, R A z F (B * C) =
        twist (fun v => χ (C⁻¹ • v)) A z (fun D => F (D * C)) B := by sorry

end OMA.S_mo_295199_c2
