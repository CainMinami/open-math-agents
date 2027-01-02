-- corrects: mo-82810
import Mathlib

/-!
Idempotent non-associative algebras, https://mathoverflow.net/questions/82810
Credit: @pankajarm
This is a partial answer for Lie algebras: one-element ideal generation passes to the product of two perfect
Lie algebras. If `L₁`, `L₂` are perfect Lie algebras over a commutative ring `R` and `xᵢ` generates `Lᵢ`
as a Lie ideal, then `(x₁, x₂)` generates `L₁ × L₂` as a Lie ideal (e.g. a product of two simple Lie
algebras). Whether every finitely generated perfect Lie algebra is generated as an ideal by one element,
and the associative, Jordan and general non-associative versions, are not covered.
-/

namespace OMA.S_mo_82810_c2

theorem main : ∀ (R L₁ L₂ : Type) [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] (x₁ : L₁) (x₂ : L₂),
    LieAlgebra.derivedSeries R L₁ 1 = ⊤ → LieAlgebra.derivedSeries R L₂ 1 = ⊤ →
    LieSubmodule.lieSpan R L₁ ({x₁} : Set L₁) = ⊤ →
    LieSubmodule.lieSpan R L₂ ({x₂} : Set L₂) = ⊤ →
    LieSubmodule.lieSpan R (L₁ × L₂) ({(x₁, x₂)} : Set (L₁ × L₂)) = ⊤ := by sorry

end OMA.S_mo_82810_c2
