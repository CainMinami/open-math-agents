-- corrects: mo-103992
import Mathlib

/-!
Standard exact sequence for a complete intersection, https://mathoverflow.net/questions/103992
Credit: @pankajarm
On an affine chart: `A` is any commutative `ℂ`-algebra, `V` is cut out by `f₁, …, fᵣ`, `B = A ⧸ (f₁, …, fᵣ)`, the
left arrow sends the `j`-th basis vector of `Bʳ` (the chart version of `⊕ O_V(-D_j)`) to `1 ⊗ d fⱼ` and the right
arrow is `B ⊗ Ω_A → Ω_B`. This proves the sequence `Bʳ → B ⊗ Ω_A → Ω_B → 0` is exact (Hartshorne II.8.12, as
abx notes in the comments). This is a partial answer: injectivity of the left arrow and the `p`-forms question
are not covered.
-/

namespace OMA.S_mo_103992_c2

open scoped TensorProduct

theorem main : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (r : ℕ) (f : Fin r → A),
    let B := A ⧸ Ideal.span (Set.range f)
    let left : (Fin r → B) →ₗ[B] B ⊗[A] KaehlerDifferential ℂ A :=
      (Pi.basisFun B (Fin r)).constr B
        (fun j => (1 : B) ⊗ₜ[A] KaehlerDifferential.D ℂ A (f j))
    let right := KaehlerDifferential.mapBaseChange ℂ A B
    Function.Exact left right ∧ Function.Surjective right := by sorry

end OMA.S_mo_103992_c2
