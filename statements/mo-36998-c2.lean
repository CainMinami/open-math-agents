-- corrects: mo-36998
import Mathlib

/-!
Ordering of completely bounded maps (MathOverflow 36998).

We test complete positivity on all rectangular Gram products X* X.
These exhaust the positive matrices over a C*-algebra by taking square roots.
Positivity of the resulting block operator is expressed by its quadratic form
on tuples of vectors in H, using the real-axis order on ℂ.

The two maps have the shared representation V* ρ(·) W and U* ρ(·) Z.
Taking W = V and Z = U gives the Stinespring case, where the criterion
compares squared norms. No minimality or finite dimension is assumed.
-/

namespace OMA.S_mo_36998_c2
open scoped InnerProductSpace ComplexOrder Matrix

variable {A H K : Type} [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def CompletelyPositive (F : A → H →L[ℂ] H) : Prop :=
  ∀ (n m : ℕ) (X : Matrix (Fin m) (Fin n) A) (ξ : Fin n → H),
    0 ≤ ∑ i, ∑ j, ⟪ξ i, F ((Xᴴ * X) i j) (ξ j)⟫_ℂ

noncomputable def compression (ρ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (V W : H →L[ℂ] K)
    (a : A) : H →L[ℂ] H :=
  (ContinuousLinearMap.adjoint V).comp ((ρ a).comp W)

noncomputable def orbitSum (ρ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K)
    {n : ℕ} (a : Fin n → A) (ξ : Fin n → H) : K :=
  ∑ i, ρ (a i) (V (ξ i))

theorem main :
    ∀ {A H K : Type} [NonUnitalCStarAlgebra A]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (ρ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (V W U Z : H →L[ℂ] K),
    CompletelyPositive (compression ρ V W - compression ρ U Z) ↔
    ∀ (n : ℕ) (a : Fin n → A) (ξ : Fin n → H),
      ⟪orbitSum ρ U a ξ, orbitSum ρ Z a ξ⟫_ℂ ≤
      ⟪orbitSum ρ V a ξ, orbitSum ρ W a ξ⟫_ℂ := by sorry

end OMA.S_mo_36998_c2
