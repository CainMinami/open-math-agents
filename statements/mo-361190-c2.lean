-- corrects: mo-361190
import Mathlib

/-!
# Conjugacy in a parabolic subgroup, final refinement of MathOverflow 361190

https://mathoverflow.net/questions/361190

We use the graded Lie algebra description of a parabolic with a chosen Levi.
For a connected complex reductive group take V = Lie(G), Ad the adjoint
action, and E the differential of a cocharacter defining P and L. Then
D i is the weight i space and F i is the sum of weights at least i.
The centralizer of E is L, and exp maps F 1 onto the unipotent radical U.
Here L denotes a Levi subgroup, identified with P/U by the quotient map.
All Levis of P are P-conjugate, so allowing p⁻¹ h p in L leaves the Levi
containing h arbitrary. The analogous witness for g is a conclusion.
See Calderbank and Noppakaew, "Parabolic subalgebras, parabolic buildings
and parabolic projection", section 3 (https://arxiv.org/abs/1607.00370).

The theorem works more generally for any group with these graded data.
We only need the exponential identity Ad(exp X) = exp(ad X) on vectors
where the series terminates. No faithfulness of Ad is required, so the
conclusion is in G itself even in the presence of a centre.
-/

namespace OMA.S_mo_361190_c2

/-- The Lie grading and Levi decomposition P = U ⋊ L.
The indices of the grading may have gaps. -/
structure GradedParabolic (G V : Type) [Group G] [LieRing V] [LieAlgebra ℂ V]
    (P U L : Subgroup G) where
  Ad : G →* (V ≃ₗ[ℂ] V)
  bracket : ∀ a x y, Ad a ⁅x, y⁆ = ⁅Ad a x, Ad a y⁆
  exp : V → G
  adjoint_exp : ∀ (x y : V) (n : ℕ), (LieAlgebra.ad ℂ V x ^ n) y = 0 →
    Ad (exp x) y = ∑ k ∈ Finset.range n,
      (k.factorial : ℂ)⁻¹ • (LieAlgebra.ad ℂ V x ^ k) y
  E : V
  D : ℤ → Submodule ℂ V
  F : ℤ → Submodule ℂ V
  degree : ∀ i x, x ∈ D i ↔ ⁅E, x⁆ = (i : ℂ) • x
  split : ∀ i, F i = D i ⊔ F (i + 1)
  direct : ∀ i, Disjoint (D i) (F (i + 1))
  bounded : ∃ b : ℤ, 0 < b ∧ F (-b) = ⊤ ∧ F b = ⊥
  filtered : ∀ i j x y, x ∈ F i → y ∈ F j → ⁅x, y⁆ ∈ F (i + j)
  radical : ∀ u, u ∈ U ↔ ∃ x ∈ F 1, exp x = u
  levi : ∀ a, a ∈ L ↔ Ad a E = E
  product : P = U ⊔ L
  normal : P ≤ Subgroup.normalizer (U : Set G)
  complement : Disjoint U L

/-- Only h is required to belong to some Levi of P. Equality modulo U
means equality in P/U. We obtain a conjugator in U and exhibit a Levi
containing g as well. -/
theorem main :
    ∀ (G V : Type) [Group G] [LieRing V] [LieAlgebra ℂ V] [FiniteDimensional ℂ V]
      (P U L : Subgroup G) (_ : GradedParabolic G V P U L)
      (g h : G), g ∈ P → h ∈ P → g * h⁻¹ ∈ U → IsConj h g →
      (∃ p ∈ P, p⁻¹ * h * p ∈ L) →
      (∃ u ∈ U, u * h * u⁻¹ = g) ∧ (∃ q ∈ P, q⁻¹ * g * q ∈ L) := by
  sorry

end OMA.S_mo_361190_c2
