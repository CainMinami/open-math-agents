-- corrects: mo-409690-c2
import Mathlib

/-!
# Continuous dual exactness at the localization map in degree one

Source: https://mathoverflow.net/questions/409690

The question allows infinitely many places in (S). The edition mo-409690-c2
uses all algebraic characters of the local term. Here the local term has the
restricted product topology of the finite discrete local groups. Its dual uses
continuous characters. The theorem also compares the discrete and Euclidean
topologies on `ℚ/ℤ` and gives the resulting cokernel identification.

In the cohomology application, (H=H^1(G_S,M')) is discrete, the local factors are
(H^1(k_v,M')) (with the usual degree-one convention at the infinite places),
and (f) is localization. Fix a finite set (T subseteq S) containing the
infinite places and the places of ramification of the action on (M'). Take the
full local group at places of (T) and the unramified subgroup at the other places.
This gives the same restricted product with its topology. A global class in the
inverse image of this product is unramified outside (T): its cocycle vanishes
on the inertia groups outside (T), since inertia there acts trivially on (M').
Inflation then identifies these classes with (H^1(G_T,M')), which is finite by
the finite-ramification finiteness theorem for finite modules. This is the
finiteness input in the statement. The proof derives the separation needed
for a continuous extension from this input. A positive integer killing (M')
kills the local groups and hence the restricted product.

The kernel of localization represents (mathrm{Sha}^1_S(k,M')), with its
discrete topology. The cokernel assertion applies to the given surjection onto
(mathrm{Sha}^2_S(k,M)) in the question.
-/

open scoped RestrictedProduct

namespace OMA.S_mo_409690_c3

/-- The additive group `ℚ/ℤ`. Its Mathlib topology is the quotient of the usual
topology of `ℚ`, equivalently the subspace topology from `ℝ/ℤ`. -/
abbrev QZ := AddCircle (1 : ℚ)

/-- The local term, with the restricted product topology. -/
abbrev LocalProduct {I : Type} (L : I → Type) [∀ i, AddCommGroup (L i)]
    (U : ∀ i, AddSubgroup (L i)) :=
  Πʳ i, [L i, U i]

theorem main :
    ∀ {I H : Type} [AddCommGroup H]
    (L : I → Type) [∀ i, AddCommGroup (L i)] [∀ i, Finite (L i)]
    [∀ i, TopologicalSpace (L i)] [∀ i, DiscreteTopology (L i)]
    (U : ∀ i, AddSubgroup (L i)) (f : H →ₗ[ℤ] LocalProduct L U)
    (hf : {x : H | ∀ i, f x i ∈ U i}.Finite)
    (n : ℕ) (hn : 0 < n) (hL : ∀ i (x : L i), n • x = 0),
    let r := LinearMap.lcomp ℤ QZ (LinearMap.ker f).subtype
    let Disc (ψ : LocalProduct L U →ₗ[ℤ] QZ) :=
      @Continuous _ _ inferInstance ⊥ ψ
    (∀ ψ : LocalProduct L U →ₗ[ℤ] QZ, Disc ψ ↔ Continuous ψ) ∧
    (∀ χ : H →ₗ[ℤ] QZ, r χ = 0 ↔
      ∃ ψ : LocalProduct L U →ₗ[ℤ] QZ, Disc ψ ∧ ψ.comp f = χ) ∧
    Function.Surjective r ∧
    ∀ (D : Type) [AddCommGroup D] (g : (H →ₗ[ℤ] QZ) →ₗ[ℤ] D),
      Function.Surjective g →
      (∀ χ, g χ = 0 ↔ ∃ ψ : LocalProduct L U →ₗ[ℤ] QZ, Disc ψ ∧ ψ.comp f = χ) →
      ∃ e : D ≃ₗ[ℤ] ((LinearMap.ker f) →ₗ[ℤ] QZ), ∀ χ, e (g χ) = r χ := by
  sorry

end OMA.S_mo_409690_c3
