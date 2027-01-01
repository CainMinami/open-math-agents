-- corrects: mo-300153
import Mathlib

/-!
Endomorphism of involution invariant vector bundles, https://mathoverflow.net/questions/300153
Credit: @pankajarm

This is a partial answer: it proves "yes" away from the fixed points of σ, and shows that the isomorphism need
not extend over a fixed point. The question for the whole curve is not covered.
Model: R is the coordinate ring of a σ-invariant affine open set, s the action of σ on R, M = Γ(End(E) ⊗ K_C) with
the involution T given by the linearisations; commuting with the diagram of the question means T m = m. These
invariants form a module over the σ-invariant functions only (not over R), so (End(E) ⊗ K_C)₊ is read that way.
`main`: (1) If some function a has a − s(a) invertible (on y² = f(x) without the Weierstrass points take a = y),
then every isomorphism between the invariants of M and M', linear over invariant functions, extends uniquely to an
R-linear isomorphism M ≅ M', and this extension commutes with the involutions. (2) At a fixed point this fails:
for R = M = M' = ℂ[t], s : t ↦ −t, T = s and T' = −s, the invariants are isomorphic over the even polynomials by an
isomorphism that is not the restriction of any isomorphism M ≅ M'.
-/

namespace OMA.S_mo_300153_c2

open Polynomial

/-- The fixed elements of an additive map, i.e. the sections commuting with the linearisations. -/
def Inv {M : Type} [AddCommGroup M] (T : M →+ M) : AddSubgroup M where
  carrier := {m | T m = m}
  zero_mem' := map_zero T
  add_mem' {a b} ha hb := by
    have ha' : T a = a := ha
    have hb' : T b = b := hb
    simp [ha', hb']
  neg_mem' {a} ha := by
    have ha' : T a = a := ha
    simp [ha']

/-- `f` is linear over the functions fixed by `s`. -/
def InvLinear {R M M' : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (s : R ≃+* R) {T : M →+ M} {T' : M' →+ M'} (f : Inv T ≃+ Inv T') : Prop :=
  ∀ c : R, s c = c → ∀ x y : Inv T, (y : M) = c • (x : M) → (f y : M') = c • (f x : M')

/-- The involution `p(t) ↦ p(-t)` of `ℂ[t]`. -/
noncomputable def sgn : ℂ[X] ≃+* ℂ[X] := algEquivAevalNegX.toRingEquiv

theorem main :
    (∀ (R M M' : Type) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
      (s : R ≃+* R) (T : M →+ M) (T' : M' →+ M'),
      (∀ r, s (s r) = r) → (∀ m, T (T m) = m) → (∀ m, T' (T' m) = m) →
      (∀ (r : R) m, T (r • m) = s r • T m) → (∀ (r : R) m, T' (r • m) = s r • T' m) →
      (∃ a, IsUnit (a - s a)) → ∀ f : Inv T ≃+ Inv T', InvLinear s f →
      ∃ F : M ≃ₗ[R] M', (∀ x : Inv T, F x = f x) ∧ (∀ m, F (T m) = T' (F m)) ∧
        ∀ G : M ≃ₗ[R] M', (∀ x : Inv T, G x = f x) → G = F) ∧
    (let T : ℂ[X] →+ ℂ[X] := sgn.toRingHom.toAddMonoidHom
      ∃ f : Inv T ≃+ Inv (-T), InvLinear sgn f ∧
        ¬ ∃ F : ℂ[X] ≃ₗ[ℂ[X]] ℂ[X], ∀ x : Inv T, F x = f x) := by sorry

end OMA.S_mo_300153_c2
