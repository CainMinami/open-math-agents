-- corrects: mo-179540
import Mathlib

/-!
# Prime order elements in GL(n, ℤ)
https://mathoverflow.net/questions/179540

The author asks in the comments for a classification up to integral conjugacy
in all dimensions. We give a classification by integral block data and their
explicit equivalence relation. The first summand is the full fixed lattice.
The quotient carries a cyclotomic operator B (the displayed sum is Φ_p(B)).
The arbitrary off-diagonal map D records the extension, including nonsplit cases.
Changing a section contributes the term H ∘ B - H. This parametrization leaves
cyclotomic lattices up to isomorphism, without enumerating ideal classes.
-/

namespace OMA.S_mo_179540_c2

abbrev V (n : ℕ) := Fin n → ℤ

noncomputable def act (n : ℕ) : GL (Fin n) ℤ ≃* (V n ≃ₗ[ℤ] V n) :=
  Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ (V n))

def Presents {n r s : ℕ} (p : ℕ) (A : GL (Fin n) ℤ)
    (B : Module.End ℤ (V s)) (D : V s →ₗ[ℤ] V r) : Prop :=
  0 < s ∧ (∑ i ∈ Finset.range p, B ^ i) = 0 ∧
  ∃ e : (V r × V s) ≃ₗ[ℤ] V n, ∀ x y, act n A (e (x, y)) = e (x + D y, B y)

def EquivalentBlocks {r s t u : ℕ}
    (B : Module.End ℤ (V s)) (D : V s →ₗ[ℤ] V r)
    (C : Module.End ℤ (V u)) (E : V u →ₗ[ℤ] V t) : Prop :=
  ∃ (P : V r ≃ₗ[ℤ] V t) (Q : V s ≃ₗ[ℤ] V u) (H : V s →ₗ[ℤ] V t),
    ∀ y, Q (B y) = C (Q y) ∧ P (D y) + H (B y) = H y + E (Q y)

theorem main : ∀ (n p : ℕ), p.Prime →
    (∀ A : GL (Fin n) ℤ, orderOf A = p ↔
      ∃ (r s : ℕ) (B : Module.End ℤ (V s)) (D : V s →ₗ[ℤ] V r), Presents p A B D) ∧
    (∀ (A A' : GL (Fin n) ℤ) (r s t u : ℕ)
      (B : Module.End ℤ (V s)) (D : V s →ₗ[ℤ] V r)
      (C : Module.End ℤ (V u)) (E : V u →ₗ[ℤ] V t),
      Presents p A B D → Presents p A' C E →
      (IsConj A A' ↔ EquivalentBlocks B D C E)) := by sorry

end OMA.S_mo_179540_c2
