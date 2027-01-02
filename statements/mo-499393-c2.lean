-- corrects: mo-499393
import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj

namespace OMA.S_mo_499393_c2

/-- Vanishing of nonabelian Čech H¹ over K for the kernel H of f.
On each test scheme T we use H(T) = {g : T ⟶ G | g ≫ f = 1}.
A pair of points over the same base point tests the double overlap.
Naturality expresses that c is a morphism there, and the triple overlap
identity is the cocycle law. We require every such cocycle on every
single fpqc cover to be a coboundary. -/
def KernelH1Vanishes {S : Scheme.{0}} {G Q : Over S} [GrpObj G] [GrpObj Q]
    (f : G ⟶ Q) [IsMonHom f] (K : Over S) : Prop :=
  ∀ (X : Over S) (p : X ⟶ K), Flat p.left → Surjective p.left → QuasiCompact p.left →
    ∀ c : ∀ (T : Over S) (u v : T ⟶ X), u ≫ p = v ≫ p → (T ⟶ G),
    (∀ T u v h, c T u v h ≫ f = 1) →
    (∀ T u v h (U : Over S) (r : U ⟶ T),
      r ≫ c T u v h = c U (r ≫ u) (r ≫ v) (by simp only [Category.assoc, h])) →
    (∀ T u v w h j, c T u v h * c T v w j = c T u w (h.trans j)) →
    ∃ b : X ⟶ G, b ≫ f = 1 ∧
      ∀ T u v h, c T u v h = (u ≫ b) * (v ≫ b)⁻¹

/-- A sufficient condition for rational sections of algebraic group quotients.
The faithfully flat quasi-compact homomorphism presents Q = G/H as an
fpqc quotient by its scheme-theoretic kernel H, closed since Q is separated
and normal since f is a homomorphism. It suffices that H have trivial
first fpqc cohomology over k(Q), in particular for a special kernel.
The section equation is f ∘ s = id on Q. -/
theorem main :
    ∀ {k : Type} [Field k] {G Q : Over (Spec (.of k))} [GrpObj G] [GrpObj Q]
      [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
      [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom] [IsSeparated Q.hom]
      [IsIntegral Q.left] (f : G ⟶ Q) [IsMonHom f] [Flat f.left]
      [Surjective f.left] [QuasiCompact f.left] [LocallyOfFiniteType f.left],
      KernelH1Vanishes f (Over.mk (Q.left.fromSpecStalk (genericPoint Q.left) ≫ Q.hom)) →
      ∃ s : Q.left ⤏ G.left, s.compHom f.left = (𝟙 Q.left : Q.left ⟶ Q.left).toRationalMap := by sorry

end OMA.S_mo_499393_c2
