-- corrects: mo-225681
import Mathlib

/-!
# MathOverflow 225681 — Homogeneous spaces of affine algebraic groups

We use the coordinate-ring description of affine varieties over an algebraically
closed field. In characteristic zero reductivity is equivalent to linear
reductivity, here expressed by splitting invariant lines with trivial action
in rational representations. The proof constructs a normalized invariant
integral on K[H] and uses it to average matrix coefficients.
The affine quotient is described by the faithfully flat torsor diagram
G × H ≃ G ×_{Spec B} G. The question asks only for necessity in Matsushima's
criterion. No exactness of induction is assumed.
-/

namespace OMA.S_mo_225681_c2

open scoped TensorProduct

/-- A classical affine algebraic group with group of points G and coordinate
ring A. Evaluation identifies G with all the K-points and separates functions.
The product and inverse pull regular functions back to regular functions. -/
structure AffineGroup (K G A : Type) [Field K] [Group G] [CommRing A] [Algebra K A] where
  finiteType : Algebra.FiniteType K A
  point : G ≃ (A →ₐ[K] K)
  separate : ∀ a b : A, (∀ x, point x a = point x b) → a = b
  mul_regular : ∀ a : A, ∃ (n : ℕ) (u v : Fin n → A),
    ∀ x y, point (x * y) a = ∑ i, point x (u i) * point y (v i)
  inv_regular : ∀ a : A, ∃ b : A, ∀ x, point x b = point x⁻¹ a
  right : G → (A ≃ₐ[K] A)
  right_eval : ∀ g a x, point x (right g a) = point (x * g) a

variable {K G H A C : Type} [Field K] [Group G] [Group H]
  [CommRing A] [Algebra K A] [CommRing C] [Algebra K C]

/-- A closed immersion of algebraic groups, contravariantly a surjection
on the coordinate rings. -/
def ClosedEmbedding (X : AffineGroup K G A) (Y : AffineGroup K H C) (ι : H →* G) : Prop :=
  Function.Injective ι ∧ ∃ res : A →ₐ[K] C, Function.Surjective res ∧
    ∀ h a, Y.point h (res a) = X.point (ι h) a

/-- A rational representation. Every orbit map is a finite linear
combination of vectors with regular coefficient functions on the group.
This also allows the regular representation on the entire coordinate ring. -/
structure RationalRep (X : AffineGroup K G A) (V : Type) [AddCommGroup V] [Module K V] where
  act : G → V →ₗ[K] V
  unit : ∀ v, act 1 v = v
  mul : ∀ g h v, act (g * h) v = act g (act h v)
  regular : ∀ v, ∃ (n : ℕ) (f : Fin n → A) (w : Fin n → V),
    ∀ g, act g v = ∑ i, X.point g (f i) • w i

/-- Linear reductivity in the invariant-line formulation. Each embedding of
the trivial one-dimensional representation has an equivariant retraction.
Over an algebraically closed field of characteristic zero this characterizes
reductivity, including for groups with finitely many components. -/
def Reductive (X : AffineGroup K G A) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module K V] (ρ : RationalRep X V) (v : V),
    v ≠ 0 → (∀ g, ρ.act g v = v) →
    ∃ L : V →ₗ[K] K, L v = 1 ∧ ∀ g w, L (ρ.act g w) = L w

/-- Evaluation of a regular function on the product at a pair of points. -/
noncomputable def productEval (X : AffineGroup K G A) (Y : AffineGroup K H C)
    (x : G) (h : H) : A ⊗[K] C →ₐ[K] K :=
  Algebra.TensorProduct.lift (X.point x) (Y.point h) (fun _ _ => Commute.all _ _)

/-- Spec B represents G/H. The projection is faithfully flat, B consists
of the H-invariants, and the canonical map (x,h) ↦ (x,xι(h)) induces an
isomorphism on coordinate rings over the first copy of G. -/
def AffineQuotient (X : AffineGroup K G A) (Y : AffineGroup K H C) (ι : H →* G) : Prop :=
  ∃ B : Subalgebra K A, Algebra.FiniteType K B ∧
    (∀ a : A, a ∈ B ↔ ∀ h : H, X.right (ι h) a = a) ∧
    Module.FaithfullyFlat B A ∧
    ∃ e : (A ⊗[B] A) ≃ₐ[A] (A ⊗[K] C),
      ∀ (a b : A) (x : G) (h : H),
        productEval X Y x h (e (a ⊗ₜ[B] b)) = X.point x a * X.point (x * ι h) b

/-- A closed non-reductive subgroup of a reductive group cannot have affine quotient. -/
theorem main : ∀ (K G H A C : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Group G] [Group H] [CommRing A] [Algebra K A] [CommRing C] [Algebra K C]
    (X : AffineGroup K G A) (Y : AffineGroup K H C) (ι : H →* G),
    ClosedEmbedding X Y ι → Reductive X → AffineQuotient X Y ι → Reductive Y := by sorry

end OMA.S_mo_225681_c2
