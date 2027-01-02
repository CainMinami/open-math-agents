-- corrects: mo-343127
import Mathlib

/-!
https://mathoverflow.net/questions/343127

We use affine coordinates (finite schemes over an affine base are affine).
A group law on Spec A is a group law on its functor of points natural in
the test algebra. The two copies of Spec (R × R) carry the constant C₂ law,
specified on the characteristic function of the nonidentity component.
Faithful flatness of the quotient gives fppf local surjectivity, while
the kernel condition is imposed on points over every test algebra.
-/

namespace OMA.S_mo_343127_c2

abbrev R := ℤ_[2]
abbrev C := R × R
abbrev Points (A B : Type) [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] :=
  A →ₐ[R] B

structure Law (A : Type) [CommRing A] [Algebra R A] where
  group (B : Type) [CommRing B] [Algebra R B] : Group (Points A B)
  natural {B D : Type} [CommRing B] [Algebra R B] [CommRing D] [Algebra R D]
      (f : B →ₐ[R] D) :
    letI := group B
    letI := group D
    ∀ x y : Points A B, f.comp (x * y) = f.comp x * f.comp y

def ConstantTwo (G : Law C) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra R B],
    letI := G.group B
    let e : C := (0, 1)
    ∀ x y : Points C B, (x * y) e = x e + y e - 2 * x e * y e

def ExactPoints {A : Type} [CommRing A] [Algebra R A]
    (G : Law C) (H : Law A) (i : A →ₐ[R] C) (q : C →ₐ[R] A) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra R B],
    letI := G.group B
    letI := H.group B
    (∀ x y : Points C B, (x * y).comp i = x.comp i * y.comp i) ∧
    (∀ x y : Points A B, (x * y).comp q = x.comp q * y.comp q) ∧
    Function.Injective (fun x : Points C B => x.comp i) ∧
    ∀ x : Points A B, x.comp q = 1 ↔ ∃ z : Points C B, z.comp i = x

theorem main : ∀ (A : Type) [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Flat R A]
    (G : Law C) (H : Law A) (i : A →ₐ[R] C) (q : C →ₐ[R] A)
    (hc : ConstantTwo G) (hq : q.toRingHom.FaithfullyFlat)
    (hex : ExactPoints G H i q), Algebra.Etale R A := by sorry

end OMA.S_mo_343127_c2
