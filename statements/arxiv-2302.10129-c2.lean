-- corrects: arxiv-2302.10129
import Mathlib

/-!
A unit quantum Euler class forces semisimplicity, https://arxiv.org/abs/2302.10129
Credit: @pankajarm
Francis, He and Shen prove Conjecture 1.3 (semisimplicity of the FJRW Frobenius manifold of (W, G) for
two-variable invertible W) in their cases by computing the quantum Euler class E = ∑ eᵢ ⋆ eⁱ at a point and
invoking Abrams' criterion ([1, Theorem 3.4]). Here (A, η) is any commutative Frobenius algebra over ℂ:
finite-dimensional, η nondegenerate with η(xy, z) = η(x, yz); `b` is a basis and eⁱ its η-dual basis.
`main` proves Tr(L_a) = η(a, E) for all a, and that E a unit implies A is a semisimple ring. Background
result: the direction of Abrams' criterion the paper uses. Conjecture 1.3 itself, the FJRW algebras and
their quantum Euler classes, and the converse direction are not covered.
-/

namespace OMA.S_arxiv_2302_10129_c2

theorem main : ∀ (A : Type) [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (η : LinearMap.BilinForm ℂ A) (hη : η.Nondegenerate),
    (∀ x y z : A, η (x * y) z = η x (y * z)) →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ A),
      (∀ a : A, Algebra.trace ℂ A a = η a (∑ i, η.dualBasis hη b i * b i)) ∧
      (IsUnit (∑ i, η.dualBasis hη b i * b i) → IsSemisimpleRing A) := by
  sorry

end OMA.S_arxiv_2302_10129_c2
