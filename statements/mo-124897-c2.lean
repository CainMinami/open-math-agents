-- corrects: mo-124897
import Mathlib

/-!
MathOverflow 124897, Isac Hedén, Edit 2 (https://mathoverflow.net/questions/124897).

We identify the degree n quotient of the kernel filtration with its image under
D^n / n! in ker D. Since the pieces are complex vector spaces, the image is
unchanged if we omit the nonzero scalar 1/n!. Thus the ambient coefficient
space is precisely ker D ∩ range (D^n). Multiplication in normalized coordinates
is ordinary multiplication, and the induced derivation acts by dropping one
degree and multiplying by n. Its stability is exactly the decreasing condition.
The product inclusion with degree zero makes each piece an ideal of b 0.
-/

namespace OMA.S_mo_124897_c2

variable {A : Type} [CommRing A] [Algebra ℂ A]

def StableGraded (D : Derivation ℂ A A) (b : ℕ → Submodule ℂ A) : Prop :=
  (∀ n, b n ≤ LinearMap.ker D.toLinearMap ⊓ LinearMap.range (D.toLinearMap ^ n)) ∧
  (1 : A) ∈ b 0 ∧ (∀ n, b (n+1) ≤ b n) ∧
  ∀ n m, b n * b m ≤ b (n+m)

def GradedImage (D : Derivation ℂ A A) (B : Subalgebra ℂ A) (n : ℕ) : Submodule ℂ A :=
  LinearMap.ker D.toLinearMap ⊓ B.toSubmodule.map (D.toLinearMap ^ n)

theorem main : ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsReduced A]
    (D : Derivation ℂ A A), (∀ f : A, ∃ n : ℕ, (D.toLinearMap ^ n) f = 0) →
    ∀ b : ℕ → Submodule ℂ A, StableGraded D b →
      ∃ B : Subalgebra ℂ A, (∀ a ∈ B, D a ∈ B) ∧ ∀ n, GradedImage D B n = b n := by
  sorry

end OMA.S_mo_124897_c2
