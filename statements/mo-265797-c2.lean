-- corrects: mo-265797
import Mathlib

/-!
MathOverflow 265797 asks for didactic examples and counterexamples in algebraic groups.
Following LSpice's suggestion of μₚ, compare the finite diagonalizable groups μₙ
on either side of the smoothness criterion. We work in the affine Hopf algebra
description. Evaluation at the group-like generator is natural in the test algebra
(by composition) and identifies the group law with multiplication of roots.
For n = p even all reduced test rings miss the nonzero nilpotent at the identity.
https://mathoverflow.net/questions/265797
-/

namespace OMA.S_mo_265797_c2

open scoped TensorProduct

/-- Coordinate Hopf algebra of the group of nth roots of unity. -/
abbrev Mu (k : Type) [Field k] (n : ℕ) := MonoidAlgebra k (Multiplicative (ZMod n))

noncomputable def t (k : Type) [Field k] (n : ℕ) : Mu k n :=
  MonoidAlgebra.of k _ (Multiplicative.ofAdd 1)

theorem main :
    ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p],
    ∀ (n : ℕ) [NeZero n], 1 < n →
      Nonempty (HopfAlgebra k (Mu k n)) ∧
      Module.Finite k (Mu k n) ∧ Module.finrank k (Mu k n) = n ∧
      Coalgebra.comul (R := k) (t k n) = t k n ⊗ₜ[k] t k n ∧
      (∀ (R : Type) [CommRing R] [Algebra k R],
        ∀ x : R, x ^ n = 1 ↔ ∃! f : Mu k n →ₐ[k] R, f (t k n) = x) ∧
      (Algebra.Smooth k (Mu k n) ↔ ¬ p ∣ n) ∧
      (n = p → t k n - 1 ≠ 0 ∧ (t k n - 1) ^ p = 0 ∧
        ∀ (R : Type) [CommRing R] [Algebra k R] [IsReduced R],
          Subsingleton (Mu k n →ₐ[k] R)) := by sorry

end OMA.S_mo_265797_c2
