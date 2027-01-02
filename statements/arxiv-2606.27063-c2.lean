-- corrects: arxiv-2606.27063
import Mathlib

/-!
# Semibricks of pairwise Ext-orthogonal rigid bricks are finite

Source: https://arxiv.org/abs/2606.27063 (version 2), Section 4, Question 4.2: "Let A be a finite
dimensional associative k-algebra. Is it true that any semibrick consisting of pairwise
Ext-orthogonal rigid bricks is necessarily finite?"

**What was wrong.** The statement was a part of Example 4.1 of the source, which is proved there:
for one family of algebras, r explicit modules are bricks without nonzero maps between them.

**What changed.** Question 4.2 is stated, with the answer yes. The answer no is a disproof of this
statement.

Notes.
* The source works over an algebraically closed field k and with finitely generated modules.
* A brick is a module whose endomorphism ring is a division ring. A semibrick is a set of
  isomorphism classes of bricks without nonzero maps from one to another. If a semibrick is
  infinite, then it has a sequence of different members. So the statement says that there is no
  sequence M 0, M 1, ... of bricks with Hom(M i, M j) = 0 for i ≠ j and Ext¹(M i, M j) = 0 for all
  i and j. For i = j the last condition is the rigidity of M i.
* Ext¹(M, N) = 0 is written in the equivalent form: every short exact sequence 0 → N → E → M → 0
  splits.
* The second sentence of Question 4.2, which asks for a bound on the sizes of these semibricks, is
  not stated here.
-/

namespace OMA.S_arxiv_2606_27063_c2

/-- The endomorphism ring of M is a division ring. -/
def IsBrick (A M : Type) [Ring A] [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ f : M →ₗ[A] M, f ≠ 0 → Function.Bijective f

/-- Ext¹(M, N) = 0: every short exact sequence 0 → N → E → M → 0 splits. -/
def ExtZero (A M N : Type) [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module A N] : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module A E] (f : N →ₗ[A] E) (g : E →ₗ[A] M),
    Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
      ∃ s : M →ₗ[A] E, g ∘ₗ s = LinearMap.id

/-- There is no infinite semibrick of pairwise Ext-orthogonal rigid bricks over a finite dimensional
algebra. -/
theorem main : ∀ (k A : Type) [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (M : ℕ → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
    [∀ i, Module.Finite A (M i)],
    ¬ ((∀ i, IsBrick A (M i)) ∧ (∀ i j, i ≠ j → ∀ f : M i →ₗ[A] M j, f = 0) ∧
      ∀ i j, ExtZero A (M i) (M j)) := by
  sorry

end OMA.S_arxiv_2606_27063_c2
