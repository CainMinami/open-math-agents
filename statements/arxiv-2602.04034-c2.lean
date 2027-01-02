-- corrects: arxiv-2602.04034
import Mathlib

/-!
# Finitely many clonoids between modules of coprime order

Source: https://arxiv.org/abs/2602.04034 (version 1), Introduction, Conjecture 1: "Let A and B be
finite modules. Then, there are only finitely many clonoids from A to B, if and only if A and B are
of coprime order."

**What was wrong.** The statement was Corollary 35 of the source, a proved lemma on generation by
minors. Clonoids were not counted.

**What changed.** The conjecture itself is stated, with the clonoids of Definition 5 of the source.

Notes.
* A is a finite module over a ring R, and B is a finite module over a ring S. The two rings may
  differ, and they need not be finite.
* The term operations of a module are its linear combinations. So a clonoid is a family of sets of
  functions A^k → B that is closed under S-linear combinations of functions of the same arity, and
  under R-linear substitution of the variables, with any change of arity.
* The arities are the positive integers. C k holds the functions with k + 1 arguments. The empty
  family is a clonoid for this definition, which adds one to the number and changes nothing.
* If A has one element, the clonoids are the submodules of B and the empty family, so there are
  finitely many, in agreement with the order 1 of A.
* "Only if" is known (Theorem 1.3 of arXiv:2307.00076, quoted in the source). "If" is the open part.
  The source proves it when A is a finite vector space, and for some products.
-/

namespace OMA.S_arxiv_2602_04034_c2

/-- A family of sets of functions from powers of A to B. `C k` is a set of functions with
`k + 1` arguments. -/
abbrev Family (A B : Type) := (k : ℕ) → Set ((Fin (k + 1) → A) → B)

/-- Clonoids from the R-module A to the S-module B (Definition 5 of the source). -/
def IsClonoid (R S : Type) {A B : Type} [Ring R] [Ring S] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module S B] (C : Family A B) : Prop :=
  (∀ (n k : ℕ) (f : Fin (n + 1) → (Fin (k + 1) → A) → B), (∀ i, f i ∈ C k) →
    ∀ s : Fin (n + 1) → S, (fun x => ∑ i, s i • f i x) ∈ C k) ∧
  (∀ (k n : ℕ) (f : (Fin (k + 1) → A) → B), f ∈ C k →
    ∀ r : Fin (k + 1) → Fin (n + 1) → R, (fun x => f (fun i => ∑ j, r i j • x j)) ∈ C n)

/-- There are finitely many clonoids from A to B if and only if the orders are coprime. -/
theorem main : ∀ (R S A B : Type) [Ring R] [Ring S] [AddCommGroup A] [Module R A] [Finite A]
    [AddCommGroup B] [Module S B] [Finite B],
    {C : Family A B | IsClonoid R S C}.Finite ↔ (Nat.card A).Coprime (Nat.card B) := by
  sorry

end OMA.S_arxiv_2602_04034_c2
