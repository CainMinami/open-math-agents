-- corrects: arxiv-1803.01377
import Mathlib

/-!
# Do the universal sequences for `X ^ X` depend on the infinite set `X`?

Source: J. Hyde, J. Jonušas, J. D. Mitchell and Y. H. Péresse, *Sets of universal sequences for
the symmetric group and analogous semigroups*, https://arxiv.org/abs/1803.01377v3, Section 3,
Question 3.1 (also in the abstract).

Quote: "Let X and Y be infinite sets. Is the set of universal sequences for X^X equal to the set
of universal sequences for Y^Y?"

**What was wrong.** The previous version stated Proposition 1.2 of the paper (one alphabet can be
translated into another), which the paper proves, in a form that a translation chosen by cases
satisfies. It did not mention the semigroups `X ^ X`.

**What changed.** `main` is now Question 3.1, in the positive form: for all infinite `X` and `Y`,
a sequence of words is universal for `X ^ X` if and only if it is universal for `Y ^ Y`. The paper
does not say which answer it expects; a disproof answers the question too.

Notes.
* `Universal` is Definition 1.1: every sequence of elements of `S` is the image of the sequence of
  words under one homomorphism from the free semigroup.
* `Function.End X` is the semigroup of all maps `X → X` under composition. The paper composes from
  left to right. Reversing every word exchanges the two conventions, for `X` and `Y` at the same
  time, so the question is the same.
* Any alphabet is allowed, as in Definition 1.1. Only countably many letters occur in a sequence.
-/

namespace OMA.S_arxiv_1803_01377_c2

/-- Definition 1.1: the sequence `words` is universal for the semigroup `S`. -/
def Universal {A : Type} (S : Type) [Semigroup S] (words : ℕ → FreeSemigroup A) : Prop :=
  ∀ values : ℕ → S, ∃ eval : FreeSemigroup A →ₙ* S, ∀ n, eval (words n) = values n

/-- Question 3.1 of arXiv:1803.01377, positive form. -/
theorem main :
    ∀ (X Y : Type) [Infinite X] [Infinite Y] (A : Type) (words : ℕ → FreeSemigroup A),
      Universal (Function.End X) words ↔ Universal (Function.End Y) words := by
  sorry

end OMA.S_arxiv_1803_01377_c2
