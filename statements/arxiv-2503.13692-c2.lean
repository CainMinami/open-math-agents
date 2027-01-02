-- corrects: arxiv-2503.13692
import Mathlib

/-!
# Locally finite minions and finitely representable minions

Source: https://arxiv.org/abs/2503.13692 (version 1), Section 7.4, Open Question 7.2, repeated in
the list of open questions: "Is every locally finite minion homomorphically equivalent to a finitely
representable minion?"

**What was wrong.** The statement was Corollary 3.1.4 of the source, a proved description of the
polymorphism minions on finite sets. None of the open questions of the source was stated.

**What changed.** Open Question 7.2 is stated. It is the question of the list that is a single yes
or no question on all minions of a class and that the source links to its other main question (point
2 of 7.1, which would imply it).

Notes.
* The source asks a question and states no expected answer. The positive form is taken here.
* A minion (Definition 2.1.1) is a functor from the non-empty finite ordinals, with all maps, to
  sets. Here `M.elt n` is the set of the elements of arity n + 1, so that all arities are positive.
* A minion is locally finite (Definition 2.5.1) if it has finitely many elements of each arity. It
  is finitely representable (Definition 4.2.1) if it embeds into the minion O(n, k) of all the
  operations from n^l to k, for some finite n and k. These are, up to isomorphism, the minions of
  polymorphisms between two relational structures on finite sets.
* Two minions are homomorphically equivalent if there is a homomorphism in each direction.
* Easy cases: a minion with a constant element is equivalent to the one-point minion O(1, 1), and
  the empty minion is O(1, 0).
* Open Question 5.1 of the source (are quotients of finitely representable minions finitely
  representable?) is not taken, because collapsing a minor-closed class of Boolean functions with
  infinitely many minimal excluded functions seems to answer it in the negative.
-/

namespace OMA.S_arxiv_2503_13692_c2

/-- A minion: for each n a type of elements of arity n + 1, and for each map between finite
ordinals a minor operation, compatible with identities and compositions. -/
structure Minion where
  /-- The elements of arity n + 1. -/
  elt : ℕ → Type
  /-- The minor of an element along a map of the indices. -/
  minor : ∀ {m n : ℕ}, (Fin (m + 1) → Fin (n + 1)) → elt m → elt n
  minor_id : ∀ {n : ℕ} (f : elt n), minor (fun i => i) f = f
  minor_comp : ∀ {l m n : ℕ} (a : Fin (l + 1) → Fin (m + 1)) (b : Fin (m + 1) → Fin (n + 1))
    (f : elt l), minor (fun i => b (a i)) f = minor b (minor a f)

/-- A family of maps is a homomorphism if it commutes with all the minor operations. -/
def IsHom (M N : Minion) (h : ∀ n, M.elt n → N.elt n) : Prop :=
  ∀ (m n : ℕ) (a : Fin (m + 1) → Fin (n + 1)) (f : M.elt m), h n (M.minor a f) = N.minor a (h m f)

/-- The minion O(n, k) of all the operations from powers of a set with n elements to a set with k
elements. -/
def operations (n k : ℕ) : Minion where
  elt l := (Fin (l + 1) → Fin n) → Fin k
  minor a f := fun x => f (fun i => x (a i))
  minor_id _ := rfl
  minor_comp _ _ _ := rfl

/-- M has finitely many elements of each arity. -/
def IsLocallyFinite (M : Minion) : Prop := ∀ n, Finite (M.elt n)

/-- M embeds into O(n, k) for some n and k. -/
def IsFinitelyRepresentable (M : Minion) : Prop :=
  ∃ (n k : ℕ) (h : ∀ l, M.elt l → (operations n k).elt l),
    IsHom M (operations n k) h ∧ ∀ l, Function.Injective (h l)

/-- **Open Question 7.2, positive form.** Every locally finite minion is homomorphically equivalent
to a finitely representable minion. -/
theorem main : ∀ M : Minion, IsLocallyFinite M →
    ∃ N : Minion, IsFinitelyRepresentable N ∧
      (∃ h : ∀ n, M.elt n → N.elt n, IsHom M N h) ∧ ∃ h : ∀ n, N.elt n → M.elt n, IsHom N M h := by
  sorry

end OMA.S_arxiv_2503_13692_c2
