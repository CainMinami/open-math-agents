-- corrects: arxiv-2504.16663
import Mathlib

/-!
# Is every computable distributive lattice isomorphic to a primitive recursive one?

Source: Nikolay Bazhenov, Dariusz Kalociński, Michał Wrocławski, *Online and feasible
presentability: from trees to modal algebras*, arXiv:2504.16663v1 (ICALP 2025), abstract: "The
question of whether distributive lattices are punctually robust remains open." Section 1, after
Corollary 9: "The remaining open question is whether the class of distributive lattices is
punctually robust."

**What was wrong.** The earlier statement was the normal form of elements of a finitely generated
Boolean subalgebra, a textbook fact used in Lemma 19. It did not mention computability.

**What changed.** `main` is now the question itself.

Notes.
* Source definitions: an infinite structure is punctual "if its domain is ℕ and all of its relations
  and functions are primitive recursive" (Definition 1); a class is punctually robust "if every
  computable member of K is punctually presentable", that is, isomorphic to a punctual structure
  (Definitions 2 and 3).
* The source asks yes or no and states no expected answer. The positive form is stated.
* Lattices are taken with their operations ∪ and ∩, as in the source ("We reserve the term
  (semi)lattice to refer specifically to these algebraic structures"). The order is
  then computable (or primitive recursive) too, since x ≤ y means x ∪ y = y.
* A computable infinite structure has an infinite computable domain, which may be taken to be ℕ.
* `DistribLattice ℕ` is Mathlib's notion; `L` and `M` are arbitrary lattice structures on the set ℕ
  and have nothing to do with the usual order of ℕ. Computability is Mathlib's `Computable₂` and
  `Primrec₂`.
* The source shows that for all lattices the answer is no, and recalls that for Boolean algebras it
  is yes.
-/

namespace OMA.S_arxiv_2504_16663_c2

/-- Every computable distributive lattice on `ℕ` is isomorphic to a primitive recursive one. -/
theorem main :
    ∀ L : DistribLattice ℕ, Computable₂ L.sup → Computable₂ L.inf →
      ∃ M : DistribLattice ℕ, Primrec₂ M.sup ∧ Primrec₂ M.inf ∧
        ∃ e : ℕ ≃ ℕ, ∀ a b : ℕ,
          e (L.sup a b) = M.sup (e a) (e b) ∧ e (L.inf a b) = M.inf (e a) (e b) := by
  sorry

end OMA.S_arxiv_2504_16663_c2
