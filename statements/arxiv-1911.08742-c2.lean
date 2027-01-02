-- corrects: arxiv-1911.08742
import Mathlib

/-!
# Is every finite group the group of many locally cyclic extensions of a number field?

Source: Kwang-Seob Kim and Joachim König, *On Galois extensions with prescribed decomposition
groups*, https://arxiv.org/abs/1911.08742v3, Section 1, Question 2 (also in the abstract).

Quote: "Let G be a finite group and K a number field. Are there infinitely many, pairwise linearly
disjoint, locally cyclic Galois extensions of K with Galois group G?" By Definition 1.1, `L/K` is
locally cyclic if all completions at primes of `K` are cyclic.

**What was wrong.** The previous version stated an auxiliary lemma of the paper (three linear forms
have no fixed prime divisor), whose printed form fails at `p = 3`. It contained no Galois group.

**What changed.** `main` is now Question 2, in the positive form. The paper says that it gives
evidence for a positive answer (end of Section 2). The answer is known for solvable `G`. It is open
in general for nonsolvable `G`, and known over `ℚ` for some of them, such as `S_n` with `n ≤ 10`
(Theorem 2.2).

Notes.
* The Galois group of the completion at a prime is the decomposition group of a prime above it. The
  nonzero primes of `L` are the valuation rings `A ≠ ⊤` of `L`, and the decomposition group is the
  stabiliser of `A`, `ValuationSubring.decompositionSubgroup`. At an archimedean place the
  completion always has degree at most two, so it needs no condition.
* The extensions are a sequence of subfields of an algebraic closure of `K`. Two linearly disjoint
  extensions of degree greater than one are different, so the sequence gives infinitely many. For
  the trivial group the only extension is `K` itself, and the statement holds.
-/

namespace OMA.S_arxiv_1911_08742_c2

/-- Definition 1.1: every decomposition group at a nonzero prime of `L` is cyclic. -/
def IsLocallyCyclic (K L : Type) [Field K] [Field L] [Algebra K L] : Prop :=
  ∀ A : ValuationSubring L, A ≠ ⊤ → IsCyclic (ValuationSubring.decompositionSubgroup K A)

/-- Question 2 of arXiv:1911.08742, positive form. -/
theorem main :
    ∀ (G : Type) [Group G] [Finite G] (K : Type) [Field K] [NumberField K],
      ∃ F : ℕ → IntermediateField K (AlgebraicClosure K),
        (∀ i, FiniteDimensional K (F i) ∧ IsGalois K (F i) ∧
          Nonempty ((F i ≃ₐ[K] F i) ≃* G) ∧ IsLocallyCyclic K (F i)) ∧
        ∀ i j, i ≠ j → (F i).LinearDisjoint (F j) := by
  sorry

end OMA.S_arxiv_1911_08742_c2
