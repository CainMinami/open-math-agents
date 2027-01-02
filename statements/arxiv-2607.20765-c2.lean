-- corrects: arxiv-2607.20765
import Mathlib

/-!
# A Legendre pair of length 333

Source: https://arxiv.org/abs/2607.20765 (version 2), abstract: "the unrestricted existence problems
remain open", and the remark after Theorem 1, which names the length 333 and the order 668.

**What was wrong.** The statement was Proposition 1 of the source: a symmetry group of a Legendre
pair of length 333 consists of units that are 1 modulo 3. The source proves it. It does not say
whether a pair exists.

**What changed.** The existence of a Legendre pair of length 333 is stated, with no symmetry
condition.

Notes.
* A Legendre pair of length L is a pair of sequences a, b with values ±1, indexed by the integers
  modulo L, whose periodic autocorrelations add up to -2 at every non-zero shift.
* The usual condition on the sums follows: adding all shifts gives (Σ a)² + (Σ b)² = 2 · 333 - 2 ·
  332 = 2, so both sums are ±1.
* The source asks a question and gives no expected answer. The existence is stated here, which is
  the answer that would give a Hadamard matrix of order 668, the smallest order for which none is
  known. Legendre pairs are conjectured to exist for every odd length.
* The source excludes many symmetry groups for such a pair. This does not decide the question.
-/

namespace OMA.S_arxiv_2607_20765_c2

/-- There is a Legendre pair of length 333. -/
theorem main : ∃ a b : ZMod 333 → ℤ,
    (∀ i, a i = 1 ∨ a i = -1) ∧ (∀ i, b i = 1 ∨ b i = -1) ∧
    ∀ s : ZMod 333, s ≠ 0 → (∑ i, a i * a (i + s)) + (∑ i, b i * b (i + s)) = -2 := by
  sorry

end OMA.S_arxiv_2607_20765_c2
