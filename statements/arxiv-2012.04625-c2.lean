-- corrects: arxiv-2012.04625
import Mathlib

/-!
Finding Structure in Sequences of Real Numbers via Graph Theory: a Problem List, https://arxiv.org/abs/2012.04625,
D. G. Korssjoen, B. Li, S. Steinerberger, R. Tripathi, R. Zhang.
Question (Section 2.5): explain the structure of the 4-regular graph (index-cycle edges plus value-order-cycle
edges) built from the first `N` terms of the sign flipping sequence `a_n = ∑ d_k (-b)^k`, `n = ∑ d_k b^k`.
Partial answer: `main` proves, for every base `b ≥ 2` and `k`, with `N = b^(2k)`: the first `N` terms take exactly
the values of the integer interval `[-b U, U]`, `U = (b^(2k) - 1)/(b+1)`, each once; the (non-wrap) value-order
edges of the graph are exactly the pairs `i, j < N` with `a_j = a_i + 1`; and the index edge `{n, n+1}` is also a
value edge (a double edge) iff the last base-`b` digit of `n` is not `b - 1` (never with `a_n = a_(n+1) + 1`). It also proves
`a_(n+1) = a_n + 1 ↔ n % b ≠ b - 1` for all `n`. The two wrap edges (`a_N`–`a_1`, max–min) are not modelled.
Open: the global shape of the graphs, other `N`; the other sequences of the list are not treated.
Parent flaw: it only stated the paper's Lemmas 1 and 2 (injectivity, digit recurrence), not the graph question.
We did not check whether the interval fact is in the literature (it is the standard base `-b` range).
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2012_04625_c2

/-- `a_n`: the base-`b` digits of `n` read in base `-b`. -/
def signFlip (b n : ℕ) : ℤ :=
  Nat.ofDigits (-(b : ℤ)) (Nat.digits b n)

/-- `U = (b^(2k) - 1)/(b + 1)`, the largest value among the first `b^(2k)` terms. -/
def U (b k : ℕ) : ℤ := (((b ^ (2 * k) - 1) / (b + 1) : ℕ) : ℤ)

/-- Value-order edge among the first `N` terms: `a_j` is the next larger value after `a_i`. -/
def valueEdge (b N i j : ℕ) : Prop :=
  i < N ∧ j < N ∧ signFlip b i < signFlip b j ∧
    ¬ ∃ m < N, signFlip b i < signFlip b m ∧ signFlip b m < signFlip b j

theorem main :
    ∀ b : ℕ, 2 ≤ b →
      (∀ k : ℕ, (Finset.range (b ^ (2 * k))).image (signFlip b) = Finset.Icc (-(b : ℤ) * U b k) (U b k) ∧
        Set.InjOn (signFlip b) (Set.Iio (b ^ (2 * k))) ∧
        (∀ i j : ℕ, valueEdge b (b ^ (2 * k)) i j ↔
          i < b ^ (2 * k) ∧ j < b ^ (2 * k) ∧ signFlip b j = signFlip b i + 1) ∧
        (∀ n : ℕ, n + 1 < b ^ (2 * k) → (valueEdge b (b ^ (2 * k)) n (n + 1) ↔ n % b ≠ b - 1) ∧
          ¬ valueEdge b (b ^ (2 * k)) (n + 1) n)) ∧
      (∀ n : ℕ, signFlip b (n + 1) = signFlip b n + 1 ↔ n % b ≠ b - 1) := by sorry

end OMA.S_arxiv_2012_04625_c2
