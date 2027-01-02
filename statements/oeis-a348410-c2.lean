-- corrects: oeis-a348410
import Mathlib

/-!
# A348410: solutions of n = Sum (a_i + b_i) with b_i even, counted, with Mathar's recurrence

Source: https://oeis.org/A348410 (OEIS Foundation, CC BY-SA 4.0)
Credit: @pankajarm

The OEIS name line of A348410 (offset 0) reads:

  Number of nonnegative integer solutions to n = Sum_{i=1..n} (a_i + b_i), with b_i even.

The merged parent statement `oeis-a348410` (@SSmurf) defines `a n` only by P. Bala's binomial sum
`Sum_{k=0..floor(n/2)} binomial(2n-2k-1, n-2k) * binomial(n+k-1, k)` (argued in its docstring by
stars and bars, not in Lean) and never defines the counted solutions; its `main` is R. J. Mathar's
recurrence (Oct 19 2021) for all `n ≥ 5`.

This completing edition keeps the parent's definition of `a` and its conjunct word for word, and
adds the clause the parent omits: for every `n ≥ 0`, the number of pairs of `n`-tuples
`(a_1, ..., a_n)`, `(b_1, ..., b_n)` of nonnegative integers with every `b_i` even and
`n = Sum_{i=1..n} (a_i + b_i)` equals `a n` (for `n = 0` the empty tuples are the single
solution, and `a 0 = 1`, as in the entry).

Earlier work:
- Parent statement @SSmurf; the proof of Mathar's recurrence on main (upstream
  `proofs/oeis-a348410.lean`, credited there to @weizj99) is reused here with credit.
- The binomial sum is P. Bala's formula in the entry (Feb 21 2022).
- google-deepmind/formal-papers-2026 (arXiv:2605.21255, H. Prodinger) formalizes the generating
  function of A348410 and Bala's sum as power series coefficients; it does not define or count
  the solutions.
- We claim only this Lean 4 formulation and the proof of the counting clause.
-/

namespace OMA.S_oeis_a348410_c2

/-- A348410, by the binomial sum of the entry:
`a(n) = Sum_{k=0..floor(n/2)} binomial(2n-2k-1, n-2k) * binomial(n+k-1, k)`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1), (2 * n - 2 * k - 1).choose (n - 2 * k) * (n + k - 1).choose k

/-- The solutions counted by A348410: pairs of tuples `a = (a_1, ..., a_n)` and
`b = (b_1, ..., b_n)` of nonnegative integers (indexed by `Fin n`) with every `b_i` even and
`n = Sum_{i=1..n} (a_i + b_i)`. -/
def solutions (n : ℕ) : Set ((Fin n → ℕ) × (Fin n → ℕ)) :=
  {s | (∀ i, Even (s.2 i)) ∧ n = ∑ i, (s.1 i + s.2 i)}

/-- Mathar's recurrence (the parent's conjunct, word for word) and the counting clause. -/
theorem main :
    (∀ n : ℕ, 5 ≤ n →
      7168 * (n : ℤ) * (2 * (n : ℤ) - 1) * ((n : ℤ) - 1) * (a n : ℤ)
        - 64 * ((n : ℤ) - 1) * (1759 * (n : ℤ) ^ 2 - 5294 * (n : ℤ) + 5112) * (a (n - 1) : ℤ)
        + 12 * (7561 * (n : ℤ) ^ 3 - 75690 * (n : ℤ) ^ 2 + 165271 * (n : ℤ) - 101070) * (a (n - 2) : ℤ)
        + 5 * (110593 * (n : ℤ) ^ 3 - 743946 * (n : ℤ) ^ 2 + 1659971 * (n : ℤ) - 1232778) * (a (n - 3) : ℤ)
        + 2680 * (4 * (n : ℤ) - 15) * (2 * (n : ℤ) - 7) * (4 * (n : ℤ) - 13) * (a (n - 4) : ℤ) = 0) ∧
      ∀ n : ℕ, (solutions n).ncard = a n := by
  sorry

end OMA.S_oeis_a348410_c2
