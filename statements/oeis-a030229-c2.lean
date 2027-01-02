-- corrects: oeis-a030229
import Mathlib

/-!
# A030229: inverse of the divisibility matrix at numbers with an even number of prime factors

Source: https://oeis.org/A030229 (comment in the OEIS entry)

A030229 lists the numbers that are the product of an even number of distinct primes
(1, 6, 10, 14, ...), i.e. the squarefree positive integers with an even number of
prime factors.

The entry's comment concerns the matrix `M(i, j) = 1` if `j` divides `i` and `0` otherwise
(rows and columns indexed by the positive integers) and the entry `Inverse(M)(a, 1)` of its
inverse at the terms `a` of the sequence.

What was corrected (issue #293290): the original edition asked for the value `-1`, which already
fails at `a = 1` (the truncations of `M` are lower unitriangular, so the `(1, 1)` entry of the
inverse is `1`). The first column of the inverse of the divisibility matrix is the Moebius
function, `Inverse(M)(a, 1) = μ(a)`, and `μ(a) = (-1)^ω(a) = +1` for every squarefree `a` with an
even number of prime factors. The `-1` is a sign slip: it is the value on A030059 (an odd
number of distinct primes). This edition states the value `+1`, for every term `a` and every
truncation size `N >= a`; `A030229` and `M` are unchanged.

`M` is lower unitriangular, so the entries of its inverse with indices `<= N` are the entries
of the inverse of the `N x N` truncation. We use the truncation to indices `1..N`
(stored as `Fin N`, so the index `i` stands for `i + 1`) for any `N >= a`, over the rationals.
-/

namespace OMA.S_oeis_a030229_c2

/-- Squarefree positive integers with an even number of prime factors. -/
def A030229 : Set ℕ := {a | 0 < a ∧ Squarefree a ∧ Even a.primeFactors.card}

/-- The divisibility matrix truncated to indices `1..N`; entry `(i, j)` stands for `(i+1, j+1)`. -/
def M (N : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  fun i j => if ((j : ℕ) + 1) ∣ ((i : ℕ) + 1) then 1 else 0

theorem main : ∀ N a : ℕ, ∀ (ha : a ∈ A030229) (hN : a ≤ N),
    (M N)⁻¹ ⟨a - 1, by have := ha.1; omega⟩ ⟨0, by have := ha.1; omega⟩ = 1 := by
  sorry

end OMA.S_oeis_a030229_c2
