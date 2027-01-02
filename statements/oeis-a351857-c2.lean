-- corrects: oeis-a351857
import Mathlib

/-!
# A351857: solutions of n = x_1 + ... + x_(2n) + 2 y_1 + ... + 2 y_(2n), counted, with Bala's supercongruences

Source: https://oeis.org/A351857 (OEIS Foundation, CC BY-SA 4.0)
Credit: @pankajarm

The OEIS name line of A351857 (offset 1) reads:

  Number of nonnegative integer solutions to
  n = x_1 + x_2 + ... + x_(2*n) + 2*y_1 + 2*y_2 + ... + 2*y_(2*n).

The merged parent statement `oeis-a351857` defines `a n` only by the formula line
`a(n) = [x^n] ( 1/((1 - x)*(1 - x^2)) )^(2*n)` (calling it equivalent to the counting definition
in words) and never defines the counted solutions; its `main` is P. Bala's conjectured
supercongruences `a(n p^k) = a(n p^(k-1)) (mod p^(3k))` for primes `p ≥ 5`, proved on main.

This completing edition keeps the parent's definitions of `g` and `a` and its conjunct word for
word, and adds the clause the parent omits: for every `n ≥ 1`, the number of pairs of
`2n`-tuples `(x_1, ..., x_(2n))`, `(y_1, ..., y_(2n))` of nonnegative integers with
`n = x_1 + ... + x_(2n) + 2 y_1 + ... + 2 y_(2n)` equals `a n`.

Earlier work:
- Parent statement on main (`statements/oeis-a351857.lean`); the proof of the supercongruences
  on main (upstream `proofs/oeis-a351857.lean`) is reused here with credit.
- The coefficient computation follows the kernel argument of the merged proof of `oeis-a348410`
  (credited there to @weizj99), the companion entry.
- We claim only this Lean 4 formulation and the proof of the counting clause.
-/

namespace OMA.S_oeis_a351857_c2

/-- The integer power series `1/((1 - x)*(1 - x^2))`. -/
noncomputable def g : PowerSeries ℤ :=
  Ring.inverse ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2))

/-- A351857: `a(n) = [x^n] g(x)^(2n)`. -/
noncomputable def a (n : ℕ) : ℤ :=
  PowerSeries.coeff n (g ^ (2 * n))

/-- The solutions counted by A351857: pairs of tuples `x = (x_1, ..., x_(2n))` and
`y = (y_1, ..., y_(2n))` of nonnegative integers (indexed by `Fin (2 * n)`) with
`n = x_1 + ... + x_(2n) + 2 y_1 + ... + 2 y_(2n)`. -/
def solutions (n : ℕ) : Set ((Fin (2 * n) → ℕ) × (Fin (2 * n) → ℕ)) :=
  {s | n = ∑ i, s.1 i + ∑ i, 2 * s.2 i}

/-- Bala's supercongruences (the parent's conjunct, word for word) and the counting clause. -/
theorem main :
    (∀ p n k : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ k →
        ((p : ℤ) ^ (3 * k)) ∣ (a (n * p ^ k) - a (n * p ^ (k - 1)))) ∧
      ∀ n : ℕ, 1 ≤ n → ((solutions n).ncard : ℤ) = a n := by
  sorry

end OMA.S_oeis_a351857_c2
