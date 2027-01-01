-- corrects: mo-342830-c2
import Mathlib

/-!
# Generalizations of an alternating Lambert-type series for the Riemann zeta function

Source: https://mathoverflow.net/questions/342830

The source establishes, for all `n : ℕ`, the identity
`∑_{k ≥ 1} (-1)^(k + 1) * k^(4*n + 1) / (exp (k * π) - (-1)^k) = ζ(-4*n - 1) / 2 + δ_{n0} / (4 * π)`
and asks two questions:
1. Whether a closed form exists when the exponent `4*n + 1` is replaced by other powers of `k`.
2. Whether a modification of the left-hand side evaluates to `ζ(-4*n - 3)` for all `n : ℕ`.

Why this edition corrects `mo-342830-c2`:
`mo-342830-c2` answers only Question 2 (via a modified Lambert series) and omits Question 1.
This edition answers both questions in full:
* Part 1 answers Question 1 by giving an explicit closed form for the original series over the
  infinite family of negative odd exponents `-(4*m + 3)` (`m : ℕ`), which is the negative integer
  continuation of the exponent family `4*n + 1`, in terms of `ζ(4*m + 3)`, `π^(4*m + 3)`, and
  Bernoulli numbers.
* Part 2 answers Question 2 (adapted from `mo-342830-c2` and rewritten directly in terms of the
  original summand) by adding `(-4)^(n + 1) * k^(4*n + 3) / (exp (2 * k * π) - 1)` to obtain
  `(1 - (-4)^(n + 1)) * ζ(-4*n - 3) / 2` for all `n : ℕ`, where `1 - (-4)^(n + 1) ≠ 0`.
-/

namespace OMA.S_mo_342830_c3

/-- The `k`-th summand of the original series with integer exponent `p`:
`(-1)^(k + 1) * k^p / (exp (k * π) - (-1)^k)`. -/
noncomputable def seriesTerm (p : ℤ) (k : ℕ+) : ℝ :=
  (-1 : ℝ) ^ ((k : ℕ) + 1) * ((k : ℕ) : ℝ) ^ p /
    (Real.exp ((k : ℕ) * Real.pi) - (-1 : ℝ) ^ (k : ℕ))

/-- Complete answer to both questions of MathOverflow 342830:
1. Closed form of the original series for all negative exponents `-(4*m + 3)` (`m : ℕ`).
2. Modified series evaluating to a nonzero elementary multiple of `ζ(-4*n - 3)` for all `n : ℕ`
   (adapted from `mo-342830-c2`). -/
theorem main :
    (∀ m : ℕ,
      HasSum (fun k : ℕ+ => (seriesTerm (-(4 * (m : ℤ) + 3)) k : ℂ))
        (riemannZeta ((4 * m + 3 : ℕ) : ℂ) / 2 +
          ((Real.pi : ℂ) ^ (4 * m + 3) / 4) *
            ∑ j ∈ Finset.range (2 * m + 3),
              (-1 : ℂ) ^ j *
                (((2 : ℂ) ^ (2 * j) - 1) * ((2 : ℂ) ^ (4 * m + 4 - 2 * j) - 1) + 1) *
                ((bernoulli (2 * j) : ℂ) / (Nat.factorial (2 * j) : ℂ)) *
                ((bernoulli (4 * m + 4 - 2 * j) : ℂ) /
                  (Nat.factorial (4 * m + 4 - 2 * j) : ℂ)))) ∧
    (∀ n : ℕ,
      HasSum (fun k : ℕ+ =>
        ((seriesTerm (4 * (n : ℤ) + 3) k +
          (-4 : ℝ) ^ (n + 1) * ((k : ℕ) : ℝ) ^ (4 * n + 3) /
            (Real.exp (2 * (k : ℕ) * Real.pi) - 1) : ℝ) : ℂ))
        ((1 - (-4 : ℂ) ^ (n + 1)) * riemannZeta (-((4 * n + 3 : ℕ) : ℂ)) / 2)) := by
  sorry

end OMA.S_mo_342830_c3
