-- corrects: oeis-a052130-c2
import Mathlib

/-!
OEIS A052130, https://oeis.org/A052130 (offset 0: `a(0) = 1, a(1) = 2, a(2) = 7, ...`)
Related sequences (with their official OEIS offsets):
* OEIS A056576, https://oeis.org/A056576 (offset 0: highest `j` with `2^j ≤ 3^k`, starting `0, 1, 3, 4, 6, ...`)
* OEIS A117630, https://oeis.org/A117630 (offset 1: complement of A056576 in `ℕ`, starting `2, 5, 8, 10, ...`, with OEIS formula `A117630(n) = ⌊n * log 3 / log (3 / 2)⌋`)
* OEIS A126279, https://oeis.org/A126279 (offset 1: triangle whose row `m ≥ 1` counts integers `1 ≤ k ≤ 2^m` with `1, 2, ..., m` prime factors with multiplicity)
* OEIS A126281, https://oeis.org/A126281 (offset 1: least `m ≥ n` where the `n`-th term from the right of row `m` in triangle A126279, namely `N m (n - 1)`, stabilizes, starting `1, 2, 5, 8, 10, ...`)

For `m, n : ℕ`, let `N m n` be the number of integers `1 ≤ k ≤ 2^m` with `m - n` prime factors
counted with multiplicity (so `N m n = 0` when `m < n`). For fixed `n`, `N m n` is eventually
constant in `m`, with limit `a(n) = A052130(n)`.

This edition strengthens `oeis-a052130-c2` (whose stabilization-step and threshold formulation is
reused in the proof) in four ways:
1. It avoids truncated `Nat` subtraction in `counted` by writing `n + cardFactors k = m`, so
   `N m n = 0` for `m < n`, and states eventual constancy together with the exact stabilization
   equivalence `N m n = a ↔ ⌊n * log 3 / log (3 / 2)⌋₊ ≤ m` for all `m, n : ℕ` (including
   `n = 0`, `n = 1`, and `m < n`, not just `2 ≤ n ≤ m`).
2. It defines `A056576` and its complement `A117630` (offset 1) from their OEIS definitions and
   proves `⌊n * log 3 / log (3 / 2)⌋₊ = A117630 n` for all `n ≥ 1`.
3. It defines `A126281` (offset 1) from its OEIS definition and proves `A126281 1 = 1` and
   `A117630 n = A126281 (n + 1)` for all `n ≥ 1`.
4. Under the official OEIS offsets (`A117630(1) = 2, A117630(2) = 5, A117630(3) = 8`,
   `A126281(1) = 1, A126281(2) = 2, A126281(3) = 5`), the printed indexing in the source comment
   (`⌊n * log 3 / log (3 / 2)⌋₊ = A117630(n + 1) = A126281(n)` for `n > 1`) places the `+ 1` shift
   on the wrong sequence (at `n = 2`, the three values are `5`, `8`, and `2`). Accordingly, `main`
   both proves the corrected shifted identity and explicitly refutes the printed indexing for every
   `n ≥ 1` (and in particular every `n > 1`).
-/

namespace OMA.S_oeis_a052130_c3

/-- The finset of integers `1 ≤ k ≤ 2^m` having `m - n` prime factors counted with multiplicity,
expressed as `n + cardFactors k = m` so it is empty whenever `m < n`. -/
def counted (m n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 ^ m)).filter fun k => n + ArithmeticFunction.cardFactors k = m

/-- `N m n` is the number of integers `1 ≤ k ≤ 2^m` with `m - n` prime factors (with multiplicity). -/
def N (m n : ℕ) : ℕ := (counted m n).card

/-- OEIS A056576 (offset 0): the largest `j : ℕ` such that `2^j ≤ 3^k`. -/
def A056576 (k : ℕ) : ℕ := Nat.log 2 (3 ^ k)

/-- OEIS A117630 (offset 1): for `n ≥ 1`, the `n`-th nonnegative integer not in the range of
`A056576`, listed in strictly increasing order (`A117630 1 = 2, A117630 2 = 5, ...`). -/
noncomputable def A117630 (n : ℕ) : ℕ :=
  Nat.nth (fun m => m ∉ Set.range A056576) (n - 1)

/-- OEIS A126281 (offset 1): for `n ≥ 1`, the least `m ≥ n` at which the `n`-th term from the right
in row `m` of OEIS A126279 (namely `N m (n - 1)`) stabilizes (`A126281 1 = 1, A126281 2 = 2,
A126281 3 = 5, ...`). -/
noncomputable def A126281 (n : ℕ) : ℕ :=
  sInf { m : ℕ | n ≤ m ∧ ∀ j : ℕ, m ≤ j → N j (n - 1) = N m (n - 1) }

theorem main :
    (∀ n : ℕ, ∃ a : ℕ, ∀ m : ℕ,
      N m n = a ↔ ⌊(n : ℝ) * Real.log 3 / Real.log (3 / 2)⌋₊ ≤ m) ∧
    A126281 1 = 1 ∧
    (∀ n : ℕ, 1 ≤ n →
      ⌊(n : ℝ) * Real.log 3 / Real.log (3 / 2)⌋₊ = A117630 n ∧
      A117630 n = A126281 (n + 1)) ∧
    (∀ n : ℕ, 1 ≤ n →
      ⌊(n : ℝ) * Real.log 3 / Real.log (3 / 2)⌋₊ ≠ A117630 (n + 1) ∧
      ⌊(n : ℝ) * Real.log 3 / Real.log (3 / 2)⌋₊ ≠ A126281 n ∧
      A117630 (n + 1) ≠ A126281 n) := by
  sorry

end OMA.S_oeis_a052130_c3
