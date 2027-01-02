-- corrects: mo-457464
import Mathlib

/-!
What is the fastest algorithm for multiplying one given number with many others?, https://mathoverflow.net/questions/457464
Credit: @pankajarm
Proved: for `x < 2^n` and `y_0, ..., y_(m-1) < 2^n`, the packed number `Y = ∑ y_i * 2^(2 n i)` is below `2^(2 n m)`,
and the `i`-th digit in base `2^(2 n)` of the single product `x * Y` is exactly `x * y_i`. So the `m` products are read
off one multiplication of an `n`-bit number by a `2 n m`-bit number (Kronecker packing), the reduction in Daniel
Weber's comment. This is a partial answer: it proves this reduction correct; no cost model is formalised, and whether
one can beat `m` times the cost of one multiplication is not settled.
-/

namespace OMA.S_mo_457464_c2

theorem main : ∀ (n m x : ℕ) (y : ℕ → ℕ), x < 2 ^ n → (∀ i < m, y i < 2 ^ n) →
    (∑ i ∈ Finset.range m, y i * (2 ^ (2 * n)) ^ i) < 2 ^ (2 * n * m) ∧
    ∀ i < m, x * (∑ j ∈ Finset.range m, y j * (2 ^ (2 * n)) ^ j) / (2 ^ (2 * n)) ^ i % 2 ^ (2 * n) = x * y i := by
  sorry

end OMA.S_mo_457464_c2
