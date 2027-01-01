-- corrects: arxiv-2503.18574
import Mathlib

/-!
# Linear congruences for biregular overpartitions

Dazhao Tang, *A conjecture of Nadji, Ahmia and Ramírez on congruences for
biregular overpartitions*, Conjecture 3.1, https://arxiv.org/abs/2503.18574v1
(equation (3.9)).

In v1 of the paper, equations (3.1)–(3.4) give generating functions of the form
`∑_{n ≥ 0} B̄_{4,3}(2^{k+3} n) q^n = 1 + ∑_{j ≥ 1} x_{k,j} ξ^j`, so the
generating-function congruence modulo `2^{7k+12}` is
`∑_{n ≥ 0} B̄_{4,3}(2^{k+4} n) q^n - c_k ∑_{n ≥ 0} B̄_{4,3}(2^{k+3} n) q^n + (c_k - 1) ≡ 0`,
where the constant term `c_k - 1` cancels only the `q^0` coefficient.
When transcribing this to coefficient congruences in (3.5)–(3.8) and
Conjecture 3.1 (3.9), the paper erroneously retained `+ c_k - 1` for all `n ≥ 0`,
which is trivially false by parity for every `n ≥ 1` because `B̄_{4,3}(m)` is
even for `m ≥ 1` while `c_k - 1` is odd.

`arxiv-2503.18574-c2` fixes this flaw in `arxiv-2503.18574` by stating the
intended coefficient congruence for all `n ≥ 1` without the constant-term
offset `+ c_k - 1` (equivalently, the full generating-function congruence with
`+ (c_k - 1) q^0`).
-/

namespace OMA.S_arxiv_2503_18574_c2

open scoped BigOperators

/-- The number of `(4,3)`-biregular overpartitions of weight `n` using parts at most
`m`, counted in the integers. Each allowed part occurring with positive multiplicity
has exactly two choices for whether its first occurrence is overlined. -/
def countUpTo : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | m + 1, n =>
    if (m + 1) % 4 ≠ 0 ∧ (m + 1) % 3 ≠ 0 then
      countUpTo m n + 2 * ∑ i ∈ Finset.range (n / (m + 1)),
        countUpTo m (n - (i + 1) * (m + 1))
    else countUpTo m n

/-- The paper's overpartition function `B̄₄,₃(n)`. -/
def overpartitionCount (n : ℕ) : ℤ := countUpTo n n

/-- Repaired Conjecture 3.1 (equation (3.9)) for `n ≥ 1`. -/
theorem main :
    ∀ k : ℕ, 1 ≤ k → ∃ c : ℤ, 0 < c ∧ Int.ModEq 8 c 0 ∧
      ∀ n : ℕ, 1 ≤ n → Int.ModEq (2 ^ (7 * k + 12))
        (overpartitionCount (2 ^ (k + 4) * n) -
          c * overpartitionCount (2 ^ (k + 3) * n)) 0 := by
  sorry

end OMA.S_arxiv_2503_18574_c2
