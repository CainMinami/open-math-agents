-- corrects: arxiv-2407.04570
import Mathlib

/-!
# A conjecture on the base-`p` digit sum of integers modulo `q - 1`

Source: Christof Beierle and Tim Beyne, *A degree bound for planar functions*,
https://arxiv.org/abs/2407.04570v2, Section 5, Conjecture 5.1.

Quote: "For all positive integers d ≤ q - 1 with d ≢ 1 (mod p - 1) and d ≢ ⌊(p + 1)/2⌋ (mod p - 1),
there exists a positive integer e ≤ q - 1 such that s_p(e ⋆ d) - s_p(e) > n(p - 1)/2, unless (i)
s_p(d) = 2, or (ii) p = 5, n odd, and d = 5^j (5^i + 1)/3 for some non-negative integers i, j."

**What was wrong.** Exception (ii) was read as an equality of integers. Multiplying `d` by `p`
modulo `q - 1` rotates its digits and changes nothing in the inequality, so the exceptions must be
read modulo `q - 1`. The disproof used `p = 5`, `n = 3`, `d = 86`, which is the residue of `5 ·
(5^3 + 1)/3 = 210` modulo `124`. The authors say that they checked all cases with `p^n ≤ 10^9` and
`n ≥ 4`, and `n = 3` for `p ≤ 400`, which is only possible with this reading.

**What changed.** In exception (ii) the equality is a congruence modulo `q - 1`. Nothing else is
changed.

Notes.
* `q = p^n`. `e ⋆ d` is the residue of `e d` modulo `q - 1` in `{1, ..., q - 1}` for positive `e`
  and `d`.
* For odd `n`, `5^n - 1` is prime to `3`, so the congruence can be multiplied by `3`. The pairs with
  even `i`, for which `5^i + 1` is not divisible by `3`, give nothing new, since `i` may be replaced
  by `i + n` modulo `5^n - 1`.
* The inequality is multiplied by `2`. For `p = 2` the first condition on `d` never holds.
* A direct computation confirms the statement for `p^n = 5^3`, `7^3`, `3^6`, `13^2` and smaller
  powers of these primes.
-/

namespace OMA.S_arxiv_2407_04570_c2

/-- The sum `s_p(m)` of the digits of `m` in base `p`. -/
def digitSum (p m : ℕ) : ℕ := (Nat.digits p m).sum

/-- `e ⋆ d`, the representative of `e d` modulo `q - 1` in `{1, ..., q - 1}`. -/
def star (q e d : ℕ) : ℕ :=
  if e = 0 ∨ d = 0 then 0 else ((e * d - 1) % (q - 1)) + 1

/-- The exceptions (i) and (ii). -/
def IsException (p n d : ℕ) : Prop :=
  digitSum p d = 2 ∨
    (p = 5 ∧ Odd n ∧ ∃ i j : ℕ, 3 * d ≡ 5 ^ j * (5 ^ i + 1) [MOD 5 ^ n - 1])

/-- Conjecture 5.1 of arXiv:2407.04570. -/
theorem main : ∀ (p n d : ℕ), p.Prime → 0 < n → 0 < d → d ≤ p ^ n - 1 →
    ¬ d ≡ 1 [MOD p - 1] → ¬ d ≡ (p + 1) / 2 [MOD p - 1] →
    ¬ IsException p n d →
    ∃ e : ℕ, 0 < e ∧ e ≤ p ^ n - 1 ∧
      n * (p - 1) + 2 * digitSum p e < 2 * digitSum p (star (p ^ n) e d) := by
  sorry

end OMA.S_arxiv_2407_04570_c2
