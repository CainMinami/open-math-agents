-- corrects: oeis-a309285-c2
import Mathlib

/-!
OEIS A309285, https://oeis.org/A309285 (CC BY-SA 4.0).

For positive integers `n`, let `p_n = Nat.nth Nat.Prime (n - 1)` be the `n`-th prime
(`p_1 = 2`), and let `a(n)` be the smallest odd composite `k` such that
`p_n ^ ((k - 1) / 2) ≡ 1 (mod k)` and `q ^ ((k - 1) / 2) ≡ -1 (mod k)` for every
prime `q < p_n`.

Edition `oeis-a309285-c2` quantified over `1 ≤ n`, which includes `n = 1` where
`a(1) = 341 = 11 * 31` fails because `p_1 = 2` is not a quadratic residue modulo `11`.
The open question asks whether `p_n` is the smallest prime quadratic residue modulo
`a(n)` for every `n ≥ 2`. This edition retains the `IsCandidate` and `IsLeast`
formulation from `oeis-a309285-c2` and restricts the index to `2 ≤ n`.
-/

namespace OMA.S_oeis_a309285_c3

def IsCandidate (n k : ℕ) : Prop :=
  let p := Nat.nth Nat.Prime (n - 1)
  1 < k ∧ Odd k ∧ ¬ k.Prime ∧
    p ^ ((k - 1) / 2) % k = 1 ∧
    ∀ q : ℕ, q.Prime → q < p → (q ^ ((k - 1) / 2) + 1) % k = 0

/-- For every `n ≥ 2`, the least prime quadratic residue modulo the least candidate `a(n)`
is the `n`-th prime `p_n`. -/
theorem main :
    ∀ n k : ℕ, 2 ≤ n → IsLeast {m : ℕ | IsCandidate n m} k →
      IsLeast {q : ℕ | q.Prime ∧ ∃ x : ℕ, x ^ 2 % k = q % k}
        (Nat.nth Nat.Prime (n - 1)) := by
  sorry

end OMA.S_oeis_a309285_c3
