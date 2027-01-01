-- corrects: oeis-a328138
import Mathlib

/-!
# OEIS A328138 — odd moduli

Source: https://oeis.org/A328138 (conjecture by Juri-Stepan Gerasimov).

Following the parent, fix n and vary the positive integer k. The review
points out that even moduli are obstructed modulo 2. We ask the conjecture
for every odd n > 1, including composite moduli. Moving k to the left
expresses the congruence without truncated subtraction.
-/

namespace OMA.S_oeis_a328138_c2

theorem main : ∀ n : ℕ, 1 < n → Odd n →
    Set.Infinite {k : ℕ | 0 < k ∧ (k ^ n + k ≡ 1 [MOD n])} := by sorry

end OMA.S_oeis_a328138_c2
