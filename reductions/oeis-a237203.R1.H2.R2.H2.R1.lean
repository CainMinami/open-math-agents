import OMAReductions.R_oeis_a237203_R1_H2_R2
import Mathlib

/-!
# Odd inputs next to a power of two
Source: https://oeis.org/A237203 (Zhi-Wei Sun).
For odd n = 2^a + k with k small, phi(n - k) = 2^(a-1), so
phi(k) * phi(n - k) is a perfect square as soon as phi(k) is a square
and a is odd, or phi(k) is twice a square and a is even. This holds for
infinitely many odd n, e.g. n = 2*4^t + 1, n = 2*4^t + 5, n = 4^t + 3 and
n = 4^t + 15. H1 covers this family; H2 keeps every other odd n.
-/

namespace OMA.R_oeis_a237203_R1_H2_R2_H2_R1
open OMA.S_oeis_a237203

def H1 : Prop :=
  ∀ n a k w : ℕ, 3000 < n → Odd n → 1 ≤ a → n = 2^a + k → 0 < k →
    (k : ℝ) < Real.sqrt n * Real.log (2 * n) →
    ((k.totient = w^2 ∧ Odd a) ∨ (k.totient = 2*w^2 ∧ Even a)) →
    ∃ j : ℕ, 0 < j ∧ (j : ℝ) < Real.sqrt n * Real.log (2 * n) ∧
      IsSquare (Nat.totient j * Nat.totient (n - j))

def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → Odd n →
    (¬ ∃ a k w : ℕ, 1 ≤ a ∧ n = 2^a + k ∧ 0 < k ∧
      (k : ℝ) < Real.sqrt n * Real.log (2 * n) ∧
      ((k.totient = w^2 ∧ Odd a) ∨ (k.totient = 2*w^2 ∧ Even a))) →
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) < Real.sqrt n * Real.log (2 * n) ∧
      IsSquare (Nat.totient k * Nat.totient (n - k))

theorem main : H1 → H2 → OMA.R_oeis_a237203_R1_H2_R2.H2 := by
  intro h1 h2 n hn ho
  by_cases h : ∃ a k w : ℕ, 1 ≤ a ∧ n = 2^a + k ∧ 0 < k ∧
      (k : ℝ) < Real.sqrt n * Real.log (2 * n) ∧
      ((k.totient = w^2 ∧ Odd a) ∨ (k.totient = 2*w^2 ∧ Even a))
  · obtain ⟨a, k, w, ha, he, hk, hb, hc⟩ := h
    exact h1 n a k w hn ho ha he hk hb hc
  · exact h2 n hn ho h

end OMA.R_oeis_a237203_R1_H2_R2_H2_R1
