-- corrects: oeis-a107877
import Mathlib

/-!
# Irwin's nested sums for OEIS A107877
https://oeis.org/A107877

The generating function is stated coefficient by coefficient over ℤ.
In degree n, the factor x^k shifts the coefficient to n-k and terms
with k > n vanish. The outer singleton sum gives the next bound 2.
Evaluating the last sum of ones gives Irwin's displayed formulas.
-/

namespace OMA.S_oeis_a107877_c2

open Polynomial

def nested : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | r + 1, u, d =>
    ∑ j ∈ Finset.range u, nested r (j + 1 + d) (d + 1)

def Generates (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1),
    (a k : ℤ) * ((1 - X : ℤ[X]) ^ (1 + k * (k + 1) / 2)).coeff (n - k)) =
      (1 : ℤ[X]).coeff n

theorem main : ∀ a : ℕ → ℕ, Generates a ↔ ∀ n, a n = nested n 1 1 := by
  sorry

end OMA.S_oeis_a107877_c2
