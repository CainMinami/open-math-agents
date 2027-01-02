-- corrects: oeis-a107878
import Mathlib

/-!
OEIS A107878, https://oeis.org/A107878. Irwin's nested sums give the
unique natural sequence satisfying the defining formal series identity
1 = ∑ a(k) X^k (1-X)^((k+1)(k+2)/2).
We compare coefficients in every degree n, so only k ≤ n contributes.
-/
namespace OMA.S_oeis_a107878_c2
open Polynomial

def nested : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | n + 1, u, d =>
    ∑ j ∈ Finset.range u, nested n (j + 1 + d) (d + 1)

def satisfiesGF (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), (a k : ℤ) *
    ((1 - X : ℤ[X]) ^ ((k + 1) * (k + 2) / 2)).coeff (n - k)) =
    (1 : ℤ[X]).coeff n

theorem main : ∀ a : ℕ → ℕ, satisfiesGF a ↔ ∀ n, a n = nested n 1 2 := by sorry

end OMA.S_oeis_a107878_c2
