-- corrects: oeis-a377110
import Mathlib

/-!
OEIS A377110 (https://oeis.org/A377110). We use the actual first seven
primes and give their corrected shortest gap words starting at index zero.
-/
namespace OMA.S_oeis_a377110_c2

/-- Coordinates of `(2 + √2 + √3)^n` in the basis `1, √2, √3, √6`. -/
def coords : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (1, 0, 0, 0)
  | n+1 =>
    let (a, b, c, d) := coords n
    (2*a + 2*b + 3*c, a + 2*b + 3*d, a + 2*c + 2*d, b + c + 2*d)

/-- A377110: the coefficient of `√2`. -/
def a (n : ℕ) : ℕ := (coords n).2.1
def displayed : List (ℕ × List ℕ) := [
  (2, [2]),
  (3, [4]),
  (5, [4, 2, 6, 6, 1, 1, 3, 1]),
  (7, [19, 14, 4, 2, 9]),
  (11, [12, 2, 10, 7, 3, 2, 3, 9, 12, 1, 8, 2, 1, 12, 12, 5, 7, 12]),
  (13, [14, 14, 9, 5, 1, 12, 1, 2, 3, 9, 12, 2]),
  (17, [5, 16, 26, 22, 13, 2, 1, 24, 16, 57, 2, 30, 9, 19, 6, 28, 12])]

def gap (k : ℕ → ℕ) (j : ℕ) := k (j+1) - k j

def purePeriod (k : ℕ → ℕ) (d : ℕ) : Prop :=
  0 < d ∧ ∀ j : ℕ, gap k (j+d) = gap k j

theorem main : ∀ p : ℕ, Nat.Prime p → ∃ k : ℕ → ℕ,
    StrictMono k ∧ (∀ n : ℕ, p ∣ a n ↔ ∃ j : ℕ, k j = n) ∧
    (∃ N d : ℕ, 0 < d ∧ ∀ j : ℕ, N ≤ j → gap k (j+d) = gap k j) ∧
    ∀ w : List ℕ, (p, w) ∈ displayed →
      (∀ j : ℕ, gap k j = w.getD (j % w.length) 0) ∧
      purePeriod k w.length ∧ (∀ d : ℕ, purePeriod k d → w.length ≤ d) := by
  sorry

end OMA.S_oeis_a377110_c2
