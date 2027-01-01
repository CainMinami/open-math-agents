-- corrects: oeis-a377111
import Mathlib

/-! OEIS https://oeis.org/A377111 (original formalization by @xor2k).
The seven printed gap words belong to 3,5,11,17,31,41,59 respectively.
Include also 2,7,13 to cover the first seven primes. Start at index zero. -/

namespace OMA.S_oeis_a377111_c2

/-- Coordinates of `(2 + √2 + √3)^n` in the basis `1, √2, √3, √6`. -/
def coords : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (1, 0, 0, 0)
  | n+1 =>
    let (a, b, c, d) := coords n
    (2*a + 2*b + 3*c, a + 2*b + 3*d, a + 2*c + 2*d, b + c + 2*d)

/-- A377111: the coefficient of `√3`. -/
def a (n : ℕ) : ℕ := (coords n).2.2.1

/-- The ten displayed periods, keyed by the prime. -/
def displayed : List (ℕ × List ℕ) := [
  (2, [2]),
  (3, [3, 3, 1, 2, 2, 1]),
  (5, [6, 1, 1, 3, 1, 4, 2, 6]),
  (7, [3,5,2,6,5,1,2,1,6,1,8,8]),
  (11, [32, 21, 20, 10, 20, 9, 8]),
  (13, [4,3,4,4,6,6,8,14,3,7,4,14,7]),
  (17, [18, 18, 8, 10, 18, 18, 11, 7, 18, 18, 1, 3, 13, 1, 5, 5, 8, 18, 14, 4, 18, 13, 5, 2, 16, 7,
    9, 2]),
  (31, [16, 16, 16, 16, 12, 4, 1, 15, 7, 8, 1, 4, 12, 16, 9, 7]),
  (41, [24, 18, 6, 24, 12, 1, 11, 24, 5, 1, 17, 1, 7, 17]),
  (59, [15, 30, 30, 8, 4, 11, 7, 30, 30, 9, 7, 14, 30, 5, 9, 16, 6, 24, 30, 30, 3, 27, 30, 30, 19,
    11, 30, 4, 21, 2, 3, 22, 8, 7, 23, 24, 6, 30, 30, 11, 10, 9, 26, 4, 30, 18, 12, 30, 30, 15])]

def gap (k : ℕ → ℕ) (j : ℕ) : ℕ := k (j+1) - k j

def purePeriod (k : ℕ → ℕ) (d : ℕ) : Prop :=
  0 < d ∧ ∀ j : ℕ, gap k (j+d) = gap k j

/-- The infinitude, eventual-period and ten explicit pure-period claims. -/
theorem main : ∀ p : ℕ, Nat.Prime p → ∃ k : ℕ → ℕ,
    StrictMono k ∧ (∀ n : ℕ, p ∣ a n ↔ ∃ j : ℕ, k j = n) ∧
    (∃ N d : ℕ, 0 < d ∧ ∀ j : ℕ, N ≤ j → gap k (j+d) = gap k j) ∧
    ∀ w : List ℕ, (p, w) ∈ displayed →
      (∀ j : ℕ, gap k j = w.getD (j % w.length) 0) ∧
      purePeriod k w.length ∧ (∀ d : ℕ, purePeriod k d → w.length ≤ d) := by
  sorry

end OMA.S_oeis_a377111_c2

