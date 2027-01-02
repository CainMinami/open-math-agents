-- corrects: oeis-a001566
import Mathlib

/-!
Gerald McGarvey 在 https://oeis.org/A001566 的猜想（2004-08-08）。
所列的 0, 1, 55, 121771 对应于 40a + 7。平方自由性和 A046194
成员资格从首个正商开始。交替整除的下标取 1, 3, 5, …。
-/

namespace OMA.S_oeis_a001566_c2

def term : ℕ → ℕ
  | 0 => 3
  | n + 1 => term n ^ 2 - 2

def a (n : ℕ) : ℕ := (term n - 7) / 40

def IsHeptagonalTriangular (x : ℕ) : Prop :=
  (∃ h : ℕ, 0 < h ∧ 2 * x = h * (5 * h - 3)) ∧
    (∃ t : ℕ, 0 < t ∧ 2 * x = t * (t + 1))

theorem main :
    (∀ n : ℕ, 2 ≤ n → ∀ d : ℕ, 1 < d → ¬ (d ^ 2 ∣ a n)) ∧
    (∀ k : ℕ, 55 ∣ a (2 * k + 1)) ∧
    (∀ n : ℕ, 2 ≤ n → IsHeptagonalTriangular (a n)) := by sorry

end OMA.S_oeis_a001566_c2
