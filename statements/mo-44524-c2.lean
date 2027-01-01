-- corrects: mo-44524
import Mathlib

/-!
Minimum tiling of a rectangle by squares, https://mathoverflow.net/questions/44524
Credit: @pankajarm
A tiling of the `m × n` rectangle is a list of integer squares inside it that covers every unit cell exactly once, and
`minSquares m n` is the least number of squares in a tiling. `euclidCount m n` counts the squares used by the greedy
(Euclidean algorithm) tiling that the comments propose. Proved for positive `m, n`: a tiling exists and
`n / m ≤ minSquares m n ≤ euclidCount m n` (the lower bound written `n ≤ m * minSquares m n`); if `m` divides `n` the
greedy tiling is optimal, with `n / m` squares; but greedy is not optimal in general, since the `5 × 6` rectangle has
a tiling with at most 5 squares while greedy uses 6. The upper bound is Gerhard Paseman's comment and the `5 × 6`
example is Aaron Meyerowitz's comment.
This is a partial answer: no efficient algorithm for `minSquares` is given, and its exact value is found only if `m ∣ n`.
-/

namespace OMA.S_mo_44524_c2

/-- The square `(x, y, s)` with lower-left corner `(x, y)` and side `s` covers the unit cell `(i, j)` when
`x ≤ i < x + s` and `y ≤ j < y + s`. -/
def Covers (q : ℕ × ℕ × ℕ) (c : ℕ × ℕ) : Prop :=
  q.1 ≤ c.1 ∧ c.1 < q.1 + q.2.2 ∧ q.2.1 ≤ c.2 ∧ c.2 < q.2.1 + q.2.2

instance (q : ℕ × ℕ × ℕ) (c : ℕ × ℕ) : Decidable (Covers q c) := by
  unfold Covers; infer_instance

/-- All squares of `L` have positive side and lie in `[0, m] × [0, n]`, and every unit cell of that rectangle is
covered by exactly one square of `L`. -/
def IsTiling (m n : ℕ) (L : List (ℕ × ℕ × ℕ)) : Prop :=
  (∀ q ∈ L, 0 < q.2.2 ∧ q.1 + q.2.2 ≤ m ∧ q.2.1 + q.2.2 ≤ n) ∧
    ∀ i < m, ∀ j < n, L.countP (fun q => decide (Covers q (i, j))) = 1

/-- The least number of squares in a tiling of the `m × n` rectangle. -/
noncomputable def minSquares (m n : ℕ) : ℕ :=
  sInf {k | ∃ L, IsTiling m n L ∧ L.length = k}

/-- The number of squares in the greedy tiling: cut off `⌊n / m⌋` squares of side `m`, then do the same with the
remaining `(n mod m) × m` rectangle. -/
def euclidCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, n => n / (m + 1) + euclidCount (n % (m + 1)) (m + 1)
termination_by m => m
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos m)

theorem main :
    (∀ m n : ℕ, 0 < m → 0 < n →
      (∃ L, IsTiling m n L ∧ L.length = minSquares m n) ∧
      n ≤ m * minSquares m n ∧ minSquares m n ≤ euclidCount m n) ∧
    (∀ m n : ℕ, 0 < m → 0 < n → m ∣ n →
      minSquares m n = n / m ∧ euclidCount m n = n / m) ∧
    (minSquares 5 6 ≤ 5 ∧ euclidCount 5 6 = 6) := by sorry

end OMA.S_mo_44524_c2
