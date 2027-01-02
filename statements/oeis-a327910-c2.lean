-- corrects: oeis-a327910
import Mathlib

/-!
# OEIS A327910 与强 Goldbach 猜想
https://oeis.org/A327910

从零开始编号。第 n 条反对角线上值为 2 的位置恰好编码
2n + 2 的有序奇素数分拆。4 = 2 + 2 单独处理。
-/

namespace OMA.S_oeis_a327910_c2

def b (i : ℕ) : ℕ := if (2 * i + 1).Prime then 1 else 0

def positions (n : ℕ) : Set ℕ :=
  {k | k ≤ n ∧ b k + b (n - k) = 2}

def decode (n k : ℕ) : ℕ × ℕ := (2 * k + 1, 2 * (n - k) + 1)

def partitions (n : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1.Prime ∧ p.2.Prime ∧ Odd p.1 ∧ Odd p.2 ∧ p.1 + p.2 = 2 * n + 2}

theorem main :
    (∀ n, Set.BijOn (decode n) (positions n) (partitions n)) ∧
    ((∀ n ≥ 2, (positions n).Nonempty) ↔
      ∀ m : ℕ, 4 ≤ m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m) := by
  sorry

end OMA.S_oeis_a327910_c2
