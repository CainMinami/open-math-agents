-- corrects: oeis-a056856
import Mathlib

/-!
Mathar 在 https://oeis.org/A056856 提出的恒等式。
按原表从 1 开始编号。https://oeis.org/A130534 从 0 开始编号，
采用该条目给出的第一类无符号 Stirling 数定义（按置换循环数计数）。
-/

namespace OMA.S_oeis_a056856_c2

open Polynomial

noncomputable def a056856 (n k : ℕ) : ℕ :=
  (∏ i ∈ Finset.range (n - 1), (C (i + 1) + C n * X : ℕ[X])).coeff (k - 1)

def a130534 (r c : ℕ) : ℕ :=
  Nat.stirlingFirst (r + 1) (c + 1)

theorem main : ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    a056856 n k = a130534 (n - 1) (k - 1) * n ^ (k - 1) := by sorry

end OMA.S_oeis_a056856_c2
