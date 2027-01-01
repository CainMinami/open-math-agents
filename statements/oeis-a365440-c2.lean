-- corrects: oeis-a365440
import Mathlib

namespace OMA.S_oeis_a365440_c2

/-!
采用 H. F. W. Höft 在 https://oeis.org/A246955/a246955_1.pdf 中的几何推论
作为 A365440 列的算术刻画。两个宽度为一的对称部分各有 2^k - 1 条
右上边界线段，计入另一侧及两端共 2^(k+1) 条边。
三角数条件等价于 2^k ≤ row(n) < p。
-/
def column (k : ℕ) : Set ℕ :=
  {n | ∃ p : ℕ, p.Prime ∧ n = 2^(k-1) * p ∧
    2^k * (2^k + 1) ≤ 2*n ∧ 2*n < p*(p+1)}

/-- A246955 的素数三角形按数值递增排列前的值集。 -/
def triangle : Set ℕ :=
  {n | ∃ a p : ℕ, p.Prime ∧ 2^(a+1) < p ∧ n = 2^a * p}

/-- n 为 d 个连续正整数之和，q 为首末两项之和。 -/
def consecutive (n d : ℕ) : Prop :=
  ∃ q : ℕ, d < q ∧ d % 2 ≠ q % 2 ∧ 2*n = d*q

open Classical in
noncomputable def jump (n d : ℕ) : ℤ :=
  if consecutive n d then 1 else 0

/-- A237591 是相邻长度的累计分拆数之差，对 n 作差即得 A364639。
列号从一开始，行末补零。 -/
noncomputable def entry (n d : ℕ) : ℤ := jump n d - jump n (d+1)

/-- 第 1 列对应 [0,1]，其余列对应 [1, 2^k-3 个零, -1, 1]。 -/
def patternRow (k : ℕ) : List ℤ :=
  if k = 1 then [0,1] else [1] ++ List.replicate (2^k-3) 0 ++ [-1,1]

theorem main :
    (∀ k n : ℕ, 0 < k → 0 < n →
      (n ∈ column k ↔ ∀ i : ℕ, entry n (i+1) = (patternRow k)[i]?.getD 0)) ∧
    (∀ k : ℕ, 0 < k → ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ i, Nat.nth (column k) i = Nat.nth triangle (f i)) ∧
    (∀ k : ℕ, 0 < k → (column k).Infinite) := by sorry

end OMA.S_oeis_a365440_c2
