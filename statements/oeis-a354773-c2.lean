-- corrects: oeis-a354773
import Mathlib

/-!
# OEIS A354773 的较小指数递推

原题 https://oeis.org/A354773 ，N. J. A. Sloane，2022 年 6 月 29 日。
二进制贪心序列见 https://oeis.org/A354169 和 De Vlieger 等人的
《The Binary Two-Up Sequence》（https://arxiv.org/abs/2209.04108）。
贪心定义及双幂判定沿用 open-math-agents 中 A354774 的形式化。
-/

namespace OMA.S_oeis_a354773_c2

/-- A354169 从第 0 项开始。每次取此前未出现过、且与前 ⌊n/2⌋ 项
均无公共二进制 1 位的最小自然数。 -/
noncomputable def a354169 (n : ℕ) : ℕ :=
  sInf {m : ℕ | (∀ i < n, m ≠ a354169 i) ∧
    ∀ i < n, (n + 1) / 2 ≤ i → m &&& a354169 i = 0}

/-- 恰为两个不同的 2 的幂之和。 -/
def isSumTwoPow2 (m : ℕ) : Prop :=
  ∃ i j : ℕ, i < j ∧ m = 2 ^ i + 2 ^ j

/-- 按出现顺序选取第 n 个双幂项，取其较小的指数。A354773 从第 1 项开始。 -/
noncomputable def a (n : ℕ) : ℕ :=
  let k := Nat.nth (fun t => isSumTwoPow2 (a354169 t)) (n - 1)
  sInf {i : ℕ | ∃ j : ℕ, i < j ∧ a354169 k = 2 ^ i + 2 ^ j}

/-- 仅列出原题指定的 19 个例外下标及其值，优先于所有通式。 -/
def exceptional : ℕ → Option ℕ
  | 1 => some 0  | 2 => some 2  | 3 => some 0  | 4 => some 1
  | 5 => some 2  | 6 => some 3  | 7 => some 8  | 9 => some 1
  | 10 => some 5 | 11 => some 12 | 13 => some 3 | 14 => some 7
  | 15 => some 16 | 21 => some 4 | 22 => some 11 | 29 => some 6
  | 30 => some 15 | 45 => some 5 | 61 => some 7
  | _ => none

/-- Sloane 的第 I、II 类奇数。 -/
def quarterCase (n : ℕ) : Prop :=
  (∃ k : ℕ, 5 ≤ k ∧ n + 3 = 3 * 2 ^ k) ∨ (∃ k : ℕ, 4 ≤ k ∧ n + 3 = 2 ^ k)

/-- Sloane 的第 III、IV 类奇数。 -/
def jumpCase (n : ℕ) : Prop :=
  (∃ k : ℕ, 2 ≤ k ∧ n + 1 = 3 * 2 ^ k) ∨ (∃ k : ℕ, 3 ≤ k ∧ n + 1 = 2 ^ k)

/-- 递推式的右端。只有非例外的偶数下标会引用前面的项。 -/
noncomputable def sloane (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  open Classical in
  match exceptional n with
  | some v => v
  | none =>
    if n % 2 = 0 then b (n / 2 - 1)
    else if quarterCase n then (n - 1) / 4
    else if jumpCase n then n + 1
    else (n + 1) / 2

theorem main : ∀ n : ℕ, 1 ≤ n → a n = sloane a n := by
  sorry

end OMA.S_oeis_a354773_c2
