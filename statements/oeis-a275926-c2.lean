-- corrects: oeis-a275926
import Mathlib

/-!
# OEIS A275926

N. J. A. Sloane 的猜想。下标从 1 起，差值在整数中计算。
A140101 按照贪心规则生成，A003144 由 Tribonacci 词中 a 出现的位置定义。
-/

namespace OMA.S_oeis_a275926_c2

noncomputable section

inductive Letter where
  | a | b | c
  deriving DecidableEq

def substLetter : Letter → List Letter
  | .a => [.a, .b]
  | .b => [.a, .c]
  | .c => [.a]

def word : ℕ → List Letter
  | 0 => [.a]
  | n + 1 => (word n).flatMap substLetter

/-- 第 n 次迭代已经包含无限词的前 n 个字母。 -/
def pref (n : ℕ) := (word n).take n

/-- 第 n 个 a 所在的位置，即首次累计到 n 个 a 的前缀长度。 -/
def A003144 (n : ℕ) : ℕ := sInf {m : ℕ | n ≤ (pref m).count .a}

/-- 第一集合记录先前的坐标，第二集合记录先前的差与和。 -/
abbrev History := Set ℕ × Set ℕ

def nextX (s : History) : ℕ := sInf {x : ℕ | 0 < x ∧ x ∉ s.1}

def nextY (s : History) : ℕ :=
  sInf {y : ℕ | nextX s < y ∧ y ∉ s.1 ∧ y - nextX s ∉ s.2}

def history : ℕ → History
  | 0 => (∅, ∅)
  | n + 1 =>
    let s := history n
    let x := nextX s
    let y := nextY s
    (insert x (insert y s.1), insert (y - x) (insert (y + x) s.2))

def A140101 : ℕ → ℕ
  | 0 => 0
  | n + 1 => nextY (history n)

def A140099 (t : ℝ) (n : ℕ) : ℤ := ⌊(n : ℝ) * (1 + t)⌋

def A275926 (t : ℝ) (n : ℕ) : ℤ := A140099 t n - (A140101 n : ℤ)

/-- t 为 Tribonacci 常数 A058265。 -/
theorem main : ∀ t : ℝ, 1 < t → t ^ 3 = t ^ 2 + t + 1 →
    ∀ n : ℕ, 1 ≤ n → A275926 t n = ⌊(n : ℝ) * t⌋ - (A003144 n : ℤ) := by sorry

end

end OMA.S_oeis_a275926_c2
