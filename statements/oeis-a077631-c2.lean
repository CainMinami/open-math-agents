-- corrects: oeis-a077631
import Mathlib

/-!
# OEIS A077631 的奇数下标猜想
https://oeis.org/A077631

下标从 1 开始。OEIS 数表列出 a(5) = 56、a(7) = 160、a(11) = 1850。
按原文保留 n > 1。周期从整数部分之后开始，以完整商首次重复为准。
-/

namespace OMA.S_oeis_a077631_c2

/-- 完整商 (√D + m) / d 的整数部分，状态为 (m,d)。 -/
def digit (D : ℕ) (s : ℕ × ℕ) : ℕ :=
  (Nat.sqrt D + s.1) / s.2

/-- 减去整数部分、取倒数并有理化。 -/
def step (D : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  let m := s.2 * digit D s - s.1
  (m, (D - m * m) / s.2)

/-- 跳过 √D 的整数部分后的首个完整商。 -/
def first (D : ℕ) := step D (0, 1)

/-- 读完 k 个周期项后，记录下一个完整商和已读项之和。 -/
def scan (D : ℕ) : ℕ → (ℕ × ℕ) × ℕ
  | 0 => (first D, 0)
  | k + 1 =>
    let p := scan D k
    (step D p.1, p.2 + digit D p.1)

/-- 对正下标，3^j - 1 模 3 余 2，故非平方数。 -/
noncomputable def a (j : ℕ) : ℕ :=
  let D := 3 ^ j - 1
  let period := sInf {k : ℕ | 0 < k ∧ (scan D k).1 = first D}
  (scan D period).2

theorem main :
    ∀ n : ℕ, 1 < n →
      Real.sqrt ((3 : ℝ) ^ (2 * n + 1)) < (a (2 * n + 1) : ℝ) ∧
      (a (2 * n + 1) : ℝ) <
        Real.sqrt (((2 * n + 1 : ℝ) * (3 : ℝ) ^ (2 * n + 1))) := by sorry

end OMA.S_oeis_a077631_c2
