-- corrects: oeis-a129807
import Mathlib

/-!
# OEIS A129807

来源 https://oeis.org/A129807 ，R. J. Mathar，2007 年 6 月 10 日。
第一项是原猜想的集合等式。第二项把同条目中关于 A001651 连续三项和的
刻画加强为唯一表示。第三项说明两种起点各自都产生无穷多项。
-/

namespace OMA.S_oeis_a129807_c2

/-- 模 18 同余于 ±7 的素数。 -/
def A129807 : Set ℕ := {p | p.Prime ∧ (p % 18 = 7 ∨ p % 18 = 11)}

/-- 模 9 同余于 7 的素数。 -/
def A061241 : Set ℕ := {p | p.Prime ∧ p % 9 = 7}

/-- 模 9 同余于 2 的素数，包括 2 本身。 -/
def A061238 : Set ℕ := {p | p.Prime ∧ p % 9 = 2}

/-- 从下标 0 开始列出不被 3 整除的正整数，每对依次为 3k+1、3k+2。 -/
def A001651 (n : ℕ) : ℕ := n + n / 2 + 1

/-- 以第 n 项为起点的连续三项和。 -/
def tripleSum (n : ℕ) : ℕ := A001651 n + A001651 (n + 1) + A001651 (n + 2)

theorem main :
    A129807 = (A061241 ∪ A061238) \ {2} ∧
    (∀ p : ℕ, p ∈ A129807 ↔ p.Prime ∧ ∃! n : ℕ, tripleSum n = p) ∧
    (∀ r : ℕ, r < 2 → {k : ℕ | (tripleSum (2 * k + r)).Prime}.Infinite) := by
  sorry

end OMA.S_oeis_a129807_c2
