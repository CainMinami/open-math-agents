-- corrects: oeis-a172505
import Mathlib

/-!
https://oeis.org/A172505 与 https://oeis.org/A172498

以每个循环块在十进制中的位值定义两个数。分别从个位块和小数点后
第一块开始求和。保留原评论的前六项，并给出反驳不等猜想的全称结论。
-/
namespace OMA.S_oeis_a172505_c2

def C : ℕ → ℕ
  | 0 => 0
  | n + 1 => C n * 10 ^ (Nat.digits 10 (n + 1)).length + (n + 1)

def L (n : ℕ) := (Nat.digits 10 (C n)).length

/-- A172505 的循环小数 C.CCC… -/
def whole (n : ℕ) (x : ℚ) : Prop :=
  HasSum (fun k : ℕ => (C n : ℝ) / (10 ^ L n) ^ k) (x : ℝ)

/-- A172498 的循环小数 0.CCC… -/
def fractional (n : ℕ) (y : ℚ) : Prop :=
  HasSum (fun k : ℕ => (C n : ℝ) / (10 ^ L n) ^ (k + 1)) (y : ℝ)

def denominator (n d : ℕ) : Prop := ∃ x : ℚ, whole n x ∧ x.den = d

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃! p : ℚ × ℚ, whole n p.1 ∧ fractional n p.2) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x y : ℚ, whole n x → fractional n y → x.den = y.den) ∧
    denominator 1 9 ∧ denominator 2 33 ∧ denominator 3 333 ∧
    denominator 4 9999 ∧ denominator 5 33333 ∧ denominator 6 333333 := by sorry

end OMA.S_oeis_a172505_c2
