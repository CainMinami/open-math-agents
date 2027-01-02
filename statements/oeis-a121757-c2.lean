-- corrects: oeis-a121757
import Mathlib

/-!
# OEIS A121757 与 A253938 的 Dyck 路径联合计数公式

https://oeis.org/A121757 中 Roger Ford 的注释指向 https://oeis.org/A253938 。
这里同时陈述系数的对应关系和整个 M · D · I 公式。
回归包括最后一次回到横轴，不计起点。参见 E. Deutsch, Dyck path enumeration, §6.5。
-/

namespace OMA.S_oeis_a121757_c2

/-- 按首次回归唯一分解的 Dyck 路径。nil 为空路径，node x y 表示 U x D y。 -/
inductive Dyck where
  | nil
  | node (inside rest : Dyck)

def semi : Dyck → ℕ
  | .nil => 0
  | .node x y => semi x + semi y + 1

/-- 内部为空时外层 UD 产生一个峰，非空时保留内部所有峰。 -/
def peaks : Dyck → ℕ
  | .nil => 0
  | .node x y => max 1 (peaks x) + peaks y

def returns : Dyck → ℕ
  | .nil => 0
  | .node _ y => returns y + 1

def paths (n p r : ℕ) : Set Dyck :=
  {w | semi w = n ∧ peaks w = p ∧ returns w = r}

noncomputable def F (n p r : ℕ) : ℕ := (paths n p r).ncard

def a (n k : ℕ) : ℕ := n.choose k * (k + 1).factorial

def D : ℕ → ℕ → ℕ
  | 0, _ => 0
  | p + 1, r =>
    if r = 1 then 1
    else if r = p + 1 then (p + 1).factorial
    else r * D p (r - 1) + D p r

def M (n p : ℕ) : ℚ :=
  ((n - 1).descFactorial (p - 1) : ℚ) / ((p - 1).factorial * (p.factorial : ℚ))

/-- 下降积 (n-r-1)⋯(n-p)，当 p=r 时取空积 1。 -/
def I (n p r : ℕ) : ℕ := (n - r - 1).descFactorial (p - r)

theorem main : ∀ n p r : ℕ, 1 ≤ r → r ≤ p → p ≤ n →
    D p r = a (p - 1) (r - 1) ∧
    (F n p r : ℚ) = M n p * D p r * I n p r := by
  sorry

end OMA.S_oeis_a121757_c2
