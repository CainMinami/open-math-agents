-- corrects: oeis-a238873
import Mathlib

/-!
# A238873 的初始区间选择与生成函数

来源 https://oeis.org/A238873 。同时证明 Gus Wiseman 的选择猜想和
Vladeta Jovovic 给出的生成函数公式（逐系数）。前者只需嵌套区间的鸽巢原理，
后者独立地从递推计算同一个计数，不预设任何分拆的枚举。

分拆按弱递减顺序列出，因此第 i 项（从零起）在反向排列中的序号为 length - i
（从一起）。相同大小的各项占据不同位置。空分拆也计入。
-/

namespace OMA.S_oeis_a238873_c2

def parts {n : ℕ} (p : Nat.Partition n) : List ℕ := p.parts.sort (· ≥ ·)

def Superdiagonal (y : List ℕ) : Prop :=
  ∀ i : Fin y.length, y.length - i.val ≤ y.get i

def Choosable (y : List ℕ) : Prop :=
  ∃ z : Fin y.length → ℕ, Function.Injective z ∧ ∀ i, 1 ≤ z i ∧ z i ≤ y.get i

noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {p : Nat.Partition n // Superdiagonal (parts p)}

/-- F j k n 是 OEIS 中多项式 F_{j,k}(x) 的 x^n 系数。 -/
def F : ℕ → ℕ → ℕ → ℕ
  | 0, k, n => if k = 0 ∧ n = 0 then 1 else 0
  | j + 1, k, n =>
    if k ≤ j + 1 then
      ∑ i ∈ Finset.range (k + 1),
        if (j + 1) * i ≤ n then F j (k - i) (n - (j + 1) * i) else 0
    else 0

theorem main : ∀ n : ℕ,
    a n = Nat.card {p : Nat.Partition n // Choosable (parts p)} ∧
    a n = (if n = 0 then 1 else 0) +
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (j + 1), F (j + 1) k (n - (j + 1)) := by
  sorry

end OMA.S_oeis_a238873_c2
