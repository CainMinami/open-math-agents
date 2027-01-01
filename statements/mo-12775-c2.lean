-- corrects: mo-12775
import Mathlib

/-!
# Williams 的三阶张量运算与 Bhattacharya–Mesner product

原题 https://mathoverflow.net/questions/12775 询问该运算在文献中的名称。
文献依据 https://www.ias.edu/sites/default/files/math/csdm/13-14/Gnang_Pa_Fi_2014.pdf
公式 (8) 及紧随其后的 HypermatrixProduct 给出了 Bhattacharya–Mesner product 的名称和指标约定。

下文按公式 (8) 独立定义该乘积。原题的三个输入分别作循环置换、交换后两轴、
保持不变，再在 (j,k,i) 处读取乘积。第二部分用 0、1 指示函数说明原题的布尔
运算正是这一乘积的支集，允许三个输入互不相同。取相同的邻接张量即得原题的例子。
-/

namespace OMA.S_mo_12775_c2

abbrev Tensor3 (n : ℕ) (R : Type) := Fin n → Fin n → Fin n → R

def bm {n : ℕ} {R : Type} [Semiring R] (X Y Z : Tensor3 n R) : Tensor3 n R :=
  fun x y z => ∑ t, X x t z * Y x y t * Z t y z

def indicator {n : ℕ} (A : Tensor3 n Bool) : Tensor3 n ℕ :=
  fun i j k => if A i j k then 1 else 0

theorem main :
    (∀ (n : ℕ) (R : Type) [Semiring R] (A B C : Tensor3 n R),
      (fun i j k => ∑ l, A i j l * B j l k * C l k i) =
      (fun i j k => bm (fun x t z => A z x t) (fun x y t => B x t y) C j k i)) ∧
    (∀ (n : ℕ) (A B C : Tensor3 n Bool) (i j k : Fin n),
      (∃ l, A i j l = true ∧ B j l k = true ∧ C l k i = true) ↔
      bm (fun x t z => indicator A z x t) (fun x y t => indicator B x t y)
        (indicator C) j k i ≠ 0) := by
  sorry

end OMA.S_mo_12775_c2
