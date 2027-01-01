-- corrects: mo-378857
import Mathlib

/-!
原题 https://mathoverflow.net/questions/378857

采用 Glynn 公式的全符号立方体形式。永久积是函数 x ↦ ∏ i, (U x) i
在最高阶 Walsh 字符上的系数。正交情形下，可在有限域二次曲面上计算
坐标乘积与经逆变换搬移的立方体奇偶函数的相关和，归一化因子为立方体大小。
公式参考 D. G. Glynn, The permanent of a square matrix,
European Journal of Combinatorics 31 (2010), 1887–1891,
https://doi.org/10.1016/j.ejc.2010.01.010 。曲面表述由正交换元得到。
-/

namespace OMA.S_mo_378857_c2
open Matrix

def vertex {n : ℕ} (K : Type) [Field K] (s : Fin n → Bool) : Fin n → K :=
  fun i => if s i then 1 else -1

noncomputable def rotatedCube {n : ℕ} {K : Type} [Field K] [Fintype K]
    (U : Matrix (Fin n) (Fin n) K) : Finset (Fin n → K) := by
  classical
  exact Finset.univ.filter fun y =>
    y ⬝ᵥ y = (n : K) ∧ ∀ i, (Uᵀ *ᵥ y) i = 1 ∨ (Uᵀ *ᵥ y) i = -1

theorem main :
    ∀ (K : Type) [Field K] [Fintype K] (p : ℕ) [CharP K p], 2 < p →
    ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) K),
      (U.permanent = (∑ s : Fin n → Bool,
        (∏ i, vertex K s i) * ∏ i, (U *ᵥ vertex K s) i) / 2 ^ n) ∧
      (Uᵀ * U = 1 → U.permanent = (∑ y ∈ rotatedCube U,
        (∏ i, (Uᵀ *ᵥ y) i) * ∏ i, y i) / 2 ^ n) := by sorry

end OMA.S_mo_378857_c2
