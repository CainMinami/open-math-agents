-- corrects: mo-333146
import Mathlib

/-!
# 全部公共根的二次方程参数化
https://mathoverflow.net/questions/333146

令 T 为一对互逆元素之和。将偶数因子的乘积模 X² − T X + 1
化为 A(T) + B(T) X。用迹和范数构造一个只依赖 p,k 的最大公因式。
对其每个域内根 t，取二次方程的全部根即可。零多项式的根取整个域，
因此也包含 k = 0。大小限制写成等价的平方形式。
-/

namespace OMA.S_mo_333146_c2
open Polynomial

variable (p : ℕ) [Fact p.Prime]

def a (j : ℕ) : ZMod p := 2 * ((j + 1 : ℕ) : ZMod p)

def target (k : ℕ) : ZMod p :=
  (-1)^k * ∏ j ∈ Finset.range k, (a p j + 1)

def f (k : ℕ) (z : ZMod p) : ZMod p :=
  (∏ j ∈ Finset.range k, (a p j - z)) - target p k

noncomputable def quadCoeffs : ℕ → (ZMod p)[X] × (ZMod p)[X]
  | 0 => (1, 0)
  | n + 1 =>
    let (u, v) := quadCoeffs n
    (C (a p n) * u + v, (C (a p n) - X) * v - u)

noncomputable def traces (k : ℕ) : (ZMod p)[X] :=
  let (u, v) := quadCoeffs p k
  gcd (2 * u + X * v - C (2 * target p k))
      (u^2 + X * u * v + v^2 - C (target p k ^ 2))

theorem main : ∀ (p k : ℕ) [Fact p.Prime], k^2 ≤ 100 * p →
    ∀ z : ZMod p, (z ≠ 0 ∧ f p k z = 0 ∧ f p k z⁻¹ = 0) ↔
      ∃ t : ZMod p, IsRoot (traces p k) t ∧ z^2 - t*z + 1 = 0 := by sorry

end OMA.S_mo_333146_c2
