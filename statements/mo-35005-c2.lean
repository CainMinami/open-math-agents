-- corrects: mo-35005
import Mathlib

/-!
MathOverflow 35005, https://mathoverflow.net/questions/35005
原帖要求解释无条件稳定性或给出反例。这里采用无指数限制的二进制最近舍入，
只使用最近值唯一的运算。系数逐项相对扰动的求和条件数为 5。
每个精度 p 都有长度 p+2 的输入使相对前向误差为 1，因此即便允许
关于次数的任意固定多项式因子，也不能得到一致的单位舍入误差界。
-/

namespace OMA.S_mo_35005_c2

open Filter Topology

def Binary (p : ℕ) (x : ℝ) : Prop :=
  ∃ (m e : ℤ), |(m : ℝ)| < (2 : ℝ)^p ∧ x = (m : ℝ) * (2 : ℝ)^e

def Nearest (p : ℕ) (x r : ℝ) : Prop :=
  Binary p r ∧ ∀ z : ℝ, Binary p z → z ≠ r → |x - r| < |x - z|

def Basis (a b F : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → F (k+1) = a k * F k + b k * F (k-1)

def Clenshaw (p n : ℕ) (a b c F : ℕ → ℝ) (s : ℝ) : Prop :=
  ∃ y : ℕ → ℝ, y (n+2) = 0 ∧ y (n+1) = 0 ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ u v w : ℝ,
      Nearest p (a k * y (k+1)) u ∧ Nearest p (b (k+1) * y (k+2)) v ∧
      Nearest p (u + v) w ∧ Nearest p (w + c k) (y k)) ∧
    ∃ u v w t : ℝ, Nearest p (y 1 * F 1) u ∧ Nearest p (b 1 * y 2) v ∧
      Nearest p (v + c 0) w ∧ Nearest p (w * F 0) t ∧ Nearest p (u + t) s

theorem main : ∃ a b F G : ℕ → ℝ,
    Basis a b F ∧ Basis a b G ∧ (∀ k, b k ≠ 0 ∧ F k ≠ 0 ∧ G k ≠ 0) ∧
    Tendsto (fun k => F k / G k) atTop (𝓝 0) ∧
    ∀ p : ℕ, 3 ≤ p → ∃ c : ℕ → ℝ,
      (∀ k, Binary p (a k) ∧ Binary p (b k) ∧ Binary p (F k) ∧ Binary p (c k)) ∧
      (∑ k ∈ Finset.range (p+2), c k * F k) = 1/2 ∧
      (∑ k ∈ Finset.range (p+2), |c k * F k|) = 5/2 ∧
      Clenshaw p (p+1) a b c F 0 := by sorry

end OMA.S_mo_35005_c2
