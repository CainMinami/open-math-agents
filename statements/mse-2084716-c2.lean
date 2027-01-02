-- corrects: mse-2084716
import Mathlib

/-!
原题 https://math.stackexchange.com/questions/2084716 的第一、二问。
以 k = m + 3 遍历全部整数 k ≥ 3。将超几何参数中的等差因子合并为阶乘，
下列 a、b 分别是 A_k / ((k-1)(k-2)) 与 B_k / k 的通项。
两者的初项分别为 1/((k-1)(k-2)) 和 1/k。令 r 分别为 k-2 和 k-1，
将相邻项相除并约去公因子，两者均得
  ∏_{j=0}^{k-2} ((k-1)n+r+j) / (k ∏_{j=1}^{k-1} (kn+k+j))。
这正是原题参数在自变量 (k-1)^(k-1)/k^k 处的超几何项比，
其中上参数 1 已与 n! 抵消。根按重数计，复对数取主值。
-/

namespace OMA.S_mse_2084716_c2
open Filter Polynomial
open scoped Topology
noncomputable section

def a (m n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (m + (m+2)*n).factorial / ((m+3)*n + m+2).factorial

def b (m n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (m+2 + (m+2)*n).factorial / ((m+3)*n + m+3).factorial

def poly (m : ℕ) : ℂ[X] := X ^ (m+3) - (X - 1)

def fa (m : ℕ) (x : ℝ) : ℝ :=
  (((m : ℝ)+2)*x - (m+3)) / (x^(m+3) - x + 1)

def fb (m : ℕ) (x : ℝ) : ℝ :=
  1 / (x * (x^(m+3) - x + 1))

theorem main : ∀ m : ℕ, ∃ u v : ℝ,
    HasSum (a m) u ∧ HasSum (b m) v ∧
    Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R, fa m x) atTop (𝓝 u) ∧
    Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R, fb m x) atTop (𝓝 v) ∧
    (u : ℂ) = -((poly m).roots.map fun z => z * Complex.log (1-z)).sum ∧
    (v : ℂ) = -((poly m).roots.map fun z =>
      Complex.log (1-z) / (((m : ℂ)+2)*z - (m+3))).sum := by
  sorry

end
end OMA.S_mse_2084716_c2
