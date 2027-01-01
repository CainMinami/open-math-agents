-- corrects: mo-387409
import Mathlib

/-!
MathOverflow 387409. 对 n+1 次独立同分布的超几何抽样，raw 给出
总和为 s 的事件上的未归一化矩。左侧按条件二阶矩减条件均值平方定义方差。

右侧只用单次抽样的有限和。令 d = (n+1)m，预先将除 s 外的节点
2^k (0 ≤ k ≤ d) 对应的线性因子相乘，得到插值权重多项式。
其系数与抽样分布无关。每个权重只需在 2^r 处计算单次抽样的和，
无需枚举样本向量或提取 n+1 重卷积的系数。
-/
namespace OMA.S_mo_387409_c2
open Polynomial Finset
noncomputable section

def mass (M N m : ℕ) (i : Fin (m+1)) : ℝ :=
  (N.choose i.val : ℝ) * ((M-N).choose (m-i.val) : ℝ) / (M.choose m : ℝ)

def raw (M N m n s q : ℕ) : ℝ :=
  ∑ x : Fin (n+1) → Fin (m+1), if (∑ j, (x j).val) = s then
    ((x 0).val : ℝ)^q * ∏ j, mass M N m (x j) else 0

def filterPoly (d s : ℕ) : ℝ[X] :=
  ∏ k ∈ (range (d+1)).erase s, (X - C ((2:ℝ)^k))

def sampleSum (M N m q r : ℕ) : ℝ :=
  ∑ i : Fin (m+1), (i.val : ℝ)^q * (mass M N m i * ((2:ℝ)^r)^i.val)

def explicitSum (M N m n s q : ℕ) : ℝ :=
  let p := filterPoly ((n+1)*m) s
  ∑ r ∈ p.support, p.coeff r * (sampleSum M N m q r * sampleSum M N m 0 r ^ n)

theorem main : ∀ (M N m n s : ℕ), N ≤ M → m ≤ M → 0 < raw M N m n s 0 →
    raw M N m n s 2 / raw M N m n s 0 -
      (raw M N m n s 1 / raw M N m n s 0)^2 =
    explicitSum M N m n s 2 / explicitSum M N m n s 0 -
      ((s : ℝ) / (n+1))^2 := by sorry

end
end OMA.S_mo_387409_c2
