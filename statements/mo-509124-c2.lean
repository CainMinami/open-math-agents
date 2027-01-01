-- corrects: mo-509124
import Mathlib

/-!
MathOverflow 509124, Pierre-Aubry Simon. 以 Tao 已证明的离散级数收敛为前提。
用单位区间上的对数积分权重分离两项：Euler–Mascheroni 级数的加权版本
以及权函数在各区间内变化产生的修正。两项均绝对收敛。
原帖的 0.490440 是数值观测，不作为假设或精度断言。
-/
namespace OMA.S_mo_509124_c2
open Real Filter Topology
noncomputable section

def weight (x : ℝ) := |sin x| ^ x
def kernel (x : ℝ) := weight x / x
def point (n : ℕ) : ℝ := n + 1
def logStep (n : ℕ) := log (point (n+1)) - log (point n)
def gammaTerm (n : ℕ) := 1 / point n - logStep n
def weighted (n : ℕ) := weight (point n) * gammaTerm n
def localCorrection (n : ℕ) :=
  ∫ x in point n..point (n+1), (weight (point n) - weight x) / x

def residual (N : ℕ) :=
  (∑ n ∈ Finset.range N, kernel (point n)) - ∫ x in (1 : ℝ)..N, kernel x

theorem main :
    Summable (fun n : ℕ => |sin (point n)| ^ (n+1) / point n) →
    HasSum gammaTerm eulerMascheroniConstant ∧
    Summable weighted ∧ Summable localCorrection ∧
    0 < (∑' n, weighted n) ∧ (∑' n, weighted n) < eulerMascheroniConstant ∧
    Tendsto residual atTop (𝓝 ((∑' n, weighted n) + ∑' n, localCorrection n)) := by sorry

end
end OMA.S_mo_509124_c2
