-- corrects: mo-472150
import Mathlib

/-!
MathOverflow 472150 第二问。取 K 在 ℝ 中的指定嵌入，整数环即 K 中整于 ℤ 的元素。
沿 w 正交投影实现几何商。若此像为满格，则它在 w 的正交补中离散且张成该空间。
使用有限坐标的乘积拓扑，它与欧氏拓扑一致。
-/
namespace OMA.S_mo_472150_c2
noncomputable section
abbrev D (n : ℕ) := ↥(n.divisors)
abbrev V (n : ℕ) := D n → ℝ

def w (n : ℕ) : V n := fun d =>
  Real.sqrt ((d.val : ℝ)^2 * ∏ p ∈ d.val.primeFactors, (1 - 1 / (p : ℝ)^2))

def K (n : ℕ) := IntermediateField.adjoin ℚ (Set.range (w n))

def dot (n : ℕ) (x : V n) := ∑ d, w n d * x d

def admissible (n : ℕ) : Set (V n) :=
  {x | (∀ d, x d ∈ K n ∧ IsIntegral ℤ (x d)) ∧
    (∃ z : ℤ, dot n x = n * (z : ℝ))}

def project (n : ℕ) (x : V n) : V n :=
  x - (dot n x / dot n (w n)) • w n

def projected (n : ℕ) := project n '' admissible n

/-- 商群按正交投影实现为满格，核恰为 w 的整数倍。 -/
theorem main : ∀ n : ℕ, 0 < n →
    IsDiscrete (projected n) ∧
    {x ∈ admissible n | project n x = 0} = Set.range (fun z : ℤ => z • w n) ∧
    (Submodule.span ℝ (projected n) : Set (V n)) = {x | dot n x = 0} := by
  sorry
end
end OMA.S_mo_472150_c2
