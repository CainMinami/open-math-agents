-- corrects: mo-402233
import Mathlib

/-!
MathOverflow 402233, yhay81. 将原级数表示为两个基本超几何函数的组合。
题设 F₀ = F₁ = 1，分别给出从下标 0 和 1 开始的前 k 项乘积对应的值。
-/
namespace OMA.S_mo_402233_c2
noncomputable section

def F (k : ℕ) : ℝ := Nat.fib (k + 1)

def φ : ℝ := Real.goldenRatio

/-- 标准 ₁φ₁(0;b;q,z) 的第 n 项，按 DLMF 17.4.1 将因子合并。 -/
def term (b q z : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (-z * q^j / ((1 - b * q^j) * (1 - q * q^j)))

def heine (b q z : ℝ) : ℝ := ∑' n, term b q z n

def value (t : ℝ) : ℝ :=
  heine (-(φ^2)⁻¹) ((φ^4)⁻¹) (-(5*t^2/φ^3)) +
  t * heine (-(φ^6)⁻¹) ((φ^4)⁻¹) (-(5*t^2/φ^5))

theorem main : ∀ x : ℝ,
    HasSum (fun k : ℕ => φ ^ (x * k) / ∏ j ∈ Finset.range k, F j) (value (φ ^ x)) ∧
    HasSum (fun k : ℕ => φ ^ (x * k) / ∏ j ∈ Finset.range k, F (j+1))
      ((value (φ ^ x) - 1) / φ ^ x) := by sorry

end
end OMA.S_mo_402233_c2
