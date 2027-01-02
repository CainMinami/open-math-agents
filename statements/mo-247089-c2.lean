-- corrects: mo-247089
import Mathlib

/-!
# 取绝对值对 p-adic 调节子矩阵的影响

https://mathoverflow.net/questions/247089

行遍历所有 p-adic 嵌入，列遍历基本单位。取模 p³ 后单位群的阶 m，
使所有单位的 m 次幂落入 1 附近，从而可用 log(xᵐ)/m 的通常级数计算 logₚ(x)。
实值绝对值没有指定的到 ℂₚ 的转换。结论适用于任意将 1 送到 1 的解释 ι。
这里只比较两种秩，不要求通常矩阵满列秩。
-/

namespace OMA.S_mo_247089_c2

open NumberField
noncomputable section

variable (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]

def unitExponent : ℕ :=
  Nat.card (𝓞 K ⧸ Ideal.span ({(p : 𝓞 K) ^ 3} : Set (𝓞 K)))ˣ

def logTerm (z : ℂ_[p]) (n : ℕ) : ℂ_[p] :=
  z ^ (n + 1) / ((n + 1 : ℕ) : ℂ_[p])

def unitLog (x : ℂ_[p]) : ℂ_[p] :=
  -(∑' n : ℕ, logTerm p (1 - x ^ unitExponent K p) n) / (unitExponent K p : ℂ_[p])

def regulatorMatrix (f : ℂ_[p] → ℂ_[p]) :
    Matrix (K →ₐ[ℚ] ℂ_[p]) (Fin (NumberField.Units.rank K)) ℂ_[p] :=
  Matrix.of fun σ i => f (σ (NumberField.Units.fundSystem K i : K))

theorem main : ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime],
    0 < unitExponent K p ∧
    (∀ (σ : K →ₐ[ℚ] ℂ_[p]) (u : (𝓞 K)ˣ),
      ‖σ (u : K)‖ = 1 ∧
      Summable (logTerm p (1 - σ (u : K) ^ unitExponent K p)) ∧
      (unitLog K p (σ (u : K)) = 0 ↔ u ^ unitExponent K p = 1)) ∧
    ∀ (ι : ℝ → ℂ_[p]), ι 1 = 1 →
      let A := regulatorMatrix K p (unitLog K p)
      let B := regulatorMatrix K p (fun x => unitLog K p (ι ‖x‖))
      B = 0 ∧ B.rank = 0 ∧ (B.rank < A.rank ↔ 0 < NumberField.Units.rank K) := by
  sorry

end
end OMA.S_mo_247089_c2
