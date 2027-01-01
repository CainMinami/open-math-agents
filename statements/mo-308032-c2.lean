-- corrects: mo-308032
import Mathlib

/-!
# 全实数域的有限处 Hilbert 符号乘积

原题 https://mathoverflow.net/questions/308032

对每个有理素数 p，用 ℚ_p ⊗[ℚ] K 的极大理想索引 p 上方的所有地方 v。
相应的剩余域就是局部因子 K_v。采用二次 Hilbert 符号在第二个参数为
−1 时的显式局部公式。由局部互反映射的范数相容性，作用在四次单位根
上的符号由局部范数 N_{K_v/ℚ_p}(a) 决定。奇素数处取 p 模 4 的特征
的赋值次幂，2 处取单位部分模 4 的特征。这里 χ₄ 的值为 ±1，因此
赋值只需看奇偶性。这一定义逐个地方计算，不使用全局范数。

具体地，(a, −1) 是局部 Artin 映射将 i 送到 i 或 −i 的符号。
在 ℚ₂ 上取单位部分的逆元与直接取单位部分模 4 相同。局部公式参见
Kedlaya, Notes on class field theory, Example 4.1.4 和 Proposition 4.3.11。
https://kskedlaya.org/cft/sec_localrecip.html
https://kskedlaya.org/cft/sec_tatethm.html

乘积按有理素数分组，要求对所有充分大的有限素数集稳定。
全实性保证每个复嵌入都取实值，故右边遍历所有实嵌入。
-/

namespace OMA.S_mo_308032_c2

open scoped TensorProduct
open Filter NumberField
noncomputable section

/-- 去掉 2 的幂，得到 2 进单位部分（零映至零）。 -/
def dyadicPart (x : ℚ_[2]) : ℤ_[2] :=
  ⟨x * (2 : ℚ_[2]) ^ (-x.valuation), by
    by_cases hx : x = 0
    · simp [hx]
    rw [norm_mul, Padic.norm_eq_zpow_neg_valuation hx]
    have h := Padic.norm_p_zpow (p := 2) (-x.valuation)
    push_cast at h
    rw [h, neg_neg, zpow_neg, Nat.cast_ofNat, inv_mul_cancel₀ (by positivity)]⟩

/-- 有理局部域上的 (x, −1)。 -/
def rationalSymbol (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℤ :=
  if h : p = 2 then
    ZMod.χ₄ (PadicInt.toZModPow 2 (dyadicPart (h ▸ x)))
  else if Even x.valuation then 1 else ZMod.χ₄ p

abbrev LocalAlgebra (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :=
  ℚ_[p] ⊗[ℚ] K

/-- 在 p 上方的单个有限处 v 计算 (a, −1)_{K_v}。 -/
def hilbertNegOne {K : Type} [Field K] [NumberField K] (a : K)
    (p : ℕ) [Fact p.Prime] (v : MaximalSpectrum (LocalAlgebra K p)) : ℤ :=
  rationalSymbol p (Algebra.norm ℚ_[p]
    (Ideal.Quotient.mk v.asIdeal ((1 : ℚ_[p]) ⊗ₜ[ℚ] a)))

/-- 上方所有有限处的乘积，包括分歧处。 -/
def above {K : Type} [Field K] [NumberField K] (a : K) (p : Nat.Primes) : ℤ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ∏ᶠ v, hilbertNegOne a p.val v

theorem main : ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (a : K), a ≠ 0 →
    (∀ᶠ s : Finset Nat.Primes in atTop,
      (∏ p ∈ s, above a p) =
        (if 0 < Algebra.norm ℚ a then (1 : ℤ) else -1)) ∧
    (if 0 < Algebra.norm ℚ a then (1 : ℤ) else -1) =
      ∏ σ : K →ₐ[ℚ] ℂ, if 0 < (σ a).re then (1 : ℤ) else -1 := by
  sorry

end
end OMA.S_mo_308032_c2
