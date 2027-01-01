-- corrects: mo-434018
import Mathlib

/-!
H. A. Helfgott 在 MathOverflow 434018 中询问双曲权重求和公式的应用。
对任意正尺度，给出 Möbius 和的闭式及其关于 1/x 的幂级数，
并将 von Mangoldt 和化为收敛的对数系数级数。
将相邻偶数、奇数项配对可得 Chebyshev 函数的显式线性上界。
两个算术函数在零点均取零。
-/
namespace OMA.S_mo_434018_c2

open ArithmeticFunction Real

theorem main :
    (∀ x : ℝ, 0 < x →
      let q := exp (-2 / x)
      HasSum (fun n : ℕ => (1 - tanh (n / x)) * (moebius n : ℝ)) (2*q - 4*q^2) ∧
      HasSum (fun n : ℕ => (1 - tanh (n / x)) * vonMangoldt n)
        (2 * (∑' n : ℕ, Real.log n * q^n) - 4 * (∑' n : ℕ, Real.log n * (q^2)^n)) ∧
      HasSum (fun k : ℕ => (2 * (-2 : ℝ)^k - 4 * (-4 : ℝ)^k) * (1/x)^k / k.factorial)
        (2*q - 4*q^2) ∧
      Summable (fun n : ℕ => Real.log n * q^n) ∧
      Summable (fun n : ℕ => Real.log n * (q^2)^n)) ∧
    ∀ N : ℕ, ∑ n ∈ Finset.range (N+1), vonMangoldt n ≤
      (exp 2 + 1) * Real.log 3 / 2 * N := by sorry

end OMA.S_mo_434018_c2
