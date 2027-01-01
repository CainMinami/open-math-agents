-- corrects: mo-465877
import Mathlib

/-!
# 正有理数赋值格的识别及其 Liouville 符号

原题 https://mathoverflow.net/questions/465877 修订后询问该格在文献中的身份。
对应 Orges Leka, *Erhart polynomials and prime numbers*, §§4, 7, 8
(https://www.orges-leka.de/Erhart_polynomials_and_prime_numbers.pdf)。

在同一个有限支撑坐标空间内识别 Γ 和 D∞，因而保留标准内积。进一步对任意
至少有两个元素的素数集 S，证明坐标截面恰由 D 型根整生成。这包括每个有限
D 型截面和全体素数的情形。再将 Γ 明确表示为素数上界 N 递增时这些有限
根格的并，N 从 7 开始以保证至少有四个素数。单坐标截面的偶和描述仍给出 2ℤ。

原帖早期的三个问题涉及符号的完全乘法性、部分和消去估计和 RH。这里证明符号
就是 Liouville 函数，且原式中的消去估计蕴含 Mathlib 的 RiemannHypothesis。
无条件的消去估计本身是 RH 等价命题，作者在修订中已将问题改为识别格。
-/

namespace OMA.S_mo_465877_c2

open Filter Topology

/-- 正有理数的既约分子与分母的素因数指数之差，非素数坐标为零。 -/
noncomputable def psi (q : ℚ) : ℕ →₀ ℤ :=
  Finsupp.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero q.num.natAbs.factorization -
  Finsupp.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero q.den.factorization

noncomputable def normSq (x : ℕ →₀ ℤ) : ℤ := x.sum fun _ a => a ^ 2

def Gamma : Set (ℕ →₀ ℤ) :=
  {x | ∃ q : ℚ, 0 < q ∧ psi q = x ∧ Even (normSq x)}

/-- 标准 D 型根格。负根已包含在整数张成中。 -/
noncomputable def rootLatticeD (S : Set ℕ) : Submodule ℤ (ℕ →₀ ℤ) :=
  Submodule.span ℤ {x | ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧
    (x = Finsupp.single i 1 - Finsupp.single j 1 ∨
     x = Finsupp.single i 1 + Finsupp.single j 1)}

/-- 对正整数取原题的符号，零点沿用算术函数的约定。 -/
noncomputable def eta (n : ℕ) : ℤ :=
  if n = 0 then 0 else (-1) ^ (normSq (psi n)).natAbs

def cancellation (f : ℕ → ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto
    (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (f n : ℝ)) / (N : ℝ) ^ (1 / 2 + ε))
    atTop (𝓝 0)

theorem main :
    Gamma = {x : ℕ →₀ ℤ | (∀ p ∈ x.support, Nat.Prime p) ∧
      Even (x.sum fun _ a => a)} ∧
    (∀ S : Set ℕ, (∀ p ∈ S, Nat.Prime p) → S.Nontrivial →
      {x ∈ Gamma | ↑x.support ⊆ S} = (rootLatticeD S : Set (ℕ →₀ ℤ))) ∧
    Gamma = (⋃ N : ℕ, ⋃ (_ : 7 ≤ N),
      (rootLatticeD {p | Nat.Prime p ∧ p ≤ N} : Set (ℕ →₀ ℤ))) ∧
    (∀ n : ℕ, eta n = ArithmeticFunction.liouville n) ∧
    (∀ m n : ℕ, eta (m * n) = eta m * eta n) ∧
    (cancellation eta → RiemannHypothesis) := by
  sorry

end OMA.S_mo_465877_c2
