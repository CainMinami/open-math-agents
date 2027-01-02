-- corrects: mo-232048
import Mathlib

/-!
# Artin 逼近与解析隐函数定理的适用范围

原题与回答见 https://mathoverflow.net/questions/232048 。

原帖把复解析 Artin 逼近定理作为已知事实，问它在隐函数定理的满秩条件之外
还能给出什么。这里在一个自变量 x、有限多个未知量和方程的情形写出其逐系统
结论，并证明原帖回答中的两点。单未知量的非零系统只有有限个形式解，所以
任意阶逼近等价于每个形式解本身收敛。对原帖补充的分解思路，若单未知量
方程在形式幂级数环中不可约且有形式解，则对未知量的偏导在原点非零。
双未知量的尖点方程在原点的 Jacobian 为零，且在形式幂级数环中不可约。
它有发散形式解，却满足完整的任意阶逼近结论。这里直接构造精确的多项式解，
无需假设一般的 Artin 定理。
-/

namespace OMA.S_mo_232048_c2

noncomputable section

abbrev Series := PowerSeries ℂ
abbrev Equation (ι : Type) := MvPowerSeries (Option ι) ℂ

variable {ι κ : Type}

/-- 在某个正半径处绝对收敛，即给出零点处的复解析芽。 -/
def Converges (y : Series) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Summable (fun n : ℕ => ‖PowerSeries.coeff n y‖ * r ^ n)

/-- 各方程的幂级数在原点附近的多圆盘上绝对收敛。 -/
def AnalyticSystem (F : κ → Equation ι) : Prop :=
  ∀ j, ∃ r : ℝ, 0 < r ∧ Summable (fun d : Option ι →₀ ℕ =>
    ‖MvPowerSeries.coeff d (F j)‖ * r ^ d.degree)

/-- none 表示自变量 x，some i 表示第 i 个未知量。 -/
def graph (y : ι → Series) : Option ι → Series
  | none => PowerSeries.X
  | some i => y i

/-- 原点处的形式解，要求代入后每一个方程都恒为零。 -/
def Solves (F : κ → Equation ι) (y : ι → Series) : Prop :=
  (∀ i, PowerSeries.constantCoeff (y i) = 0) ∧
  ∀ j, MvPowerSeries.subst (graph y) (F j) = 0

/-- 对每个形式解和每个 c，存在满足 P 的精确解，与原解模 x^c 同余。 -/
def ApproximableBy (F : κ → Equation ι) (P : Series → Prop) : Prop :=
  ∀ y, Solves F y → ∀ c : ℕ, ∃ z, Solves F z ∧ (∀ i, P (z i)) ∧
    ∀ i, PowerSeries.trunc c (z i) = PowerSeries.trunc c (y i)

/-- 复解析 Artin 逼近定理对给定系统的结论。 -/
def ArtinApproximation (F : κ → Equation ι) : Prop :=
  ApproximableBy F Converges

/-- 原帖回答的方程 y₁² − y₂³ = 0，两个未知量依次用 false 和 true 标记。 -/
def cusp (_ : Unit) : Equation Bool :=
  MvPowerSeries.X (some false) ^ 2 - MvPowerSeries.X (some true) ^ 3

theorem main :
    (∀ {m : ℕ} (F : Fin m → Equation Unit), AnalyticSystem F → (∃ j, F j ≠ 0) →
      {y | Solves F y}.Finite ∧
      (ArtinApproximation F ↔ ∀ y, Solves F y → ∀ i, Converges (y i))) ∧
    (∀ f : Equation Unit, Irreducible f →
      (∃ y, Solves (fun _ : Unit => f) y) →
      MvPowerSeries.constantCoeff (MvPowerSeries.pderiv ℂ (some ()) f) ≠ 0) ∧
    AnalyticSystem cusp ∧
    Irreducible (cusp ()) ∧
    (∀ i, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv ℂ i (cusp ())) = 0) ∧
    (∀ y, Solves cusp y ↔ ∃ z : Series, PowerSeries.constantCoeff z = 0 ∧
      y false = z ^ 3 ∧ y true = z ^ 2) ∧
    (∃ y, Solves cusp y ∧ ¬ Converges (y true)) ∧
    ArtinApproximation cusp ∧
    ApproximableBy cusp (fun s => ∃ p : Polynomial ℂ, (p : Series) = s) := by
  sorry

end

end OMA.S_mo_232048_c2
