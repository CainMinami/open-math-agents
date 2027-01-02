-- corrects: mo-348003
import Mathlib

/-!
# 从普通生成函数到对数指数生成函数的系数渐近展开

https://mathoverflow.net/questions/348003

原题从一次项开始。对给定的解析芽 F，先取 1 + F(z) - F(0)，这样
常数项为 1，所有正次系数不变。其指数生成函数 B 正好是原题的 1 + M。
对任意截断半径 R，把闭圆盘内的零点按重数计入，得到
c_{n+1}/n! = -∑ ord(a)/a^{n+1} + O(R^{-n})。
因此 R 取在最小和下一个不同的零点模长之间时，误差在指数尺度上更小，
且同模零点的振荡贡献全部保留。根式例子另证最近零点集合非空，并给出相应的首项展开。
-/

namespace OMA.S_mo_348003_c2

noncomputable section

def m (F : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n (fun z => 1 + (F z - F 0)) 0 / n.factorial

def B (F : ℂ → ℂ) : ℂ → ℂ :=
  FormalMultilinearSeries.ofScalarsSum (fun n => m F n / n.factorial)

def c (F : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n (Complex.log ∘ B F) 0

def estimate (F : ℂ → ℂ) (S : Finset ℂ) (R : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    ‖c F (n + 1) / n.factorial +
      ∑ a ∈ S, (analyticOrderNatAt (B F) a : ℂ) / a ^ (n + 1)‖ ≤ C / R ^ n

def expansion (F : ℂ → ℂ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ S : Finset ℂ, (∀ a, a ∈ S ↔ ‖a‖ ≤ R ∧ B F a = 0) ∧
    estimate F S R

def leading (F : ℂ → ℂ) : Prop :=
  ∃ (ρ R : ℝ) (S : Finset ℂ), 0 < ρ ∧ ρ < R ∧ S.Nonempty ∧
    (∀ a, a ∈ S ↔ ‖a‖ ≤ R ∧ B F a = 0) ∧ (∀ a ∈ S, ‖a‖ = ρ) ∧
    estimate F S R

def radical (z : ℂ) : ℂ := (-1 - z - Complex.sqrt (1 - 14 * z + z ^ 2)) / 8

theorem main :
    (∀ F : ℂ → ℂ, AnalyticAt ℂ F 0 → expansion F) ∧
    expansion radical ∧ leading radical := by sorry

end
end OMA.S_mo_348003_c2
