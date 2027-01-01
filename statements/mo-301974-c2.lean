-- corrects: mo-301974
import Mathlib

/-!
MathOverflow 301974 的闭性猜想。取定向闭流形 ℝ/(2πℤ)，使用覆盖坐标 x。
零形式和一形式分别用 f 和 f dx 的系数表示。光滑性通过局部微分同胚
ℝ → ℝ/(2πℤ) 拉回检验。任意度量唯一写成 ρ² dx²，其中 ρ 光滑且严格正。
体积形式为 ρ dx，因此两个次数上的 Hodge 星分别乘以和除以 ρ。
一个圆周上的反例即可否定一般猜想。
https://mathoverflow.net/questions/301974
-/
namespace OMA.S_mo_301974_c2

open scoped ContDiff
noncomputable section

abbrev CircleM := AddCircle (2 * Real.pi)

def liftCoeff (f : CircleM → ℝ) (x : ℝ) : ℝ := f (x : CircleM)

inductive Degree where
  | zero
  | one

structure Form (k : Degree) where
  coeff : CircleM → ℝ
  smooth : ContDiff ℝ ∞ (liftCoeff coeff)

structure Metric where
  density : Form .zero
  pos : ∀ p, 0 < density.coeff p

def starZero (g : Metric) (f : Form .zero) : Form .one where
  coeff p := f.coeff p * g.density.coeff p
  smooth := f.smooth.mul g.density.smooth

def starOne (g : Metric) (a : Form .one) : Form .zero where
  coeff p := a.coeff p / g.density.coeff p
  smooth := a.smooth.div g.density.smooth (fun x => (g.pos ↑x).ne')

def Closed : {k : Degree} → Form k → Prop
  | .zero, f => ∀ x : ℝ, deriv (liftCoeff f.coeff) x = 0
  | .one, _ => True

def Coclosed (g : Metric) : {k : Degree} → Form k → Prop
  | .zero, f => Closed (starZero g f)
  | .one, a => Closed (starOne g a)

def Harmonic (g : Metric) {k : Degree} (u : Form k) : Prop :=
  Closed u ∧ Coclosed g u

def doubleStar (g h : Metric) : {k : Degree} → Form k → Form k
  | .zero, f => starOne h (starZero g f)
  | .one, a => starZero h (starOne g a)

theorem main : ∀ (g h : Metric) (k : Degree) (u : Form k),
    Harmonic g u → Closed (doubleStar g h u) := by sorry

end
end OMA.S_mo_301974_c2
