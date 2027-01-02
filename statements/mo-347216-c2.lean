-- corrects: mo-347216
import Mathlib

/-!
MathOverflow 347216, https://mathoverflow.net/questions/347216

全部常规解的标量参数化。要求被积矩阵在均匀分布的整个支撑上可逆。
F 是均匀分布的 Cauchy 变换。根据极点位置选取对数方向，避免跨越割线。
H 为二阶分母对应的差商，重根处用有理式。

第一族只需求两个独立的一元方程的根。第二族先取 s，再由线性方程求 r、d，
并检验 H = 1。τ = 1 时须有 z 为实数，s + F(s) = z，d 自由，
异根 r 也满足 r + F(r) = z。两个对角元只受乘积约束。
-/

namespace OMA.S_mo_347216_c2

open scoped ComplexConjugate

noncomputable def mean (a b : ℝ) (f : ℝ → ℂ) : ℂ :=
  (∫ u in a..b, f u) / ((b : ℂ) - a)

noncomputable def pencil (z : ℂ) (τ : ℝ) (x y v w : ℂ) (u : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-w, z - u - τ * v; conj z - u - τ * y, -x]

def Solves (a b : ℝ) (z : ℂ) (τ : ℝ) (x y v w : ℂ) : Prop :=
  (∀ u ∈ Set.Icc a b, (pencil z τ x y v w u).det ≠ 0) ∧
  !![x, y; v, w] = Matrix.of fun i j =>
    mean a b fun u => (pencil z τ x y v w u)⁻¹ i j

def Outside (a b : ℝ) (s : ℂ) : Prop :=
  ∀ u ∈ Set.Icc a b, s - (u : ℂ) ≠ 0

noncomputable def F (a b : ℝ) (s : ℂ) : ℂ :=
  if s.re < a then (Complex.log (a - s) - Complex.log (b - s)) / ((b : ℂ) - a)
  else (Complex.log (s - a) - Complex.log (s - b)) / ((b : ℂ) - a)

noncomputable def H (a b : ℝ) (r s : ℂ) : ℂ :=
  if r = s then ((s - a) * (s - b))⁻¹ else (F a b r - F a b s) / (s - r)

theorem main : ∀ (a b : ℝ), a < b → ∀ (z : ℂ) (τ : ℝ) (x y v w : ℂ),
    Solves a b z τ x y v w ↔
      (∃ r s : ℂ, Outside a b r ∧ Outside a b s ∧
        r + τ * F a b r = z ∧ s + τ * F a b s = conj z ∧
        x = 0 ∧ w = 0 ∧ y = F a b s ∧ v = F a b r) ∨
      (∃ s r d : ℂ, Outside a b s ∧ Outside a b r ∧
        (1 - (τ : ℂ)) * r + (1 + (τ : ℂ)) * s + 2 * τ * F a b s = z + conj z ∧
        (1 - (τ : ℂ)) * d = z - conj z ∧ H a b r s = 1 ∧
        x * w = ((r - s)^2 - d^2) / 4 ∧
        y = F a b s + (s - r + d) / 2 ∧
        v = F a b s + (s - r - d) / 2) := by sorry

end OMA.S_mo_347216_c2
