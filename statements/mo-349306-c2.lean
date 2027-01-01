-- corrects: mo-349306
import Mathlib

/-!
# 异指数超椭球的欧氏表面积
https://mathoverflow.net/questions/349306

采用闭超椭球的绝对值幂约定，允许任意正实指数。第一卦限用直角坐标图形，
其余七片由等距反射得到。坐标面上的接缝是有限条单调平面弧，不贡献面积。
右侧给出只含 Gamma 值与算术运算的收敛公式。它对相等的半轴也成立，
特别包括三个半轴都为 1 的原问题。无需假设指数相异。
-/
namespace OMA.S_mo_349306_c2
open MeasureTheory Set Filter Topology
noncomputable section

structure Axis where
  a : ℝ
  m : ℝ
  ha : 0 < a
  hm : 0 < m

def Axis.power (X : Axis) (x : ℝ) := (x / X.a) ^ X.m
def Axis.root (X : Axis) (u : ℝ) := X.a * u ^ X.m⁻¹

def height (X Y Z : Axis) (x y : ℝ) :=
  Z.root (1 - X.power x - Y.power y)

/-- 直角坐标图形 z = f(x,y) 在 0 < x < a, 0 < y < b(x) 上的欧氏面积。 -/
def graphArea (a : ℝ) (b : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in Ioo 0 a, ∫ y in Ioo 0 (b x),
    Real.sqrt (1 + (deriv (fun t => f t y) x)^2 + (deriv (f x) y)^2)

abbrev Moments := ℝ → ℝ → ℝ → ℝ

def beta (s t : ℝ) := Real.Gamma s * Real.Gamma t / Real.Gamma (s + t)
def initial : Moments := fun s t r => beta t r * beta s (t + r)

/-- 提取可能有边界奇性的公共权重后，剩下的幂次均非负。 -/
def Axis.d (X : Axis) := min X.m⁻¹ 1
def Axis.k (X : Axis) := X.a * X.m⁻¹

structure Term where
  c : ℝ
  i : ℝ
  j : ℝ
  k : ℝ

def first (X Y Z : Axis) : Term :=
  ⟨Y.k * Z.k, 1 - X.d, Y.m⁻¹ - Y.d, Z.m⁻¹ - Z.d⟩
def second (X Y Z : Axis) : Term :=
  ⟨X.k * Z.k, X.m⁻¹ - X.d, 1 - Y.d, Z.m⁻¹ - Z.d⟩
def third (X Y Z : Axis) : Term :=
  ⟨X.k * Y.k, X.m⁻¹ - X.d, Y.m⁻¹ - Y.d, 1 - Z.d⟩

def Term.shift (q : Term) (F : Moments) : Moments :=
  fun s t r => q.c * F (s + q.i) (t + q.j) (r + q.k)

def Term.square (q : Term) (F : Moments) := q.shift (q.shift F)

def bound (X Y Z : Axis) := (Y.k * Z.k) + (X.k * Z.k) + (X.k * Y.k)

/-- 在矩上实现多项式迭代 P ↦ P + (T - P²)/(2D)，其中平方对应算子复合。 -/
def iterate (X Y Z : Axis) : ℕ → Moments → Moments
  | 0, _ => 0
  | n+1, F => fun s t r =>
    iterate X Y Z n F s t r +
      ((first X Y Z).square F s t r + (second X Y Z).square F s t r +
        (third X Y Z).square F s t r - iterate X Y Z n (iterate X Y Z n F) s t r) /
      (2 * bound X Y Z)

def approxArea (X Y Z : Axis) (n : ℕ) :=
  8 * iterate X Y Z n initial X.d Y.d Z.d

theorem main : ∀ X Y Z : Axis,
    (∀ x y z : ℝ, X.power |x| + Y.power |y| + Z.power |z| = 1 ↔
      |x| ≤ X.a ∧ |y| ≤ Y.root (1 - X.power |x|) ∧
      |z| = height X Y Z |x| |y|) ∧
    let S := 8 * graphArea X.a (fun x => Y.root (1 - X.power x)) (height X Y Z)
    0 < S ∧ Tendsto (approxArea X Y Z) atTop (𝓝 S) ∧
    ∀ n : ℕ, approxArea X Y Z n ≤ S ∧
      S ≤ approxArea X Y Z n +
        16 * bound X Y Z * initial X.d Y.d Z.d / ((n : ℝ) + 2) := by sorry

end
end OMA.S_mo_349306_c2
