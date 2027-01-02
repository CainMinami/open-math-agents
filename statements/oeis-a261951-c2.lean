-- corrects: oeis-a261951
import Mathlib

/-!
# OEIS A261951 的几何生长与 Colin Barker 的两个猜想

Kival Ngaokrajang 的原题和图示见 https://oeis.org/A261951 及
https://oeis.org/A261951/a261951.pdf 。偶数代的接触方向见 https://oeis.org/A249246 。
取平面 x + y + z = 0 内的等边三角形为种子。三角形用无序的实数顶点集合表示。
每代的计数仅由几何规则确定。递推式在整数中成立，生成函数在 ℤ 上的形式幂级数环中清分母。

几何定义改编自 Stephen Lamb 的 Euclidean.lean（Apache 2.0），
https://gist.github.com/Lamb-Stephen/dcaa663fbdb6e5b875a5a852ae15e899 。
原题公式由 @ivillar 形式化。本版同时要求证明生长过程存在、唯一及各代有限且等边。
-/

namespace OMA.S_oeis_a261951_c2

noncomputable section
namespace Triangles

abbrev V := ℝ × ℝ × ℝ
abbrev Triangle := Set V

def shape (a b c : V) : Triangle := {a,b,c}
def seed := shape (4,-2,-2) (-2,4,-2) (-2,-2,4)

def sqdist (a b : V) : ℝ :=
  (a.1-b.1)^2 + (a.2.1-b.2.1)^2 + (a.2.2-b.2.2)^2

def Equilateral (T : Triangle) : Prop :=
  ∃ a b c, T = shape a b c ∧ sqdist a b = 72 ∧ sqdist b c = 72 ∧ sqdist c a = 72

/-- 严格正的重心坐标给出相对内部，边界接触不算重叠。 -/
def filled (T : Triangle) (x : V) : Prop :=
  ∃ a b c, T = shape a b c ∧ ∃ u v w : ℝ,
    0 < u ∧ 0 < v ∧ 0 < w ∧ u+v+w = 1 ∧ u • a + v • b + w • c = x

/-- 奇数代绕选定顶点旋转半周。偶数代平移，使该顶点落在原三角形对边的中点。 -/
def child (odd : Bool) (a b c : V) : Triangle :=
  if odd then shape a (a+a-b) (a+a-c)
  else
    let mid := (2:ℝ)⁻¹ • (b+c)
    shape mid (mid-a+b) (mid-a+c)

def proposed (n : ℕ) (T U : Triangle) : Prop :=
  ∃ a b c, T = shape a b c ∧ U = child (n%2 == 1) a b c

/-- 每代同时生成，排除与任一旧代内部相交的候选。同代可以重叠，完全相同的三角形只计一次。 -/
def law (F : ℕ → Set Triangle) : Prop :=
  F 0 = {seed} ∧ ∀ n U, U ∈ F (n+1) ↔
    (∃ T ∈ F n, proposed (n+1) T U) ∧
    ¬ ∃ m, m ≤ n ∧ ∃ T ∈ F m, ∃ x, filled U x ∧ filled T x

def count (F : ℕ → Set Triangle) (n : ℕ) : ℤ := (F n).ncard

end Triangles

open Triangles PowerSeries

theorem main :
    (∃! F : ℕ → Set Triangle, law F) ∧
    ∀ F : ℕ → Set Triangle, law F →
      (∀ n, (F n).Finite ∧ ∀ T ∈ F n, Equilateral T) ∧
      (∀ n : ℕ, 10 < n → count F n = count F (n - 2) + count F (n - 8) - count F (n - 10)) ∧
      PowerSeries.mk (count F) * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1)) =
        7 * X ^ 10 + 3 * X ^ 9 + 14 * X ^ 8 + 3 * X ^ 7 + 15 * X ^ 6 + 12 * X ^ 5 + 15 * X ^ 4 +
          9 * X ^ 3 + 8 * X ^ 2 + 3 * X + 1 := by sorry

end

end OMA.S_oeis_a261951_c2
