-- corrects: mo-430934
import Mathlib

/-!
# 用三次式的极化与内投影刻画割线簇为三次超曲面的射影簇

原题 https://mathoverflow.net/questions/430934

用复射影空间中不可约射影簇的仿射锥 S 表示该簇。锥上两点之和
遍历割线的仿射代表，取消失理想自动包含 Zariski 闭包。
左侧要求这个理想恰由一个不可约齐次三次式生成。

右侧给出几何充要判据，适用于割线簇达到或未达到预期维数的两种情形。
一是 S 上的二次方程空间包含某个非零三次式的全部一阶偏导数，
即原簇位于该三次式的奇点集。二是从原簇某点内投影后，投影像的
割线充满目标空间。把这条稠密性条件沿商映射拉回即得到下述三项和。
两项条件可分别检验，无须事先知道割线簇的次数、方程或预期维数。
-/

namespace OMA.S_mo_430934_c2

open MvPolynomial

abbrev Vec (n : ℕ) := Fin (n + 1) → ℂ
abbrev Forms (n : ℕ) := MvPolynomial (Fin (n + 1)) ℂ

variable {n : ℕ}

def VanishesOn (S : Set (Vec n)) (f : Forms n) : Prop :=
  ∀ x ∈ S, eval x f = 0

/-- 非空射影簇的仿射锥，要求数乘封闭、Zariski 闭且消失理想为素理想。 -/
def ProjectiveCone (S : Set (Vec n)) : Prop :=
  (∃ x ∈ S, x ≠ 0) ∧
  (∀ x ∈ S, ∀ t : ℂ, t • x ∈ S) ∧
  (∀ x, (∀ f : Forms n, VanishesOn S f → eval x f = 0) → x ∈ S) ∧
  (∀ f g : Forms n, VanishesOn S (f * g) → VanishesOn S f ∨ VanishesOn S g)

/-- 割线簇的齐次理想中的成员条件。 -/
def SecantEquation (S : Set (Vec n)) (g : Forms n) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, eval (u + v) g = 0

def CubicSecant (S : Set (Vec n)) : Prop :=
  ∃ f : Forms n, f.IsHomogeneous 3 ∧ Irreducible f ∧
    ∀ g : Forms n, SecantEquation S g ↔ f ∣ g

def SingularCubic (S : Set (Vec n)) : Prop :=
  ∃ f : Forms n, f.IsHomogeneous 3 ∧ f ≠ 0 ∧
    ∀ i, VanishesOn S (pderiv i f)

def FullInnerProjection (S : Set (Vec n)) (p : Vec n) : Prop :=
  ∀ g : Forms n, (∀ u ∈ S, ∀ v ∈ S, ∀ t : ℂ, eval (u + v + t • p) g = 0) → g = 0

theorem main : ∀ (n : ℕ) (S : Set (Vec n)), ProjectiveCone S →
    (CubicSecant S ↔ SingularCubic S ∧ ∃ p ∈ S, p ≠ 0 ∧ FullInnerProjection S p) := by sorry

end OMA.S_mo_430934_c2
