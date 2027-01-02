-- corrects: mo-358978
import Mathlib

/-!
MathOverflow 358978. 一个充分条件是源空间有可数粗网，即某个序列的
固定半径闭球覆盖全空间。它包括非空可分空间，也允许不可分空间。
目标空间无需任何附加条件。原题已知自反性与传递性，问题在于对称性。

为明确 ZF 中的构造，结论对每个给定的网和每组常数都指定逆向映射的
完整图像。它只涉及自然数最小元，在 ZF 中可直接用分离公理形成。
还要求两个复合映射与恒等映射的距离一致有界。
-/

namespace OMA.S_mo_358978_c2

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

def Bounds (f : X → Y) (A B C : ℝ) : Prop :=
  1 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
  (∀ x y, 1 / A * dist x y - B ≤ dist (f x) (f y) ∧
    dist (f x) (f y) ≤ A * dist x y + B) ∧
  ∀ z, ∃ x, dist z (f x) ≤ C

def FirstNear (s : ℕ → X) (f : X → Y) (D : ℝ) (z : Y) (x : X) : Prop :=
  ∃ n, x = s n ∧ dist z (f (s n)) ≤ D ∧ ∀ m < n, D < dist z (f (s m))

theorem main :
    ∀ {X Y : Type} [MetricSpace X] [MetricSpace Y]
      (s : ℕ → X) (R : ℝ), 0 ≤ R → (∀ x, ∃ n, dist x (s n) ≤ R) →
      ∀ (f : X → Y) (A B C : ℝ), Bounds f A B C →
      let D := C + (A * R + B)
      ∃ g : Y → X, (∀ z x, g z = x ↔ FirstNear s f D z x) ∧
        Bounds g A (A * (B + 2 * D)) (A * (D + B)) ∧
        (∀ z, dist z (f (g z)) ≤ D) ∧
        ∀ x, dist x (g (f x)) ≤ A * (D + B) := by sorry

end OMA.S_mo_358978_c2
