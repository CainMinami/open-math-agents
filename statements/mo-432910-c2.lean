-- corrects: mo-432910
import Mathlib

/-!
# MathOverflow 432910 — When is the angular metric on the space of directions intrinsic?

https://mathoverflow.net/questions/432910

分别考察去掉内蕴性和去掉完备性的情形。两个反例都取欧氏平面 ℂ 的子集，
使用限制距离，且原点的每个相对开球都有 Hausdorff 维数 2。依照
Alexander、Kapovitch 与 Petrunin 的《Alexandrov geometry: foundations》，
用四点比较定义 CBB(0)，把完备性和长度空间条件单独列出。

内蕴性用弧长参数化的等价形式表述，即两点间存在耗时任意接近距离的
1-Lipschitz 曲线。原点的每条非平凡单位速测地线都由单位向量给出。
两向量的比较角对任意正参数都相同，因而也等于取极限得到的夹角。
在这两个例子中，测地方向恰为两个闭圆弧，角度度量已经完备。
-/

namespace OMA.S_mo_432910_c2

open Set

noncomputable def comparison (p x y : ℂ) : ℝ :=
  Real.arccos ((dist x p ^ 2 + dist y p ^ 2 - dist x y ^ 2) /
    (2 * dist x p * dist y p))

def CBBZero (X : Set ℂ) : Prop :=
  ∀ p ∈ X, ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ p → y ≠ p → z ≠ p →
    comparison p x y + comparison p y z + comparison p z x ≤ 2 * Real.pi

def ShortCurve {M : Type} [MetricSpace M] (X : Set M) (x y : M) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∃ f : ℝ → M, f 0 = x ∧ f L = y ∧ MapsTo f (Icc 0 L) X ∧
    ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (f s) (f t) ≤ dist s t

def Intrinsic {M : Type} [MetricSpace M] (X : Set M) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ ε : ℝ, 0 < ε →
    ∃ L : ℝ, L < dist x y + ε ∧ ShortCurve X x y L

def FromZero (X : Set ℂ) (g : ℝ → ℂ) (L : ℝ) : Prop :=
  0 < L ∧ g 0 = 0 ∧ MapsTo g (Icc 0 L) X ∧
    ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (g s) (g t) = dist s t

def velocities (X : Set ℂ) : Set ℂ :=
  {v | ‖v‖ = 1 ∧ ∃ L : ℝ, FromZero X (fun t => t • v) L}

def DisconnectedDirections (X : Set ℂ) : Prop :=
  (∀ (g : ℝ → ℂ) (L : ℝ), FromZero X g L →
    ∃ v ∈ velocities X, ∀ t ∈ Icc 0 L, g t = t • v) ∧
  ∃ (D : Type) (_m : MetricSpace D), CompleteSpace D ∧
    ∃ u : D → ℂ, range u = velocities X ∧
      (∀ a b : D, ∀ s t : ℝ, 0 < s → 0 < t →
        dist a b = comparison 0 (s • u a) (t • u b)) ∧
      (∃ a b : D, dist a b = Real.pi ∧ ¬ Joined a b) ∧ ¬ Intrinsic (univ : Set D)

def ExampleAtZero (X : Set ℂ) : Prop :=
  0 ∈ X ∧ dimH X = 2 ∧ (∀ r : ℝ, 0 < r → dimH (X ∩ Metric.ball 0 r) = 2) ∧
    CBBZero X ∧ velocities X = {v | ‖v‖ = 1 ∧ |v.im| ≤ |v.re|} ∧
    DisconnectedDirections X

theorem main :
    (∃ X : Set ℂ, ExampleAtZero X ∧ IsComplete X ∧ IsPathConnected X ∧ ¬ Intrinsic X) ∧
    (∃ Y : Set ℂ, ExampleAtZero Y ∧ Intrinsic Y ∧ ¬ IsComplete Y) := by sorry

end OMA.S_mo_432910_c2
