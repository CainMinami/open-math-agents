-- corrects: mo-310624
import Mathlib

/-!
原题 https://mathoverflow.net/questions/310624

采用正射线坐标表示球面。每条射线恰有一个单位代表元。光滑映射用去心空间上
二次齐次的非零光滑提升 F 表示，单位球上取 F / ‖F‖₂。任意光滑球面映射 f
都可取提升 ‖x‖₂² f(x / ‖x‖₂)。纤维用去心锥表示，即球面纤维与正实轴的积。
分支同样用去心锥表示。两个非空连通集分割纤维且各自相对闭，恰为两个连通分支。

采用题中给出的 Hopf 不变量的正则纤维定义。链接数用 DeTurck–Gluck,
Linking integrals in the n-sphere, Prop. 3.3 (https://arxiv.org/abs/0802.0320)
的 join 映射度数计算。该文按 K × L × [0,1] 定向，链接数为度数的负值。
这里用 K × [0,1] × L 的次序吸收负号，在避开两端的正则方向 z 数有向原像。
从单位代表 x 到 -y 的弧上出现 z 的方向，等价于 r x - s y = z，r,s > 0。
故只须数 X = r x 在第一去心锥且 X - z 在第二去心锥的交点。
两锥的定向由各自目标坐标的前两个微分拉回给出。局部符号是两个定向余法标架
叠成的四阶行列式的符号（第二锥取负不改变二维定向），按前两行展开。
这里固定任一合法的度数计算方向，不涉及重新证明度数的选择无关性。
-/

namespace OMA.S_mo_310624_c2
open Set
open scoped ContDiff
noncomputable section

abbrev V := Fin 4 → ℝ
abbrev W := Fin 3 → ℝ

def SmoothSphereMap (F : V → W) : Prop :=
  ∀ x : V, x ≠ 0 → ContDiffAt ℝ ∞ F x ∧ F x ≠ 0 ∧
    ∀ r : ℝ, 0 < r → F (r • x) = r^2 • F x

/-- 正定向的目标坐标系，前两个坐标为零且第三个为正指定一个球面点。 -/
structure Frame where
  u : W
  v : W
  w : W
  pos : 0 < Matrix.det (Matrix.of ![u,v,w])

def coord (u y : W) : ℝ := ∑ i, u i * y i

def ray (p : Frame) : Set W :=
  {y | coord p.u y = 0 ∧ coord p.v y = 0 ∧ 0 < coord p.w y}

def fiber (F : V → W) (p : Frame) : Set V :=
  {x | x ≠ 0 ∧ F x ∈ ray p}

def partialAt (g : V → ℝ) (x : V) (i : Fin 4) : ℝ :=
  deriv (fun t : ℝ => g (x + t • Pi.single i 1)) 0

/-- 纤维的定向余法标架的二阶子式。 -/
def minor (F : V → W) (p : Frame) (x : V) (i j : Fin 4) : ℝ :=
  partialAt (coord p.u ∘ F) x i * partialAt (coord p.v ∘ F) x j -
  partialAt (coord p.u ∘ F) x j * partialAt (coord p.v ∘ F) x i

def Regular (F : V → W) (p : Frame) : Prop :=
  ∀ x ∈ fiber F p, ∃ i j, minor F p x i j ≠ 0

def TwoComponents (S A B : Set V) : Prop :=
  S = A ∪ B ∧ Disjoint A B ∧ IsConnected A ∧ IsConnected B ∧
    IsClosed (insert 0 A) ∧ IsClosed (insert 0 B)

def hits (z : V) (A B : Set V) : Set V := {x | x ∈ A ∧ x - z ∈ B}

def jac (F : V → W) (p q : Frame) (z x : V) : ℝ :=
  let a := minor F p x
  let b := minor F q (x - z)
  a 0 1 * b 2 3 - a 0 2 * b 1 3 + a 0 3 * b 1 2 +
  a 1 2 * b 0 3 - a 1 3 * b 0 2 + a 2 3 * b 0 1

def linking (F : V → W) (p q : Frame) (z : V) (A B : Set V) : ℤ :=
  ∑ᶠ x ∈ hits z A B, if 0 < jac F p q z x then (1 : ℤ) else -1

def hopf (F : V → W) (p q : Frame) (z : V) : ℤ :=
  linking F p q z (fiber F p) (fiber F q)

def Admissible (F : V → W) (p q : Frame) (z : V) (A B C D : Set V) : Prop :=
  SmoothSphereMap F ∧ Disjoint (ray p) (ray q) ∧ Regular F p ∧ Regular F q ∧
  TwoComponents (fiber F p) A B ∧ TwoComponents (fiber F q) C D ∧
  z ≠ 0 ∧ z ∉ fiber F p ∧ -z ∉ fiber F q ∧
  (hits z (fiber F p) (fiber F q)).Finite ∧
  ∀ x ∈ hits z (fiber F p) (fiber F q), jac F p q z x ≠ 0

theorem main :
    (∀ F p q z A B C D, Admissible F p q z A B C D →
      hopf F p q z = linking F p q z A C + linking F p q z A D +
        linking F p q z B C + linking F p q z B D) ∧
    (∃ F p q z A B C D, Admissible F p q z A B C D ∧
      hopf F p q z ≠ linking F p q z A C ∧ hopf F p q z ≠ linking F p q z A D ∧
      hopf F p q z ≠ linking F p q z B C ∧ hopf F p q z ≠ linking F p q z B D) := by
  sorry

end
end OMA.S_mo_310624_c2
