-- corrects: mo-23454
import Mathlib

/-!
# 向量丛联络的分类
https://mathoverflow.net/questions/23454

使用局部平凡化和直线段平行移动描述任意有限秩实光滑向量丛上的联络。
可把底流形的平凡化坐标域缩到开球，再把开球微分同胚地参数化为整个 X。
b i 是逆坐标图，c 和 R 分别是底坐标和纤维坐标的转换，只在交叠处使用。
P i x y 是在第 i 张图中从 x 到 y 的直线段平行移动。沿同一直线的复合律
包括反向行进。对终点求导给出水平提升，每个水平空间是这个提升的像。
提升的底分量就是输入方向，纤维分量对底方向和纤维变量分别线性，
故给出与垂直空间互补的尺度不变分布。
反过来，通常的线性联络沿坐标直线解线性常微分方程即给出这些光滑的 P。

分类不变量保留回路标记。每张图中的线段和图间换标可以任意拼接。
每个基点只用一个线性同构同时共轭所有回路的平行移动。原题的等价允许
任意光滑纤维微分同胚，包括移动零截面的情形。

另给出在原题覆盖恒等映射的约束下，环境同痕存在的充要条件：
线性丛自同构群中存在从恒等到交织所有平行移动的自同构的光滑路径。
中间时刻无需保持联络。时间参数取实数，端点取 0 和 1，通常的闭区间
同痕可通过在两端附近取常值的光滑重参数化延拓到实轴。
-/

namespace OMA.S_mo_23454_c2
noncomputable section
open scoped ContDiff

variable {M I X F : Type} [TopologicalSpace M]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Atlas (M I X F : Type) [TopologicalSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] where
  b : I → X → M
  chart : ∀ i, Topology.IsOpenEmbedding (b i)
  cover : ∀ m, ∃ i x, b i x = m
  c : I → I → X → X
  coord : ∀ i j x y, b i x = b j y → c i j x = y
  smooth : ∀ i j x y, b i x = b j y → ContDiffAt ℝ ∞ (c i j) x
  R : I → I → X → F ≃L[ℝ] F
  regular : ∀ i j x y, b i x = b j y →
    ∀ v, ContDiffAt ℝ ∞ (fun q : X × F => R i j q.1 q.2) (x, v)
  unit : ∀ i x v, R i i x v = v
  cocycle : ∀ i j k x y z, b i x = b j y → b j y = b k z →
    ∀ v, R j k y (R i j x v) = R i k x v

abbrev Transport (I X F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  I → X → X → F ≃L[ℝ] F

def track (P : Transport I X F) (i : I) (x : X) (v : F) (u : X) (t : ℝ) : X × F :=
  (x + t • u, P i x (x + t • u) v)

def lift (P : Transport I X F) (i : I) (x : X) (v : F) (u : X) : X × F :=
  deriv (track P i x v u) 0

structure Connection (D : Atlas M I X F) where
  P : Transport I X F
  smooth : ∀ i, ContDiff ℝ ∞ (fun q : X × X × F => P i q.1 q.2.1 q.2.2)
  unit : ∀ i x v, P i x x v = v
  line : ∀ i x u (t s : ℝ) v,
    P i (x + t • u) (x + s • u) (P i x (x + t • u) v) = P i x (x + s • u) v
  glue : ∀ i j x y, D.b i x = D.b j y → ∀ v u,
    fderiv ℝ (fun q : X × F => (D.c i j q.1, D.R i j q.1 q.2)) (x,v)
      (lift P i x v u) = lift P j y (D.R i j x v) (fderiv ℝ (D.c i j) x u)

variable {D : Atlas M I X F}

abbrev Family (I X F : Type) := I × X → F → F

def total (g : Family I X F) (i : I) (q : X × F) : X × F := (q.1, g (i,q.1) q.2)

structure Automorphism (D : Atlas M I X F) (g k : Family I X F) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (total g i)
  inverseSmooth : ∀ i, ContDiff ℝ ∞ (total k i)
  left : ∀ p v, k p (g p v) = v
  right : ∀ p v, g p (k p v) = v
  glue : ∀ i j x y, D.b i x = D.b j y → ∀ v, g (j,y) (D.R i j x v) = D.R i j x (g (i,x) v)

def Carries (A B : Connection D) (g : Family I X F) : Prop :=
  ∀ i x v u, fderiv ℝ (total g i) (x,v) (lift A.P i x v u) = lift B.P i x (g (i,x) v) u

def Equivalent (A B : Connection D) : Prop :=
  ∃ g k, Automorphism D g k ∧ Carries A B g

inductive Route (A B : Connection D) :
    I × X → I × X → (F ≃L[ℝ] F) → (F ≃L[ℝ] F) → Prop
  | segment (i : I) (x y : X) : Route A B (i,x) (i,y) (A.P i x y) (B.P i x y)
  | change (i j : I) (x y : X) (h : D.b i x = D.b j y) :
      Route A B (i,x) (j,y) (D.R i j x) (D.R i j x)
  | join {p q r L N L' N'} : Route A B p q L N → Route A B q r L' N' →
      Route A B p r (L.trans L') (N.trans N')
  | rev {p q L N} : Route A B p q L N → Route A B q p L.symm N.symm

def SameHolonomy (A B : Connection D) : Prop :=
  ∀ p, ∃ C : F ≃L[ℝ] F, ∀ L N, Route A B p p L N → ∀ v, C (L v) = N (C v)

def JointSmooth (g : ℝ → Family I X F) : Prop :=
  ∀ i, ContDiff ℝ ∞ (fun q : ℝ × X × F => g q.1 (i,q.2.1) q.2.2)

structure Isotopy (D : Atlas M I X F) (g k : ℝ → Family I X F) : Prop where
  aut : ∀ t, Automorphism D (g t) (k t)
  smooth : JointSmooth g
  inverseSmooth : JointSmooth k
  start : ∀ p v, g 0 p v = v

def Isotopic (A B : Connection D) : Prop :=
  ∃ g k, Isotopy D g k ∧ Carries A B (g 1)

def LinearDeformation (A B : Connection D) : Prop :=
  ∃ g k, Isotopy D g k ∧ (∀ t p, ∃ C : F ≃L[ℝ] F, g t p = ⇑C) ∧
    ∀ p q L N, Route A B p q L N → ∀ v, g 1 q (L v) = N (g 1 p v)

theorem main : ∀ {M I X F : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : Atlas M I X F) (A B : Connection D),
    (Equivalent A B ↔ SameHolonomy A B) ∧ (Isotopic A B ↔ LinearDeformation A B) := by sorry

end
end OMA.S_mo_23454_c2
