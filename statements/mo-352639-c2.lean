-- corrects: mo-352639
import Mathlib

/-!
MathOverflow 352639（Pierre PC）。讨论连通二重覆盖存在的维数 n ≥ 2。
旗由正标架模对角线为正的上三角基变换给出，最高维的定向固定。
先证明任意度量的正交标架丛与旗丛典范同胚，再从逐纤维的覆盖恢复作用。
Spin 采用拓扑刻画，即 SO 的唯一连通二重覆盖群。唯一性仅涉及模型空间。
有关标架丛的覆盖刻画和度量无关性，参见 Lawson–Michelsohn, Spin Geometry,
II §1, Theorem 1.4 和 Remark 1.9。原帖中 Johannes Ebert 的评论另述 GL⁺ 方法。
-/

namespace OMA.S_mo_352639_c2

open Set Bundle
open scoped Manifold ContDiff
noncomputable section

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Rot (n : ℕ) := Matrix.specialOrthogonalGroup (Fin n) ℝ
abbrev Fib {X B : Type} (p : X → B) (b : B) := {x : X // p x = b}

/-- 局部乘积图，不要求保持任何群作用。 -/
def BundleWith {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (p : X → B) (F : Type) [TopologicalSpace F] : Prop :=
  Continuous p ∧ ∀ b, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
    ∃ t : (U × F) ≃ₜ (p ⁻¹' U), ∀ z, p (t z).val = z.1.val

def DoubleCover {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (q : X → Y) : Prop :=
  IsCoveringMap q ∧ ∀ y, ∃ a b, a ≠ b ∧ ∀ x, q x = y ↔ x = a ∨ x = b

/-- 模型的覆盖唯一性只在 SO(n) 上陈述，不含底流形、丛或作用的提升。 -/
structure SpinModel {n : ℕ} {K : Type} [Group K] [TopologicalSpace K]
    (ρ : K →* Rot n) : Prop where
  double : DoubleCover ρ
  unique : ∀ (Z : Type) [TopologicalSpace Z] [ConnectedSpace Z] (f : Z → Rot n),
    DoubleCover f → ∃ i : K ≃ₜ Z, ∀ k, f (i k) = ρ k

section Geometry

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (V n) M]
  [IsManifold 𝓘(ℝ, V n) ∞ M] {E : Type} [TopologicalSpace E]

abbrev Tx (n : ℕ) {B : Type} [TopologicalSpace B] [ChartedSpace (V n) B] (x : B) :=
  TangentSpace 𝓘(ℝ, V n) x

abbrev Pos (o : ∀ x : M, Orientation ℝ (Tx n x) (Fin n)) (x : M) :=
  {b : Module.Basis (Fin n) ℝ (Tx n x) // b.orientation = o x}

/-- 正标架赋予来自 n 个切向量的拓扑。 -/
def columns (o : ∀ x : M, Orientation ℝ (Tx n x) (Fin n)) (u : Σ x, Pos o x) :
    M × (Fin n → TangentBundle 𝓘(ℝ, V n) M) :=
  (u.1, fun i => ⟨u.1, u.2.val i⟩)

/-- 定向完全旗丛。相同的旗恰好相差正上三角基变换。
总空间的拓扑为正标架空间的商拓扑。 -/
structure Flags (o : ∀ x : M, Orientation ℝ (Tx n x) (Fin n)) (p : E → M) where
  flag : ∀ x, Pos o x → E
  base_eq : ∀ x b, p (flag x b) = x
  onto : ∀ e, ∃ b, flag (p e) b = e
  same : ∀ x (b c : Pos o x), flag x b = flag x c ↔
    ∀ j : Fin n, 0 < b.val.repr (c.val j) j ∧
      ∀ i : Fin n, j < i → b.val.repr (c.val j) i = 0
  quotient : letI := TopologicalSpace.induced (columns o) inferInstance
             Topology.IsQuotientMap (fun u : Σ x, Pos o x => flag u.1 u.2)
  bundle : BundleWith p (Rot n)

abbrev MetricData (n : ℕ) (B : Type) [TopologicalSpace B] [ChartedSpace (V n) B]
    [IsManifold 𝓘(ℝ, V n) ∞ B] :=
  ContMDiffRiemannianMetric 𝓘(ℝ, V n) ∞ (V n) (Tx n (B := B))

def UnitFrame (o : ∀ x : M, Orientation ℝ (Tx n x) (Fin n))
    (g : MetricData n M) (u : Σ x, Pos o x) : Prop :=
  ∀ i j, g.inner u.1 (u.2.val i) (u.2.val j) = if i = j then 1 else 0

/-- 原题给定的正交标架丛。其点恰为全部正定向正交单位标架，
拓扑来自切向量，右作用为标架的矩阵换基。此处不涉及旗和二重覆盖。 -/
structure OrthoFrames (o : ∀ x : M, Orientation ℝ (Tx n x) (Fin n))
    (g : MetricData n M) (P : Type) [TopologicalSpace P] where
  frame : P → (Σ x, Pos o x)
  faithful : Function.Injective frame
  image : ∀ u, u ∈ range frame ↔ UnitFrame o g u
  topology : Topology.IsInducing (fun z => columns o (frame z))
  bundle : BundleWith (fun z => (frame z).1) (Rot n)
  act : P → Rot n → P
  rotate : ∀ z a, ∃ b : Pos o (frame z).1, frame (act z a) = ⟨(frame z).1,b⟩ ∧
    ∀ j, b.val j = ∑ i, a.val i j • (frame z).2.val i
  continuous_act : Continuous (Function.uncurry act)
  unit : ∀ z, act z 1 = z
  mul : ∀ z a b, act (act z a) b = act z (a * b)
  orbit : ∀ z, ∃ t : Rot n ≃ₜ Fib (fun u => (frame u).1) (frame z).1,
    ∀ a, (t a).val = act z a

end Geometry

variable {M X E K : Type} [TopologicalSpace M] [TopologicalSpace X]
  [TopologicalSpace E] [TopologicalSpace K] [Group K]

def onFibre (p : E → M) (q : X → E) (b : M) :
    Fib (p ∘ q) b → Fib p b := fun z => ⟨q z.val, z.property⟩

/-- 与度量无关的输入。只逐纤维要求连通二重覆盖。 -/
def FlagCover (p : E → M) (q : X → E) (S : Type) [TopologicalSpace S] : Prop :=
  BundleWith (p ∘ q) S ∧ Continuous q ∧
  ∀ b, ConnectedSpace (Fib (p ∘ q) b) ∧ DoubleCover (onFibre p q b)

/-- 局部截面 s 与连续坐标 c 给出互逆的局部平凡化 (b,k) ↦ s(b)·k。
坐标公式和作用律保证这些平凡化等变。 -/
def Principal (r : X → M) (A : X → K → X) : Prop :=
  Continuous r ∧ Continuous (Function.uncurry A) ∧
  (∀ x, A x 1 = x) ∧ (∀ x a b, A (A x a) b = A x (a * b)) ∧
  (∀ x k, r (A x k) = r x) ∧
  ∀ b, ∃ U : Set M, IsOpen U ∧ b ∈ U ∧
    ∃ s : U → X, Continuous s ∧ (∀ u, r (s u) = u.val) ∧
    ∃ c : X → K, ContinuousOn c (r ⁻¹' U) ∧
      (∀ u k, c (A (s u) k) = k) ∧
      ∀ x (hx : r x ∈ U), A (s ⟨r x, hx⟩) (c x) = x

theorem main :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
      [ChartedSpace (V n) B] [IsManifold 𝓘(ℝ, V n) ∞ B]
      (o : ∀ x : B, Orientation ℝ (Tx n x) (Fin n))
      (Y : Type) [TopologicalSpace Y] [T2Space Y] (p : Y → B) (F : Flags o p)
      (S : Type) [TopologicalSpace S] [Group S] [IsTopologicalGroup S]
      [T2Space S] [CompactSpace S] [ConnectedSpace S]
      (ρ : S →* Rot n), SpinModel ρ →
    ∀ (Z : Type) [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z]
      (q : Z → Y), FlagCover p q S →
    ∀ (g : MetricData n B) (P : Type) [TopologicalSpace P] (I : OrthoFrames o g P),
    ∃ e : P ≃ₜ Y, (∀ u, e u = F.flag (I.frame u).1 (I.frame u).2) ∧
      DoubleCover q ∧ ∃! A : Z → S → Z, Principal (p ∘ q) A ∧
        ∀ z k, e.symm (q (A z k)) = I.act (e.symm (q z)) (ρ k) := by sorry

end
end OMA.S_mo_352639_c2
