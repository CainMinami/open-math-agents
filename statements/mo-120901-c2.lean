-- corrects: mo-120901
import Mathlib

/-!
# 紧齐性复流形上的全纯向量丛与截面表示

原题 https://mathoverflow.net/questions/120901

问题是底空间的全纯作用能否提升到任意给定的全纯向量丛，并在全纯截面上诱导表示。
单独给截面空间赋予平凡表示不能回答这个问题。旗流形的 Borel–Weil 构造中，
从稳定子群的特征标构造的伴随线丛自带左平移作用。这里不预设这种等变结构。

用连续传递作用刻画 G/K。用开集上的局部同胚 pᵢ 给出复坐标的逆映射，
允许一个参数域包含多个坐标片。每个参数域上取平凡丛，在同一底点的任意两个
坐标代表间用 T 粘合。单位律和余循环律保证转换可逆。普通坐标图逐个取逆
也是这种描述，故无需假设底空间有全局覆盖坐标或丛全局平凡。
-/

open Filter Topology
namespace OMA.S_mo_120901_c2

variable {M ι V F : Type} [TopologicalSpace M]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- 全纯向量丛的坐标数据。overlap 同时要求换坐标和丛的转换矩阵全纯。 -/
structure HolBundle (M ι V F : Type) [TopologicalSpace M]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup F] [NormedSpace ℂ F] where
  U : ι → Set V
  p : ι → V → M
  isOpen : ∀ i, IsOpen (U i)
  localChart : ∀ i, IsLocalHomeomorphOn (p i) (U i)
  cover : ∀ x, ∃ i z, z ∈ U i ∧ p i z = x
  T : ι → ι → V → V → F →ₗ[ℂ] F
  unit : ∀ i z, z ∈ U i → ∀ v, T i i z z v = v
  cocycle : ∀ i j k z w u, z ∈ U i → w ∈ U j → u ∈ U k →
    p i z = p j w → p j w = p k u → ∀ v, T j k w u (T i j z w v) = T i k z u v
  overlap : ∀ i j z w, z ∈ U i → w ∈ U j → p i z = p j w →
    ∃ f : V → V, f z = w ∧ (∀ᶠ t in 𝓝 z, f t ∈ U j ∧ p j (f t) = p i t) ∧
      DifferentiableAt ℂ f z ∧ ∀ v, DifferentiableAt ℂ (fun t => T i j t (f t) v) z

/-- 全纯截面的局部表达。在参数域以外统一填零，使每个截面的表达唯一。 -/
def HolBundle.sections (B : HolBundle M ι V F) : Submodule ℂ (ι → V → F) where
  carrier := {s | (∀ i z, z ∉ B.U i → s i z = 0) ∧
    (∀ i z, z ∈ B.U i → DifferentiableAt ℂ (s i) z) ∧
    ∀ i j z w, z ∈ B.U i → w ∈ B.U j → B.p i z = B.p j w → B.T i j z w (s i z) = s j w}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => differentiableAt_const _, fun _ _ _ _ _ _ _ =>
    map_zero _⟩
  add_mem' := by
    rintro s t ⟨hs, ds, ts⟩ ⟨ht, dt, tt⟩
    exact ⟨fun i z h => by simp [hs i z h, ht i z h],
      fun i z h => (ds i z h).add (dt i z h),
      fun i j z w a b c => by simp [ts i j z w a b c, tt i j z w a b c]⟩
  smul_mem' := by
    rintro a s ⟨hs, ds, ts⟩
    exact ⟨fun i z h => by simp [hs i z h], fun i z h => (ds i z h).const_smul a,
      fun i j z w b c d => by simp [ts i j z w b c d]⟩

def HolBundle.baseHol (B : HolBundle M ι V F) (G : Type) [Group G] [MulAction G M] : Prop :=
  ∀ (g : G) i j z w, z ∈ B.U i → w ∈ B.U j → g • B.p i z = B.p j w →
    ∃ f : V → V, f z = w ∧ (∀ᶠ t in 𝓝 z, f t ∈ B.U j ∧ B.p j (f t) = g • B.p i t) ∧
      DifferentiableAt ℂ f z

/-- A g i j z w 把 z 处的纤维坐标送到 g 作用后的 w 处。one 和 mul 同时表达
与坐标转换的相容性及群作用律。hol 在任一局部坐标表达中检验全纯性。 -/
structure Linearization (G : Type) [Group G] [MulAction G M] (B : HolBundle M ι V F) where
  A : G → ι → ι → V → V → F →ₗ[ℂ] F
  one : ∀ i j z w, z ∈ B.U i → w ∈ B.U j → B.p i z = B.p j w →
    ∀ v, A 1 i j z w v = B.T i j z w v
  mul : ∀ (g h : G) i j k z w u, z ∈ B.U i → w ∈ B.U j → u ∈ B.U k →
    h • B.p i z = B.p j w → g • B.p j w = B.p k u →
    ∀ v, A g j k w u (A h i j z w v) = A (g * h) i k z u v
  hol : ∀ (g : G) i j z (f : V → V), z ∈ B.U i → DifferentiableAt ℂ f z →
    (∀ᶠ t in 𝓝 z, f t ∈ B.U j ∧ B.p j (f t) = g • B.p i t) →
    ∀ v, DifferentiableAt ℂ (fun t => A g i j t (f t) v) z

theorem main : ∀ (G M ι V F : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [Nonempty M]
    [MulAction G M] [ContinuousSMul G M] [MulAction.IsPretransitive G M]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (B : HolBundle M ι V F), B.baseHol G →
    ∃ (L : Linearization G B) (ρ : Representation ℂ G B.sections),
      ∀ (g : G) (s : B.sections) i j z w, z ∈ B.U i → w ∈ B.U j →
        g • B.p i z = B.p j w → (ρ g s).val j w = L.A g i j z w (s.val i z) := by sorry

end OMA.S_mo_120901_c2
