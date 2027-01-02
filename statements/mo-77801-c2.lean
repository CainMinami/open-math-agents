-- corrects: mo-77801
import Mathlib

/-!
# Appell–Chetaev 规则与非理想约束
https://mathoverflow.net/questions/77801

采用 C.-M. Marle, Various approaches to conservative and nonconservative
nonholonomic systems, §3 的几何描述。运动约束与机构允许的反力是两项独立数据。
用动能度量升指标，反力记作 r，实际力协向量是 K(r,·)。Chetaev 的零虚功
作用在速度纤维的切空间上，即把约束子流形的余法空间沿垂直提升拉回。
沿用原题给定的自由场 X_L。结论对任意光滑二阶场成立，因而无需限制势函数 V，
也无需假设约束对速度是线性或仿射的。

先给出逐点适用条件，再对光滑直和分解给出 M 上的光滑二阶场。
最后在非线性恒速约束上展示两种可由执行器实现的不同动力学。
-/
namespace OMA.S_mo_77801_c2

open scoped Manifold ContDiff
noncomputable section

section Fiber
variable {A Z : Type} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
  [AddCommGroup Z] [Module ℝ Z]

/-- T 是嵌入后约束流形的切空间，L 是垂直提升，x 是自由场的值。
D 是虚位移空间。H 是机构给定的反力方向空间，a 是预置反力。
第二种表述规定虚功，a = 0 时正是 Chetaev 规则。 -/
def ReactionLaws (T : Submodule ℝ Z) (L : A →ₗ[ℝ] Z) (x : Z)
    (G : A →L[ℝ] A →L[ℝ] ℝ) : Prop :=
  let D := T.comap L
  let compatible := fun r => x + L r ∈ T
  let work := fun a r : A => ∀ w ∈ D, G r w = G a w
  (∀ (H : Submodule ℝ A) (a : A),
    (∃! r, compatible r ∧ r - a ∈ H) ↔
      x + L a ∈ T ⊔ H.map L ∧ Disjoint D H) ∧
  ((∃ r, compatible r) →
    (∀ a, ∃! r, compatible r ∧ work a r) ∧
    (∀ a r s, compatible r → work a r → compatible s → work 0 s →
      (x + L r = x + L s ↔ ∀ w ∈ D, G a w = 0)) ∧
    (D ≠ ⊥ → ∃ a r s, compatible r ∧ work a r ∧ compatible s ∧ work 0 s ∧
      ¬ work 0 r ∧ x + L r ≠ x + L s))

end Fiber

section Geometry
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Q M : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

/-- 沿嵌入 i 的光滑环境向量场。 -/
def Along (i : M → (TangentBundle 𝓘(ℝ, E) Q)) (Y : ∀ m, TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (i m)) : Prop :=
  ContMDiff 𝓘(ℝ, F) ((𝓘(ℝ, E).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, E × E)) ∞
    (fun m => (⟨i m, Y m⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (TangentBundle 𝓘(ℝ, E) Q)))

def SmoothField (U : ∀ m : M, TangentSpace 𝓘(ℝ, F) m) : Prop :=
  ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F)) ∞
    (fun m => (⟨m, U m⟩ : TangentBundle 𝓘(ℝ, F) M))

/-- 垂直提升用纤维内直线的实际导数指定。 -/
def Vertical (z : TangentBundle 𝓘(ℝ, E) Q) (L : TangentSpace 𝓘(ℝ, E) z.1 →ₗ[ℝ] TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, E)) z) : Prop :=
  Function.Injective L ∧
  (∀ w, L w = mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
    (fun t : ℝ => (⟨z.1, z.2 + t • w⟩ : TangentBundle 𝓘(ℝ, E) Q)) 0
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)) ∧
  ∀ w, mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E)
        (fun p : TangentBundle 𝓘(ℝ, E) Q => p.1) z (L w) = 0

/-- P 描述与自由场无关的光滑分解，沿提升的 H 投影到 TM。
允许 H 随状态变化，也允许预置力 a 随状态变化。 -/
def ProjectedDynamics (i : M → (TangentBundle 𝓘(ℝ, E) Q))
    (L : ∀ m, TangentSpace 𝓘(ℝ, E) (i m).1 →ₗ[ℝ] TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (i m))
    (X : ∀ m, TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (i m)) : Prop :=
  let j := fun m => (mfderiv 𝓘(ℝ, F) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) i m).toLinearMap
  ∀ (H : ∀ m, Submodule ℝ (TangentSpace 𝓘(ℝ, E) (i m).1))
    (P : ∀ m, TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (i m) →ₗ[ℝ] TangentSpace 𝓘(ℝ, F) m),
    (∀ m u, P m (j m u) = u) →
    (∀ m, LinearMap.ker (P m) = (H m).map (L m)) →
    (∀ Y, Along (F := F) i Y → SmoothField (fun m => P m (Y m))) →
    ∀ a : ∀ m, TangentSpace 𝓘(ℝ, E) (i m).1, Along (F := F) i (fun m => L m (a m)) →
    let U := fun m => P m (X m + L m (a m))
    SmoothField U ∧ ∀ m,
      mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E)
        (fun p : TangentBundle 𝓘(ℝ, E) Q => p.1) (i m) (j m (U m)) = (i m).2 ∧
      ∃ r, ∀ (u : TangentSpace 𝓘(ℝ, F) m) (s : TangentSpace 𝓘(ℝ, E) (i m).1),
        (j m u = X m + L m s ∧ s - a m ∈ H m) ↔ (u = U m ∧ s = r)

def Mechanics (i : M → (TangentBundle 𝓘(ℝ, E) Q))
    (K : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : Q → Type))
    (L : ∀ m, TangentSpace 𝓘(ℝ, E) (i m).1 →ₗ[ℝ] TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (i m))
    (X : ∀ m, TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (i m)) : Prop :=
  Manifold.IsSmoothEmbedding 𝓘(ℝ, F) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ i →
  (∀ m, Vertical (i m) (L m)) →
  Along (F := F) i X →
  (∀ m, mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E)
        (fun p : TangentBundle 𝓘(ℝ, E) Q => p.1) (i m) (X m) = (i m).2) →
  (∀ m, ReactionLaws (LinearMap.range (mfderiv 𝓘(ℝ, F) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) i m).toLinearMap)
    (L m) (X m) (K.inner (i m).1)) ∧ ProjectedDynamics (F := F) i L X
end Geometry

/-! 单位质量、欧氏度量、势项 V(q) = g q₁。速度 v(θ) = (cos θ, sin θ)，
故 M = ℝ² × S¹。取斜向执行器 v + b v'，推力大小 λ 由恒速要求确定。
b = 0 是法向执行器。在角坐标的覆盖空间上，角速度 ω 给出完整二阶场 (v, ω)。 -/
def velocity (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)
def turn (θ : ℝ) : ℝ × ℝ := (-Real.sin θ, Real.cos θ)
def thrust (b θ c : ℝ) := c • (velocity θ + b • turn θ)
def rate (g b θ : ℝ) := -g * (Real.sin θ + b * Real.cos θ)
def servoField (g b : ℝ) (z : (ℝ × ℝ) × ℝ) := (velocity z.2, rate g b z.2)

def Servo : Prop :=
  ∀ g b : ℝ, ContDiff ℝ ∞ (servoField g b) ∧ ∀ θ : ℝ,
    (velocity θ).1 ^ 2 + (velocity θ).2 ^ 2 = 1 ∧
    (∀ w : ℝ × ℝ, w.1 * (velocity θ).1 + w.2 * (velocity θ).2 = 0 ↔
      ∃ u : ℝ, w = u • turn θ) ∧
    HasDerivAt velocity (turn θ) θ ∧
    (∀ c omega : ℝ, omega • turn θ = (g, (0 : ℝ)) + thrust b θ c ↔
      c = -g * Real.cos θ ∧ omega = rate g b θ) ∧
    (∀ r : ℝ × ℝ, r.1 * (turn θ).1 + r.2 * (turn θ).2 = 0 ↔
      ∃ c : ℝ, r = thrust 0 θ c) ∧
    (g ≠ 0 → b ≠ 0 → Real.cos θ ≠ 0 →
      rate g b θ ≠ rate g 0 θ ∧
      ¬ ∃ c : ℝ, thrust b θ (-g * Real.cos θ) = thrust 0 θ c)

theorem main :
    (∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (Q M : Type) [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
      [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
      (i : M → TangentBundle 𝓘(ℝ, E) Q)
      (K : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : Q → Type))
      (L : ∀ m, TangentSpace 𝓘(ℝ, E) (i m).1 →ₗ[ℝ]
        TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (i m))
      (X : ∀ m, TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (i m)),
      Mechanics (F := F) i K L X) ∧ Servo := by sorry

end
end OMA.S_mo_77801_c2
