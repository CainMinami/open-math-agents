-- corrects: mo-104924
import Mathlib

namespace OMA.S_mo_104924_c2

open MeasureTheory Set Laplacian
open scoped InnerProductSpace ContDiff

/-!
MathOverflow 104924。一般延拓判据及 Robert Israel 回答所指的孤立能级情形。
采用原子单位，固定原子核。Ω 可取全配置空间，也允许有边界的区域。
D 携带共同定义域的 Banach 范数，J 是到波函数空间的稠密嵌入。
这并不要求位置或动能在 L² 范数下有界。能级存在与谱条件均须另行验证，
尤其不能由外场解析性推断全空间 Stark 算子有束缚态。
-/

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Config (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin 3)

noncomputable def position {n : ℕ} (x : Config n) (i : Fin n) : Point :=
  WithLp.toLp 2 (fun k => x (i, k))

noncomputable def coulomb {n m : ℕ} (p : Fin m → Point) (Z : Fin m → ℝ)
    (x : Config n) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n with i < j, (dist (position x i) (position x j))⁻¹) -
  (∑ i : Fin n, ∑ a : Fin m, Z a / dist (position x i) (p a)) +
  (∑ a : Fin m, ∑ b : Fin m with a < b, Z a * Z b / dist (p a) (p b))

noncomputable def hamiltonian {D H : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (T V : D →L[ℂ] H)
    (X : Fin 3 → D →L[ℂ] H) (a : Fin 3 → ℂ) : D →L[ℂ] H :=
  T + V + ∑ k, a k • X k

/-- 通过位置表象指定算符。动能采用分布意义的负半 Laplacian，
库仑项及三个总偶极坐标是乘法算符。定义域编码边界条件。 -/
structure Molecule (D H : Type) [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  n : ℕ
  m : ℕ
  electrons : 0 < n
  nuclei : 0 < m
  p : Fin m → Point
  distinct : Function.Injective p
  Z : Fin m → ℝ
  positive : ∀ a, 0 < Z a
  Ω : Set (Config n)
  region : IsOpen Ω
  reprL2 : H ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict Ω)
  J : D →L[ℂ] H
  embedding : Function.Injective J
  dense : DenseRange J
  T : D →L[ℂ] H
  V : D →L[ℂ] H
  X : Fin 3 → D →L[ℂ] H
  kinetic : ∀ (u : D) (φ : Config n → ℂ), ContDiff ℝ ∞ φ →
    HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x in Ω, φ x * reprL2 (T u) x) =
      -(1 / 2 : ℂ) * ∫ x in Ω, (Δ φ) x * reprL2 (J u) x
  potential : ∀ u, ∀ᵐ x ∂volume.restrict Ω,
    reprL2 (V u) x = (coulomb p Z x : ℂ) * reprL2 (J u) x
  dipole : ∀ k u, ∀ᵐ x ∂volume.restrict Ω,
    reprL2 (X k u) x = (∑ i : Fin n, (x (i, k) : ℂ)) * reprL2 (J u) x
  symmetric : ∀ (a : Fin 3 → ℝ) u v,
    ⟪J u, hamiltonian T V X (fun k => a k) v⟫_ℂ =
    ⟪hamiltonian T V X (fun k => a k) u, J v⟫_ℂ

/-- 实轴上的简单孤立能级。除本征方程外，核由该态张成，
且在其正交补上可以解非齐次方程。 -/
def SimpleLevel {D H : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J A : D →L[ℂ] H) (v : D) (e : ℝ) : Prop :=
  (∀ u, A u = (e : ℂ) • J u → ∃ c : ℂ, u = c • v) ∧
  (∀ w, ⟪J v, w⟫_ℂ = 0 → ∃ u, A u - (e : ℂ) • J u = w)

/-- 同一组全纯函数在实轴上精确还原给定本征对。复时间不要求正规性。
开邻域包含每段紧时间区间附近的正宽度带，宽度可依赖于该区间。 -/
def HasContinuation {D H : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (M : Molecule D H)
    (F : ℂ → Fin 3 → ℂ) (v : ℝ → D) (E : ℝ → ℝ) : Prop :=
  ∃ (U : Set ℂ) (ψ : ℂ → D) (ε : ℂ → ℂ),
    IsOpen U ∧ (∀ t : ℝ, (t : ℂ) ∈ U) ∧
    (∀ K : Set ℝ, IsCompact K → ∃ δ : ℝ, 0 < δ ∧
      ∀ z : ℂ, z.re ∈ K → |z.im| < δ → z ∈ U) ∧
    AnalyticOnNhd ℂ ψ U ∧ AnalyticOnNhd ℂ ε U ∧
    (∀ t : ℝ, ψ t = v t ∧ ε t = (E t : ℂ)) ∧
    ∀ z ∈ U, M.J (ψ z) ≠ 0 ∧ hamiltonian M.T M.V M.X (F z) (ψ z) = ε z • M.J (ψ z)

/-- 对任意实时间本征分支，延拓的充要条件是态在共同定义域中实解析，
无需预设能量的正则性。对简单孤立能级，只需态在 L² 中连续并固定复双线性
归一化以排除任意非解析相位。例如实波函数可用无共轭的波函数乘积积分。 -/
theorem main :
    ∀ (D H : Type) [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : Molecule D H) (f : ℝ → Fin 3 → ℝ) (F : ℂ → Fin 3 → ℂ)
      (v : ℝ → D) (E : ℝ → ℝ),
      (∀ (t : ℝ) k, AnalyticAt ℂ (fun z => F z k) (t : ℂ)) →
      (∀ (t : ℝ) k, F t k = (f t k : ℂ)) →
      (∀ t, M.J (v t) ≠ 0) →
      (∀ t, hamiltonian M.T M.V M.X (fun k => f t k) (v t) = (E t : ℂ) • M.J (v t)) →
      (HasContinuation M F v E ↔ ∀ t, AnalyticAt ℝ v t) ∧
      (Continuous (M.J ∘ v) →
        (∃ B : D →L[ℂ] D →L[ℂ] ℂ, ∀ t, B (v t) (v t) = 1) →
        (∀ t, SimpleLevel M.J (hamiltonian M.T M.V M.X (fun k => f t k)) (v t) (E t)) →
        HasContinuation M F v E) := by
  sorry

end OMA.S_mo_104924_c2
