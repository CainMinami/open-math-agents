-- corrects: mo-303140
import Mathlib

/-!
# Witt 的对数构造与 Gelfand–Mazur 定理
https://mathoverflow.net/questions/303140

在交换实 Banach 代数中，指数映射是覆盖映射，单位元所在连通分支之外的纤维可为空。
在含单位元的单连通可逆元开集上，归一化对数满足 dL = x⁻¹ dx，沿路径积分得到其端点值。
若整个单位群单连通，该对数给出乘法群到加法群的同构。L 在指定定义域外的值不受约束。

第二问允许复 Banach 除代数非交换且无限维。结论是每个元素都来自复标量。
-/

namespace OMA.S_mo_303140_c2

open NormedSpace

noncomputable def expUnit {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (x : A) : Aˣ := by
  letI : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  exact (isUnit_exp x).unit

/-- 在 U 内沿任意从 1 出发的 C¹ 路径积分，所得值只取决于终点。 -/
def ByIntegration {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A]
    (U : Set A) (L : A → A) : Prop :=
  ∀ γ : ℝ → A, ContDiff ℝ 1 γ → γ 0 = 1 → (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U) →
    (∫ t in (0 : ℝ)..1, Ring.inverse (γ t) * deriv γ t) = L (γ 1)

theorem main :
    (∀ (A : Type) [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A],
      IsCoveringMap (expUnit (A := A)) ∧
      (∀ U : Set A, IsOpen U → IsSimplyConnected U → 1 ∈ U → (∀ x ∈ U, IsUnit x) →
        ∃ L : A → A, L 1 = 0 ∧ ByIntegration U L ∧ (∀ x ∈ U, exp (L x) = x) ∧
          ∀ u : Aˣ, (u : A) ∈ U → HasFDerivAt L ((↑u⁻¹ : A) • (1 : A →L[ℝ] A)) (u : A)) ∧
      (SimplyConnectedSpace Aˣ →
        ∃ L : A → A,
          L 1 = 0 ∧ ByIntegration {x | IsUnit x} L ∧
          (∀ u v : Aˣ, L (↑u * ↑v) = L u + L v) ∧
          Function.Bijective (fun u : Aˣ => L u) ∧
          (∀ x : A, L (exp x) = x) ∧
          (∀ u : Aˣ, exp (L u) = (u : A)) ∧
          ∀ u : Aˣ, HasFDerivAt L ((↑u⁻¹ : A) • (1 : A →L[ℝ] A)) (u : A))) ∧
    (∀ (K : Type) [NormedRing K] [NormedAlgebra ℂ K] [CompleteSpace K] [Nontrivial K],
      (∀ x : K, x ≠ 0 → IsUnit x) → Function.Surjective (algebraMap ℂ K)) := by
  sorry

end OMA.S_mo_303140_c2
