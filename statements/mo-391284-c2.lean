-- corrects: mo-391284
import Mathlib

/-!
# MathOverflow 391284 中整个 BV 对偶的表示

原题 https://mathoverflow.net/questions/391284 讨论任意连续线性泛函，包括不能由
测度给出的泛函。这里用固定可数列的超滤极限刻画每个闭对偶球。参数 a = 0 对应
Torres 综述在全空间上采用的齐次范数，a = 1 对应通常的非齐次 BV 范数。
BV 在这里作为 L¹ 的线性子空间构造。连续性用明确的 BV 范数界表达。
同一超滤须同时给出所有 BV 输入上的值，无须假设光滑函数在 BV 范数下稠密。
这种表示不要求把奇异导数的作用写成单个逐点可测向量场的通量。
-/

namespace OMA.S_mo_391284_c2

open MeasureTheory Filter Set Topology
noncomputable section

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Input (d : ℕ) := Lp ℝ 1 (volume : Measure (E d))

/-- 紧支撑 C¹ 向量场的单位球，逐点使用欧氏范数。 -/
def Test (d : ℕ) := {F : E d → E d //
  ContDiff ℝ 1 F ∧ HasCompactSupport F ∧ ∀ x, ‖F x‖ ≤ 1}

def divergence {d : ℕ} (F : Test d) (x : E d) : ℝ :=
  ∑ i : Fin d, (fderiv ℝ F.val x (EuclideanSpace.single i 1)) i

/-- 与有界可测函数的积分配对，定义在 L¹ 等价类上。 -/
def integrateAgainst {d : ℕ} (g : E d → ℝ)
    (hg : AEStronglyMeasurable g volume)
    (hb : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) : Input d →ₗ[ℝ] ℝ := by
  have hi (u : Input d) : Integrable (fun x => u x * g x) := by
    obtain ⟨C, hC⟩ := hb
    exact (L1.integrable_coeFn u).mul_bdd hg (ae_of_all _ hC)
  exact {
    toFun := fun u => ∫ x, u x * g x
    map_add' := by
      intro u v
      rw [← integral_add (hi u) (hi v)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add u v] with x hx
      simp only [hx, Pi.add_apply, add_mul]
    map_smul' := by
      intro c u
      simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c u] with x hx
      simp only [hx, Pi.smul_apply, smul_eq_mul, mul_assoc] }

/-- 将测试场散度视作有界连续函数。 -/
def boundedDiv {d : ℕ} (F : Test d) : BoundedContinuousFunction (E d) ℝ :=
  let g : CompactlySupportedContinuousMap (E d) ℝ := {
    toFun := divergence F
    continuous_toFun := by
      have h := F.property.1.continuous_fderiv (by simp)
      unfold divergence
      fun_prop
    hasCompactSupport' := by
      exact (F.property.2.1.fderiv ℝ).comp_left
        (g := fun A : E d →L[ℝ] E d => ∑ i : Fin d, (A (EuclideanSpace.single i 1)) i)
        (by simp) }
  g.toBoundedContinuousFunction

/-- 测试积分 ∫ u div F 等于分布配对 -⟨Du, F⟩。 -/
def testAction {d : ℕ} (F : Test d) : Input d →ₗ[ℝ] ℝ :=
  integrateAgainst (divergence F) (boundedDiv F).continuous.aestronglyMeasurable
    ⟨‖boundedDiv F‖, (boundedDiv F).norm_coe_le_norm⟩

/-- BV(ℝᵈ) 采用分布全变差的标准上确界定义。 -/
def BV (d : ℕ) : Submodule ℝ (Input d) where
  carrier := {u | ∃ B : ℝ, ∀ F : Test d, |testAction F u| ≤ B}
  zero_mem' := ⟨0, fun F => by simp⟩
  add_mem' := by
    rintro u v ⟨A, h⟩ ⟨B, k⟩
    exact ⟨A + B, fun F => by
      rw [map_add]
      exact (abs_add_le _ _).trans (add_le_add (h F) (k F))⟩
  smul_mem' := by
    rintro c u ⟨A, h⟩
    exact ⟨|c| * A, fun F => by
      rw [map_smul, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (h F) (abs_nonneg _)⟩

def variation {d : ℕ} (u : BV d) : ℝ :=
  ⨆ F : Test d, |testAction F u.val|

/-- 零阶项的实有界可测密度。 -/
def Density (d : ℕ) := {g : E d → ℝ //
  AEStronglyMeasurable g volume ∧ ∀ x, ‖g x‖ ≤ 1}

/-- 对每个维数与范数，存在一列与泛函无关的测试场和密度。对偶球恰为这些
积分泛函的所有逐点超滤极限按半径缩放所得。齐次情形只用到散度项。 -/
theorem main :
    ∀ (d : ℕ), 0 < d → ∀ a : ℝ, 0 ≤ a →
    ∃ (F : ℕ → Test d) (g : ℕ → Density d) (L : Ultrafilter ℕ → BV d → ℝ),
      (∀ (p : Ultrafilter ℕ) (u : BV d),
        Tendsto (fun n => a * (∫ x, u.val x * (g n).val x) +
          ∫ x, u.val x * divergence (F n) x) (p : Filter ℕ) (𝓝 (L p u))) ∧
      ∀ M : ℝ, 0 ≤ M → ∀ T : BV d → ℝ,
        ((IsLinearMap ℝ T ∧ ∀ u : BV d, |T u| ≤ M * (a * ‖u.val‖ + variation u)) ↔
          ∃ p : Ultrafilter ℕ, ∀ u : BV d, T u = M * L p u) := by sorry

end
end OMA.S_mo_391284_c2
