-- corrects: mo-320044
import Mathlib

/-!
MathOverflow 320044, https://mathoverflow.net/questions/320044

用正交标架表示实 Grassmannian 上的 Haar 抽样。取 O(k+m) 中独立的
Haar 矩阵 U,V，各自前 k 列张成随机 k 维子空间。两组正交标准基的
交叉 Gram 矩阵是 U⁻¹V 的左上 k 阶子块。由 Eckart–Young 定理，
它的第 i+1 大奇异值等于它到秩至多 i 的矩阵集的欧氏算子范数距离。
这些奇异值的反余弦就是主角，主角向量的二范数就是测地距离。
固定任意 k，让余维 m 趋于无穷，即环境维数 n = k + m 趋于无穷。
-/

namespace OMA.S_mo_320044_c2

open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Ortho (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ

scoped instance orthoMeas (n : ℕ) : MeasurableSpace (Ortho n) := borel _
scoped instance orthoBorel (n : ℕ) : BorelSpace (Ortho n) := ⟨rfl⟩

def wholeGroup (n : ℕ) : TopologicalSpace.PositiveCompacts (Ortho n) := by
  have hc : IsCompact (unitary (Mat n) : Set (Mat n)) := by
    refine (isCompact_closedBall (0 : Mat n) ‖(1 : Mat n)‖).of_isClosed_subset
      isClosed_unitary ?_
    intro A hA
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa only [mul_one] using (CStarRing.norm_mem_unitary_mul (1 : Mat n) hA).le
  letI : CompactSpace (Ortho n) := isCompact_iff_compactSpace.mp hc
  exact ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

noncomputable def haarO (n : ℕ) : Measure (Ortho n) :=
  Measure.haarMeasure (wholeGroup n)

def block (k m : ℕ) (W : Ortho (k + m)) : Mat k :=
  W.val.submatrix (Fin.castAdd m) (Fin.castAdd m)

noncomputable def principalAngle {k : ℕ} (A : Mat k) (i : Fin k) : ℝ :=
  Real.arccos (Metric.infDist A {B : Mat k | B.rank ≤ i.val})

noncomputable def angleNorm {k : ℕ} (A : Mat k) : ℝ :=
  Real.sqrt (∑ i : Fin k, (principalAngle A i) ^ 2)

noncomputable def meanDistance (k m : ℕ) : ℝ :=
  ∫ U, ∫ V, angleNorm (block k m (U⁻¹ * V)) ∂haarO (k + m) ∂haarO (k + m)

theorem main :
    ∀ k : ℕ,
      (∀ m : ℕ, Real.sqrt k * (Real.pi / 2) *
          (1 - (k : ℝ) ^ 2 * Real.sqrt (1 / ((k + m : ℕ) : ℝ))) ≤ meanDistance k m ∧
        meanDistance k m ≤ Real.sqrt k * (Real.pi / 2)) ∧
      Tendsto (meanDistance k) atTop (nhds (Real.sqrt k * (Real.pi / 2))) := by sorry

end OMA.S_mo_320044_c2
