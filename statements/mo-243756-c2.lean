-- corrects: mo-243756
import Mathlib

/-!
MathOverflow 243756. 每条正定射线 T = tD 上的精确尺度界。
对固定的 A，第二部分给出 B 空间中的开半空间族的交。
原帖的非严格范数界允许等号，严格正定问题单独处理。
第三部分给出任意确定性方向序列的高概率尺度判据。分位数仅依赖
方向、样本尺寸和容许失败概率，可在选取尺度之前求得。

相关文献为 Alikakos & Bates, Estimates for the eigenvalues of the
Jordan product of Hermitian matrices (1984), doi:10.1016/0024-3795(84)90175-7.
令 y = Dx，下面的商即负 Jordan 积 -(S D⁻¹ + D⁻¹ S) 的 Rayleigh 商。
-/

namespace OMA.S_mo_243756_c2
open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
noncomputable section

abbrev Mat (p : ℕ) := Matrix (Fin p) (Fin p) ℝ
abbrev Samples (n p : ℕ) := Fin n → Fin p → ℝ

/-- 欧氏算子范数至多为一，按平方范数的逐向量定义展开。 -/
def contracts {p : ℕ} (S T : Mat p) : Prop :=
  ∀ y : Fin p → ℝ, let z := (S * (S + T)⁻¹) *ᵥ y
                  z ⬝ᵥ z ≤ y ⬝ᵥ y

def slope {p : ℕ} (S D : Mat p) (x : Fin p → ℝ) : ℝ :=
  (-2 * ((S *ᵥ x) ⬝ᵥ (D *ᵥ x))) / ((D *ᵥ x) ⬝ᵥ (D *ᵥ x))

def cutoff {p : ℕ} (S D : Mat p) : ℝ≥0∞ :=
  ⨆ x : Fin p → ℝ, ENNReal.ofReal (slope S D x)

def cov {n p : ℕ} (X : Samples n p) : Mat p :=
  (n : ℝ)⁻¹ • ((Matrix.of X)ᴴ * Matrix.of X)

def law (n p : ℕ) : Measure (Samples n p) :=
  Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1

def quantile (n : ℕ) {p : ℕ} (D : Mat p) (ε : ℝ≥0∞) : ℝ≥0∞ :=
  sSup {r | ε < law n p {X | r < cutoff (cov X) D}}

theorem main :
    (∀ {p : ℕ} (S D : Mat p) (t : ℝ), S.PosSemidef → D.PosDef → 0 < t →
      (contracts S (t • D) ↔ cutoff S D ≤ ENNReal.ofReal t)) ∧
    (∀ {p : ℕ} (A B : Mat p), A.PosDef → B.PosDef →
      ((A ^ 2 + A * B + B * A).PosDef ↔
        ∀ x : Fin p → ℝ, x ≠ 0 → slope B A x < 1)) ∧
    (∀ (n p : ℕ → ℕ) (c : ℝ) (D : ∀ k, Mat (p k)) (t : ℕ → ℝ),
      (∀ k, 0 < n k) → Tendsto n atTop atTop → Tendsto p atTop atTop →
      Tendsto (fun k => (p k : ℝ) / n k) atTop (𝓝 c) →
      (∀ k, (D k).PosDef) → (∀ k, 0 < t k) →
      (Tendsto (fun k => law (n k) (p k)
        {X | ¬ contracts (cov X) (t k • D k)}) atTop (𝓝 0) ↔
       ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ k in atTop,
         quantile (n k) (D k) ε ≤ ENNReal.ofReal (t k))) := by sorry

end
end OMA.S_mo_243756_c2
