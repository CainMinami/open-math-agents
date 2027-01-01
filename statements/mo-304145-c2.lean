-- corrects: mo-304145
import Mathlib

namespace OMA.S_mo_304145_c2

open MeasureTheory Filter
open scoped ENNReal Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable abbrev Functions (n : ℕ) (p : ℝ≥0∞) := Lp ℝ p (volume : Measure (Space n))

variable {n : ℕ} {p : ℝ≥0∞}

noncomputable def lpTranslate (h : Space n) (f : Functions n p) : Functions n p :=
  Lp.compMeasurePreserving (· + h) (measurePreserving_add_right volume h) f

/-- 带标准归一化系数的对称二阶差分核。两个方向平均，故分母含 2。 -/
noncomputable def kernel [Fact (1 ≤ p)] (s : ℝ) (f : Functions n p) (h : Space n) :
    Functions n p :=
  ((4 ^ s * s * Real.Gamma ((n : ℝ) / 2 + s)) /
    (2 * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (1 - s) * ‖h‖ ^ ((n : ℝ) + 2 * s))) •
    ((f - lpTranslate h f) + (f - lpTranslate (-h) f))

/-- 分数阶 Laplacian 的强主值定义。每个截断积分都要求 Bochner 可积，
当截断半径从右趋于零时，积分在 Lᵖ 范数下收敛到 F。 -/
def HasFracLaplacian [Fact (1 ≤ p)] (s : ℝ) (f F : Functions n p) : Prop :=
  (∀ ε : ℝ, 0 < ε → IntegrableOn (kernel s f) {h | ε < ‖h‖}) ∧
  Tendsto (fun ε : ℝ => ∫ h in {h : Space n | ε < ‖h‖}, kernel s f h)
    (𝓝[>] 0) (𝓝 F)

/-- 对原帖中提问者认可的 Hölder 共轭空间给出充分条件。
两个函数分别属于相应空间上的强主值定义域，无需额外的 L² 条件。 -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ (s : ℝ), 0 < s → s < 1 →
    ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
      (f F : Functions n p) (g G : Functions n q),
    HasFracLaplacian s f F → HasFracLaplacian s g G →
    Integrable (fun x => F x * g x) ∧ Integrable (fun x => G x * f x) ∧
    (∫ x, F x * g x) = ∫ x, G x * f x := by sorry

end OMA.S_mo_304145_c2
