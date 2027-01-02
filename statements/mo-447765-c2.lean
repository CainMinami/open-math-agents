-- corrects: mo-447765
import Mathlib

/-!
回答原题中构造转移概率的分支。时间重标为单位区间，参考过程先按初始分布和
Gibbs 转移核取端点，再按任意保持端点的条件核抽取连续路径。静态参考测度
采用 μ(dx) q(x,dy)，将初始边缘纳入参考律。严格凸性本身不保证配分函数有限。
本命题不要求参考过程具有平稳独立增量，也不声称其漂移代价为 c。
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
noncomputable section
namespace OMA.S_mo_447765_c2

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Traj (n : ℕ) := C(unitInterval, Space n)

variable {n : ℕ}

instance trajMeasurable : MeasurableSpace (Traj n) := borel (Traj n)
instance trajBorel : BorelSpace (Traj n) := ⟨rfl⟩

def ends (w : Traj n) : Space n × Space n := (w 0, w 1)

def weight (c : Space n → ℝ) (ε : ℝ) (z : Space n) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-c z / ε))

def partition (c : Space n → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, weight c ε z

def feasible (μ ν : Measure (Space n)) (π : Measure (Space n × Space n)) : Prop :=
  IsProbabilityMeasure π ∧ π.fst = μ ∧ π.snd = ν

def staticValue (μ ν : Measure (Space n)) (ε : ℝ) (R : Measure (Space n × Space n)) :=
  ⨅ π, ⨅ (_ : feasible μ ν π), ENNReal.ofReal ε * klDiv π R

def pathValue (μ ν : Measure (Space n)) (ε : ℝ) (R : Measure (Traj n)) :=
  ⨅ P : Measure (Traj n), ⨅ (_ : IsProbabilityMeasure P),
    ⨅ (_ : feasible μ ν (P.map ends)), ENNReal.ofReal ε * klDiv P R

theorem main :
    ∀ (n : ℕ) (c : Space n → ℝ) (ε : ℝ), StrictConvexOn ℝ Set.univ c → 0 < ε →
    0 < partition c ε → partition c ε < ⊤ →
    ∃ q : Kernel (Space n) (Space n), IsMarkovKernel q ∧
      (∀ x, q x = volume.withDensity
        (fun y => (partition c ε)⁻¹ * weight c ε (y - x))) ∧
      (∃ K : Kernel (Space n × Space n) (Traj n), IsMarkovKernel K ∧
        K.map ends = Kernel.id) ∧
      ∀ (μ ν : Measure (Space n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        (K : Kernel (Space n × Space n) (Traj n)) [IsMarkovKernel K],
        K.map ends = Kernel.id →
        (K ∘ₘ (μ ⊗ₘ q)).map ends = μ ⊗ₘ q ∧
        pathValue μ ν ε (K ∘ₘ (μ ⊗ₘ q)) = staticValue μ ν ε (μ ⊗ₘ q) := by sorry

end OMA.S_mo_447765_c2
