-- corrects: mo-384720
import Mathlib

/-!
原题 https://mathoverflow.net/questions/384720 的假设不足以保证极限存在。
取 m = k = n，两个比例恒为一，原式各项维度相容。乘积测度的四个坐标
依次表示尺寸、矩阵编号、行、列，故三个矩阵的全部元素独立且服从标准正态分布。
按原题不作缩放。用 Portmanteau 开集条件表述经验分布弱收敛到概率测度。
只考察 n 趋于无穷，故 n = 0 处的零测度不影响结论。
-/

namespace OMA.S_mo_384720_c2
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology

abbrev Ω := (ℕ × Fin 3 × ℕ × ℕ) → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def law : Measure Ω := Measure.infinitePi (fun _ => gaussianReal 0 1)

def sample (n : ℕ) (a : Fin 3) (ω : Ω) : Mat n :=
  Matrix.of fun i j => ω (n, a, i.val, j.val)

def noise (n : ℕ) (ω : Ω) : Mat n :=
  sample n 0 ω * sample n 1 ω + sample n 2 ω

def R (c : ℕ → ℝ) (n : ℕ) (ω : Ω) : Mat n :=
  noise n ω + c n • (1 : Mat n)

def sv {n : ℕ} (M : Mat n) (i : Fin n) : ℝ :=
  (Matrix.toEuclideanLin M).singularValues i.val

def empirical {n : ℕ} (M : Mat n) : Measure ℝ :=
  (n : ENNReal)⁻¹ • ∑ i : Fin n, Measure.dirac (sv M i)

def WeakLimit (μ : ℕ → Measure ℝ) (ν : ProbabilityMeasure ℝ) : Prop :=
  ∀ G : Set ℝ, IsOpen G → (ν : Measure ℝ) G ≤ atTop.liminf (fun n => μ n G)

/-- 存在确定性平移 Aₙ = cₙ I，使下边缘几乎必然逃向正无穷，
且经验奇异值分布几乎必然没有概率弱极限，因此也无一般的极限支撑边界。 -/
theorem main : ∃ c : ℕ → ℝ, ∀ᵐ ω ∂law,
    (∀ b : ℝ, ∀ᶠ n in atTop, ∀ i : Fin n, b < sv (R c n ω) i) ∧
    ¬ ∃ ν : ProbabilityMeasure ℝ, WeakLimit (fun n => empirical (R c n ω)) ν := by
  sorry

end
end OMA.S_mo_384720_c2
