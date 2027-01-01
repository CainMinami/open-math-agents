-- corrects: mo-246858
import Mathlib

/-!
# 矩阵指数乘积积分的首次正奇异时间
原题来自 nadia，https://mathoverflow.net/questions/246858 。

在固定单位区间取平均，使零时刻的平均矩阵为单位阵。
对非负有理时刻，以时刻加上平均矩阵行列式绝对值的 n 倍为代价。
无需预知任何根或搜索上界，代价下确界单调逼近首次正奇异时间。
若不存在这样的时间，下确界趋于正无穷。
-/
namespace OMA.S_mo_246858_c2
open Matrix Set Filter
open scoped Matrix.Norms.Operator Topology
noncomputable section
variable {d : ℕ}
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def product (A B : Mat d) (t : ℝ) : Mat d :=
  NormedSpace.exp (t • A) * NormedSpace.exp (t • B)

def singularTimes (A B : Mat d) : Set ℝ :=
  {t | 0 < t ∧ (∫ s in (0 : ℝ)..t, product A B s).det = 0}

def residual (A B : Mat d) (t : ℝ) : ℝ :=
  |(∫ u in (0 : ℝ)..1, product A B (u * t)).det|

def estimate (A B : Mat d) (n : ℕ) : ℝ :=
  sInf ((fun q : ℚ => (q : ℝ) + n * residual A B q) '' Ici 0)

theorem main : ∀ (d : ℕ) (A B : Mat d),
    Monotone (estimate A B) ∧
    ((singularTimes A B = ∅ ∧ Tendsto (estimate A B) atTop atTop) ∨
      ∃ T : ℝ, IsLeast (singularTimes A B) T ∧
        Tendsto (estimate A B) atTop (𝓝 T)) := by sorry
end
end OMA.S_mo_246858_c2
