-- corrects: mo-186534
import Mathlib

/-!
# 随机顺序放置单位立方体的饱和期望
https://mathoverflow.net/questions/186534

按原题的最小角坐标约定，投放域为 [0,n]^d。若要求整个立方体留在边长 L
的容器中，则取 n = L - 1。允许边界相接。每次从投放域独立均匀取点，
若重叠就拒绝并继续尝试。接受数是有限前缀中接受数的上确界。
以无限乘积测度取期望，故零体积的剩余位置不会贡献额外的接受数。

给出任意维数、任意正实数 n 的有限积分公式，以及固定维数的 Θ(n^d)
增长阶。这里不主张二维极限密度等于一维常数的平方。
-/

namespace OMA.S_mo_186534_c2

open MeasureTheory Set
open scoped ENNReal
noncomputable section

abbrev Point (d : ℕ) := Fin d → ℝ

def box (d : ℕ) (n : ℝ) : Set (Point d) := Icc 0 (fun _ => n)

variable {d : ℕ}

/-- 与以 x 为最小角的单位立方体发生严格重叠的最小角集合。 -/
def blocked (x : Point d) : Set (Point d) :=
  Set.pi univ (fun i => Ioo (x i - 1) (x i + 1))

open scoped Classical in
/-- 前 t 次尝试接受的数量。A 是当前可接受的最小角集合。 -/
def accepted : ℕ → Set (Point d) → (ℕ → Point d) → ℝ≥0∞
  | 0, _, _ => 0
  | t + 1, A, ω =>
    if ω 0 ∈ A then 1 + accepted t (A \ blocked (ω 0)) (fun i => ω (i + 1))
    else accepted t A (fun i => ω (i + 1))

def uniformBox (d : ℕ) (n : ℝ) : Measure (Point d) :=
  (volume (box d n))⁻¹ • volume.restrict (box d n)

def expected (d : ℕ) (n : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ⨆ t, accepted t (box d n) ω ∂Measure.infinitePi (fun _ : ℕ => uniformBox d n)

/-- 有限积分公式的每层只对可接受的角积分。零体积时积分为零，0 / 0 = 0。 -/
def quadrature : ℕ → Set (Point d) → ℝ≥0∞
  | 0, _ => 0
  | k + 1, A => (∫⁻ x in A, 1 + quadrature k (A \ blocked x)) / volume A

theorem main : ∀ (d : ℕ), 0 < d →
    (∀ (n : ℝ), 0 < n →
    expected d n = quadrature ⌊(n + 1) ^ d⌋₊ (box d n) ∧
    ENNReal.ofReal (n ^ d) / 2 ^ d ≤ expected d n ∧
    expected d n ≤ ENNReal.ofReal ((n + 1) ^ d)) ∧
    Asymptotics.IsTheta Filter.atTop (fun n : ℝ => (expected d n).toReal)
      (fun n : ℝ => n ^ d) := by sorry

end
end OMA.S_mo_186534_c2
