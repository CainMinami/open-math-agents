-- corrects: mo-107013
import Mathlib

/-!
# 从 Legendre 与 Hermite 多项式反推生灭过程
https://mathoverflow.net/questions/107013

把最低状态编号为 0。对 Legendre 取 y = 1 - x，使谱变量 x 非负。
乘以 y 的三项递推给出总跳率为 1 的嵌入链。每一步上升或下降，
路径的权是沿途各步概率之积。从 0 出发走 k 步回到 0 的概率
就是区间 [-1,1] 上均匀概率测度的 k 阶矩。取 k = 0 及任意起终点，
格路公式还给出 Legendre 多项式的正交性和平方范数。
按单位速率 Poisson 时钟混合各步数，得到连续时间转移概率及其谱积分。
时间相加对应转移核的复合，对时间求导得到 Kolmogorov 后向方程。
按高度截断返回路径，从最高层逐层消元，得到返回概率生成函数的连分数。

Hermite 采用概率论约定。即使允许非退化仿射换元和逐阶缩放，
也无法满足同一半直线生灭模型。原因是当 x ≤ 0 时，生灭递推强制
所有 Q_i(x) 为正，而 Hermite 多项式无法在同一条射线上逐阶保持符号。

参考 Karlin 与 McGregor (1957), The differential equations of birth-and-death
processes, and the Stieltjes moment problem，以及 Flajolet 与 Guillemin,
The formal theory of birth-and-death processes, lattice path combinatorics
and continued fractions (https://algo.inria.fr/flajolet/Publications/RR-3667.pdf)。
-/

namespace OMA.S_mo_107013_c2
noncomputable section
open Filter
open scoped Topology

def birth (i : ℕ) : ℝ := (i + 1 : ℝ) / (2 * i + 1)
def death (i : ℕ) : ℝ := i / (2 * i + 1 : ℝ)

def leg : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, y => y
  | i+2, y => ((2 * (i + 1 : ℝ) + 1) * y * leg (i+1) y -
      (i + 1 : ℝ) * leg i y) / (i + 2 : ℝ)

def herm : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, y => y
  | i+2, y => y * herm (i+1) y - (i + 1 : ℝ) * herm i y

def KM (Q : ℕ → ℝ → ℝ) (b d : ℕ → ℝ) : Prop :=
  Q 0 = (fun _ => 1) ∧ d 0 = 0 ∧ (∀ i, 0 < b i) ∧ (∀ i, 0 < d (i+1)) ∧
  ∀ i x, b i * Q (i+1) x + (x - b i - d i) * Q i x + d i * Q (i-1) x = 0

/-- 按第一步分解从 m 到 n 的 k 步加权格路。 -/
def walk : ℕ → ℕ → ℕ → ℝ
  | 0, m, n => if m = n then 1 else 0
  | k+1, m, n => birth m * walk k (m+1) n + death m * walk k (m-1) n

def transition (t : ℝ) (m n : ℕ) : ℝ :=
  ∑' k : ℕ, (Real.exp (-t) * (t ^ k / k.factorial)) * walk k m n

/-- 从高度 i 开始保留 h 层的 Jacobi 连分数。 -/
def frac (z : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | h+1, i => 1 / (1 - z^2 * birth i * death (i+1) * frac z h (i+1))

theorem main :
    KM (fun i x => leg i (1-x)) birth death ∧
    (∀ i, birth i + death i = 1) ∧
    (∀ k m, HasSum (walk k m) 1) ∧
    (∀ k m n, walk k m n = ((2 * n + 1 : ℝ) / 2) *
      ∫ y in (-1 : ℝ)..1, y^k * (leg m y * leg n y)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ m, HasSum (transition t m) 1 ∧
      ∀ n, 0 ≤ transition t m n ∧ transition t m n = ((2 * n + 1 : ℝ) / 2) *
        ∫ y in (-1 : ℝ)..1, Real.exp (-t * (1-y)) * (leg m y * leg n y)) ∧
    (∀ m n, transition 0 m n = if m = n then 1 else 0) ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ m n,
      HasSum (fun i => transition s m i * transition t i n) (transition (s+t) m n)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ m n, HasDerivWithinAt (fun u => transition u m n)
      (birth m * (transition t (m+1) n - transition t m n) +
        death m * (transition t (m-1) n - transition t m n)) (Set.Ici 0) t) ∧
    (∀ z : ℝ, 0 ≤ z → z < 1 →
      Tendsto (fun h => frac z h 0) atTop (𝓝 (∑' k : ℕ, z^k * walk k 0 0))) ∧
    (¬ ∃ (a s : ℝ) (c b d : ℕ → ℝ), s ≠ 0 ∧
      KM (fun i x => c i * herm i (a - s*x)) b d) := by sorry

end
end OMA.S_mo_107013_c2
