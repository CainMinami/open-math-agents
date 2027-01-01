-- corrects: mo-428037
import Mathlib

/-!
# Hecke 特征值符号序列的熵

采用拓扑熵的解释，单位为 bit。保留零特征值所在的位置。全模群用平移和
反演两个生成元刻画。函数在上半平面以外的取值无关紧要。
-/

namespace OMA.S_mo_428037_c2

open Filter Topology Set
noncomputable section

def upper : Set ℂ := {z | 0 < z.im}

def second (f : ℂ → ℂ) (z v : ℂ) : ℂ :=
  deriv (fun t : ℝ => deriv (fun s : ℝ => f (z + (s : ℂ) * v)) t) 0

/-- 全纯权 k 或权零 Maass 尖点形式。后一种情形要求双曲 Laplace
本征方程及水平常数项为零。两者均要求在无穷远一致衰减。 -/
def cusp (k : ℕ) (f : ℂ → ℂ) : Prop :=
  (∀ z ∈ upper, f (z + 1) = f z ∧ f (-1 / z) = z ^ k * f z) ∧
  (∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ z : ℂ, Y < z.im → ‖f z‖ < ε) ∧
  ((0 < k ∧ DifferentiableOn ℂ f upper) ∨
    (k = 0 ∧ ContDiffOn ℝ ⊤ f upper ∧
      (∃ E : ℝ, ∀ z ∈ upper,
        -(z.im : ℂ)^2 * (second f z 1 + second f z Complex.I) = (E : ℂ) * f z) ∧
      ∀ y : ℝ, 0 < y →
        (∫ x : ℝ in (0 : ℝ)..1, f ((x : ℂ) + (y : ℂ) * Complex.I)) = 0))

/-- 归一化 Tₙ，外因子为 n^((k-1)/2)，包括 Maass 情形的 n^(-1/2)。 -/
def hecke (k : ℕ) (f : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (Real.rpow (n : ℝ) (((k : ℝ) - 1) / 2) : ℂ) *
    ∑ d ∈ n.divisors, ∑ b ∈ Finset.range d,
      f ((((n / d : ℕ) : ℂ) * z + b) / d) / (d : ℂ)^k

def signCode (x : ℝ) : Fin 3 := if x < 0 then 0 else if x = 0 then 1 else 2

def signs (a : ℕ → ℝ) (j : ℕ) := signCode (a (j + 1))

def words (s : ℕ → Fin 3) (m : ℕ) : Set (Fin m → Fin 3) :=
  range fun j : ℕ => fun i : Fin m => s (j + i.val)

def orbitClosure (s : ℕ → Fin 3) : Set (ℕ → Fin 3) :=
  closure (range fun j : ℕ => fun i : ℕ => s (j + i))

/-- 前 r+1 个坐标的柱集划分在连续 m 次移位下的公共加细，
对 m ≥ 1 恰由长度 m+r 的前缀刻画。各尺度的熵均为 h，因此上确界也是 h。 -/
def hasShiftEntropy (X : Set (ℕ → Fin 3)) (h : ℝ) : Prop :=
  ∀ r : ℕ, Tendsto (fun m : ℕ =>
    Real.logb 2 (((fun x : ℕ → Fin 3 => fun i : Fin (m + r) => x i.val) '' X).ncard) / m)
    atTop (𝓝 h)

/-- 从任一非零取值点的 Hecke 算子商构造符号动力系统。
其熵等于归一化特征值序列中不同符号词的指数增长率。 -/
theorem main :
    ∀ (k : ℕ) (f : ℂ → ℂ) (a : ℕ → ℝ), cusp k f →
      (∃ z ∈ upper, f z ≠ 0) →
      (∀ n : ℕ, 0 < n → ∀ z ∈ upper, hecke k f n z = (a n : ℂ) * f z) →
      ∃ h : ℝ,
        Tendsto (fun m : ℕ => Real.logb 2 (words (signs a) m).ncard / m) atTop (𝓝 h) ∧
        ∀ z ∈ upper, f z ≠ 0 →
          hasShiftEntropy (orbitClosure (signs (fun n => (hecke k f n z / f z).re))) h := by
  sorry

end
end OMA.S_mo_428037_c2
