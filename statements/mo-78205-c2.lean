-- corrects: mo-78205
import Mathlib

/-!
MathOverflow 78205. 对每个维数 d ≥ 2，用从第 0 个截点出发的弦
确定各截点处梯度长度之比。检验只用给定的坐标和单位法向量。
-/
namespace OMA.S_mo_78205_c2

variable {d : ℕ}

def axis (x : Fin d → ℝ) (i j : Fin d) : ℝ :=
  if j = i then x i else 0

/-- 第 i 个外法向量与从 k 到 i 的弦的内积。 -/
def chord (x : Fin d → ℝ) (u : Fin d → Fin d → ℝ) (i k : Fin d) : ℝ :=
  x i * u i i - x k * u i k

noncomputable def weight [NeZero d] (x : Fin d → ℝ) (u : Fin d → Fin d → ℝ) (i : Fin d) : ℝ :=
  if i = 0 then 1 else chord x u 0 i / chord x u i 0

/-- 弦两端严格向外。按弦比缩放后，每列的非对角元相等且严格小于对角元。 -/
def compatible [NeZero d] (x : Fin d → ℝ) (u : Fin d → Fin d → ℝ) : Prop :=
  (∀ i k, i ≠ k → 0 < chord x u i k) ∧
  (∀ j i k, i ≠ j → k ≠ j → weight x u i * u i j = weight x u k * u k j) ∧
  (∀ j i, i ≠ j → weight x u i * u i j < weight x u j * u j j)

/-- 参数依次为半轴长度的平方倒数和中心。方程右端固定为 1。
在每个指定截点，梯度的一半为给定单位外法向量的正倍数。 -/
def fits (x : Fin d → ℝ) (u : Fin d → Fin d → ℝ)
    (E : (Fin d → ℝ) × (Fin d → ℝ)) : Prop :=
  (∀ j, 0 < E.1 j) ∧
  (∀ i, ∑ j, E.1 j * (axis x i j - E.2 j) ^ 2 = 1) ∧
  ∀ i, ∃ t : ℝ, 0 < t ∧ ∀ j, E.1 j * (axis x i j - E.2 j) = t * u i j

theorem main :
    ∀ (n : ℕ) (x : Fin (n + 2) → ℝ) (u : Fin (n + 2) → Fin (n + 2) → ℝ),
      (∀ i, 0 < x i) → (∀ i, ∑ j, u i j ^ 2 = 1) →
      ((compatible x u ↔ ∃ E, fits x u E) ∧
        ∀ E F, fits x u E → fits x u F → E = F) := by sorry

end OMA.S_mo_78205_c2
