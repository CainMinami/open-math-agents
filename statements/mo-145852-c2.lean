-- corrects: mo-145852
import Mathlib

/-!
# 逆矩阵的中心带匹配问题

原题 https://mathoverflow.net/questions/145852

按原作者的澄清，非负指半正定。取 μ = 1 即为原题，取 μ = lam 则两个平移量相同。
带内条件用两个不等式表达 |i-j| ≤ k，以避免自然数截断减法。

将区间 [i, i+k] 限制在矩阵下标范围内，取 X 对应主子矩阵的逆的首行，
在区间外补零，得到 R 的第 i 行。闭式解和加权二次型判据只需要 X 的带内数据及 μ。
-/

namespace OMA.S_mo_145852_c2

open Matrix
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

abbrev InWindow (k : ℕ) (i j : Fin n) := i ≤ j ∧ j.val ≤ i.val + k

abbrev Window (k : ℕ) (i : Fin n) := {j : Fin n // InWindow k i j}

def firstIdx (k : ℕ) (i : Fin n) : Window k i := ⟨i, le_rfl, Nat.le_add_right _ _⟩

def blockX (k : ℕ) (X : Mat n) (i : Fin n) : Matrix (Window k i) (Window k i) ℂ :=
  X.submatrix Subtype.val Subtype.val

def rowsX (k : ℕ) (X : Mat n) : Mat n :=
  Matrix.of fun i j =>
    if h : InWindow k i j then (blockX k X i)⁻¹ (firstIdx k i) ⟨j, h⟩ else 0

def weights (R : Mat n) : Mat n := diagonal (fun i => (R i i)⁻¹)

def Banded (k : ℕ) (A : Mat n) : Prop :=
  ∀ i j, ¬ (i.val ≤ j.val + k ∧ j.val ≤ i.val + k) → A i j = 0

def Matches (k : ℕ) (X Y : Mat n) : Prop :=
  ∀ i j, i.val ≤ j.val + k → j.val ≤ i.val + k → X i j = Y i j

def Solves (k : ℕ) (μ : ℝ) (X G : Mat n) : Prop :=
  G.IsHermitian ∧ Banded k G ∧ IsUnit (G + μ • (1 : Mat n)) ∧
    Matches k X (G + μ • (1 : Mat n))⁻¹

/-- 对任意阶数和带宽，给出唯一的 Hermitian 带状解及存在半正定解的充要条件。 -/
theorem main : ∀ (n k : ℕ) (G₁ : Mat n) (lam μ : ℝ),
    G₁.PosSemidef → 0 < lam → 0 < μ →
    let X := (G₁ + lam • (1 : Mat n))⁻¹
    let R := rowsX k X
    (∀ G₂ : Mat n, Solves k μ X G₂ ↔ G₂ = Rᴴ * weights R * R - μ • (1 : Mat n)) ∧
    ((∃ G₂ : Mat n, Solves k μ X G₂ ∧ G₂.PosSemidef) ↔
      ∀ v : Fin n → ℂ, μ • (star v ⬝ᵥ v) ≤
        star (R *ᵥ v) ⬝ᵥ (weights R *ᵥ (R *ᵥ v))) := by sorry

end

end OMA.S_mo_145852_c2
