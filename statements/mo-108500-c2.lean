-- corrects: mo-108500
import Mathlib

/-!
# 实矩阵对凸包的支撑函数判据

原题由 jo1 提出，见 https://mathoverflow.net/questions/108500 。

用 p 的纤维划分坐标。U 给出公共左标架，V 和 W 的行在每个块上
张成同一右子空间。对每个线性泛函，只需在这样的正交标架和划分上
取各块二维欧氏范数之和的最大值。划分和标架可以随泛函而变。
判据无需求解原来的两组 Gram 方程，也无需引入凸组合的权重。
-/

namespace OMA.S_mo_108500_c2
open Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Pair (n : ℕ) := Mat n × Mat n

def balanced (n : ℕ) : Set (Pair n) :=
  {X | X.1 * X.1ᵀ + X.2 * X.2ᵀ = 1 ∧ X.1ᵀ * X.1 + X.2ᵀ * X.2 = 1}

def frames {n : ℕ} (p : Fin n → Fin n) (U V W : Mat n) : Prop :=
  U * Uᵀ = 1 ∧ V * Vᵀ = 1 ∧ W * Wᵀ = 1 ∧
    ∀ i j, p i ≠ p j → (V * Wᵀ) i j = 0

def blockPart {n : ℕ} (p : Fin n → Fin n) (k : Fin n) (U V : Mat n) : Mat n :=
  U * diagonal (fun i => if p i = k then (1 : ℝ) else 0) * V

noncomputable def score {n : ℕ} (f : Pair n →ₗ[ℝ] ℝ) (p : Fin n → Fin n)
    (U V W : Mat n) : ℝ :=
  ∑ k, Real.sqrt ((f (blockPart p k U V, 0)) ^ 2 + (f (0, blockPart p k U W)) ^ 2)

theorem main : ∀ (n : ℕ) (X : Pair n),
    X ∈ convexHull ℝ (balanced n) ↔
    ∀ f : Pair n →ₗ[ℝ] ℝ, ∃ (p : Fin n → Fin n) (U V W : Mat n),
      frames p U V W ∧ f X ≤ score f p U V W := by
  sorry

end OMA.S_mo_108500_c2
