-- corrects: mo-179372
import Mathlib

/-!
MathOverflow 179372, Charles Y. Zheng. 窗口坐标从零开始，坐标 i 表示正整数 i+1。
每个窗口给出误差至多 max D / N 的双侧估计。
-/
namespace OMA.S_mo_179372_c2

def Hits (k : ℕ) (D : Finset ℕ) (H : Set ℕ) : Prop :=
  ∀ a : ℕ, 0 < a → ∀ d ∈ D, ∃ j < k, a + j * d ∈ H

noncomputable def count (H : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun i => i + 1 ∈ H).card

def densities (k : ℕ) (D : Finset ℕ) : Set ℝ :=
  {x | ∃ H, Hits k D H ∧ Filter.Tendsto (fun n : ℕ => (count H n : ℝ) / n)
    Filter.atTop (nhds x)}

def Covers (k : ℕ) (D : Finset ℕ) (N : ℕ) (R : Finset ℕ) : Prop :=
  R ⊆ Finset.range N ∧ ∀ a : ℕ, ∀ d ∈ D, a + (k-1)*d < N →
    ∃ j < k, a + j*d ∈ R

theorem main : ∀ (k : ℕ) (D : Finset ℕ), 0 < k → ∀ hD : D.Nonempty,
    (∀ d ∈ D, 0 < d) →
    1 / (k : ℝ) ≤ sInf (densities k D) ∧
    sInf (densities k D) ≤ ((D.sup id : ℕ) : ℝ) /
      (((k-1 : ℕ) : ℝ) * D.min' hD + D.sup id) ∧
    ∀ N : ℕ, 0 < N →
    ∃ b : ℕ, IsLeast {c | ∃ R, Covers k D N R ∧ R.card = c} b ∧
      (b : ℝ) / N ≤ sInf (densities k D) ∧
      sInf (densities k D) ≤ ((b : ℝ) + D.sup id) / ((N : ℝ) + D.sup id) := by sorry

end OMA.S_mo_179372_c2
