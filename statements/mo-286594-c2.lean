-- corrects: mo-286594
import Mathlib

/-!
原题 https://mathoverflow.net/questions/286594
给定指数规模和最小距离可行时，是否总能在相同参数下实现严格小于 4αn 的直径？
-/

namespace OMA.S_mo_286594_c2

abbrev Cube (n : ℕ) := Fin n → Bool

def diameter {n : ℕ} (A : Finset (Cube n)) : ℕ :=
  A.sup fun x => A.sup fun y => hammingDist x y

def code {n : ℕ} (α β : ℝ) (A : Finset (Cube n)) : Prop :=
  (2 : ℝ) ^ (β * n) ≤ A.card ∧
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → α * n ≤ (hammingDist x y : ℝ)

theorem main : ∀ (n : ℕ), 0 < n → ∀ (α β : ℝ), 0 < α → α < 1 → 0 < β →
    (∃ A : Finset (Cube n), code α β A) →
    ∃ B : Finset (Cube n), code α β B ∧ (diameter B : ℝ) < 4 * α * n := by sorry

end OMA.S_mo_286594_c2
