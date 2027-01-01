-- corrects: mo-355549
import Mathlib

/-! 对任意光滑系数的有限可行性判据。每个测试只读取有限多个有限维
导数变量，未读取的分量可填零。所有有限测试共用同一组界和微分余项尺度。
来源 https://mathoverflow.net/questions/355549 -/
noncomputable section
open scoped ContDiff
namespace OMA.S_mo_355549_c2

abbrev E := Fin 3 → ℝ
abbrev J (n : ℕ) := E [×n]→L[ℝ] ℝ
abbrev Data := ∀ n : ℕ, E → J n
abbrev Test := ℕ × E × E × ℝ

def splitJet (n : ℕ) :=
  continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) ℝ

def passes (F : E → E) (G H : E → ℝ) (δ : ℕ → E → ℝ → ℝ)
    (a : Data) (t : Test) : Prop :=
  let n := t.1
  let x := t.2.1
  let y := t.2.2.1
  let ε := t.2.2.2
  a 1 x (Fin.snoc 0 (F x)) + G x * a 0 x 0 + H x = 0 ∧
    (0 < ε → dist y x < δ n x ε →
      ‖a n y - a n x - splitJet n (a (n+1) x) (y-x)‖ ≤ ε * ‖y-x‖)

def feasible (F : E → E) (G H : E → ℝ) : Prop :=
  ∃ (B : ℕ → E → ℝ) (δ : ℕ → E → ℝ → ℝ),
    (∀ n x ε, 0 < ε → 0 < δ n x ε) ∧
    ∀ s : Finset Test, ∃ a : Data, (∀ n x, ‖a n x‖ ≤ B n x) ∧
      ∀ t ∈ s, passes F G H δ a t

theorem main : ∀ (F : E → E) (G H : E → ℝ),
    ContDiff ℝ ∞ F → ContDiff ℝ ∞ G → ContDiff ℝ ∞ H →
    ((∃ u : E → ℝ, ContDiff ℝ ∞ u ∧
      ∀ x, fderiv ℝ u x (F x) + G x * u x + H x = 0) ↔ feasible F G H) := by sorry

end OMA.S_mo_355549_c2
