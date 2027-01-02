-- corrects: mo-218543
import Mathlib

/-!
Above/below directed graph on cells of arrangement of lines, https://mathoverflow.net/questions/218543
Credit: @pankajarm
This is a partial answer to Q1: it shows that the largest sink weight over `n ≥ 1` lines is between `2^(n-1)` and `n!`;
the exact maximum and Q2 are not covered. The lower bound and its tangent-line arrangement are from Will Brian's answer
(he uses a circle; the proof here uses tangents to a parabola).
The lines are `y = m i * x + b i`. A cell is a sign vector `σ`, with `σ i = true` when the cell is above line `i`,
realised by a point off all lines. `Above y x` says that cell `y` is adjacently above cell `x`: they differ in one line.
`IsWeight w` is the rule of the question: the top cell has weight 1, and every other cell has the sum of the weights of
the cells adjacently above it. `main` proves: such a weight exists for every arrangement; the sink (below all lines)
always has weight at most `n!`; and for every `n ≥ 1` some arrangement with distinct slopes has sink weight `2^(n-1)`.
-/

namespace OMA.S_mo_218543_c2

/-- The sign vector `σ` is realised by a point of the plane. -/
def IsCell {n : ℕ} (m b : Fin n → ℝ) (σ : Fin n → Bool) : Prop :=
  ∃ x y : ℝ, ∀ i, (σ i = true → m i * x + b i < y) ∧ (σ i = false → y < m i * x + b i)

/-- Cell `y` is adjacently above cell `x`. -/
def Above {n : ℕ} (m b : Fin n → ℝ) (y x : Fin n → Bool) : Prop :=
  IsCell m b y ∧ IsCell m b x ∧ ∃ k, y k = true ∧ x k = false ∧ ∀ i, i ≠ k → y i = x i

open Classical in
/-- The weight rule of the question. -/
def IsWeight {n : ℕ} (m b : Fin n → ℝ) (w : (Fin n → Bool) → ℕ) : Prop :=
  w (fun _ => true) = 1 ∧
    ∀ x, IsCell m b x → x ≠ (fun _ => true) → w x = ∑ y with Above m b y x, w y

theorem main :
    (∀ (n : ℕ) (m b : Fin n → ℝ), ∃ w, IsWeight m b w) ∧
    (∀ (n : ℕ) (m b : Fin n → ℝ) (w : (Fin n → Bool) → ℕ), IsWeight m b w →
      w (fun _ => false) ≤ n.factorial) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ m b : Fin n → ℝ, Function.Injective m ∧
      ∀ w : (Fin n → Bool) → ℕ, IsWeight m b w → w (fun _ => false) = 2 ^ (n - 1)) := by sorry

end OMA.S_mo_218543_c2
