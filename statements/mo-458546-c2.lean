-- corrects: mo-458546
import Mathlib
namespace OMA.S_mo_458546_c2
abbrev Square (n : ℕ) := Fin n × Fin n ≃ Fin (n*n)
def val {n : ℕ} (A : Square n) (i j : Fin n) : ℝ := (A (i,j)).val + (1 : ℝ)
def weight {n : ℕ} (A : Square n) (p : Equiv.Perm (Fin n)) := ∑ i, val A i (p i)

/-- Both ordinary diagonals, all rows and all columns have the magic sum. -/
def Magic {n : ℕ} (A : Square n) : Prop :=
  let s := (n : ℝ) * (n^2 + 1) / 2
  (∀ i, ∑ j, val A i j = s) ∧ (∀ j, ∑ i, val A i j = s) ∧
  (∑ i, val A i i) = s ∧ (∑ i, val A i (Fin.rev i)) = s

/-! https://mathoverflow.net/questions/458546
Uniform bounds for normal magic squares, including pandiagonal ones.
The cell inequalities hold for every tie at either optimum. -/
theorem main : ∀ (n : ℕ) (A : Square n), 1 < n → Magic A →
    ∀ p q : Equiv.Perm (Fin n),
    (∀ r, weight A p ≤ weight A r) → (∀ r, weight A r ≤ weight A q) →
    3 * weight A p ≤ (n : ℝ) * (n^2 + 1) ∧
    2 * (n : ℝ) * (n^2 + 1) ≤ 3 * weight A q ∧
    (∀ i, (n : ℝ) * val A i (p i) + weight A p ≤ (n : ℝ) * (n^2 + 1)) ∧
    (∀ i, (n : ℝ) * (n^2 + 1) ≤ (n : ℝ) * val A i (q i) + weight A q) ∧
    (∃ i, 3 * val A i (p i) ≤ (n : ℝ)^2 + 1) ∧
    (∃ i, 2 * ((n : ℝ)^2 + 1) ≤ 3 * val A i (q i)) := by sorry
end OMA.S_mo_458546_c2
