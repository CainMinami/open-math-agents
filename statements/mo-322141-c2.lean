-- corrects: mo-322141
import Mathlib

/-!
MathOverflow 322141. We interpret closed form for an optimizer in the classical
algebraic sense of arithmetic and arbitrary radicals, allowing complex intermediate
values. A single rational input excludes even a choice among several such formulas.
The obstruction concerns the optimizing vector, not the optimal value.
-/
namespace OMA.S_mo_322141_c2

noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def sphere (n : ℕ) : Set (Vec n) := {x | ∑ i, (x i)^2 = 1}

def form {n : ℕ} (A : Mat n) (x : Vec n) : ℝ :=
  ∑ i, ∑ j, x i * A i j * x j

def quartic {n m : ℕ} (M : Fin m → Mat n) (x : Vec n) : ℝ :=
  ∑ k, (form (M k) x)^2

def optimizer {n m : ℕ} (M : Fin m → Mat n) (x : Vec n) : Prop :=
  x ∈ sphere n ∧ ∀ y ∈ sphere n, quartic M y ≤ quartic M x

theorem main :
    (∀ n : ℕ, 0 < n → ¬ Convex ℝ (sphere n)) ∧
    ∃ (m : ℕ) (M : Fin m → Mat 4), 0 < m ∧
      (∀ k i j, ∃ r : ℚ, M k i j = ↑r) ∧
      (∀ k, ∃ y, form (M k) y < 0) ∧
      (∃ x, optimizer M x) ∧
      ∀ x, optimizer M x → ∃ i, (x i : ℂ) ∉ solvableByRad ℚ ℂ := by sorry

end

end OMA.S_mo_322141_c2
