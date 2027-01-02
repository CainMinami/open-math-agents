-- corrects: mo-476806
import Mathlib

/-!
# An explicit series for the trace-budget supremum

Drew Brady, MathOverflow 476806, https://mathoverflow.net/questions/476806
(CC BY-SA 4.0).

Each term uses two finite power sums. The sampling matrices and their
positive-definiteness and trace tests involve only rational numbers and
can be tabulated independently of P, Q and v. No critical points or
optimizers enter the formula. The cost is high, but the partial sum
through level k has relative error at most 2 / (2^k + 2), even for
a supremum approached only at singular budgets.
-/

namespace OMA.S_mo_476806_c2
open Matrix
noncomputable section

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

def objective (P Q X : Sq n) (v : Vec n) : ℝ :=
  v ⬝ᵥ ((P + X⁻¹)⁻¹ *ᵥ v) + v ⬝ᵥ ((Q + X⁻¹)⁻¹ *ᵥ v)

abbrev Grid (n m : ℕ) := Fin n → Fin n → Fin (2 * (n^2 * m) + 1)

def budget {m : ℕ} (g : Grid n m) : Sq n :=
  ((n : ℝ)^2 * (m + 1))⁻¹ •
    (Matrix.of (fun i j => (g i j : ℝ) - (n : ℝ)^2 * m) + (n : ℝ) • (1 : Sq n))

open Classical in
def sample (P Q : Sq n) (v : Vec n) {m : ℕ} (g : Grid n m) : ℝ :=
  if (budget g).PosDef ∧ (budget g).trace ≤ 1 then objective P Q (budget g) v else 0

def momentRatio (P Q : Sq n) (v : Vec n) (m : ℕ) : ℝ :=
  let p := (m + 2) * Fintype.card (Grid n m)
  (∑ g : Grid n m, sample P Q v g ^ (p + 1)) /
    (∑ g : Grid n m, sample P Q v g ^ p)

def level (P Q : Sq n) (v : Vec n) (k : ℕ) : ℝ :=
  momentRatio P Q v (2^k)

theorem main : ∀ {n : ℕ}, 0 < n → ∀ (P Q : Sq n) (v : Vec n),
    P.PosDef → Q.PosDef → P ≠ Q → v ≠ 0 → v ⬝ᵥ v = 1 →
    let F := sSup {y : ℝ | ∃ X : Sq n, X.PosDef ∧ X.trace ≤ 1 ∧ y = objective P Q X v}
    let a := level P Q v
    F = a 0 + ∑' k : ℕ, (a (k + 1) - a k) ∧
    Summable (fun k : ℕ => a (k + 1) - a k) ∧
    ∀ k : ℕ, a k ≤ F ∧ (2 : ℝ)^k * F ≤ (2^k + 2) * a k := by
  sorry

end
end OMA.S_mo_476806_c2
