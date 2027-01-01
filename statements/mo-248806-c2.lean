-- corrects: mo-248806
import Mathlib

namespace OMA.S_mo_248806_c2

/-!
https://mathoverflow.net/questions/248806

There are n opponents and one focal player. Action k represents the
positive integer k + 1. The player's private draw is independent of the
opponents' joint law, which can in particular be any independent profile.
Payoff is the probability of winning, with no payoff for a tie or no winner.
-/

open scoped ENNReal
noncomputable section

def Wins {n : ℕ} (k : ℕ) (x : Fin n → ℕ) : Prop :=
  (∀ i, x i ≠ k) ∧ ∀ j < k, ¬ ∃! i, x i = j

open Classical in
def score {n : ℕ} (μ : PMF (Fin n → ℕ)) (k : ℕ) : ℝ≥0∞ :=
  ∑' x, if Wins k x then μ x else 0

def payoff {n : ℕ} (μ : PMF (Fin n → ℕ)) (p : PMF ℕ) : ℝ≥0∞ :=
  ∑' k, p k * score μ k

def Best {n : ℕ} (μ : PMF (Fin n → ℕ)) (p : PMF ℕ) : Prop :=
  ∀ q : PMF ℕ, payoff μ q ≤ payoff μ p

/-- Characterization of all optimal distributions given beliefs about the
opponents, and of those optimal knowing only the number of opponents. -/
theorem main :
    ∀ (n : ℕ) (p : PMF ℕ),
      (∀ μ : PMF (Fin n → ℕ), Best μ p ↔
        ∀ k, p k ≠ 0 → ∀ j, score μ j ≤ score μ k) ∧
      ((∀ μ : PMF (Fin n → ℕ), Best μ p) ↔
        n = 0 ∨ (n = 1 ∧ p = PMF.pure 0)) := by
  sorry

end
end OMA.S_mo_248806_c2
