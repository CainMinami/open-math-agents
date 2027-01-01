import OMAReductions.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2_H2_R1_H2_R1

/-!
Refine H2 at n = 606.
-/

namespace OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2_H2_R1_H2_R1_H2_R1

open MeasureTheory Mandelbrot Metric Set Complex Real

def H1 : Prop :=
  ∀ n : ℕ, 303 < n → n ≤ 606 → volume {c : ℂ | c ∈ frontier (multibrotSet n) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖(fun z : ℂ => z ^ n + c)^[k] 0‖ < ε) ∧
      ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi / ((n : ℝ) - 1) ∧
        c = (‖c‖ : ℂ) * Complex.exp (θ * Complex.I)} = 0

def H2 : Prop :=
  ∀ n : ℕ, 606 < n → volume {c : ℂ | c ∈ frontier (multibrotSet n) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖(fun z : ℂ => z ^ n + c)^[k] 0‖ < ε) ∧
      ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi / ((n : ℝ) - 1) ∧
        c = (‖c‖ : ℂ) * Complex.exp (θ * Complex.I)} = 0

theorem main : H1 → H2 → OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 606
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R2_H2_R1_H2_R1_H2_R1
