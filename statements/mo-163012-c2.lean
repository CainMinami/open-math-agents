-- corrects: mo-163012
import Mathlib

/-!
MathOverflow 163012, neil, https://mathoverflow.net/questions/163012
The two questions ask for existence of an improved dimension-dependent
coefficient, including the shifted doubly stochastic case in the comment.
In dimension one the zero matrix attains the benchmark (S = I, α = 1).
The indexed Hermitian eigenvalues count multiplicities.
-/
namespace OMA.S_mo_163012_c2
open Matrix
abbrev RMat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev CMat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def admissible {n : ℕ} (a : ℝ) (A : RMat n) : Prop :=
  ∃ h : A.IsHermitian, Function.Injective h.eigenvalues ∧
    ∀ i, h.eigenvalues i ∈ Set.Icc (-a) a

def shifted {n : ℕ} (A : RMat n) : Prop :=
  ∃ (S : RMat n) (α : ℝ), α ∈ Set.Icc (0:ℝ) 1 ∧
    (∀ i j, 0 ≤ S i j) ∧ (∀ i, ∑ j, S i j = 1) ∧
    (∀ j, ∑ i, S i j = 1) ∧ A = S - α • 1

noncomputable def pencil {n : ℕ} (A : RMat n) (δ : ℝ) : CMat n :=
  ((δ : ℂ) * Complex.I) • (1 : CMat n) - A.map Complex.ofReal

def improved (n : ℕ) (P : RMat n → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < Real.sqrt n ∧
    ∀ (a : ℝ) (A : RMat n), admissible a A → P A →
    ∀ δ : ℝ, 0 < δ → IsUnit (pencil A δ) ∧
      ∀ i, ∑ j, ‖(pencil A δ)⁻¹ i j‖ ≤ c / δ

theorem main : ∀ n : ℕ, 2 ≤ n →
    improved n (fun _ => True) ∧ improved n shifted := by sorry
end OMA.S_mo_163012_c2
