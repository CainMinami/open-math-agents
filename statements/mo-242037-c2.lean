-- corrects: mo-242037
import Mathlib

/-!
[MathOverflow 242037](https://mathoverflow.net/questions/242037)

要求光滑凸域具有非空边界，使齐次 Dirichlet 条件在实际边界上成立。
原题允许自由选择区域，未要求有界。
-/

namespace OMA.S_mo_242037_c2

open scoped ContDiff

noncomputable def partialDeriv {n : ℕ} (i : Fin n) (u : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  lineDeriv ℝ u x (Pi.single i 1)

noncomputable def laplacian {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, partialDeriv k (partialDeriv k u) x

def HasSmoothBoundary {n : ℕ} (Ω : Set (Fin n → ℝ)) : Prop :=
  ∃ φ : (Fin n → ℝ) → ℝ,
    ContDiff ℝ ∞ φ ∧
    (∀ x, x ∈ Ω ↔ 0 < φ x) ∧
    (∀ x, x ∈ frontier Ω ↔ φ x = 0) ∧
    (∀ x ∈ frontier Ω, fderiv ℝ φ x ≠ 0)

theorem main :
    ∀ (n : ℕ) (i j : Fin n) (C₀ C₁ : ℝ),
      C₀ ≠ 0 → C₁ ≠ 0 → (i = j → C₀ * C₁ < 0) →
      ∃ (Ω : Set (Fin n → ℝ)) (u₀ u₁ : (Fin n → ℝ) → ℝ),
        IsOpen Ω ∧
        Ω.Nonempty ∧
        Convex ℝ Ω ∧
        (frontier Ω).Nonempty ∧
        HasSmoothBoundary Ω ∧
        ContDiff ℝ ∞ u₀ ∧
        ContDiff ℝ ∞ u₁ ∧
        (∃ x ∈ Ω, u₀ x ≠ 0) ∧
        (∃ x ∈ Ω, u₁ x ≠ 0) ∧
        (∀ x ∈ frontier Ω, u₀ x = 0 ∧ u₁ x = 0) ∧
        (∀ x ∈ Ω, laplacian u₁ x = C₁ * partialDeriv i (partialDeriv j u₀) x) ∧
        (∀ x ∈ Ω, laplacian u₀ x = C₀ * u₁ x) := by
  sorry

end OMA.S_mo_242037_c2

