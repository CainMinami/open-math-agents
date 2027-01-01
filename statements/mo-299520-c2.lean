-- corrects: mo-299520
import Mathlib

/-!
MathOverflow 299520. A comparison principle, a global damping-dependent
bound, and failure of any finite data-only bound in general.
-/
open Set
namespace OMA.S_mo_299520_c2

noncomputable def D (k : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in 0..t, Real.exp (-(k * (t - u))) * f u

noncomputable def J (k : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  D k (fun u => f u * D k f u)

def Data (T : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, 0 ≤ f t

def Subsolution (T C k : ℝ) (a p : ℝ → ℝ) : Prop :=
  Data T p ∧ ∀ t ∈ Icc 0 T, p t ≤ a t + C * J k p t

theorem main :
    (∀ (T C k : ℝ) (a p : ℝ → ℝ), 0 ≤ T → 0 < C → 0 < k →
      Data T a → Subsolution T C k a p →
      (∀ b : ℝ → ℝ, Data T b → (∀ t ∈ Icc 0 T, a t + C * J k b t < b t) →
        ∀ t ∈ Icc 0 T, p t < b t) ∧
      (∀ B : ℝ, 0 < B → (∀ t ∈ Icc 0 T, a t + C * (B / k)^2 ≤ B) →
        ∀ t ∈ Icc 0 T, p t ≤ a t + C * (B / k)^2 * (1 - Real.exp (-(k*t))))) ∧
    (∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ R : ℝ, ∃ p : ℝ → ℝ,
      Subsolution 1 C 1 (fun _ => M) p ∧ R < p 1) := by
  sorry

end OMA.S_mo_299520_c2
