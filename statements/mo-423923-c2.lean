-- corrects: mo-423923
import Mathlib

/-!
MathOverflow 423923, with the signs as printed. We use the weak formulation
linked by the author (423301), with bounded C² test functions vanishing at zero.
The boundary flux in (*) is the right derivative. We ask for the identity
when this trace exists and all three integrals are finite.
-/
namespace OMA.S_mo_423923_c2
open MeasureTheory Set
open scoped ContDiff

def BD (w : ℝ × ℝ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ p, ‖iteratedFDeriv ℝ n w p‖ ≤ C

def Test (φ d dd : ℝ → ℝ) : Prop :=
  φ 0 = 0 ∧ ContinuousOn dd (Ici 0) ∧
  (∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt φ (d x) (Ici 0) x ∧
    HasDerivWithinAt d (dd x) (Ici 0) x) ∧
  ∃ C : ℝ, ∀ x ∈ Ici (0 : ℝ), |φ x| ≤ C ∧ |d x| ≤ C ∧ |dd x| ≤ C

def Weak (b σ u : ℝ × ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  Measurable u ∧ (∀ t : ℝ, 0 ≤ t → u (t,0) = 0 ∧
    (∀ x : ℝ, 0 ≤ x → 0 ≤ u (t,x)) ∧ IntegrableOn (fun x => u (t,x)) (Ioi (0 : ℝ))) ∧
  (∀ x : ℝ, 0 ≤ x → u (0,x) = f x) ∧
  ∀ φ d dd, Test φ d dd → ∀ t : ℝ, 0 ≤ t →
    let L := fun s x => (b (s,x) * d x + σ (s,x)^2 / 2 * dd x) * u (s,x)
    (∀ s ∈ Icc 0 t, IntegrableOn (L s) (Ioi 0)) ∧
    IntervalIntegrable (fun s => ∫ x in Ioi 0, L s x) volume 0 t ∧
    (∫ x in Ioi (0 : ℝ), φ x * (u (t,x) - f x)) =
      ∫ s in (0 : ℝ)..t, ∫ x in Ioi (0 : ℝ), L s x

theorem main : ∀ (b σ u v : ℝ × ℝ → ℝ) (f g : ℝ → ℝ),
    ContDiff ℝ ∞ b → ContDiff ℝ ∞ σ → BD b → BD σ →
    (∃ ε : ℝ, 0 < ε ∧ ∀ p, ε ≤ σ p) →
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    Weak b σ u f → ContDiff ℝ 2 v → (∀ x, v (0,x) = g x) →
    (∀ t x : ℝ, 0 < t → deriv (fun s => v (s,x)) t -
      b (t,x) * deriv (fun y => v (t,y)) x -
      σ (t,x)^2 / 2 * deriv (deriv (fun y => v (t,y))) x = 0) →
    ∀ (T : ℝ) (q : ℝ → ℝ), 0 < T →
    (∀ t ∈ Ioo 0 T, HasDerivWithinAt (fun x => σ (t,x)^2 * u (t,x)) (q t) (Ici 0) 0) →
    IntegrableOn (fun x => u (T,x) * v (T,x)) (Ioi (0 : ℝ)) →
    IntegrableOn (fun x => f x * g x) (Ioi (0 : ℝ)) →
    IntervalIntegrable (fun t => q t * v (t,0) / 2) volume 0 T →
    (∫ x in Ioi (0 : ℝ), u (T,x) * v (T,x)) -
      (∫ x in Ioi (0 : ℝ), f x * g x) + (∫ t in (0 : ℝ)..T, q t * v (t,0) / 2) = 0 := by sorry

end OMA.S_mo_423923_c2
