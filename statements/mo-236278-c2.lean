-- corrects: mo-236278
import Mathlib

/-!
MathOverflow 236278. We take the standard Hilbert sequence space ℓ².
For the analytic vector field f(x) = x, row n comes from the derivative
of x^(n+1) along f. The operator has its maximal ℓ² domain.
The generator graph uses the strong right derivative at zero.
-/
namespace OMA.S_mo_236278_c2

abbrev E := lp (fun _ : ℕ => ℝ) 2

def carleman (u v : E) : Prop :=
  ∀ n : ℕ, v n = ((n : ℝ) + 1) * u n

def Generates (T : ℝ → E →L[ℝ] E) : Prop :=
  (∀ u, T 0 u = u) ∧
  (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ u, T (s + t) u = T s (T t u)) ∧
  (∀ u, ContinuousOn (fun t => T t u) (Set.Ici 0)) ∧
  (∀ u v, carleman u v ↔ HasDerivWithinAt (fun t => T t u) v (Set.Ici 0) 0)

theorem main :
    AnalyticOnNhd ℝ (fun x : ℝ => x) Set.univ ∧
    (∀ (n : ℕ) (x : ℝ), deriv (fun y : ℝ => y ^ (n + 1)) x * x =
      ((n : ℝ) + 1) * x ^ (n + 1)) ∧
    ¬ ∃ T : ℝ → E →L[ℝ] E, Generates T := by sorry

end OMA.S_mo_236278_c2
