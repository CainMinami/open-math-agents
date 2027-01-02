-- corrects: mo-285531
import Mathlib

namespace OMA.S_mo_285531_c2

/-!
For the memory wave equation of https://mathoverflow.net/questions/285531,
use the free wave group on the energy space V × H. The spatial realization
is arbitrary. D is the Laplacian domain with graph norm, i and j are the
inclusions D ↪ V ↪ H, and Δ acts from D to H, possibly unbounded on H.
The generator condition is imposed only on free waves with data in D × V.

For a classical trajectory with velocity v and acceleration a, the change
w = u - ∫ g u yields the augmented evolution
(u,w,v)' = (v, v - g(t)u, Δw) with w(0) = u(0).
The time-dependent perturbation on V × (V × H) is bounded at each time.
We characterize solutions by the corresponding variation of constants
formula in the moving frame S(-t), leaving the kinematic equation u' = v
as a common hypothesis. No evolution for the memory equation is assumed.
-/

theorem main :
    ∀ (D V H : Type)
      [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
      (i : D →L[ℝ] V) (j : V →L[ℝ] H) (Δ : D →L[ℝ] H),
    Function.Injective i → Function.Injective j →
    ∀ S : ℝ → (V × H) →L[ℝ] (V × H),
    (∀ x, S 0 x = x) →
    (∀ r s x, S (r + s) x = S r (S s x)) →
    Continuous (fun p : ℝ × (V × H) => S p.1 p.2) →
    (∀ (d : D) (z : V) (r : ℝ),
      HasDerivAt (fun s => S s (i d, j z)) (S r (z, Δ d)) r) →
    ∀ (g : ℝ → ℝ) (u : ℝ → D) (v : ℝ → V) (a : ℝ → H),
    Continuous g → Continuous u →
    (∀ t ≥ 0, HasDerivAt (fun s => i (u s)) (v t) t) →
    (∀ t ≥ 0, HasDerivAt (fun s => j (v s)) (a t) t) →
    let w := fun t => u t - ∫ s in (0 : ℝ)..t, g s • u s
    (∀ t ≥ 0, a t - Δ (u t) + (∫ s in (0 : ℝ)..t, g s • Δ (u s)) = 0) ↔
    (∀ t ≥ 0, S (-t) (i (w t), j (v t)) =
      (i (u 0), j (v 0)) + ∫ s in (0 : ℝ)..t, S (-s) (-(g s • i (u s)), 0)) := by
  sorry

end OMA.S_mo_285531_c2
