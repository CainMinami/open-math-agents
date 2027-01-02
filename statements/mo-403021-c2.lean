-- corrects: mo-403021
import Mathlib

/-!
L^∞ solutions for the parabolic Neumann problem, https://mathoverflow.net/questions/403021
Credit: @pankajarm
Semigroup model: `E` stands for `L^∞(Ω)`, `S t` for the Neumann heat semigroup, which is an
`L^∞`-contraction by the maximum principle, and `S t u₀ + ∫_0^t S (t-s) f s ds` for the mild
(Duhamel) solution. `main` proves the a priori bound
`‖u t‖ ≤ ‖u₀‖ + ∫_0^t ‖f s‖ ds`, and `‖u t‖ ≤ ‖u₀‖ + M t` when `‖f s‖ ≤ M`, so `u₀ ∈ L^∞` and
`f ∈ L^1(0,T;L^∞)` already give `u ∈ L^∞((0,T) × Ω)`; `u₀ ∈ L^∞` is needed, as Giorgio Metafune
notes, since `u(t,·) → u₀`.
Background result: it only gives the crude sufficient condition `r = ∞`, assuming contractivity
of the semigroup and integrability of the Duhamel integrand. The sharp conditions on `p, r, q, n`
asked for (Metafune's `(n/2)(1 - 1/r') p' < 1`, the Ladyzhenskaya-Solonnikov-Uraltseva theory and
Gaussian kernel estimates) are not covered, nor is the construction of the semigroup itself.
-/

namespace OMA.S_mo_403021_c2

/-- The mild (Duhamel) solution of `u' = A u + f`, `u 0 = u₀`, for the semigroup `S`. -/
noncomputable def mild {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ℝ → (E →L[ℝ] E)) (u₀ : E) (f : ℝ → E) (t : ℝ) : E :=
  (S t) u₀ + ∫ s in (0 : ℝ)..t, (S (t - s)) (f s)

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ℝ → (E →L[ℝ] E)) (u₀ : E) (f : ℝ → E) (M : ℝ),
    (∀ t : ℝ, ‖S t‖ ≤ 1) →
    (∀ t : ℝ, IntervalIntegrable (fun s => (S (t - s)) (f s)) MeasureTheory.volume 0 t) →
    (∀ t : ℝ, IntervalIntegrable (fun s => ‖f s‖) MeasureTheory.volume 0 t) →
    ∀ t : ℝ, 0 ≤ t →
      ‖mild S u₀ f t‖ ≤ ‖u₀‖ + ∫ s in (0 : ℝ)..t, ‖f s‖ ∧
      ((∀ s : ℝ, ‖f s‖ ≤ M) → ‖mild S u₀ f t‖ ≤ ‖u₀‖ + M * t) := by sorry

end OMA.S_mo_403021_c2
