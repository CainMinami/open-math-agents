-- corrects: mo-99180
import Mathlib

/-!
# The ergodic theorem and Lorentz norms, with the right constant

Source: https://mathoverflow.net/questions/99180 (asked by Scott Armstrong on 2012-06-09).
Credit: @pankajarm

## The question, word for word

> Let $\Omega$ be a probability space, and $\{ \tau \}_{y\in \mathbb R^d}$ an ergodic group of measure-preserving transformations, $\tau_y:\Omega \to \Omega$.
>
> The ergodic theorem says that if $f \in L^1(\Omega)$, and we define $\hat f:\mathbb R^d\times\Omega \to \mathbb R$ by $\hat f(y,\omega):= f(\tau_y\omega)$, then
> $$\lim_{R\to \infty} |B_R|^{-1} \int_{B_R} \hat f(y,\omega) \, dy = \mathbb E[f],$$
> at least almost surely in $\omega$.
>
> In particular, for any $p\geq 1$, the quantity $\| \hat f \|_{L^p(B_R)}$, for large $R$ and up to a scaling factor, should be approximately $\| f \|_{L^p(\Omega)}$.
>
> My question is this: can we say the same thing about Lorentz norms?
>
> Let me define the Lorentz norm $\| \cdot \|_{L^{d,1}}$, which is the particular one I care about. Let $(X,\mu)$ be a measure space, and say $\mu(X) < \infty$. Then for $f:X\to\mathbb R$ we define
> $$\| f \|_{L^{d,1}(\Omega)} := d \int_0^\infty \mu \left( \{ x\in X: |f(x)| \geq t \} \right)^{1/d} \ dt$$
>
> What I think should be true:
> $$\lim_{R\to \infty} R^{-1} \| \hat f \|_{L^{d,1}(B_R)} = c_d \| f \|_{L^{d,1}(\Omega)},$$
> where $c_d = |B_1|$, the volume of the unit ball in $\mathbb R^d$.
>
> An attempt at the proof: check that
> $$R^{-1} \| \hat f \|_{L^{d,1}(B_R)}  = |B_1| d \int_0^\infty \left( |B_R|^{-1} \int_{B_R} I_{\{|f|\geq t \}}(\tau_y\omega) \ dy \right)^{1/d} \ dt.$$
> Here $I_E$ is the indicator function of the event $E$.
>
> Okay, now notice that the integrand converges to $\mathbb P[f \geq t]^{1/d}$, again by the ergodic theorem. So if we could pass to limits under the integral, we'd be done! Unfortunately, I don't know how to do this.
>
> Is there a simple trick that I am missing? Or do I have to revisit the proof of the ergodic theorem and work from scratch?

## What is stated

The answer is yes, with the constant `c_d = |B_1|^(1/d)`. The factor taken out of
`|B_R|^(1/d) = |B_1|^(1/d) R` in the displayed attempt is `|B_1|^(1/d)`, not `|B_1|`; the
function `f = 1` shows this at once. The two values agree for `d = 1`.

For every `d ≥ 1`, every probability space `(Ω, μ)` and every ergodic action of `ℝ^d` on `Ω` by
measure-preserving maps, `main` states two facts.

1. For every almost everywhere measurable `f : Ω → ℝ` and almost every `ω`, as the real radius
   `R` tends to infinity, `R⁻¹ ‖f̂(·, ω)‖_{L^{d,1}(B_R)}` tends to
   `|B_1|^(1/d) ‖f‖_{L^{d,1}(Ω)}`.
2. No other constant is possible: in each such system, if the limit relation holds with a
   constant `c` for the function `f = 1`, then `c = |B_1|^(1/d)`.

Conventions and scope.

- `ℝ^d` is `EuclideanSpace ℝ (Fin d)` with Lebesgue measure, `B_R` is the open ball of radius `R`
  centred at `0`, and `τ_y ω` is written `y +ᵥ ω`. The group law of `τ` is the `AddAction`
  structure.
- `lorentzNorm d ν g` is the functional of the question for a measure `ν` and a real function
  `g`, with values in `[0, ∞]`. The norm on `B_R` uses Lebesgue measure restricted to `B_R`.
- No finiteness of `‖f‖_{L^{d,1}(Ω)}` is assumed. When it is finite, clause 1 is the convergence
  asked for, to a finite limit. When it is infinite, clause 1 says that the left side tends to
  infinity. The exceptional null set may depend on `f`.
- Ergodic means Mathlib's `ErgodicVAdd`: a measurable set `A` such that, for every `y`, the sets
  `τ_y⁻¹ A` and `A` agree up to a null set, is null or conull.
- The map `(y, ω) ↦ τ_y ω` is assumed measurable on the product. The question leaves this
  implicit; it is needed for the integrals over `B_R` to make sense and for Fubini.
- Only the exponent pair `(d, 1)` of the question is treated, with the same `d` as the dimension
  of the group. Other Lorentz norms, and convergence in mean, are not covered.

## How it is settled

The idea is Terry Tao's, in a comment on the question (2012-06-09): "The Hardy-Littlewood maximal
operator is bounded on every $L^p$ space for $p>1$, so is also bounded on Lorentz spaces such as
$L^{d,1}$ by Marcinkiewicz interpolation. This should be enough to get the type of convergence you
want by a limiting argument (cf. the proof of the pointwise ergodic theorem assuming the maximal
ergodic theorem)." The formula for the norm on `B_R` as an integral over the levels `t`, up to the
constant, and the convergence of the integrand for each `t` are in the question itself.

The proof carries this out. Mathlib has no pointwise ergodic theorem, so it is proved here as
well and is not assumed.

- Maximal inequality: Vitali's covering lemma in `ℝ^d` on a single orbit, then integration over
  `Ω` (transference), gives the weak type `(1, 1)` bound for the ball averages (Wiener).
- Pointwise ergodic theorem for real radii (Wiener): for bounded functions, differences
  `1_A ∘ τ_z - 1_A` have averages tending to zero, by ergodicity their span is dense in the mean
  zero part of `L²`, and the maximal inequality passes to the closure; truncation gives `L¹`.
- Levels: applied to the events `{|f| ≥ q}` with `q` rational, and by monotonicity in `t`, this
  gives for almost every `ω` convergence of the integrand at every continuity point `t` of the
  distribution function of `|f|`, hence at almost every `t`.
- Passage to the limit: for `d ≥ 2` and finite norm, the `1/d`-th power of the maximal function
  of `1_{|f| ≥ t}` is an integrable majorant in `t` for almost every `ω`, because the weak type
  bound gives `E[(M 1_A)^(1/d)] ≤ C P(A)^(1/d)` (Kolmogorov's inequality, used here in place of
  the interpolation in the comment). For `d = 1` the claim is the ergodic theorem for `|f|`. For
  infinite norm Fatou's lemma is enough.

These steps are standard. What is new here is the formal statement and the Lean proof, which was
written with Claude.

## Earlier work

- The question has no posted answer; Tao's comment above is the only comment.
- The former edition `statements/mo-99180.lean` keeps the constant `|B_1|` of the question, as its
  docstring says. It was refuted (the site credits bufoproover, pull request 187814). According to
  the review below, the refutation takes `d = 2`, a one-point space and `f = 1`, so it only
  concerns the constant and says nothing on the convergence.
- The defect was reported in community review issue 265165 by CydeWeys (confirmed by Cameron-Lyons
  and Qwert-ly), as recorded in the review data of the site; it points out that the factor should
  be `|B_1|^(1/d)`. The comments under that issue were not available to us. The site's own text of
  the problem also notes that `f = 1` forces `|B_1|^(1/d)`.
- The definition `lorentzNorm` and the way the action is stated are taken from the former edition.
-/

namespace OMA.S_mo_99180_c2

open MeasureTheory Filter
open scoped ENNReal

/-- The Lorentz norm of the question: `d` times the integral over `t ≥ 0` of
`ν {x | |g x| ≥ t} ^ (1/d)`, with values in `[0, ∞]`. -/
noncomputable def lorentzNorm (d : ℕ) {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (g : X → ℝ) : ℝ≥0∞ :=
  (d : ℝ≥0∞) *
    (∫⁻ t in Set.Ici (0 : ℝ), (ν {x | t ≤ |g x|}) ^ (1 / (d : ℝ)))

/-- The quantity `R⁻¹ ‖f̂(·, ω)‖_{L^{d,1}(B_R)}`, where `f̂(y, ω) = f (τ_y ω)`. -/
noncomputable def scaledNorm (d : ℕ) {Ω : Type*} [AddAction (EuclideanSpace ℝ (Fin d)) Ω]
    (f : Ω → ℝ) (ω : Ω) (R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal R⁻¹ *
    lorentzNorm d (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R))
      (fun y => f (y +ᵥ ω))

/-- The constant `|B_1|^(1/d)`, where `|B_1|` is the volume of the unit ball of `ℝ^d`. -/
noncomputable def ballConst (d : ℕ) : ℝ≥0∞ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (1 / (d : ℝ))

theorem main :
    ∀ (d : ℕ), 0 < d →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      [AddAction (EuclideanSpace ℝ (Fin d)) Ω],
      Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω => p.1 +ᵥ p.2) →
      (∀ y : EuclideanSpace ℝ (Fin d), MeasurePreserving (fun ω : Ω => y +ᵥ ω) μ μ) →
      ErgodicVAdd (EuclideanSpace ℝ (Fin d)) Ω μ →
      (∀ f : Ω → ℝ, AEMeasurable f μ →
        ∀ᵐ ω ∂μ, Tendsto (scaledNorm d f ω) atTop
          (nhds (ballConst d * lorentzNorm d μ f))) ∧
      (∀ c : ℝ≥0∞,
        (∀ᵐ ω ∂μ, Tendsto (scaledNorm d (fun _ : Ω => (1 : ℝ)) ω) atTop
          (nhds (c * lorentzNorm d μ (fun _ : Ω => (1 : ℝ))))) →
        c = ballConst d) := by
  sorry

end OMA.S_mo_99180_c2
