-- corrects: mo-253544
import Mathlib

/-!
# Asymptotics of rapidly decaying even cosine integrals and Paley-Wiener strip equivalence

Source: https://mathoverflow.net/questions/253544
MathOverflow 253544 (score 3, 0 answers, 2 comments) asks how to study the large-`A`
asymptotics of `I(A) = ∫_0^∞ cos(A t) g(t) dt` for a smooth even function `g : ℝ → ℂ`
whose derivatives tend to `0` and are integrable on `(0, ∞)`, beyond the `o(A^(-n))` decay
obtained by repeated integration by parts. The question highlights the explicit examples
`g(t) = 1 / (t² + c²)` (`I(A) = (π / (2c)) e^(-c A)`) and `g(t) = e^(-t²)`
(`I(A) = (√π / 2) e^(-A² / 4)`). Two comments point out the Paley-Wiener link between
exponential decay of `I(A)` and analytic continuation of `g` to a horizontal strip
`{|Im z| < c}`.

The parent statement `mo-253544` (flagged on 2026-12-13) stated only the full-line
complex Fourier integral of the Gaussian `e^(-t²)`.

This corrected edition preserves the parent statement verbatim and states:
1. **Parent Gaussian identity verbatim**:
   `∫ t : ℝ, exp (i a t) * exp (-t²) = π^(1/2) * exp (-a² / 4)` for all `a : ℝ`.
2. **Half-line Gaussian cosine example**:
   `∫ t in (0, ∞), cos (A t) * exp (-t²) = (√π / 2) * exp (-A² / 4)` for all `A : ℝ`.
3. **Half-line Lorentzian cosine example**:
   `∫ t in (0, ∞), cos (A t) / (t² + c²) = (π / (2c)) * exp (-c A)` for all `c > 0`, `A ≥ 0`.
4. **Super-polynomial decay `o(A^(-n))`**: for every smooth (`C^∞`) even `g : ℝ → ℂ`
   such that for every `n : ℕ` (including `n = 0`, which is needed since constant functions
   satisfy the `n ≥ 1` conditions), `iteratedDeriv n g → 0` at `+∞` and
   `iteratedDeriv n g ∈ L¹((0, ∞))`, we have `A^n * I(A) → 0` as `A → +∞` for all `n : ℕ`.
5. **Paley-Wiener forward bound** (strip analytic continuation implies exponential decay):
   if `g : ℂ → ℂ` is even, holomorphic on `{|Im z| < c}` (`c > 0`), and on each closed
   substrip `{|Im z| ≤ r}` (`0 < r < c`) satisfies `∫ ‖g(t + i y)‖ dt ≤ M` uniformly and
   vanishes uniformly as `|t| → ∞`, then `‖I(A)‖ ≤ (M / 2) * exp (-r A)` for all `A ≥ 0`.
6. **Paley-Wiener converse** (exponential decay implies strip analytic continuation):
   if `g : ℝ → ℂ` is continuous, even, and in `L¹(ℝ)`, and satisfies
   `‖I(A)‖ ≤ M * exp (-c A)` for all `A ≥ 0` (`c > 0`), then `g` extends to a function
   holomorphic on `{z : ℂ | |z.im| < c}`.

Not covered: exact sub-exponential asymptotics for functions with branch-point
singularities such as `(t² + 1)^(-1/2)` (yielding `K_0(A)`) or functions holomorphic only
on a non-uniform neighborhood of `ℝ`.

Formalization: parent statement AI-generated with Codex, submitted by @Genbox.
Credit: @Genbox (Codex), @yhay81
-/

open MeasureTheory Set Filter Topology

namespace OMA.S_mo_253544_c2

theorem main :
    (∀ (a : ℝ),
      (∫ t : ℝ, Complex.exp (Complex.I * (a : ℂ) * t) * Complex.exp (-(t : ℂ) ^ 2)) =
        (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-(a : ℂ) ^ 2 / 4)) ∧
    (∀ (A : ℝ),
      (∫ t : ℝ in Ioi 0, Real.cos (A * t) * Real.exp (-t ^ 2)) =
        Real.sqrt Real.pi / 2 * Real.exp (-A ^ 2 / 4)) ∧
    (∀ (c : ℝ), 0 < c → ∀ (A : ℝ), 0 ≤ A →
      (∫ t : ℝ in Ioi 0, Real.cos (A * t) / (t ^ 2 + c ^ 2)) =
        Real.pi / (2 * c) * Real.exp (-c * A)) ∧
    (∀ (g : ℝ → ℂ),
      (∀ t : ℝ, g (-t) = g t) →
      ContDiff ℝ (⊤ : ℕ∞) g →
      (∀ n : ℕ, Tendsto (iteratedDeriv n g) atTop (𝓝 0)) →
      (∀ n : ℕ, IntegrableOn (iteratedDeriv n g) (Ioi 0) volume) →
      ∀ n : ℕ,
        Tendsto (fun A : ℝ => (A : ℂ) ^ n * ∫ t : ℝ in Ioi 0, (Real.cos (A * t) : ℂ) * g t)
          atTop (𝓝 0)) ∧
    (∀ (c : ℝ), 0 < c → ∀ (g : ℂ → ℂ),
      (∀ z : ℂ, g (-z) = g z) →
      DifferentiableOn ℂ g {z : ℂ | |z.im| < c} →
      ∀ r : ℝ, 0 < r → r < c → ∀ M : ℝ, 0 ≤ M →
        (∀ y : ℝ, |y| ≤ r →
          Integrable (fun t : ℝ => g ((t : ℂ) + (y : ℂ) * Complex.I)) volume) →
        (∀ y : ℝ, |y| ≤ r →
          ∫ t : ℝ, ‖g ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M) →
        (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
          ∀ t : ℝ, T ≤ |t| → ∀ y : ℝ, |y| ≤ r →
            ‖g ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ε) →
        ∀ A : ℝ, 0 ≤ A →
          ‖∫ t : ℝ in Ioi 0, (Real.cos (A * t) : ℂ) * g (t : ℂ)‖ ≤
            (M / 2) * Real.exp (-r * A)) ∧
    (∀ (c : ℝ), 0 < c → ∀ (g : ℝ → ℂ),
      Continuous g →
      (∀ t : ℝ, g (-t) = g t) →
      Integrable g volume →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ A : ℝ, 0 ≤ A →
        ‖∫ t : ℝ in Ioi 0, (Real.cos (A * t) : ℂ) * g t‖ ≤ M * Real.exp (-c * A)) →
      ∃ G : ℂ → ℂ,
        DifferentiableOn ℂ G {z : ℂ | |z.im| < c} ∧
        (∀ t : ℝ, G (t : ℂ) = g t)) := by
  sorry

end OMA.S_mo_253544_c2
