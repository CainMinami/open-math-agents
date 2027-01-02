-- corrects: mo-196186
import Mathlib

/-!
# Twisted Poisson summation for primitive Dirichlet characters with an `L¹` singularity at zero

Source: https://mathoverflow.net/questions/196186
MathOverflow 196186 (score 5, 0 answers, 0 comments) asks whether the twisted Poisson
summation formula for a primitive Dirichlet character `χ` of conductor `q`,
`∑_{n ∈ ℤ} χ(n) f(n x / √q) = (A / x) ∑_{m ∈ ℤ} χ̄(m) f̂(m / (x √q))`
(where `A = √q / τ(χ̄)` is the root number of modulus `1` for even `χ`; in general
`A = τ(χ) / √q = χ(-1) √q / τ(χ̄)` under the convention `f̂(w) = ∫ e^(-2πitw) f(t) dt`
and `τ(χ) = ∑_{a mod q} χ(a) e^(2πia/q)`), extends to functions with a singularity at `0`
such as `f(t) = |t|^(-1/2) exp(-t²)`, beyond the standard continuous `O((1 + |t|)^(-1-δ))`
hypothesis on both `f` and `f̂`.

The parent statement `mo-196186` (flagged on 2026-12-13) stated only the untwisted Poisson
summation formula (`χ = 1`, `x = 1`) for continuous functions with `O(|t|^(-b))` decay
for both `f` and `f̂`.

This corrected edition preserves the parent statement verbatim and states:
1. **Parent untwisted Poisson summation verbatim**: `∑' n : ℤ, f n = ∑' n : ℤ, 𝓕 f n`
   for continuous `f` with `f` and `𝓕 f` both `O(|t|^(-b))` (`b > 1`).
2. **Root number properties** for every primitive `χ : DirichletCharacter ℂ q` (`q ≥ 1`):
   `‖rootNumber χ‖ = 1` and `rootNumber χ = χ (-1) * (√q / gaussSum χ⁻¹ ZMod.stdAddChar)`
   (so `rootNumber χ = √q / τ(χ̄)` whenever `χ` is even).
3. **Standard twisted Poisson summation** for every primitive `χ` (`q ≥ 1`), every `x > 0`,
   and every continuous `f : ℝ → ℂ` with both `f` and `𝓕 f` decaying as `O(|t|^(-b))`
   (`b > 1`): `∑' n, χ n * f (n x / √q) = (rootNumber χ / x) * ∑' m, χ⁻¹ m * 𝓕 f (m / (x √q))`.
4. **Singular-at-zero extension** (answering the question): for every primitive `χ` with
   `q ≥ 2`, every `x > 0`, and every `f ∈ L¹(ℝ)` that is differentiable on `ℝ \ {0}`, decays
   as `O(|t|^(-b))` (`b > 1`) at infinity, and satisfies `‖deriv f t‖ ≤ C_r |t|^(-b)` on
   `{|t| ≥ r}` for every `r > 0` (with no decay hypothesis on `𝓕 f`), the left-hand side is
   summable and the symmetric partial sums of the right-hand side converge to it (since
   `χ(0) = 0`, the periodized sum is Lipschitz near `0` and Dini's test + Riemann-Lebesgue
   applies).
5. **Explicit singular family including `|t|^(-1/2) exp(-t²)`**: for all `0 < α < 1`,
   `c > 0`, every primitive `χ` with `q ≥ 2`, and every `x > 0`, the singular function
   `t ↦ |t|^(-α) exp(-c t²)` satisfies the twisted Poisson summation formula via symmetric
   partial sums, and in particular so does `t ↦ |t|^(-1/2) exp(-t²)`.

Not covered: non-symmetric or unconditional convergence of the RHS for singular functions,
the case `q = 1` with a singularity at `0` (where `f(0)` enters the LHS), or singularities
away from `0`.

Credit: @yhay81
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators FourierTransform

namespace OMA.S_mo_196186_c2

/-- The root number `A = τ(χ) / √q` associated with a Dirichlet character `χ` mod `q`,
using `ZMod.stdAddChar` (`a ↦ exp(2πi a / q)`). -/
noncomputable def rootNumber {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ :=
  gaussSum χ ZMod.stdAddChar / (Real.sqrt q : ℂ)

theorem main :
    (∀ (f : ℝ → ℂ), Continuous f → ∀ b : ℝ, 1 < b →
      Asymptotics.IsBigO (Filter.cocompact ℝ) f (fun t : ℝ => |t| ^ (-b)) →
      Asymptotics.IsBigO (Filter.cocompact ℝ) (𝓕 f) (fun t : ℝ => |t| ^ (-b)) →
      ∑' n : ℤ, f n = ∑' n : ℤ, 𝓕 f n) ∧
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ‖rootNumber χ‖ = 1 ∧
      rootNumber χ = χ (-1) * ((Real.sqrt q : ℂ) / gaussSum χ⁻¹ ZMod.stdAddChar)) ∧
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (x : ℝ), 0 < x → ∀ (f : ℝ → ℂ), Continuous f → ∀ b : ℝ, 1 < b →
      Asymptotics.IsBigO (Filter.cocompact ℝ) f (fun t : ℝ => |t| ^ (-b)) →
      Asymptotics.IsBigO (Filter.cocompact ℝ) (𝓕 f) (fun t : ℝ => |t| ^ (-b)) →
      ∑' n : ℤ, χ n * f (n * x / Real.sqrt q) =
        (rootNumber χ / (x : ℂ)) * ∑' m : ℤ, χ⁻¹ m * 𝓕 f (m / (x * Real.sqrt q))) ∧
    (∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (x : ℝ), 0 < x → ∀ (f : ℝ → ℂ),
      Integrable f volume →
      (∀ t : ℝ, t ≠ 0 → DifferentiableAt ℝ f t) →
      (∃ b : ℝ, 1 < b ∧
        Asymptotics.IsBigO (Filter.cocompact ℝ) f (fun t : ℝ => |t| ^ (-b)) ∧
        ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ t : ℝ, r ≤ |t| → ‖deriv f t‖ ≤ C * |t| ^ (-b)) →
      Summable (fun n : ℤ => χ n * f (n * x / Real.sqrt q)) ∧
      Tendsto
        (fun N : ℕ => (rootNumber χ / (x : ℂ)) *
          ∑ m ∈ Finset.Icc (-(N : ℤ)) N, χ⁻¹ m * 𝓕 f (m / (x * Real.sqrt q)))
        atTop (𝓝 (∑' n : ℤ, χ n * f (n * x / Real.sqrt q)))) ∧
    (∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (x α c : ℝ), 0 < x → 0 < α → α < 1 → 0 < c →
      let f : ℝ → ℂ := fun t => ((|t| ^ (-α) * Real.exp (-c * t ^ 2) : ℝ) : ℂ)
      Summable (fun n : ℤ => χ n * f (n * x / Real.sqrt q)) ∧
      Tendsto
        (fun N : ℕ => (rootNumber χ / (x : ℂ)) *
          ∑ m ∈ Finset.Icc (-(N : ℤ)) N, χ⁻¹ m * 𝓕 f (m / (x * Real.sqrt q)))
        atTop (𝓝 (∑' n : ℤ, χ n * f (n * x / Real.sqrt q)))) ∧
    (∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (x : ℝ), 0 < x →
      let f : ℝ → ℂ := fun t => ((|t| ^ (-(1 / 2 : ℝ)) * Real.exp (-t ^ 2) : ℝ) : ℂ)
      Summable (fun n : ℤ => χ n * f (n * x / Real.sqrt q)) ∧
      Tendsto
        (fun N : ℕ => (rootNumber χ / (x : ℂ)) *
          ∑ m ∈ Finset.Icc (-(N : ℤ)) N, χ⁻¹ m * 𝓕 f (m / (x * Real.sqrt q)))
        atTop (𝓝 (∑' n : ℤ, χ n * f (n * x / Real.sqrt q)))) := by
  sorry

end OMA.S_mo_196186_c2
