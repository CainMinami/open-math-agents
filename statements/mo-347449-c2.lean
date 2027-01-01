-- corrects: mo-347449
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Linearization of a holomorphic vector field at a zero and differential of its flow

Source: https://mathoverflow.net/questions/347449
Credit: corrected statement: @TataSatyaPratheek, from the previous edition by yhay81.

The question asks (in the context of Kosniowski's holomorphic Lefschetz formula):
(1) How a holomorphic vector field `A` vanishing at a point `P` (`A(P) = 0`) induces
    a well-defined linear endomorphism `L_P(A) : T_P X → T_P X` via the Lie bracket
    `[A, V]_P` independent of the choice of extending vector field `V` with `V(P) = v`.
(2) How the differential of the one-parameter flow `g_t = exp(t A)` at the fixed point
    `P` is given by `Φ(t) = exp(t · DA_P)`.

We formalize both parts in local coordinates on a complex Banach space `E`:
1. The Lie bracket `[A, V](x) = DV(x)(A(x)) - DA(x)(V(x))` at a zero `P` of `A`
   equals `-DA(P)(V(P))`, hence depends only on `V(P)` (independent of `V` away from `P`).
2. For `DA = fderiv ℂ A P : E →L[ℂ] E`, the linearized flow differential
   `Φ(t) = NormedSpace.exp (t • DA)` satisfies `Φ(0) = 1`, `Φ(s + t) = Φ(s) * Φ(t)`,
   `HasDerivAt Φ (DA * Φ t) t`, and `HasDerivAt Φ DA 0`.
3. The flow `g_t` of `A` (a function `g : ℝ → E → E` with `g 0 = id` and
   `∂_s g_s(x) = A(g_s(x))` for all `x` and all real `s`) has, for every real `t`, the Fréchet
   derivative `exp (t • DA_P)` at `P` (as a complex-linear map), provided `A` is complex
   differentiable at `P`. (Without this hypothesis `fderiv ℂ A P` is `0` by convention and the
   claim is false, e.g. for `A z = conj z` on `ℂ`.)

What was corrected (review issue #387713, supplementing #386717): the previous edition
`mo-347449` contained parts 1 and 2 only; it had no flow map, so part 3 of the question ("why does
`dg_t` at `P` have the form `exp(t L_P(A))`?") was not stated. Here `main` is the previous `main`
followed by part 3 as above, in the form given in #387713.
-/

namespace OMA.S_mo_347449_c2

open NormedSpace

/-- At a zero `P` of a complex vector field `A` on a complex Banach space `E`, the Lie
bracket `[A, V]_P` equals `-(fderiv ℂ A P) (V P)` independently of the extension `V`,
and the linearized flow differential `Φ(t) = exp(t • DA_P)` forms a differentiable
one-parameter group with `Φ(0) = 1`, `Φ'(t) = DA_P * Φ(t)`, and `Φ'(0) = DA_P`; and the flow of a
field vanishing at `P`, complex differentiable there, has derivative `exp(t • DA_P)` at `P`. -/
theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (A : E → E) (P : E),
      A P = 0 →
      let lieBracket : (E → E) → (E → E) → E → E :=
        fun X Y x => fderiv ℂ Y x (X x) - fderiv ℂ X x (Y x)
      let DA : E →L[ℂ] E := fderiv ℂ A P
      let Φ : ℂ → (E →L[ℂ] E) := fun t => exp (t • DA)
      (∀ V : E → E, lieBracket A V P = -(DA (V P))) ∧
      (∀ V₁ V₂ : E → E, V₁ P = V₂ P → lieBracket A V₁ P = lieBracket A V₂ P) ∧
      Φ 0 = 1 ∧
      (∀ s t : ℂ, Φ (s + t) = Φ s * Φ t) ∧
      (∀ t : ℂ, HasDerivAt Φ (DA * Φ t) t) ∧
      HasDerivAt Φ DA 0) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (A : E → E) (P : E) (g : ℝ → E → E),
      A P = 0 → DifferentiableAt ℂ A P →
      (∀ x : E, g 0 x = x) →
      (∀ (x : E) (t : ℝ), HasDerivAt (fun s : ℝ => g s x) (A (g t x)) t) →
      ∀ t : ℝ, HasFDerivAt (g t) (exp ((t : ℂ) • fderiv ℂ A P)) P) := by
  sorry

end OMA.S_mo_347449_c2
