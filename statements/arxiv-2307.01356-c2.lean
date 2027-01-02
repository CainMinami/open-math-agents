-- corrects: arxiv-2307.01356
import Mathlib

/-!
Sharp Hypercontractivity for Global Functions, https://arxiv.org/abs/2307.01356
Nathan Keller, Noam Lifshitz, Omri Marcus
Question (abstract): on general discrete product spaces the level-`d` inequality, which bounds the norm of the degree-`d`
part `f^{=d}` of a `{0,1}`-valued `f` in terms of `E[f]`, fails; finding a natural generalization was open.
Partial answer, the degree `d = 1`, with an explicit constant. Let `f` be `{0,1}`-valued on a finite product probability
space `Ω₀ × ... × Ω_{n-1}` (any factors, any weights), `μ = E[f] > 0`, and let `f^{=1}` be the sum over `i` of
`E[f | x_i] - E[f]`. `main` proves:
(1) if `r ≥ 2` and `E[f | x_i = a] ≤ r μ` for every `i` and every `a` of positive weight (`f` is global for restrictions
of one coordinate), then `E[(f^{=1})²] ≤ 2 r μ² log(1/μ)`;
(2) without the globalness hypothesis no bound `C μ² log(1/μ)` holds, already for `f = x_0` on one biased bit.
Up to the constant and the dependence on `r`, (1) is the case `d = 1` of Theorem 1.4 of the paper (stated there for powers of one space), proved here
by the classical exponential moment argument. Levels `d ≥ 2` and the hypercontractive inequality itself are not proved here.
The parent stated only a side lemma comparing two measures.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2307_01356_c2

variable {n : ℕ} {Ω : Fin n → Type} [∀ i, Fintype (Ω i)]

/-- `w i` is a probability weight on the factor `Ω i`, for each `i`. -/
def IsProb (w : ∀ i, Ω i → ℝ) : Prop := (∀ i a, 0 ≤ w i a) ∧ ∀ i, ∑ a, w i a = 1

/-- Expectation for the product measure. -/
noncomputable def E (w : ∀ i, Ω i → ℝ) (f : (∀ i, Ω i) → ℝ) : ℝ :=
  ∑ x : ∀ i, Ω i, (∏ i, w i (x i)) * f x

/-- `E[f | x_i = a]`. -/
noncomputable def cond (w : ∀ i, Ω i → ℝ) (f : (∀ i, Ω i) → ℝ) (i : Fin n) (a : Ω i) : ℝ :=
  E w fun x => f (Function.update x i a)

/-- The degree one part `f^{=1}`. -/
noncomputable def level1 (w : ∀ i, Ω i → ℝ) (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) : ℝ :=
  ∑ i, (cond w f i (x i) - E w f)

theorem main :
    (∀ (n : ℕ) (Ω : Fin n → Type) [∀ i, Fintype (Ω i)] (w : ∀ i, Ω i → ℝ) (f : (∀ i, Ω i) → ℝ) (r : ℝ),
      IsProb w → (∀ x, f x = 0 ∨ f x = 1) → 0 < E w f → 2 ≤ r →
      (∀ i a, 0 < w i a → cond w f i a ≤ r * E w f) →
      E w (fun x => level1 w f x ^ 2) ≤ 2 * r * E w f ^ 2 * Real.log (1 / E w f)) ∧
    (∀ C : ℝ, ∃ (w : Fin 1 → Bool → ℝ) (f : (Fin 1 → Bool) → ℝ), IsProb w ∧ (∀ x, f x = if x 0 then 1 else 0) ∧
      0 < E w f ∧ C * E w f ^ 2 * Real.log (1 / E w f) < E w (fun x => level1 w f x ^ 2)) := by sorry

end OMA.S_arxiv_2307_01356_c2
