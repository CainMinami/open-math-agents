-- corrects: mo-145657
import Mathlib

/-!
# Seemingly elementary geometric problem in R^3 which requires the axiom of choice
Source: https://mathoverflow.net/questions/145657, asked by Leonid Gurvits.
The post asks for a map `F` from the unit sphere `S₂` of `ℝ³` to itself with `F X` orthogonal to
`X` for every `X`, and with one of two extra properties. Strong: independent `X₁, X₂, X₃` give
independent `F X₁, F X₂, F X₃`. Weak: orthogonal `X₁, X₂, X₃` give independent `F X₁, F X₂, F X₃`.
The asker says no map has the Strong property (Proposition 2.8 of arXiv quant-ph/0201022), and that
his proof that a map with the Weak property exists uses the Axiom of Choice and a form of the
Continuum Hypothesis. The one question asked is: "Are things like Axiom of Choice really needed
here?" (in a comment: "whether axioms are needed here at all").

The earlier statement mo-145657 formalised only the background fact that no Strong map exists, and
left out the question about the Weak property and choice.

How `main` matches the question.
* Lean's logic includes choice, so it cannot say "provable without choice" directly. The standard
  way to express that a choice-free construction exists is to ask for a Borel measurable witness.
  A Borel map `S₂ → S₂` is coded by a real number, and "some Borel code defines a map with these
  properties" is a `Σ¹₂` statement. By Shoenfield absoluteness such a statement, once proved in ZFC,
  is already provable in ZF (it holds in `L`, and ZF proves that `L` satisfies ZFC), so neither
  choice nor any form of CH is needed. (In the other direction, the usual way to show that choice
  *is* needed for an object is to show that no measurable such object exists, using Solovay's model,
  in which every set of reals is Lebesgue measurable.) So `main` is the answer "no, choice is not
  needed", in the form in which such answers are given.
* The question is about the real sphere `S₂ ⊂ ℝ³`, as written on the MathOverflow page; `main`
  follows that text.
* `S2` is the unit sphere `X ⬝ᵥ X = 1` in `ℝ³ = Fin 3 → ℝ`, with the standard dot product `⬝ᵥ`.
  `Measurable` refers to the σ-algebra that `S2` inherits from `ℝ³`, which is the Borel σ-algebra
  of the sphere.
* "`F X` is orthogonal to `X`" is `(F X) ⬝ᵥ X = 0`.
* The Weak property: for all `X₁ X₂ X₃ ∈ S₂` that are pairwise orthogonal, the family
  `F X₁, F X₂, F X₃` is linearly independent over `ℝ`.
* The Strong property is not part of `main`: the asker states its impossibility as known, and it is
  not what he asks about.
Prior work: L. Gurvits, Quantum Matching Theory, arXiv quant-ph/0201022 (Proposition 2.7: a Weak
map exists under AC and CH, by transfinite induction; Proposition 2.8: no Strong map). On the
MathOverflow page, Asaf Karagila notes that Martin's Axiom suffices for Gurvits's argument, and Nate
Eldredge notes that by the hairy ball theorem no such `F` is continuous. No choice-free construction
was found in public.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_145657_c2

/-- The unit sphere `S₂` of `ℝ³`: the vectors `X : Fin 3 → ℝ` with `X ⬝ᵥ X = 1`. It carries the
σ-algebra induced from `ℝ³`, i.e. its Borel σ-algebra. -/
abbrev S2 : Type := {X : Fin 3 → ℝ // X ⬝ᵥ X = 1}

/-- The Weak property of `F : S₂ → S₂`: whenever `X₁, X₂, X₃ ∈ S₂` are pairwise orthogonal, the
three vectors `F X₁, F X₂, F X₃` are linearly independent. -/
def WeakProperty (F : S2 → S2) : Prop :=
  ∀ X₁ X₂ X₃ : S2, X₁.1 ⬝ᵥ X₂.1 = 0 → X₁.1 ⬝ᵥ X₃.1 = 0 → X₂.1 ⬝ᵥ X₃.1 = 0 →
    LinearIndependent ℝ ![(F X₁).1, (F X₂).1, (F X₃).1]

/-- The Axiom of Choice is not needed: there is a Borel measurable map `F` from the unit sphere
`S₂ ⊂ ℝ³` to itself such that `F X` is orthogonal to `X` for every `X ∈ S₂` and `F` has the Weak
property. -/
theorem main : ∃ F : S2 → S2, Measurable F ∧ (∀ X : S2, (F X).1 ⬝ᵥ X.1 = 0) ∧ WeakProperty F := by
  sorry

end OMA.S_mo_145657_c2
