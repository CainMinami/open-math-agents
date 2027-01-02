-- corrects: arxiv-1904.11237
import Mathlib

/-!
# Qualitative counting closed geodesics: the quasimorphism criterion for infinite diameter

Source: https://arxiv.org/abs/1904.11237
Credit: @pankajarm; the question and the quasimorphism method are due to Karlhofer, Kedra,
Marcinkowski and Trost.

The source asks when the word metric on the fundamental group with respect to the elements
represented by closed geodesics has infinite diameter. The generating set is modelled as an
arbitrary subset `S` of a group `G`. This is a background result: `main` proves the criterion
used for infinite diameter, namely if a quasimorphism `φ : G → ℝ` (defect `D`) is bounded on
`S` and unbounded on `G`, then for every `k` some element is not a product of at most `k`
elements of `S`, so the diameter is infinite. Which manifolds admit such a quasimorphism,
and all finite-diameter cases, are not covered.
-/

namespace OMA.S_arxiv_1904_11237_c2

/-- `g` is a product of at most `k` elements of `S`. -/
def WordLengthLE {G : Type} [Group G] (S : Set G) (k : ℕ) (g : G) : Prop :=
  ∃ xs : List G, xs.prod = g ∧ (∀ s ∈ xs, s ∈ S) ∧ xs.length ≤ k

theorem main : ∀ (G : Type) [Group G] (S : Set G) (φ : G → ℝ) (D C : ℝ),
    (∀ a b : G, |φ (a * b) - φ a - φ b| ≤ D) →
    (∀ s ∈ S, |φ s| ≤ C) →
    (∀ M : ℝ, ∃ g : G, M < |φ g|) →
    ∀ k : ℕ, ∃ g : G, ¬ WordLengthLE S k g := by sorry

end OMA.S_arxiv_1904_11237_c2
