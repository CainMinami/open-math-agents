-- corrects: mo-239685
import Mathlib

/-!
# Lie algebra deformations of a Poisson bracket that come from no star product
https://mathoverflow.net/questions/239685
Credit: @pankajarm

Partial answer to question 2a, negative for the zero Poisson bracket when nothing beyond a Lie
deformation is asked. `A` is any commutative ring, e.g. `C^∞(M)`. A star product is its list of
biadditive coefficients `B k`, `B 0` the product, associative at every order in `ħ`. The normalized
commutator `(f ⋆ g - g ⋆ f)/ħ` has `ħ^k`-coefficient `starComm B (k+1)`.
(1) For every star product the first nonzero coefficient of the commutator is a Poisson bracket: a
derivation in each slot, satisfying Jacobi. (2) For a nonzero derivation (vector field) `X`, the
bracket `w(f,g) = f X(g) - X(f) g` is alternating and satisfies Jacobi, so `ħ w` is a Lie
deformation of the zero bracket by bidifferential operators; but no star product has commutator
`0 + ħ w + O(ħ²)`, whatever its higher terms.
Not covered: nonzero or symplectic Poisson brackets, extra conditions on the deformation that would
exclude `w`, and the classification asked in 2b.
-/

namespace OMA.S_mo_239685_c2

/-- `B` lists the coefficients of an associative formal deformation of the product of `A`. -/
def IsStarProduct {A : Type} [CommRing A] (B : ℕ → A →+ A →+ A) : Prop :=
  (∀ f g, B 0 f g = f * g) ∧
  ∀ (n : ℕ) (f g h : A),
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, B p.1 (B p.2 f g) h =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, B p.1 f (B p.2 g h)

/-- The coefficient of `ħ^k` in `f ⋆ g - g ⋆ f`. -/
def starComm {A : Type} [CommRing A] (B : ℕ → A →+ A →+ A) (k : ℕ) (f g : A) : A :=
  B k f g - B k g f

/-- The bracket `f X(g) - X(f) g` attached to a derivation `X`. -/
def vectorBracket {A : Type} [CommRing A] (X : Derivation ℤ A A) (f g : A) : A :=
  f * X g - X f * g

theorem main : ∀ (A : Type) [CommRing A],
    (∀ (B : ℕ → A →+ A →+ A), IsStarProduct B → ∀ n : ℕ,
      (∀ k < n, ∀ f g, starComm B k f g = 0) →
        (∀ f g h, starComm B n (f * g) h = f * starComm B n g h + starComm B n f h * g) ∧
        (∀ f g h, starComm B n h (f * g) = f * starComm B n h g + starComm B n h f * g) ∧
        (∀ f g h, starComm B n (starComm B n f g) h + starComm B n (starComm B n g h) f
          + starComm B n (starComm B n h f) g = 0)) ∧
    (∀ X : Derivation ℤ A A, X ≠ 0 →
      (∀ f, vectorBracket X f f = 0) ∧
      (∀ f g h, vectorBracket X (vectorBracket X f g) h
        + vectorBracket X (vectorBracket X g h) f
        + vectorBracket X (vectorBracket X h f) g = 0) ∧
      ¬ ∃ B : ℕ → A →+ A →+ A, IsStarProduct B ∧
        (∀ f g, starComm B 1 f g = 0) ∧ ∀ f g, starComm B 2 f g = vectorBracket X f g) := by sorry

end OMA.S_mo_239685_c2
