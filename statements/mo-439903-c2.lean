-- corrects: mo-439903
import Mathlib

/-! Ellerman and Rota, A Measure Theoretic Approach to Logical Quantification
(1978), pp. 243–244. For Boolean inputs the nonzero rectangular pieces
are precisely indicators of inner rectangles. The two unions below take
the supremum of their supports and their one-level sets respectively.
The coefficient ring in the existence assertion records all finite
empirical probabilities simultaneously, including on uncountable domains.
-/

namespace OMA.S_mo_439903_c2
noncomputable section

variable {X R : Type} [CommRing R]

open Classical in
def ind {Y : Type} (A : Set Y) : Y → R := fun y => if y ∈ A then 1 else 0

/-- Integration against a normalized ring-valued finitely additive measure
whose only null event is empty. The event measure is A ↦ L (ind A). -/
def FaithfulMean (L : (X → R) →ₗ[R] R) : Prop :=
  L 1 = 1 ∧ ∀ A : Set X, L (ind A) = 0 ↔ A = ∅

def expect (L : (X → R) →ₗ[R] R) (i : ℕ)
    (f : (ℕ → X) → R) (s : ℕ → X) : R :=
  L (fun x => f (Function.update s i x))

def Finitary (A : Set (ℕ → X)) : Prop :=
  ∃ d : Finset ℕ, ∀ s t : ℕ → X, (∀ j ∈ d, s j = t j) → (s ∈ A ↔ t ∈ A)

def Rectangle (B : Set (ℕ → X)) : Prop :=
  ∃ (d : Finset ℕ) (p : ℕ → Set X), B = {s | ∀ j ∈ d, s j ∈ p j}

def project (L : (X → R) →ₗ[R] R) (i : ℕ) (A : Set (ℕ → X))
    (test : R → Prop) : Set (ℕ → X) :=
  ⋃ (B : Set (ℕ → X)) (_ : Rectangle B) (_ : B ⊆ A),
    {s | test (expect L i (ind B) s)}

abbrev Samples (X : Type) := {d : Finset X // d.Nonempty}

theorem main :
    (∀ (X : Type) [Nonempty X],
      ∃ L : (X → Samples X → ℚ) →ₗ[Samples X → ℚ] (Samples X → ℚ),
        FaithfulMean L ∧ ∀ (f : X → Samples X → ℚ) (d : Samples X),
          L f d = (∑ x ∈ d.val, f x d) / (d.val.card : ℚ)) ∧
    (∀ (X R : Type) [Nonempty X] [CommRing R] [Nontrivial R]
        (L : (X → R) →ₗ[R] R), FaithfulMean L → ∀ i : ℕ,
      (∀ f g : (ℕ → X) → R,
        expect L i f * expect L i g = expect L i (f * expect L i g)) ∧
      (∀ A : Set (ℕ → X), Finitary A →
        project L i A (· ≠ 0) = {s | ∃ x, Function.update s i x ∈ A} ∧
        project L i A (· = 1) = {s | ∀ x, Function.update s i x ∈ A})) := by
  sorry

end
end OMA.S_mo_439903_c2
