-- corrects: mo-427145
import Mathlib

/-!
Ramsey's infinite principle (MathOverflow 427145).
Excluded middle is explicit so that the proof can be audited independently
of Lean's derivation of classical logic from choice. Infinitude means that
no finite list covers the set. Dependent choice is used on a sequence of
successively thinned sets, with no well-order on the ambient type.
-/

namespace OMA.S_mo_427145_c2

def DependentChoice : Prop :=
  ∀ (X : Type) (R : X → X → Prop), (∀ x, ∃ y, R x y) →
    ∀ x₀, ∃ f : ℕ → X, f 0 = x₀ ∧ ∀ n, R (f n) (f (n+1))

def Large {α : Type} (S : Set α) : Prop :=
  ∀ l : List α, ∃ x, x ∈ S ∧ x ∉ l

/-- A set of exactly n elements, built by adjoining one fresh point at a time. -/
def HasSize {α : Type} : ℕ → Set α → Prop
  | 0, T => T = ∅
  | n+1, T => ∃ x U, HasSize n U ∧ x ∉ U ∧ T = insert x U

theorem main : (∀ P : Prop, P ∨ ¬ P) → DependentChoice →
    ∀ {α : Type} (S : Set α), Large S →
    ∀ r μ : ℕ, 0 < r → 0 < μ →
    ∀ c : {t : Set α // HasSize r t} → Fin μ,
    ∃ (H : Set α) (i : Fin μ), H ⊆ S ∧ Large H ∧
      ∀ t : {t : Set α // HasSize r t}, t.val ⊆ H → c t = i := by
  sorry

end OMA.S_mo_427145_c2
