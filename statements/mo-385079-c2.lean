-- corrects: mo-385079
import Mathlib

/-!
MathOverflow 385079, Strengthening of Freiman's theorem.
We ask the coset progression version for arbitrary abelian groups, allowing a
different finite subgroup in each piece. This removes the obstruction from
large finite subgroups of bounded exponent. Lengths may be zero (empty
pieces) or one (unused directions). No properness is imposed.
-/

namespace OMA.S_mo_385079_c2

def IsCosetGAP {G : Type} [AddCommGroup G] (d : ℕ) (X : Set G) : Prop :=
  ∃ (H : AddSubgroup G) (_ : Set.Finite (H : Set G)) (a : G)
    (v : Fin d → G) (N : Fin d → ℕ),
    X = {x | ∃ k : Fin d → ℕ, (∀ i, k i < N i) ∧
      x - (a + ∑ i, k i • v i) ∈ H}

def IsStructured {G : Type} [AddCommGroup G] (d : ℕ) (X : Set G) : Prop :=
  ∃ P : Fin d → Set G, (∀ j, IsCosetGAP d (P j)) ∧ X = ⋃ j, P j

theorem main : ∀ C ε : ℝ, 0 < C → 0 < ε → ∃ d : ℕ, ∀ (G : Type) [AddCommGroup G] [DecidableEq G],
    ∀ A B : Finset G, A.card = B.card →
      ((Finset.image₂ (· + ·) A B).card : ℝ) ≤ C * (A.card : ℝ) →
      ∃ A' B' : Finset G, A ⊆ A' ∧ B ⊆ B' ∧ IsStructured d (A' : Set G) ∧
        IsStructured d (B' : Set G) ∧
        ((Finset.image₂ (· + ·) A' B').card : ℝ) ≤ (C + ε) * (A.card : ℝ) := by
  sorry

end OMA.S_mo_385079_c2
