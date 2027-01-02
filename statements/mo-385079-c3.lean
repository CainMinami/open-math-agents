-- corrects: mo-385079-c2
import Mathlib

/-!
# Strengthening of Freiman's theorem

Source: https://mathoverflow.net/questions/385079

The source fixes an abelian group before asking for the bound on structure.
This correction to `mo-385079-c2` places the group before `C`, `ε`, and `d`
and includes groups with torsion. Each piece is a pure generalized arithmetic
progression with positive lengths. The union has at most `d` pieces, so the
empty set is the union of zero pieces.
-/

namespace OMA.S_mo_385079_c3

/-- `X` is a `d`-dimensional generalized arithmetic progression in `G`:
`{v₀ + ∑_{i < d} m_i • v_i : 0 ≤ m_i < N_i}` with `N_i ≥ 1`. No properness is assumed. -/
def IsGAP {G : Type} [AddCommGroup G] (d : ℕ) (X : Set G) : Prop :=
  ∃ (v₀ : G) (v : Fin d → G) (N : Fin d → ℕ),
    (∀ i, 1 ≤ N i) ∧
    X = {x | ∃ m : Fin d → ℕ, (∀ i, m i < N i) ∧ x = v₀ + ∑ i, m i • v i}

/-- `X` is `d`-structured: a union of at most `d` generalized arithmetic progressions
of dimension `d`. -/
def IsStructured {G : Type} [AddCommGroup G] (d : ℕ) (X : Set G) : Prop :=
  ∃ (k : ℕ) (_ : k ≤ d) (P : Fin k → Set G),
    (∀ j, IsGAP d (P j)) ∧ X = ⋃ j, P j

theorem main : ∀ (G : Type) [AddCommGroup G] [DecidableEq G],
    ∀ C ε : ℝ, 0 < C → 0 < ε → ∃ d : ℕ,
      ∀ A B : Finset G, A.card = B.card →
        ((Finset.image₂ (· + ·) A B).card : ℝ) ≤ C * (A.card : ℝ) →
        ∃ A' B' : Finset G, A ⊆ A' ∧ B ⊆ B' ∧ IsStructured d (A' : Set G) ∧
          IsStructured d (B' : Set G) ∧
          ((Finset.image₂ (· + ·) A' B').card : ℝ) ≤ (C + ε) * (A.card : ℝ) := by
  sorry

end OMA.S_mo_385079_c3
