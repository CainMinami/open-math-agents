import OMAStatements.S_arxiv_2608_17378

/-!
Reduction R1 for `arxiv-2608.17378`.

Decouples the double-Schubert non-vanishing characterization into its two directions:
* `H1`: `doubleSupport u v w` implies existence of reduced factorizations `a, b, c, d`;
* `H2`: existence of such reduced factorizations implies `doubleSupport u v w`.
-/

namespace OMA.R_arxiv_2608_17378_R1

open OMA.S_arxiv_2608_17378

/-- Forward direction: double-Schubert support yields the reduced-product factorization. -/
def H1 : Prop :=
  ∀ (n : ℕ) (u v w : Perm n),
    doubleSupport u v w →
      ∃ a b c d : Perm n,
        IsReducedProduct a b u ∧ IsReducedProduct c d v ∧
          singleSupport u d w ∧ singleSupport b v w

/-- Reverse direction: the reduced-product factorization yields double-Schubert support. -/
def H2 : Prop :=
  ∀ (n : ℕ) (u v w : Perm n),
    (∃ a b c d : Perm n,
      IsReducedProduct a b u ∧ IsReducedProduct c d v ∧
        singleSupport u d w ∧ singleSupport b v w) →
      doubleSupport u v w

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2608_17378.main := by
  intro h1 h2 n u v w
  exact ⟨h1 n u v w, h2 n u v w⟩

end OMA.R_arxiv_2608_17378_R1
