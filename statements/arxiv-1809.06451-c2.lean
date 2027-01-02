-- corrects: arxiv-1809.06451
import Mathlib

/-!
# The basic lower bound c_2(p, q) ≥ p - q + 1 for Hadwiger-Debrunner numbers in the plane

Source: https://arxiv.org/abs/1809.06451
Credit: @pankajarm; the source is by Chaya Keller and Shakhar Smorodinsky, who prove the much
stronger lower bound c_2(p, q) ≥ p^(1 + Ω(1/q)).

A finite indexed family F of sets has the (p, q) property if among any p members (p distinct
indices) some q have a common point; it is pierced by a finite set P if every member meets P.
This is a partial answer: for all 1 ≤ q ≤ p we exhibit a family of compact convex subsets of the
plane ℝ × ℝ with the (p, q) property that cannot be pierced by p - q points (p - q + 1 distinct
points and q - 1 copies of a segment through them), so c_2(p, q) ≥ p - q + 1. The source's lower
bound and the asymptotic order of c_d(p, q) are not covered.
-/

namespace OMA.S_arxiv_1809_06451_c2

/-- The (p, q) property of an indexed family of sets. -/
def HasPQ {ι E : Type} (F : ι → Set E) (p q : ℕ) : Prop :=
  ∀ S : Finset ι, S.card = p → ∃ T ⊆ S, T.card = q ∧ (⋂ i ∈ T, F i).Nonempty

/-- The family is pierced by at most `c` points. -/
def PiercedBy {ι E : Type} (F : ι → Set E) (c : ℕ) : Prop :=
  ∃ P : Finset E, P.card ≤ c ∧ ∀ i, ∃ x ∈ P, x ∈ F i

theorem main :
    ∀ p q : ℕ, 1 ≤ q → q ≤ p →
      ∃ (n : ℕ) (F : Fin n → Set (ℝ × ℝ)), (∀ i, IsCompact (F i) ∧ Convex ℝ (F i)) ∧
        HasPQ F p q ∧ ¬ PiercedBy F (p - q) := by
  sorry

end OMA.S_arxiv_1809_06451_c2
