-- corrects: mo-148821
import Mathlib

/-!
MathOverflow 148821, https://mathoverflow.net/questions/148821

A finite simple graph is a set of two-element vertex sets. Each round
is a matching and meets every remaining edge, including its own edges.
The comparison holds for every b-matching, hence also a maximum one.
The guaranteed fraction is 1/2 for b = 1, 2 and b/(3b-2) thereafter,
so stays above 1/3. No optimality of this bound is asserted.
-/
namespace OMA.S_mo_148821_c2

abbrev Edges (n : ℕ) := Finset (Finset (Fin n))

def deg {n : ℕ} (E : Edges n) (v : Fin n) : ℕ :=
  (E.filter fun e => v ∈ e).card

def legal {n b : ℕ} (G : Edges n) (R : Fin b → Edges n) : Prop :=
  (∀ i, R i ⊆ G) ∧ (∀ i v, deg (R i) v ≤ 1) ∧
  (∀ i j, i ≠ j → Disjoint (R i) (R j)) ∧
  ∀ i, ∀ e ∈ G, (∀ j, j < i → e ∉ R j) →
    ∃ f ∈ R i, ∃ v ∈ e, v ∈ f

theorem main : ∀ (n b : ℕ), 0 < b → ∀ (G : Edges n) (R : Fin b → Edges n)
    (O : Edges n), (∀ e ∈ G, e.card = 2) → legal G R →
    O ⊆ G → (∀ v, deg O v ≤ b) →
    b * O.card ≤ (2 * b + (b - 2)) * (Finset.univ.biUnion R).card := by sorry

end OMA.S_mo_148821_c2
