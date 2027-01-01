-- corrects: mo-41123
import Mathlib

/-!
# Cliques of hyperedges
https://mathoverflow.net/questions/41123/cliques-of-hyperedges

The optimal universal kernel size has order (2r choose r), equivalently
4^r / √r as in the author's update citing Tuza. The two inequalities
give explicit constants. Indices allow repeated edges and infinite cliques.
-/

namespace OMA.S_mo_41123_c2

def Clique {α ι : Type} (r : ℕ) (E : ι → Finset α) : Prop :=
  (∀ i, (E i).card ≤ r) ∧ ∀ i j, i ≠ j → ∃ x, x ∈ E i ∧ x ∈ E j

def Kernel {α ι : Type} (E : ι → Finset α) (S : Finset α) : Prop :=
  ∀ i j, i ≠ j → ∃ x ∈ S, x ∈ E i ∧ x ∈ E j

theorem main :
    (∀ (r : ℕ) (α ι : Type) (E : ι → Finset α), Clique r E →
      ∃ S, Kernel E S ∧ S.card ≤ 2 * r.centralBinom) ∧
    (∀ r : ℕ, 2 ≤ r → ∃ (α ι : Type) (E : ι → Finset α), Clique r E ∧
      ∀ S, Kernel E S → r.centralBinom ≤ 16 * S.card) := by
  sorry

end OMA.S_mo_41123_c2
