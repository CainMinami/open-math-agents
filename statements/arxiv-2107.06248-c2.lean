-- corrects: arxiv-2107.06248
import Mathlib

/-!
Abelian sections of the symmetric groups with respect to their index (Luca Sabatini),
https://arxiv.org/abs/2107.06248
Credit: @pankajarm

`BestPossible G` says that the bound `|H/[H,H]| ≤ |G:H|^(α / log log |G:H|)` is attained up to the constant along the
family `G 0, G 1, ...`: for some `c > 0` there are subgroups `H` of members of the family, of arbitrarily large index,
with `|H/[H,H]| ≥ |G:H|^(c / log log |G:H|)`. With this reading the conjecture "best possible for every family of
arbitrarily large finite groups" is false (first part). The second part says exactly what goes wrong among abelian
groups of prime power order: such a family, with orders tending to infinity, is best possible if and only if
infinitely many of its members do not have prime order.
The criterion is for abelian groups of prime power order only; which other families are best possible is not settled.
-/

namespace OMA.S_arxiv_2107_06248_c2

/-- The bound `|H/[H,H]| ≤ |G:H|^(α / log log |G:H|)` is attained, up to the constant in the exponent, by subgroups
of arbitrarily large index in members of the family `G`. -/
def BestPossible (G : ℕ → Type) [∀ n, Group (G n)] : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n, ∃ H : Subgroup (G n), N ≤ H.index ∧ 3 ≤ H.index ∧
    (H.index : ℝ) ^ (c / Real.log (Real.log (H.index : ℝ))) ≤ (Nat.card (Abelianization H) : ℝ)

theorem main :
    (¬ ∀ (G : ℕ → Type) [∀ n, Group (G n)] [∀ n, Finite (G n)],
      Filter.Tendsto (fun n => Nat.card (G n)) Filter.atTop Filter.atTop → BestPossible G) ∧
    ∀ (G : ℕ → Type) [∀ n, CommGroup (G n)] [∀ n, Finite (G n)],
      (∀ n, IsPrimePow (Nat.card (G n))) →
      Filter.Tendsto (fun n => Nat.card (G n)) Filter.atTop Filter.atTop →
      (BestPossible G ↔ ∃ᶠ n in Filter.atTop, ¬ (Nat.card (G n)).Prime) := by sorry

end OMA.S_arxiv_2107_06248_c2
