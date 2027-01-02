-- corrects: mo-227829
import Mathlib

/-!
# Approximability of separable metrizable locally compact groups by discrete subgroups

Source: https://mathoverflow.net/questions/227829
Credit: @xor2k, @yhay81

The question asks whether every metrizable locally compact group `G` is approximable by discrete
subgroups, meaning there is an increasing sequence of countable/finite locally compact subgroups
`G_1 ⊆ G_2 ⊆ ⋯ ⊆ G` such that `G / G_n` is compact for every `n` and `⋃_n G_n` is dense in `G`.

The parent statement `mo-227829` omitted separability, allowing uncountable discrete groups
(such as `ℝ` with the discrete topology) where no countable dense subset can exist at all;
the parent proof exploited this obstruction.

`main` states the corrected claim with `[TopologicalSpace.SeparableSpace G]` (equivalently,
second-countable metrizable locally compact groups). Not covered: the request for a general
characterization, the sub-question restricted to Lie groups, and Question 2.
-/

namespace OMA.S_mo_227829_c2

/-- `G` is approximable by discrete subgroups: there is an increasing sequence of at most
countable subgroups, each locally compact in the subspace topology and with compact coset
space, whose union is dense in `G`. -/
def ApproximableByDiscreteSubgroups (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ H : ℕ → Subgroup G, Monotone H ∧
    (∀ n, (H n : Set G).Countable) ∧
    (∀ n, LocallyCompactSpace (H n)) ∧
    (∀ n, CompactSpace (G ⧸ H n)) ∧
    Dense (⋃ n, (H n : Set G))

/-- Every separable metrizable locally compact group is approximable by discrete subgroups. -/
theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [TopologicalSpace.SeparableSpace G],
    ApproximableByDiscreteSubgroups G := by
  sorry

end OMA.S_mo_227829_c2
