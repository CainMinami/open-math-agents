-- corrects: mo-179576
import Mathlib

/-!
# Periodic points are recurrent for noncompact locally compact groups

Source: https://mathoverflow.net/questions/179576
Credit: @yhay81

The question quotes the definitions from *Dynamical systems and semisimple groups: an
introduction* for a topological group `G` acting continuously on a topological space `X`:
* `x` is *periodic* if `G / G_x` is compact, where `G_x` is the stabilizer of `x`;
* `x` is *recurrent* if for each neighborhood `U` of `x` and each compact `K ⊆ G`
  there is `g ∉ K` with `g • x ∈ U`.

The parent statement (`mo-179576`) omitted the noncompactness assumption on `G`, allowing
a trivial 6-line disproof with `G = Circle` and `K = Set.univ`.

This corrected edition states the genuine theorem: for every noncompact locally compact
topological group `G` acting continuously on a topological space `X`, every periodic point
`x : X` is recurrent.

Not covered: the second part of the question concerning syndetic-set formulations.
-/

namespace OMA.S_mo_179576_c2

/-- `x` is periodic: the coset space `G / G_x` of the stabilizer is compact. -/
def IsPeriodicPoint (G : Type) {X : Type} [Group G] [TopologicalSpace G] [MulAction G X]
    (x : X) : Prop :=
  CompactSpace (G ⧸ MulAction.stabilizer G x)

/-- `x` is recurrent: for every neighborhood `U` of `x` and every compact `K ⊆ G` some `g ∉ K`
moves `x` into `U`. -/
def IsRecurrentPoint (G : Type) {X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] (x : X) : Prop :=
  ∀ U ∈ nhds x, ∀ K : Set G, IsCompact K → ∃ g : G, g ∉ K ∧ g • x ∈ U

/-- For a noncompact locally compact topological group `G`, every periodic point is recurrent. -/
theorem main :
    ∀ (G X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (x : X),
      ¬ CompactSpace G → IsPeriodicPoint G x → IsRecurrentPoint G x := by
  sorry

end OMA.S_mo_179576_c2
