-- corrects: mo-123034
import Mathlib

/-!
# Visualizing a graph in three dimensions
https://mathoverflow.net/questions/123034/visualizing-a-graph

Use metric multidimensional scaling (MDS). Split the input at infinite
distances and use shortest-path distances within each component. A finite
metric space represents one such distance matrix, allowing arbitrary
positive edge lengths. There is no size or valency restriction.

One software route, for a finite component distance array D, is
`from sklearn.manifold import smacof` followed by
`xyz, stress = smacof(D, n_components=3, metric=True)`.
Plot the rows as points and join the original edges. The numerical method
can find a local minimum. The theorem concerns the ideal global target
of this procedure, without claiming that a run finds it. Counting ordered
pairs doubles the usual raw stress and leaves its minimizers unchanged.
-/

namespace OMA.S_mo_123034_c2

abbrev Point3 := EuclideanSpace ℝ (Fin 3)

noncomputable def stress {V : Type} [Fintype V] [MetricSpace V] (p : V → Point3) : ℝ :=
  ∑ i, ∑ j, (dist (p i) (p j) - dist i j) ^ 2

theorem main :
    ∀ (Component : Type) [Fintype Component] (V : Component → Type)
      [∀ c, Fintype (V c)] [∀ c, MetricSpace (V c)],
      ∃ draw : (c : Component) → V c → Point3,
        ∀ c, Function.Injective (draw c) ∧
          ∀ q : V c → Point3, stress (draw c) ≤ stress q := by
  sorry

end OMA.S_mo_123034_c2
