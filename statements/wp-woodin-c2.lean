-- corrects: wp-woodin
import Mathlib

/-!
# Woodin's question on GCH below a strongly compact cardinal

The filter extension characterization of strong compactness quantifies over
proper filters. In Lean this is the hypothesis `F.NeBot`. The class
`CardinalInterFilter F κ` expresses closure under intersections of fewer
than κ sets. Both the extension property and GCH range over one fixed
universe, including types of arbitrarily large cardinality in that universe.

Original question at https://lefttosolve.com/p/wp-woodin
See also Zhixing You, *The generalized continuum hypothesis above a strongly
compact cardinal*, Theorem A, https://arxiv.org/abs/2610.07537.
-/

namespace OMA.S_wp_woodin_c2

/-- Every proper κ-complete filter on any set extends to a κ-complete ultrafilter. -/
def StronglyCompact (κ : Cardinal.{0}) : Prop :=
  Cardinal.aleph0 < κ ∧
    ∀ (α : Type) (F : Filter α), F.NeBot → CardinalInterFilter F κ →
      ∃ U : Ultrafilter α, (U : Filter α) ≤ F ∧ CardinalInterFilter (U : Filter α) κ

theorem main :
    ∀ κ : Cardinal.{0}, StronglyCompact κ →
      (∀ μ : Cardinal.{0}, Cardinal.aleph0 ≤ μ → μ < κ → 2 ^ μ = Order.succ μ) →
      ∀ μ : Cardinal.{0}, Cardinal.aleph0 ≤ μ → 2 ^ μ = Order.succ μ := by
  sorry

end OMA.S_wp_woodin_c2
