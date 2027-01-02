-- corrects: mo-424366
import Mathlib

/-!
# Minimal vertex count for a `K₄` or an `n`-vertex triangle-free induced subgraph

Source: https://mathoverflow.net/questions/424366

The MathOverflow question asks for the minimal `m(n)` such that every simple graph on `m`
vertices contains either a complete subgraph `K₄` or an `n`-vertex induced subgraph without
triangles, and explicitly asks whether the quadratic upper bound `2n²` is tight.

We formalize `HasK4OrTriFree m n`, define the minimal threshold `minimalM n := sInf {m | HasK4OrTriFree m n}`,
and state that `minimalM n` always exists (attains the property) and is strictly subquadratic:
`minimalM n / n² → 0` as `n → ∞`, proving that no quadratic upper bound is tight.
-/

namespace OMA.S_mo_424366_c2

/-- Every simple graph on `m` vertices contains either a `K₄` or an `n`-vertex
triangle-free induced subgraph. -/
def HasK4OrTriFree (m n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin m),
    (∃ s : Finset (Fin m), s.card = 4 ∧ G.IsClique (s : Set (Fin m))) ∨
    (∃ t : Finset (Fin m), t.card = n ∧
      ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c))

/-- The minimal `m(n)` such that every graph on `m(n)` vertices contains either a `K₄`
or an `n`-vertex triangle-free induced subgraph. -/
noncomputable def minimalM (n : ℕ) : ℕ :=
  sInf {m : ℕ | HasK4OrTriFree m n}

/-- For every `n`, the minimal threshold `minimalM n` satisfies `HasK4OrTriFree (minimalM n) n`,
and the quadratic upper bound is not tight: `minimalM n / n² → 0` as `n → ∞`. -/
theorem main :
    (∀ n : ℕ, HasK4OrTriFree (minimalM n) n) ∧
    Filter.Tendsto (fun n : ℕ => (minimalM n : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_424366_c2
