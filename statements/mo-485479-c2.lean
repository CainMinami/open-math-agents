-- corrects: mo-485479
import Mathlib

namespace OMA.S_mo_485479_c2

/-!
The plane is ℂ. The real part of the quotient of two unit directions
is the cosine of the ordinary unoriented angle. Only edges must be nonzero.
This applies to every finite graph, in particular to planar graphs.
-/
variable {V : Type}

noncomputable def unitDir (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

noncomputable def turn (q : V → ℂ) (v u w : V) : ℂ :=
  unitDir (q w - q v) / unitDir (q u - q v)

def fiber (G : SimpleGraph V) (p : V → ℂ) : Set (V → ℂ) :=
  {q | (∀ v u, G.Adj v u → q u ≠ q v) ∧
    ∀ v u w, G.Adj v u → G.Adj v w → (turn q v u w).re = (turn p v u w).re}

/-- All parallel redrawings with strictly positive edge multipliers. -/
def cell (G : SimpleGraph V) (r : V → ℂ) : Set (V → ℂ) :=
  {x | ∀ v u, G.Adj v u → ∃ t : ℝ, 0 < t ∧ x u - x v = t • (r u - r v)}

/-- Rotate each connected component independently. Translations and
positive rescalings are already allowed in the parallel cell. -/
def branch (G : SimpleGraph V) (r : V → ℂ) : Set (V → ℂ) :=
  {q | ∃ k : V → ℂ, (∀ v, ‖k v‖ = 1) ∧ (∀ v u, G.Adj v u → k v = k u) ∧
    (fun v => q v / k v) ∈ cell G r}

theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (p : V → ℂ),
    (∀ v u, G.Adj v u → p u ≠ p v) →
    ∃ R : Set (V → ℂ), R.Finite ∧ R.Nonempty ∧ R ⊆ fiber G p ∧
      (∀ r ∈ R, r ∈ cell G r ∧ Convex ℝ (cell G r)) ∧
      R.Pairwise (fun r s => Disjoint (branch G r) (branch G s)) ∧
      fiber G p = ⋃ r ∈ R, branch G r := by
  sorry

end OMA.S_mo_485479_c2
