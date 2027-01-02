-- corrects: mo-184984
import Mathlib

/-!
MathOverflow 184984 asks for general explanations of median Laplacian peaks.
Here repeated open neighborhoods give a sufficient mechanism. For example,
the leaves of an n-vertex star force at least n-2 copies of 1.
The median condition uses both strict tails, so it covers both parities.
-/
namespace OMA.S_mo_184984_c2

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (d : ℕ),
    (∀ v ∈ S, G.degree v = d) →
    let e := (G.isHermitian_lapMatrix ℝ).eigenvalues
    let k := S.card - (S.image (fun v => G.neighborFinset v)).card
    k ≤ (Finset.univ.filter fun i => e i = (d : ℝ)).card ∧
    (Fintype.card V < 2 * k → ∀ m : ℝ,
      (2 * (Finset.univ.filter fun i => e i < m).card ≤ Fintype.card V ∧
       2 * (Finset.univ.filter fun i => m < e i).card ≤ Fintype.card V) ↔ m = d) := by
  sorry

end OMA.S_mo_184984_c2
