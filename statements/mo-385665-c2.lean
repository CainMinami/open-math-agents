-- corrects: mo-385665
import Mathlib

/-!
# Graph energy under edge edits
https://mathoverflow.net/questions/385665

For any step G → H on a fixed vertex set, t = 1 inserts uv and t = -1
deletes it. The matrix equality specifies precisely these two changed entries.
The maximum uses only G and the edit. Energy increases iff some orthogonal
matrix earns more at the two edited entries than its trace deficit on G.
It decreases iff every matrix earns strictly less, since the maximum is attained.
The formula applies successively in any deletion order, including from K₄.
-/

namespace OMA.S_mo_385665_c2

open Matrix

noncomputable def energy {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ i, |(isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues i|

theorem main : ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (u v : V) (_ : u ≠ v) (t : ℝ), (t = 1 ∨ t = -1) →
    H.adjMatrix ℝ = G.adjMatrix ℝ + single u v t + single v u t →
    IsGreatest (Set.range fun Q : unitaryGroup V ℝ =>
      t * (Q.val u v + Q.val v u) - (energy G - trace (G.adjMatrix ℝ * Q.val)))
      (energy H - energy G) ∧ |energy H - energy G| ≤ 2 := by
  sorry

end OMA.S_mo_385665_c2
