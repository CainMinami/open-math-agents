-- corrects: mo-264569
import Mathlib

/-!
MathOverflow 264569. We use real rank. The diagonal common-neighbour
counts are the left degrees. The sum of squares of all ordered counts
is the fourth walk moment on the left, giving the rank bound in the
second answer (Alon, Hall, Knauer, Pinchasi and Yuster). The strict
threshold uses integrality of rank and needs no spectral computation.
-/
namespace OMA.S_mo_264569_c2

variable {L R : Type}

noncomputable def biadjacency (E : L → R → Prop) : Matrix L R ℝ := by
  classical
  exact fun i j => if E i j then 1 else 0

noncomputable def common [Fintype R] (E : L → R → Prop) : Matrix L L ℝ := by
  classical
  exact fun i k => ↑(Finset.univ.filter (fun j => E i j ∧ E k j)).card

theorem main :
    ∀ (L R : Type) [Fintype L] [DecidableEq L] [Fintype R]
      (_ : Fintype.card L ≤ Fintype.card R) (E : L → R → Prop),
      let n : ℝ := Fintype.card L
      let edges := ∑ i, common E i i
      let walks := ∑ i, ∑ k, (common E i k) ^ 2
      ((biadjacency E).rank = Fintype.card L ↔ (0 : ℝ) ∉ spectrum ℝ (common E)) ∧
      edges ^ 2 ≤ ((biadjacency E).rank : ℝ) * walks ∧
      ((n - 1) * walks < edges ^ 2 → (biadjacency E).rank = Fintype.card L) := by
  sorry

end OMA.S_mo_264569_c2
