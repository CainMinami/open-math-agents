import OMAStatements.S_oeis_a301283_c2

/-! The distance from the base vertex is, on each of the twelve vertex classes, a maximum of
linear forms in the cell coordinates (with a correction on the diagonal for classes `B`, `D`).
`Q v n` says that this distance is at most `n`. The sphere of radius `n` then splits into
segments whose end points are floors of linear functions of `n`, and the count follows. -/

namespace OMA.P_oeis_a301283_c2

open OMA.S_oeis_a301283_c2

def Q : Vertex → ℤ → Prop
  | (x,y,.A), n => 8*y + 1 ≤ n ∧ -8*y - 1 ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y - 1 ≤ n ∧ -2*x + 6*y + 1 ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y - 1 ≤ n ∧ -3*x + 3*y + 1 ≤ n ∧ -3*x - 3*y + 1 ≤ n
  | (x,y,.B), n => 8*y ≤ n ∧ -8*y ≤ n ∧ x + 7*y ≤ n ∧ -x - 7*y ≤ n ∧ x - 7*y ≤ n ∧ -x + 7*y ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y ≤ n ∧ -2*x + 6*y ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y ≤ n ∧ -3*x + 3*y ≤ n ∧ -3*x - 3*y ≤ n ∧ (x = y → 0 < x → 8*x + 1 ≤ n) ∧ (x = y → x < 0 → -8*x + 1 ≤ n)
  | (x,y,.C), n => 8*y ≤ n ∧ -8*y ≤ n ∧ 2*x + 6*y + 1 ≤ n ∧ 2*x - 6*y + 1 ≤ n ∧ -2*x + 6*y - 1 ≤ n ∧ -2*x - 6*y - 1 ≤ n ∧ 3*x + 3*y + 1 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y - 1 ≤ n
  | (x,y,.D), n => 8*y - 1 ≤ n ∧ -8*y + 1 ≤ n ∧ x + 7*y ≤ n ∧ -x - 7*y + 1 ≤ n ∧ x - 7*y + 1 ≤ n ∧ -x + 7*y - 1 ≤ n ∧ 2*x + 6*y - 1 ≤ n ∧ 2*x - 6*y + 1 ≤ n ∧ -2*x + 6*y - 1 ≤ n ∧ -2*x - 6*y + 1 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y ≤ n ∧ -3*x + 3*y ≤ n ∧ -3*x - 3*y + 1 ≤ n ∧ (x = y → x < 0 → -8*x + 2 ≤ n)
  | (x,y,.E), n => 8*y - 1 ≤ n ∧ -8*y + 1 ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y + 2 ≤ n ∧ -2*x + 6*y - 2 ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y + 1 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y - 1 ≤ n
  | (x,y,.F), n => 8*y - 2 ≤ n ∧ -8*y + 2 ≤ n ∧ 2*x + 6*y - 1 ≤ n ∧ 2*x - 6*y + 2 ≤ n ∧ -2*x + 6*y - 2 ≤ n ∧ -2*x - 6*y + 1 ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y ≤ n
  | (x,y,.G), n => 8*y - 3 ≤ n ∧ -8*y + 3 ≤ n ∧ 2*x + 6*y - 2 ≤ n ∧ 2*x - 6*y + 3 ≤ n ∧ -2*x + 6*y - 3 ≤ n ∧ -2*x - 6*y + 2 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y + 1 ≤ n
  | (x,y,.H), n => 8*y - 4 ≤ n ∧ -8*y + 4 ≤ n ∧ 2*x + 6*y - 3 ≤ n ∧ 2*x - 6*y + 3 ≤ n ∧ -2*x + 6*y - 3 ≤ n ∧ -2*x - 6*y + 3 ≤ n ∧ 3*x + 3*y - 2 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y + 2 ≤ n
  | (x,y,.I), n => 8*y - 4 ≤ n ∧ -8*y + 4 ≤ n ∧ x + 7*y - 2 ≤ n ∧ -x - 7*y + 4 ≤ n ∧ 2*x + 6*y - 2 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 2 ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y + 3 ≤ n ∧ -3*x + 3*y - 3 ≤ n ∧ -3*x - 3*y ≤ n
  | (x,y,.J), n => 8*y - 5 ≤ n ∧ -8*y + 5 ≤ n ∧ 2*x + 6*y - 4 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 4 ≤ n ∧ 3*x + 3*y - 2 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y + 2 ≤ n
  | (x,y,.K), n => 8*y - 5 ≤ n ∧ -8*y + 5 ≤ n ∧ x + 7*y - 3 ≤ n ∧ -x - 7*y + 5 ≤ n ∧ 2*x + 6*y - 3 ≤ n ∧ 2*x - 6*y + 5 ≤ n ∧ -2*x + 6*y - 5 ≤ n ∧ -2*x - 6*y + 3 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y + 3 ≤ n ∧ -3*x + 3*y - 3 ≤ n ∧ -3*x - 3*y + 1 ≤ n
  | (x,y,.L), n => 8*y - 6 ≤ n ∧ -8*y + 6 ≤ n ∧ 2*x + 6*y - 5 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 5 ≤ n ∧ 3*x + 3*y - 3 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y + 3 ≤ n

lemma Q_zero (v : Vertex) : Q v 0 ↔ v = (0,0,.B) := by
  obtain ⟨x, y, s⟩ := v
  cases s <;> simp only [Q, Prod.mk.injEq, reduceCtorEq, and_false, and_true, iff_false] <;> omega

lemma nb_symm (u v : Vertex) : v ∈ neighbors u ↔ u ∈ neighbors v := by
  obtain ⟨x, y, s⟩ := u
  obtain ⟨z, w, t⟩ := v
  cases s <;> cases t <;>
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, reduceCtorEq,
      and_false, and_true, or_false, false_or] <;> omega

lemma up_A0 {x y n : ℤ} (h : 8*(y + 1) - 6 ≤ n ∧ -8*(y + 1) + 6 ≤ n ∧ 2*x + 6*(y + 1) - 5 ≤ n ∧ 2*x - 6*(y + 1) + 4 ≤ n ∧ -2*x + 6*(y + 1) - 4 ≤ n ∧ -2*x - 6*(y + 1) + 5 ≤ n ∧ 3*x + 3*(y + 1) - 3 ≤ n ∧ 3*x - 3*(y + 1) + 1 ≤ n ∧ -3*x + 3*(y + 1) - 1 ≤ n ∧ -3*x - 3*(y + 1) + 3 ≤ n) :
    8*y + 1 ≤ n + 1 ∧ -8*y - 1 ≤ n + 1 ∧ 2*x + 6*y ≤ n + 1 ∧ 2*x - 6*y - 1 ≤ n + 1 ∧ -2*x + 6*y + 1 ≤ n + 1 ∧ -2*x - 6*y ≤ n + 1 ∧ 3*x + 3*y - 1 ≤ n + 1 ∧ 3*x - 3*y - 1 ≤ n + 1 ∧ -3*x + 3*y + 1 ≤ n + 1 ∧ -3*x - 3*y + 1 ≤ n + 1 := by
  omega

lemma up_A1 {x y n : ℤ} (h : 8*y ≤ n ∧ -8*y ≤ n ∧ x + 7*y ≤ n ∧ -x - 7*y ≤ n ∧ x - 7*y ≤ n ∧ -x + 7*y ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y ≤ n ∧ -2*x + 6*y ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y ≤ n ∧ -3*x + 3*y ≤ n ∧ -3*x - 3*y ≤ n ∧ (x = y → 0 < x → 8*x + 1 ≤ n) ∧ (x = y → x < 0 → -8*x + 1 ≤ n)) :
    8*y + 1 ≤ n + 1 ∧ -8*y - 1 ≤ n + 1 ∧ 2*x + 6*y ≤ n + 1 ∧ 2*x - 6*y - 1 ≤ n + 1 ∧ -2*x + 6*y + 1 ≤ n + 1 ∧ -2*x - 6*y ≤ n + 1 ∧ 3*x + 3*y - 1 ≤ n + 1 ∧ 3*x - 3*y - 1 ≤ n + 1 ∧ -3*x + 3*y + 1 ≤ n + 1 ∧ -3*x - 3*y + 1 ≤ n + 1 := by
  omega

lemma up_A2 {x y n : ℤ} (h : 8*y ≤ n ∧ -8*y ≤ n ∧ 2*(x - 1) + 6*y + 1 ≤ n ∧ 2*(x - 1) - 6*y + 1 ≤ n ∧ -2*(x - 1) + 6*y - 1 ≤ n ∧ -2*(x - 1) - 6*y - 1 ≤ n ∧ 3*(x - 1) + 3*y + 1 ≤ n ∧ 3*(x - 1) - 3*y + 1 ≤ n ∧ -3*(x - 1) + 3*y - 1 ≤ n ∧ -3*(x - 1) - 3*y - 1 ≤ n) :
    8*y + 1 ≤ n + 1 ∧ -8*y - 1 ≤ n + 1 ∧ 2*x + 6*y ≤ n + 1 ∧ 2*x - 6*y - 1 ≤ n + 1 ∧ -2*x + 6*y + 1 ≤ n + 1 ∧ -2*x - 6*y ≤ n + 1 ∧ 3*x + 3*y - 1 ≤ n + 1 ∧ 3*x - 3*y - 1 ≤ n + 1 ∧ -3*x + 3*y + 1 ≤ n + 1 ∧ -3*x - 3*y + 1 ≤ n + 1 := by
  omega

lemma up_B0 {x y n : ℤ} (h : 8*y + 1 ≤ n ∧ -8*y - 1 ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y - 1 ≤ n ∧ -2*x + 6*y + 1 ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y - 1 ≤ n ∧ -3*x + 3*y + 1 ≤ n ∧ -3*x - 3*y + 1 ≤ n) :
    8*y ≤ n + 1 ∧ -8*y ≤ n + 1 ∧ x + 7*y ≤ n + 1 ∧ -x - 7*y ≤ n + 1 ∧ x - 7*y ≤ n + 1 ∧ -x + 7*y ≤ n + 1 ∧ 2*x + 6*y ≤ n + 1 ∧ 2*x - 6*y ≤ n + 1 ∧ -2*x + 6*y ≤ n + 1 ∧ -2*x - 6*y ≤ n + 1 ∧ 3*x + 3*y ≤ n + 1 ∧ 3*x - 3*y ≤ n + 1 ∧ -3*x + 3*y ≤ n + 1 ∧ -3*x - 3*y ≤ n + 1 ∧ (x = y → 0 < x → 8*x + 1 ≤ n + 1) ∧ (x = y → x < 0 → -8*x + 1 ≤ n + 1) := by
  omega

lemma up_B1 {x y n : ℤ} (h : 8*y ≤ n ∧ -8*y ≤ n ∧ 2*x + 6*y + 1 ≤ n ∧ 2*x - 6*y + 1 ≤ n ∧ -2*x + 6*y - 1 ≤ n ∧ -2*x - 6*y - 1 ≤ n ∧ 3*x + 3*y + 1 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y - 1 ≤ n) :
    8*y ≤ n + 1 ∧ -8*y ≤ n + 1 ∧ x + 7*y ≤ n + 1 ∧ -x - 7*y ≤ n + 1 ∧ x - 7*y ≤ n + 1 ∧ -x + 7*y ≤ n + 1 ∧ 2*x + 6*y ≤ n + 1 ∧ 2*x - 6*y ≤ n + 1 ∧ -2*x + 6*y ≤ n + 1 ∧ -2*x - 6*y ≤ n + 1 ∧ 3*x + 3*y ≤ n + 1 ∧ 3*x - 3*y ≤ n + 1 ∧ -3*x + 3*y ≤ n + 1 ∧ -3*x - 3*y ≤ n + 1 ∧ (x = y → 0 < x → 8*x + 1 ≤ n + 1) ∧ (x = y → x < 0 → -8*x + 1 ≤ n + 1) := by
  omega

lemma up_B2 {x y n : ℤ} (h : 8*y - 1 ≤ n ∧ -8*y + 1 ≤ n ∧ x + 7*y ≤ n ∧ -x - 7*y + 1 ≤ n ∧ x - 7*y + 1 ≤ n ∧ -x + 7*y - 1 ≤ n ∧ 2*x + 6*y - 1 ≤ n ∧ 2*x - 6*y + 1 ≤ n ∧ -2*x + 6*y - 1 ≤ n ∧ -2*x - 6*y + 1 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y ≤ n ∧ -3*x + 3*y ≤ n ∧ -3*x - 3*y + 1 ≤ n ∧ (x = y → x < 0 → -8*x + 2 ≤ n)) :
    8*y ≤ n + 1 ∧ -8*y ≤ n + 1 ∧ x + 7*y ≤ n + 1 ∧ -x - 7*y ≤ n + 1 ∧ x - 7*y ≤ n + 1 ∧ -x + 7*y ≤ n + 1 ∧ 2*x + 6*y ≤ n + 1 ∧ 2*x - 6*y ≤ n + 1 ∧ -2*x + 6*y ≤ n + 1 ∧ -2*x - 6*y ≤ n + 1 ∧ 3*x + 3*y ≤ n + 1 ∧ 3*x - 3*y ≤ n + 1 ∧ -3*x + 3*y ≤ n + 1 ∧ -3*x - 3*y ≤ n + 1 ∧ (x = y → 0 < x → 8*x + 1 ≤ n + 1) ∧ (x = y → x < 0 → -8*x + 1 ≤ n + 1) := by
  omega

lemma up_C0 {x y n : ℤ} (h : 8*y + 1 ≤ n ∧ -8*y - 1 ≤ n ∧ 2*(x + 1) + 6*y ≤ n ∧ 2*(x + 1) - 6*y - 1 ≤ n ∧ -2*(x + 1) + 6*y + 1 ≤ n ∧ -2*(x + 1) - 6*y ≤ n ∧ 3*(x + 1) + 3*y - 1 ≤ n ∧ 3*(x + 1) - 3*y - 1 ≤ n ∧ -3*(x + 1) + 3*y + 1 ≤ n ∧ -3*(x + 1) - 3*y + 1 ≤ n) :
    8*y ≤ n + 1 ∧ -8*y ≤ n + 1 ∧ 2*x + 6*y + 1 ≤ n + 1 ∧ 2*x - 6*y + 1 ≤ n + 1 ∧ -2*x + 6*y - 1 ≤ n + 1 ∧ -2*x - 6*y - 1 ≤ n + 1 ∧ 3*x + 3*y + 1 ≤ n + 1 ∧ 3*x - 3*y + 1 ≤ n + 1 ∧ -3*x + 3*y - 1 ≤ n + 1 ∧ -3*x - 3*y - 1 ≤ n + 1 := by
  omega

lemma up_C1 {x y n : ℤ} (h : 8*y ≤ n ∧ -8*y ≤ n ∧ x + 7*y ≤ n ∧ -x - 7*y ≤ n ∧ x - 7*y ≤ n ∧ -x + 7*y ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y ≤ n ∧ -2*x + 6*y ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y ≤ n ∧ -3*x + 3*y ≤ n ∧ -3*x - 3*y ≤ n ∧ (x = y → 0 < x → 8*x + 1 ≤ n) ∧ (x = y → x < 0 → -8*x + 1 ≤ n)) :
    8*y ≤ n + 1 ∧ -8*y ≤ n + 1 ∧ 2*x + 6*y + 1 ≤ n + 1 ∧ 2*x - 6*y + 1 ≤ n + 1 ∧ -2*x + 6*y - 1 ≤ n + 1 ∧ -2*x - 6*y - 1 ≤ n + 1 ∧ 3*x + 3*y + 1 ≤ n + 1 ∧ 3*x - 3*y + 1 ≤ n + 1 ∧ -3*x + 3*y - 1 ≤ n + 1 ∧ -3*x - 3*y - 1 ≤ n + 1 := by
  omega

lemma up_C2 {x y n : ℤ} (h : 8*y - 1 ≤ n ∧ -8*y + 1 ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y + 2 ≤ n ∧ -2*x + 6*y - 2 ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y + 1 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y - 1 ≤ n) :
    8*y ≤ n + 1 ∧ -8*y ≤ n + 1 ∧ 2*x + 6*y + 1 ≤ n + 1 ∧ 2*x - 6*y + 1 ≤ n + 1 ∧ -2*x + 6*y - 1 ≤ n + 1 ∧ -2*x - 6*y - 1 ≤ n + 1 ∧ 3*x + 3*y + 1 ≤ n + 1 ∧ 3*x - 3*y + 1 ≤ n + 1 ∧ -3*x + 3*y - 1 ≤ n + 1 ∧ -3*x - 3*y - 1 ≤ n + 1 := by
  omega

lemma up_D0 {x y n : ℤ} (h : 8*y ≤ n ∧ -8*y ≤ n ∧ x + 7*y ≤ n ∧ -x - 7*y ≤ n ∧ x - 7*y ≤ n ∧ -x + 7*y ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y ≤ n ∧ -2*x + 6*y ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y ≤ n ∧ -3*x + 3*y ≤ n ∧ -3*x - 3*y ≤ n ∧ (x = y → 0 < x → 8*x + 1 ≤ n) ∧ (x = y → x < 0 → -8*x + 1 ≤ n)) :
    8*y - 1 ≤ n + 1 ∧ -8*y + 1 ≤ n + 1 ∧ x + 7*y ≤ n + 1 ∧ -x - 7*y + 1 ≤ n + 1 ∧ x - 7*y + 1 ≤ n + 1 ∧ -x + 7*y - 1 ≤ n + 1 ∧ 2*x + 6*y - 1 ≤ n + 1 ∧ 2*x - 6*y + 1 ≤ n + 1 ∧ -2*x + 6*y - 1 ≤ n + 1 ∧ -2*x - 6*y + 1 ≤ n + 1 ∧ 3*x + 3*y - 1 ≤ n + 1 ∧ 3*x - 3*y ≤ n + 1 ∧ -3*x + 3*y ≤ n + 1 ∧ -3*x - 3*y + 1 ≤ n + 1 ∧ (x = y → x < 0 → -8*x + 2 ≤ n + 1) := by
  omega

lemma up_D1 {x y n : ℤ} (h : 8*y - 2 ≤ n ∧ -8*y + 2 ≤ n ∧ 2*x + 6*y - 1 ≤ n ∧ 2*x - 6*y + 2 ≤ n ∧ -2*x + 6*y - 2 ≤ n ∧ -2*x - 6*y + 1 ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y ≤ n) :
    8*y - 1 ≤ n + 1 ∧ -8*y + 1 ≤ n + 1 ∧ x + 7*y ≤ n + 1 ∧ -x - 7*y + 1 ≤ n + 1 ∧ x - 7*y + 1 ≤ n + 1 ∧ -x + 7*y - 1 ≤ n + 1 ∧ 2*x + 6*y - 1 ≤ n + 1 ∧ 2*x - 6*y + 1 ≤ n + 1 ∧ -2*x + 6*y - 1 ≤ n + 1 ∧ -2*x - 6*y + 1 ≤ n + 1 ∧ 3*x + 3*y - 1 ≤ n + 1 ∧ 3*x - 3*y ≤ n + 1 ∧ -3*x + 3*y ≤ n + 1 ∧ -3*x - 3*y + 1 ≤ n + 1 ∧ (x = y → x < 0 → -8*x + 2 ≤ n + 1) := by
  omega

lemma up_D2 {x y n : ℤ} (h : 8*y - 1 ≤ n ∧ -8*y + 1 ≤ n ∧ 2*(x - 1) + 6*y ≤ n ∧ 2*(x - 1) - 6*y + 2 ≤ n ∧ -2*(x - 1) + 6*y - 2 ≤ n ∧ -2*(x - 1) - 6*y ≤ n ∧ 3*(x - 1) + 3*y + 1 ≤ n ∧ 3*(x - 1) - 3*y + 2 ≤ n ∧ -3*(x - 1) + 3*y - 2 ≤ n ∧ -3*(x - 1) - 3*y - 1 ≤ n) :
    8*y - 1 ≤ n + 1 ∧ -8*y + 1 ≤ n + 1 ∧ x + 7*y ≤ n + 1 ∧ -x - 7*y + 1 ≤ n + 1 ∧ x - 7*y + 1 ≤ n + 1 ∧ -x + 7*y - 1 ≤ n + 1 ∧ 2*x + 6*y - 1 ≤ n + 1 ∧ 2*x - 6*y + 1 ≤ n + 1 ∧ -2*x + 6*y - 1 ≤ n + 1 ∧ -2*x - 6*y + 1 ≤ n + 1 ∧ 3*x + 3*y - 1 ≤ n + 1 ∧ 3*x - 3*y ≤ n + 1 ∧ -3*x + 3*y ≤ n + 1 ∧ -3*x - 3*y + 1 ≤ n + 1 ∧ (x = y → x < 0 → -8*x + 2 ≤ n + 1) := by
  omega

lemma up_E0 {x y n : ℤ} (h : 8*y ≤ n ∧ -8*y ≤ n ∧ 2*x + 6*y + 1 ≤ n ∧ 2*x - 6*y + 1 ≤ n ∧ -2*x + 6*y - 1 ≤ n ∧ -2*x - 6*y - 1 ≤ n ∧ 3*x + 3*y + 1 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y - 1 ≤ n) :
    8*y - 1 ≤ n + 1 ∧ -8*y + 1 ≤ n + 1 ∧ 2*x + 6*y ≤ n + 1 ∧ 2*x - 6*y + 2 ≤ n + 1 ∧ -2*x + 6*y - 2 ≤ n + 1 ∧ -2*x - 6*y ≤ n + 1 ∧ 3*x + 3*y + 1 ≤ n + 1 ∧ 3*x - 3*y + 2 ≤ n + 1 ∧ -3*x + 3*y - 2 ≤ n + 1 ∧ -3*x - 3*y - 1 ≤ n + 1 := by
  omega

lemma up_E1 {x y n : ℤ} (h : 8*y - 1 ≤ n ∧ -8*y + 1 ≤ n ∧ (x + 1) + 7*y ≤ n ∧ -(x + 1) - 7*y + 1 ≤ n ∧ (x + 1) - 7*y + 1 ≤ n ∧ -(x + 1) + 7*y - 1 ≤ n ∧ 2*(x + 1) + 6*y - 1 ≤ n ∧ 2*(x + 1) - 6*y + 1 ≤ n ∧ -2*(x + 1) + 6*y - 1 ≤ n ∧ -2*(x + 1) - 6*y + 1 ≤ n ∧ 3*(x + 1) + 3*y - 1 ≤ n ∧ 3*(x + 1) - 3*y ≤ n ∧ -3*(x + 1) + 3*y ≤ n ∧ -3*(x + 1) - 3*y + 1 ≤ n ∧ ((x + 1) = y → (x + 1) < 0 → -8*(x + 1) + 2 ≤ n)) :
    8*y - 1 ≤ n + 1 ∧ -8*y + 1 ≤ n + 1 ∧ 2*x + 6*y ≤ n + 1 ∧ 2*x - 6*y + 2 ≤ n + 1 ∧ -2*x + 6*y - 2 ≤ n + 1 ∧ -2*x - 6*y ≤ n + 1 ∧ 3*x + 3*y + 1 ≤ n + 1 ∧ 3*x - 3*y + 2 ≤ n + 1 ∧ -3*x + 3*y - 2 ≤ n + 1 ∧ -3*x - 3*y - 1 ≤ n + 1 := by
  omega

lemma up_E2 {x y n : ℤ} (h : 8*y - 2 ≤ n ∧ -8*y + 2 ≤ n ∧ 2*x + 6*y - 1 ≤ n ∧ 2*x - 6*y + 2 ≤ n ∧ -2*x + 6*y - 2 ≤ n ∧ -2*x - 6*y + 1 ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y ≤ n) :
    8*y - 1 ≤ n + 1 ∧ -8*y + 1 ≤ n + 1 ∧ 2*x + 6*y ≤ n + 1 ∧ 2*x - 6*y + 2 ≤ n + 1 ∧ -2*x + 6*y - 2 ≤ n + 1 ∧ -2*x - 6*y ≤ n + 1 ∧ 3*x + 3*y + 1 ≤ n + 1 ∧ 3*x - 3*y + 2 ≤ n + 1 ∧ -3*x + 3*y - 2 ≤ n + 1 ∧ -3*x - 3*y - 1 ≤ n + 1 := by
  omega

lemma up_F0 {x y n : ℤ} (h : 8*y - 1 ≤ n ∧ -8*y + 1 ≤ n ∧ x + 7*y ≤ n ∧ -x - 7*y + 1 ≤ n ∧ x - 7*y + 1 ≤ n ∧ -x + 7*y - 1 ≤ n ∧ 2*x + 6*y - 1 ≤ n ∧ 2*x - 6*y + 1 ≤ n ∧ -2*x + 6*y - 1 ≤ n ∧ -2*x - 6*y + 1 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y ≤ n ∧ -3*x + 3*y ≤ n ∧ -3*x - 3*y + 1 ≤ n ∧ (x = y → x < 0 → -8*x + 2 ≤ n)) :
    8*y - 2 ≤ n + 1 ∧ -8*y + 2 ≤ n + 1 ∧ 2*x + 6*y - 1 ≤ n + 1 ∧ 2*x - 6*y + 2 ≤ n + 1 ∧ -2*x + 6*y - 2 ≤ n + 1 ∧ -2*x - 6*y + 1 ≤ n + 1 ∧ 3*x + 3*y ≤ n + 1 ∧ 3*x - 3*y + 1 ≤ n + 1 ∧ -3*x + 3*y - 1 ≤ n + 1 ∧ -3*x - 3*y ≤ n + 1 := by
  omega

lemma up_F1 {x y n : ℤ} (h : 8*y - 1 ≤ n ∧ -8*y + 1 ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y + 2 ≤ n ∧ -2*x + 6*y - 2 ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y + 1 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y - 1 ≤ n) :
    8*y - 2 ≤ n + 1 ∧ -8*y + 2 ≤ n + 1 ∧ 2*x + 6*y - 1 ≤ n + 1 ∧ 2*x - 6*y + 2 ≤ n + 1 ∧ -2*x + 6*y - 2 ≤ n + 1 ∧ -2*x - 6*y + 1 ≤ n + 1 ∧ 3*x + 3*y ≤ n + 1 ∧ 3*x - 3*y + 1 ≤ n + 1 ∧ -3*x + 3*y - 1 ≤ n + 1 ∧ -3*x - 3*y ≤ n + 1 := by
  omega

lemma up_F2 {x y n : ℤ} (h : 8*y - 3 ≤ n ∧ -8*y + 3 ≤ n ∧ 2*x + 6*y - 2 ≤ n ∧ 2*x - 6*y + 3 ≤ n ∧ -2*x + 6*y - 3 ≤ n ∧ -2*x - 6*y + 2 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y + 1 ≤ n) :
    8*y - 2 ≤ n + 1 ∧ -8*y + 2 ≤ n + 1 ∧ 2*x + 6*y - 1 ≤ n + 1 ∧ 2*x - 6*y + 2 ≤ n + 1 ∧ -2*x + 6*y - 2 ≤ n + 1 ∧ -2*x - 6*y + 1 ≤ n + 1 ∧ 3*x + 3*y ≤ n + 1 ∧ 3*x - 3*y + 1 ≤ n + 1 ∧ -3*x + 3*y - 1 ≤ n + 1 ∧ -3*x - 3*y ≤ n + 1 := by
  omega

lemma up_G0 {x y n : ℤ} (h : 8*y - 2 ≤ n ∧ -8*y + 2 ≤ n ∧ 2*x + 6*y - 1 ≤ n ∧ 2*x - 6*y + 2 ≤ n ∧ -2*x + 6*y - 2 ≤ n ∧ -2*x - 6*y + 1 ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y ≤ n) :
    8*y - 3 ≤ n + 1 ∧ -8*y + 3 ≤ n + 1 ∧ 2*x + 6*y - 2 ≤ n + 1 ∧ 2*x - 6*y + 3 ≤ n + 1 ∧ -2*x + 6*y - 3 ≤ n + 1 ∧ -2*x - 6*y + 2 ≤ n + 1 ∧ 3*x + 3*y - 1 ≤ n + 1 ∧ 3*x - 3*y + 2 ≤ n + 1 ∧ -3*x + 3*y - 2 ≤ n + 1 ∧ -3*x - 3*y + 1 ≤ n + 1 := by
  omega

lemma up_G1 {x y n : ℤ} (h : 8*y - 4 ≤ n ∧ -8*y + 4 ≤ n ∧ 2*x + 6*y - 3 ≤ n ∧ 2*x - 6*y + 3 ≤ n ∧ -2*x + 6*y - 3 ≤ n ∧ -2*x - 6*y + 3 ≤ n ∧ 3*x + 3*y - 2 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y + 2 ≤ n) :
    8*y - 3 ≤ n + 1 ∧ -8*y + 3 ≤ n + 1 ∧ 2*x + 6*y - 2 ≤ n + 1 ∧ 2*x - 6*y + 3 ≤ n + 1 ∧ -2*x + 6*y - 3 ≤ n + 1 ∧ -2*x - 6*y + 2 ≤ n + 1 ∧ 3*x + 3*y - 1 ≤ n + 1 ∧ 3*x - 3*y + 2 ≤ n + 1 ∧ -3*x + 3*y - 2 ≤ n + 1 ∧ -3*x - 3*y + 1 ≤ n + 1 := by
  omega

lemma up_G2 {x y n : ℤ} (h : 8*y - 4 ≤ n ∧ -8*y + 4 ≤ n ∧ x + 7*y - 2 ≤ n ∧ -x - 7*y + 4 ≤ n ∧ 2*x + 6*y - 2 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 2 ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y + 3 ≤ n ∧ -3*x + 3*y - 3 ≤ n ∧ -3*x - 3*y ≤ n) :
    8*y - 3 ≤ n + 1 ∧ -8*y + 3 ≤ n + 1 ∧ 2*x + 6*y - 2 ≤ n + 1 ∧ 2*x - 6*y + 3 ≤ n + 1 ∧ -2*x + 6*y - 3 ≤ n + 1 ∧ -2*x - 6*y + 2 ≤ n + 1 ∧ 3*x + 3*y - 1 ≤ n + 1 ∧ 3*x - 3*y + 2 ≤ n + 1 ∧ -3*x + 3*y - 2 ≤ n + 1 ∧ -3*x - 3*y + 1 ≤ n + 1 := by
  omega

lemma up_H0 {x y n : ℤ} (h : 8*y - 3 ≤ n ∧ -8*y + 3 ≤ n ∧ 2*x + 6*y - 2 ≤ n ∧ 2*x - 6*y + 3 ≤ n ∧ -2*x + 6*y - 3 ≤ n ∧ -2*x - 6*y + 2 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y + 1 ≤ n) :
    8*y - 4 ≤ n + 1 ∧ -8*y + 4 ≤ n + 1 ∧ 2*x + 6*y - 3 ≤ n + 1 ∧ 2*x - 6*y + 3 ≤ n + 1 ∧ -2*x + 6*y - 3 ≤ n + 1 ∧ -2*x - 6*y + 3 ≤ n + 1 ∧ 3*x + 3*y - 2 ≤ n + 1 ∧ 3*x - 3*y + 1 ≤ n + 1 ∧ -3*x + 3*y - 1 ≤ n + 1 ∧ -3*x - 3*y + 2 ≤ n + 1 := by
  omega

lemma up_H1 {x y n : ℤ} (h : 8*y - 4 ≤ n ∧ -8*y + 4 ≤ n ∧ (x - 1) + 7*y - 2 ≤ n ∧ -(x - 1) - 7*y + 4 ≤ n ∧ 2*(x - 1) + 6*y - 2 ≤ n ∧ 2*(x - 1) - 6*y + 4 ≤ n ∧ -2*(x - 1) + 6*y - 4 ≤ n ∧ -2*(x - 1) - 6*y + 2 ≤ n ∧ 3*(x - 1) + 3*y ≤ n ∧ 3*(x - 1) - 3*y + 3 ≤ n ∧ -3*(x - 1) + 3*y - 3 ≤ n ∧ -3*(x - 1) - 3*y ≤ n) :
    8*y - 4 ≤ n + 1 ∧ -8*y + 4 ≤ n + 1 ∧ 2*x + 6*y - 3 ≤ n + 1 ∧ 2*x - 6*y + 3 ≤ n + 1 ∧ -2*x + 6*y - 3 ≤ n + 1 ∧ -2*x - 6*y + 3 ≤ n + 1 ∧ 3*x + 3*y - 2 ≤ n + 1 ∧ 3*x - 3*y + 1 ≤ n + 1 ∧ -3*x + 3*y - 1 ≤ n + 1 ∧ -3*x - 3*y + 2 ≤ n + 1 := by
  omega

lemma up_H2 {x y n : ℤ} (h : 8*y - 5 ≤ n ∧ -8*y + 5 ≤ n ∧ 2*x + 6*y - 4 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 4 ≤ n ∧ 3*x + 3*y - 2 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y + 2 ≤ n) :
    8*y - 4 ≤ n + 1 ∧ -8*y + 4 ≤ n + 1 ∧ 2*x + 6*y - 3 ≤ n + 1 ∧ 2*x - 6*y + 3 ≤ n + 1 ∧ -2*x + 6*y - 3 ≤ n + 1 ∧ -2*x - 6*y + 3 ≤ n + 1 ∧ 3*x + 3*y - 2 ≤ n + 1 ∧ 3*x - 3*y + 1 ≤ n + 1 ∧ -3*x + 3*y - 1 ≤ n + 1 ∧ -3*x - 3*y + 2 ≤ n + 1 := by
  omega

lemma up_I0 {x y n : ℤ} (h : 8*y - 3 ≤ n ∧ -8*y + 3 ≤ n ∧ 2*x + 6*y - 2 ≤ n ∧ 2*x - 6*y + 3 ≤ n ∧ -2*x + 6*y - 3 ≤ n ∧ -2*x - 6*y + 2 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y + 1 ≤ n) :
    8*y - 4 ≤ n + 1 ∧ -8*y + 4 ≤ n + 1 ∧ x + 7*y - 2 ≤ n + 1 ∧ -x - 7*y + 4 ≤ n + 1 ∧ 2*x + 6*y - 2 ≤ n + 1 ∧ 2*x - 6*y + 4 ≤ n + 1 ∧ -2*x + 6*y - 4 ≤ n + 1 ∧ -2*x - 6*y + 2 ≤ n + 1 ∧ 3*x + 3*y ≤ n + 1 ∧ 3*x - 3*y + 3 ≤ n + 1 ∧ -3*x + 3*y - 3 ≤ n + 1 ∧ -3*x - 3*y ≤ n + 1 := by
  omega

lemma up_I1 {x y n : ℤ} (h : 8*y - 4 ≤ n ∧ -8*y + 4 ≤ n ∧ 2*(x + 1) + 6*y - 3 ≤ n ∧ 2*(x + 1) - 6*y + 3 ≤ n ∧ -2*(x + 1) + 6*y - 3 ≤ n ∧ -2*(x + 1) - 6*y + 3 ≤ n ∧ 3*(x + 1) + 3*y - 2 ≤ n ∧ 3*(x + 1) - 3*y + 1 ≤ n ∧ -3*(x + 1) + 3*y - 1 ≤ n ∧ -3*(x + 1) - 3*y + 2 ≤ n) :
    8*y - 4 ≤ n + 1 ∧ -8*y + 4 ≤ n + 1 ∧ x + 7*y - 2 ≤ n + 1 ∧ -x - 7*y + 4 ≤ n + 1 ∧ 2*x + 6*y - 2 ≤ n + 1 ∧ 2*x - 6*y + 4 ≤ n + 1 ∧ -2*x + 6*y - 4 ≤ n + 1 ∧ -2*x - 6*y + 2 ≤ n + 1 ∧ 3*x + 3*y ≤ n + 1 ∧ 3*x - 3*y + 3 ≤ n + 1 ∧ -3*x + 3*y - 3 ≤ n + 1 ∧ -3*x - 3*y ≤ n + 1 := by
  omega

lemma up_I2 {x y n : ℤ} (h : 8*y - 5 ≤ n ∧ -8*y + 5 ≤ n ∧ x + 7*y - 3 ≤ n ∧ -x - 7*y + 5 ≤ n ∧ 2*x + 6*y - 3 ≤ n ∧ 2*x - 6*y + 5 ≤ n ∧ -2*x + 6*y - 5 ≤ n ∧ -2*x - 6*y + 3 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y + 3 ≤ n ∧ -3*x + 3*y - 3 ≤ n ∧ -3*x - 3*y + 1 ≤ n) :
    8*y - 4 ≤ n + 1 ∧ -8*y + 4 ≤ n + 1 ∧ x + 7*y - 2 ≤ n + 1 ∧ -x - 7*y + 4 ≤ n + 1 ∧ 2*x + 6*y - 2 ≤ n + 1 ∧ 2*x - 6*y + 4 ≤ n + 1 ∧ -2*x + 6*y - 4 ≤ n + 1 ∧ -2*x - 6*y + 2 ≤ n + 1 ∧ 3*x + 3*y ≤ n + 1 ∧ 3*x - 3*y + 3 ≤ n + 1 ∧ -3*x + 3*y - 3 ≤ n + 1 ∧ -3*x - 3*y ≤ n + 1 := by
  omega

lemma up_J0 {x y n : ℤ} (h : 8*y - 4 ≤ n ∧ -8*y + 4 ≤ n ∧ 2*x + 6*y - 3 ≤ n ∧ 2*x - 6*y + 3 ≤ n ∧ -2*x + 6*y - 3 ≤ n ∧ -2*x - 6*y + 3 ≤ n ∧ 3*x + 3*y - 2 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y + 2 ≤ n) :
    8*y - 5 ≤ n + 1 ∧ -8*y + 5 ≤ n + 1 ∧ 2*x + 6*y - 4 ≤ n + 1 ∧ 2*x - 6*y + 4 ≤ n + 1 ∧ -2*x + 6*y - 4 ≤ n + 1 ∧ -2*x - 6*y + 4 ≤ n + 1 ∧ 3*x + 3*y - 2 ≤ n + 1 ∧ 3*x - 3*y + 2 ≤ n + 1 ∧ -3*x + 3*y - 2 ≤ n + 1 ∧ -3*x - 3*y + 2 ≤ n + 1 := by
  omega

lemma up_J1 {x y n : ℤ} (h : 8*y - 6 ≤ n ∧ -8*y + 6 ≤ n ∧ 2*x + 6*y - 5 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 5 ≤ n ∧ 3*x + 3*y - 3 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y + 3 ≤ n) :
    8*y - 5 ≤ n + 1 ∧ -8*y + 5 ≤ n + 1 ∧ 2*x + 6*y - 4 ≤ n + 1 ∧ 2*x - 6*y + 4 ≤ n + 1 ∧ -2*x + 6*y - 4 ≤ n + 1 ∧ -2*x - 6*y + 4 ≤ n + 1 ∧ 3*x + 3*y - 2 ≤ n + 1 ∧ 3*x - 3*y + 2 ≤ n + 1 ∧ -3*x + 3*y - 2 ≤ n + 1 ∧ -3*x - 3*y + 2 ≤ n + 1 := by
  omega

lemma up_J2 {x y n : ℤ} (h : 8*y - 5 ≤ n ∧ -8*y + 5 ≤ n ∧ x + 7*y - 3 ≤ n ∧ -x - 7*y + 5 ≤ n ∧ 2*x + 6*y - 3 ≤ n ∧ 2*x - 6*y + 5 ≤ n ∧ -2*x + 6*y - 5 ≤ n ∧ -2*x - 6*y + 3 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y + 3 ≤ n ∧ -3*x + 3*y - 3 ≤ n ∧ -3*x - 3*y + 1 ≤ n) :
    8*y - 5 ≤ n + 1 ∧ -8*y + 5 ≤ n + 1 ∧ 2*x + 6*y - 4 ≤ n + 1 ∧ 2*x - 6*y + 4 ≤ n + 1 ∧ -2*x + 6*y - 4 ≤ n + 1 ∧ -2*x - 6*y + 4 ≤ n + 1 ∧ 3*x + 3*y - 2 ≤ n + 1 ∧ 3*x - 3*y + 2 ≤ n + 1 ∧ -3*x + 3*y - 2 ≤ n + 1 ∧ -3*x - 3*y + 2 ≤ n + 1 := by
  omega

lemma up_K0 {x y n : ℤ} (h : 8*y - 4 ≤ n ∧ -8*y + 4 ≤ n ∧ x + 7*y - 2 ≤ n ∧ -x - 7*y + 4 ≤ n ∧ 2*x + 6*y - 2 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 2 ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y + 3 ≤ n ∧ -3*x + 3*y - 3 ≤ n ∧ -3*x - 3*y ≤ n) :
    8*y - 5 ≤ n + 1 ∧ -8*y + 5 ≤ n + 1 ∧ x + 7*y - 3 ≤ n + 1 ∧ -x - 7*y + 5 ≤ n + 1 ∧ 2*x + 6*y - 3 ≤ n + 1 ∧ 2*x - 6*y + 5 ≤ n + 1 ∧ -2*x + 6*y - 5 ≤ n + 1 ∧ -2*x - 6*y + 3 ≤ n + 1 ∧ 3*x + 3*y - 1 ≤ n + 1 ∧ 3*x - 3*y + 3 ≤ n + 1 ∧ -3*x + 3*y - 3 ≤ n + 1 ∧ -3*x - 3*y + 1 ≤ n + 1 := by
  omega

lemma up_K1 {x y n : ℤ} (h : 8*y - 5 ≤ n ∧ -8*y + 5 ≤ n ∧ 2*x + 6*y - 4 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 4 ≤ n ∧ 3*x + 3*y - 2 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y + 2 ≤ n) :
    8*y - 5 ≤ n + 1 ∧ -8*y + 5 ≤ n + 1 ∧ x + 7*y - 3 ≤ n + 1 ∧ -x - 7*y + 5 ≤ n + 1 ∧ 2*x + 6*y - 3 ≤ n + 1 ∧ 2*x - 6*y + 5 ≤ n + 1 ∧ -2*x + 6*y - 5 ≤ n + 1 ∧ -2*x - 6*y + 3 ≤ n + 1 ∧ 3*x + 3*y - 1 ≤ n + 1 ∧ 3*x - 3*y + 3 ≤ n + 1 ∧ -3*x + 3*y - 3 ≤ n + 1 ∧ -3*x - 3*y + 1 ≤ n + 1 := by
  omega

lemma up_K2 {x y n : ℤ} (h : 8*y - 6 ≤ n ∧ -8*y + 6 ≤ n ∧ 2*(x + 1) + 6*y - 5 ≤ n ∧ 2*(x + 1) - 6*y + 4 ≤ n ∧ -2*(x + 1) + 6*y - 4 ≤ n ∧ -2*(x + 1) - 6*y + 5 ≤ n ∧ 3*(x + 1) + 3*y - 3 ≤ n ∧ 3*(x + 1) - 3*y + 1 ≤ n ∧ -3*(x + 1) + 3*y - 1 ≤ n ∧ -3*(x + 1) - 3*y + 3 ≤ n) :
    8*y - 5 ≤ n + 1 ∧ -8*y + 5 ≤ n + 1 ∧ x + 7*y - 3 ≤ n + 1 ∧ -x - 7*y + 5 ≤ n + 1 ∧ 2*x + 6*y - 3 ≤ n + 1 ∧ 2*x - 6*y + 5 ≤ n + 1 ∧ -2*x + 6*y - 5 ≤ n + 1 ∧ -2*x - 6*y + 3 ≤ n + 1 ∧ 3*x + 3*y - 1 ≤ n + 1 ∧ 3*x - 3*y + 3 ≤ n + 1 ∧ -3*x + 3*y - 3 ≤ n + 1 ∧ -3*x - 3*y + 1 ≤ n + 1 := by
  omega

lemma up_L0 {x y n : ℤ} (h : 8*(y - 1) + 1 ≤ n ∧ -8*(y - 1) - 1 ≤ n ∧ 2*x + 6*(y - 1) ≤ n ∧ 2*x - 6*(y - 1) - 1 ≤ n ∧ -2*x + 6*(y - 1) + 1 ≤ n ∧ -2*x - 6*(y - 1) ≤ n ∧ 3*x + 3*(y - 1) - 1 ≤ n ∧ 3*x - 3*(y - 1) - 1 ≤ n ∧ -3*x + 3*(y - 1) + 1 ≤ n ∧ -3*x - 3*(y - 1) + 1 ≤ n) :
    8*y - 6 ≤ n + 1 ∧ -8*y + 6 ≤ n + 1 ∧ 2*x + 6*y - 5 ≤ n + 1 ∧ 2*x - 6*y + 4 ≤ n + 1 ∧ -2*x + 6*y - 4 ≤ n + 1 ∧ -2*x - 6*y + 5 ≤ n + 1 ∧ 3*x + 3*y - 3 ≤ n + 1 ∧ 3*x - 3*y + 1 ≤ n + 1 ∧ -3*x + 3*y - 1 ≤ n + 1 ∧ -3*x - 3*y + 3 ≤ n + 1 := by
  omega

lemma up_L1 {x y n : ℤ} (h : 8*y - 5 ≤ n ∧ -8*y + 5 ≤ n ∧ 2*x + 6*y - 4 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 4 ≤ n ∧ 3*x + 3*y - 2 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y + 2 ≤ n) :
    8*y - 6 ≤ n + 1 ∧ -8*y + 6 ≤ n + 1 ∧ 2*x + 6*y - 5 ≤ n + 1 ∧ 2*x - 6*y + 4 ≤ n + 1 ∧ -2*x + 6*y - 4 ≤ n + 1 ∧ -2*x - 6*y + 5 ≤ n + 1 ∧ 3*x + 3*y - 3 ≤ n + 1 ∧ 3*x - 3*y + 1 ≤ n + 1 ∧ -3*x + 3*y - 1 ≤ n + 1 ∧ -3*x - 3*y + 3 ≤ n + 1 := by
  omega

lemma up_L2 {x y n : ℤ} (h : 8*y - 5 ≤ n ∧ -8*y + 5 ≤ n ∧ (x - 1) + 7*y - 3 ≤ n ∧ -(x - 1) - 7*y + 5 ≤ n ∧ 2*(x - 1) + 6*y - 3 ≤ n ∧ 2*(x - 1) - 6*y + 5 ≤ n ∧ -2*(x - 1) + 6*y - 5 ≤ n ∧ -2*(x - 1) - 6*y + 3 ≤ n ∧ 3*(x - 1) + 3*y - 1 ≤ n ∧ 3*(x - 1) - 3*y + 3 ≤ n ∧ -3*(x - 1) + 3*y - 3 ≤ n ∧ -3*(x - 1) - 3*y + 1 ≤ n) :
    8*y - 6 ≤ n + 1 ∧ -8*y + 6 ≤ n + 1 ∧ 2*x + 6*y - 5 ≤ n + 1 ∧ 2*x - 6*y + 4 ≤ n + 1 ∧ -2*x + 6*y - 4 ≤ n + 1 ∧ -2*x - 6*y + 5 ≤ n + 1 ∧ 3*x + 3*y - 3 ≤ n + 1 ∧ 3*x - 3*y + 1 ≤ n + 1 ∧ -3*x + 3*y - 1 ≤ n + 1 ∧ -3*x - 3*y + 3 ≤ n + 1 := by
  omega

lemma down_A {x y n : ℤ} (hn : 0 ≤ n) (h : 8*y + 1 ≤ n + 1 ∧ -8*y - 1 ≤ n + 1 ∧ 2*x + 6*y ≤ n + 1 ∧ 2*x - 6*y - 1 ≤ n + 1 ∧ -2*x + 6*y + 1 ≤ n + 1 ∧ -2*x - 6*y ≤ n + 1 ∧ 3*x + 3*y - 1 ≤ n + 1 ∧ 3*x - 3*y - 1 ≤ n + 1 ∧ -3*x + 3*y + 1 ≤ n + 1 ∧ -3*x - 3*y + 1 ≤ n + 1) :
    (8*y + 1 ≤ n ∧ -8*y - 1 ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y - 1 ≤ n ∧ -2*x + 6*y + 1 ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y - 1 ≤ n ∧ -3*x + 3*y + 1 ≤ n ∧ -3*x - 3*y + 1 ≤ n) ∨
    (8*(y + 1) - 6 ≤ n ∧ -8*(y + 1) + 6 ≤ n ∧ 2*x + 6*(y + 1) - 5 ≤ n ∧ 2*x - 6*(y + 1) + 4 ≤ n ∧ -2*x + 6*(y + 1) - 4 ≤ n ∧ -2*x - 6*(y + 1) + 5 ≤ n ∧ 3*x + 3*(y + 1) - 3 ≤ n ∧ 3*x - 3*(y + 1) + 1 ≤ n ∧ -3*x + 3*(y + 1) - 1 ≤ n ∧ -3*x - 3*(y + 1) + 3 ≤ n) ∨
    (8*y ≤ n ∧ -8*y ≤ n ∧ x + 7*y ≤ n ∧ -x - 7*y ≤ n ∧ x - 7*y ≤ n ∧ -x + 7*y ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y ≤ n ∧ -2*x + 6*y ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y ≤ n ∧ -3*x + 3*y ≤ n ∧ -3*x - 3*y ≤ n ∧ (x = y → 0 < x → 8*x + 1 ≤ n) ∧ (x = y → x < 0 → -8*x + 1 ≤ n)) ∨
    (8*y ≤ n ∧ -8*y ≤ n ∧ 2*(x - 1) + 6*y + 1 ≤ n ∧ 2*(x - 1) - 6*y + 1 ≤ n ∧ -2*(x - 1) + 6*y - 1 ≤ n ∧ -2*(x - 1) - 6*y - 1 ≤ n ∧ 3*(x - 1) + 3*y + 1 ≤ n ∧ 3*(x - 1) - 3*y + 1 ≤ n ∧ -3*(x - 1) + 3*y - 1 ≤ n ∧ -3*(x - 1) - 3*y - 1 ≤ n) := by
  by_cases h0 : 8*y + 1 ≤ n ∧ -8*y - 1 ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y - 1 ≤ n ∧ -2*x + 6*y + 1 ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y - 1 ≤ n ∧ -3*x + 3*y + 1 ≤ n ∧ -3*x - 3*y + 1 ≤ n
  · exact Or.inl h0
  by_cases c2 : y < 0
  · exact Or.inr (Or.inl (by omega))
  · by_cases c4 : 0 < x
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    · exact Or.inr (Or.inr (Or.inl (by omega)))

lemma down_B {x y n : ℤ} (hn : 0 ≤ n) (h : 8*y ≤ n + 1 ∧ -8*y ≤ n + 1 ∧ x + 7*y ≤ n + 1 ∧ -x - 7*y ≤ n + 1 ∧ x - 7*y ≤ n + 1 ∧ -x + 7*y ≤ n + 1 ∧ 2*x + 6*y ≤ n + 1 ∧ 2*x - 6*y ≤ n + 1 ∧ -2*x + 6*y ≤ n + 1 ∧ -2*x - 6*y ≤ n + 1 ∧ 3*x + 3*y ≤ n + 1 ∧ 3*x - 3*y ≤ n + 1 ∧ -3*x + 3*y ≤ n + 1 ∧ -3*x - 3*y ≤ n + 1 ∧ (x = y → 0 < x → 8*x + 1 ≤ n + 1) ∧ (x = y → x < 0 → -8*x + 1 ≤ n + 1)) :
    (8*y ≤ n ∧ -8*y ≤ n ∧ x + 7*y ≤ n ∧ -x - 7*y ≤ n ∧ x - 7*y ≤ n ∧ -x + 7*y ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y ≤ n ∧ -2*x + 6*y ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y ≤ n ∧ -3*x + 3*y ≤ n ∧ -3*x - 3*y ≤ n ∧ (x = y → 0 < x → 8*x + 1 ≤ n) ∧ (x = y → x < 0 → -8*x + 1 ≤ n)) ∨
    (8*y + 1 ≤ n ∧ -8*y - 1 ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y - 1 ≤ n ∧ -2*x + 6*y + 1 ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y - 1 ≤ n ∧ -3*x + 3*y + 1 ≤ n ∧ -3*x - 3*y + 1 ≤ n) ∨
    (8*y ≤ n ∧ -8*y ≤ n ∧ 2*x + 6*y + 1 ≤ n ∧ 2*x - 6*y + 1 ≤ n ∧ -2*x + 6*y - 1 ≤ n ∧ -2*x - 6*y - 1 ≤ n ∧ 3*x + 3*y + 1 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y - 1 ≤ n) ∨
    (8*y - 1 ≤ n ∧ -8*y + 1 ≤ n ∧ x + 7*y ≤ n ∧ -x - 7*y + 1 ≤ n ∧ x - 7*y + 1 ≤ n ∧ -x + 7*y - 1 ≤ n ∧ 2*x + 6*y - 1 ≤ n ∧ 2*x - 6*y + 1 ≤ n ∧ -2*x + 6*y - 1 ≤ n ∧ -2*x - 6*y + 1 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y ≤ n ∧ -3*x + 3*y ≤ n ∧ -3*x - 3*y + 1 ≤ n ∧ (x = y → x < 0 → -8*x + 2 ≤ n)) := by
  by_cases h0 : 8*y ≤ n ∧ -8*y ≤ n ∧ x + 7*y ≤ n ∧ -x - 7*y ≤ n ∧ x - 7*y ≤ n ∧ -x + 7*y ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y ≤ n ∧ -2*x + 6*y ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y ≤ n ∧ -3*x + 3*y ≤ n ∧ -3*x - 3*y ≤ n ∧ (x = y → 0 < x → 8*x + 1 ≤ n) ∧ (x = y → x < 0 → -8*x + 1 ≤ n)
  · exact Or.inl h0
  by_cases c2 : 0 < y
  · by_cases c4 : -3*x + 3*y = n + 1
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  · by_cases c4 : -2*x - 6*y = n + 1
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · by_cases c6 : -3*x - 3*y = n + 1
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inl (by omega))

lemma down_C {x y n : ℤ} (hn : 0 ≤ n) (h : 8*y ≤ n + 1 ∧ -8*y ≤ n + 1 ∧ 2*x + 6*y + 1 ≤ n + 1 ∧ 2*x - 6*y + 1 ≤ n + 1 ∧ -2*x + 6*y - 1 ≤ n + 1 ∧ -2*x - 6*y - 1 ≤ n + 1 ∧ 3*x + 3*y + 1 ≤ n + 1 ∧ 3*x - 3*y + 1 ≤ n + 1 ∧ -3*x + 3*y - 1 ≤ n + 1 ∧ -3*x - 3*y - 1 ≤ n + 1) :
    (8*y ≤ n ∧ -8*y ≤ n ∧ 2*x + 6*y + 1 ≤ n ∧ 2*x - 6*y + 1 ≤ n ∧ -2*x + 6*y - 1 ≤ n ∧ -2*x - 6*y - 1 ≤ n ∧ 3*x + 3*y + 1 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y - 1 ≤ n) ∨
    (8*y + 1 ≤ n ∧ -8*y - 1 ≤ n ∧ 2*(x + 1) + 6*y ≤ n ∧ 2*(x + 1) - 6*y - 1 ≤ n ∧ -2*(x + 1) + 6*y + 1 ≤ n ∧ -2*(x + 1) - 6*y ≤ n ∧ 3*(x + 1) + 3*y - 1 ≤ n ∧ 3*(x + 1) - 3*y - 1 ≤ n ∧ -3*(x + 1) + 3*y + 1 ≤ n ∧ -3*(x + 1) - 3*y + 1 ≤ n) ∨
    (8*y ≤ n ∧ -8*y ≤ n ∧ x + 7*y ≤ n ∧ -x - 7*y ≤ n ∧ x - 7*y ≤ n ∧ -x + 7*y ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y ≤ n ∧ -2*x + 6*y ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y ≤ n ∧ -3*x + 3*y ≤ n ∧ -3*x - 3*y ≤ n ∧ (x = y → 0 < x → 8*x + 1 ≤ n) ∧ (x = y → x < 0 → -8*x + 1 ≤ n)) ∨
    (8*y - 1 ≤ n ∧ -8*y + 1 ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y + 2 ≤ n ∧ -2*x + 6*y - 2 ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y + 1 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y - 1 ≤ n) := by
  by_cases h0 : 8*y ≤ n ∧ -8*y ≤ n ∧ 2*x + 6*y + 1 ≤ n ∧ 2*x - 6*y + 1 ≤ n ∧ -2*x + 6*y - 1 ≤ n ∧ -2*x - 6*y - 1 ≤ n ∧ 3*x + 3*y + 1 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y - 1 ≤ n
  · exact Or.inl h0
  by_cases c2 : 0 < y
  · by_cases c4 : 3*x + 3*y + 1 = n + 1
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  · by_cases c4 : 2*x - 6*y + 1 = n + 1
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · by_cases c6 : 3*x - 3*y + 1 = n + 1
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inl (by omega))

lemma down_D {x y n : ℤ} (hn : 0 ≤ n) (h : 8*y - 1 ≤ n + 1 ∧ -8*y + 1 ≤ n + 1 ∧ x + 7*y ≤ n + 1 ∧ -x - 7*y + 1 ≤ n + 1 ∧ x - 7*y + 1 ≤ n + 1 ∧ -x + 7*y - 1 ≤ n + 1 ∧ 2*x + 6*y - 1 ≤ n + 1 ∧ 2*x - 6*y + 1 ≤ n + 1 ∧ -2*x + 6*y - 1 ≤ n + 1 ∧ -2*x - 6*y + 1 ≤ n + 1 ∧ 3*x + 3*y - 1 ≤ n + 1 ∧ 3*x - 3*y ≤ n + 1 ∧ -3*x + 3*y ≤ n + 1 ∧ -3*x - 3*y + 1 ≤ n + 1 ∧ (x = y → x < 0 → -8*x + 2 ≤ n + 1)) :
    (8*y - 1 ≤ n ∧ -8*y + 1 ≤ n ∧ x + 7*y ≤ n ∧ -x - 7*y + 1 ≤ n ∧ x - 7*y + 1 ≤ n ∧ -x + 7*y - 1 ≤ n ∧ 2*x + 6*y - 1 ≤ n ∧ 2*x - 6*y + 1 ≤ n ∧ -2*x + 6*y - 1 ≤ n ∧ -2*x - 6*y + 1 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y ≤ n ∧ -3*x + 3*y ≤ n ∧ -3*x - 3*y + 1 ≤ n ∧ (x = y → x < 0 → -8*x + 2 ≤ n)) ∨
    (8*y ≤ n ∧ -8*y ≤ n ∧ x + 7*y ≤ n ∧ -x - 7*y ≤ n ∧ x - 7*y ≤ n ∧ -x + 7*y ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y ≤ n ∧ -2*x + 6*y ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y ≤ n ∧ -3*x + 3*y ≤ n ∧ -3*x - 3*y ≤ n ∧ (x = y → 0 < x → 8*x + 1 ≤ n) ∧ (x = y → x < 0 → -8*x + 1 ≤ n)) ∨
    (8*y - 2 ≤ n ∧ -8*y + 2 ≤ n ∧ 2*x + 6*y - 1 ≤ n ∧ 2*x - 6*y + 2 ≤ n ∧ -2*x + 6*y - 2 ≤ n ∧ -2*x - 6*y + 1 ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y ≤ n) ∨
    (8*y - 1 ≤ n ∧ -8*y + 1 ≤ n ∧ 2*(x - 1) + 6*y ≤ n ∧ 2*(x - 1) - 6*y + 2 ≤ n ∧ -2*(x - 1) + 6*y - 2 ≤ n ∧ -2*(x - 1) - 6*y ≤ n ∧ 3*(x - 1) + 3*y + 1 ≤ n ∧ 3*(x - 1) - 3*y + 2 ≤ n ∧ -3*(x - 1) + 3*y - 2 ≤ n ∧ -3*(x - 1) - 3*y - 1 ≤ n) := by
  by_cases h0 : 8*y - 1 ≤ n ∧ -8*y + 1 ≤ n ∧ x + 7*y ≤ n ∧ -x - 7*y + 1 ≤ n ∧ x - 7*y + 1 ≤ n ∧ -x + 7*y - 1 ≤ n ∧ 2*x + 6*y - 1 ≤ n ∧ 2*x - 6*y + 1 ≤ n ∧ -2*x + 6*y - 1 ≤ n ∧ -2*x - 6*y + 1 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y ≤ n ∧ -3*x + 3*y ≤ n ∧ -3*x - 3*y + 1 ≤ n ∧ (x = y → x < 0 → -8*x + 2 ≤ n)
  · exact Or.inl h0
  by_cases c2 : 0 < y
  · by_cases c4 : 2*x + 6*y - 1 = n + 1
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    · by_cases c6 : 3*x + 3*y - 1 = n + 1
      · exact Or.inr (Or.inr (Or.inr (by omega)))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
  · by_cases c4 : 3*x - 3*y = n + 1
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    · exact Or.inr (Or.inl (by omega))

lemma down_E {x y n : ℤ} (hn : 0 ≤ n) (h : 8*y - 1 ≤ n + 1 ∧ -8*y + 1 ≤ n + 1 ∧ 2*x + 6*y ≤ n + 1 ∧ 2*x - 6*y + 2 ≤ n + 1 ∧ -2*x + 6*y - 2 ≤ n + 1 ∧ -2*x - 6*y ≤ n + 1 ∧ 3*x + 3*y + 1 ≤ n + 1 ∧ 3*x - 3*y + 2 ≤ n + 1 ∧ -3*x + 3*y - 2 ≤ n + 1 ∧ -3*x - 3*y - 1 ≤ n + 1) :
    (8*y - 1 ≤ n ∧ -8*y + 1 ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y + 2 ≤ n ∧ -2*x + 6*y - 2 ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y + 1 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y - 1 ≤ n) ∨
    (8*y ≤ n ∧ -8*y ≤ n ∧ 2*x + 6*y + 1 ≤ n ∧ 2*x - 6*y + 1 ≤ n ∧ -2*x + 6*y - 1 ≤ n ∧ -2*x - 6*y - 1 ≤ n ∧ 3*x + 3*y + 1 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y - 1 ≤ n) ∨
    (8*y - 1 ≤ n ∧ -8*y + 1 ≤ n ∧ (x + 1) + 7*y ≤ n ∧ -(x + 1) - 7*y + 1 ≤ n ∧ (x + 1) - 7*y + 1 ≤ n ∧ -(x + 1) + 7*y - 1 ≤ n ∧ 2*(x + 1) + 6*y - 1 ≤ n ∧ 2*(x + 1) - 6*y + 1 ≤ n ∧ -2*(x + 1) + 6*y - 1 ≤ n ∧ -2*(x + 1) - 6*y + 1 ≤ n ∧ 3*(x + 1) + 3*y - 1 ≤ n ∧ 3*(x + 1) - 3*y ≤ n ∧ -3*(x + 1) + 3*y ≤ n ∧ -3*(x + 1) - 3*y + 1 ≤ n ∧ ((x + 1) = y → (x + 1) < 0 → -8*(x + 1) + 2 ≤ n)) ∨
    (8*y - 2 ≤ n ∧ -8*y + 2 ≤ n ∧ 2*x + 6*y - 1 ≤ n ∧ 2*x - 6*y + 2 ≤ n ∧ -2*x + 6*y - 2 ≤ n ∧ -2*x - 6*y + 1 ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y ≤ n) := by
  by_cases h0 : 8*y - 1 ≤ n ∧ -8*y + 1 ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y + 2 ≤ n ∧ -2*x + 6*y - 2 ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y + 1 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y - 1 ≤ n
  · exact Or.inl h0
  by_cases c2 : 0 < y
  · by_cases c4 : -2*x + 6*y - 2 = n + 1
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · by_cases c6 : -3*x + 3*y - 2 = n + 1
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
  · by_cases c4 : -3*x - 3*y - 1 = n + 1
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inl (by omega))

lemma down_F {x y n : ℤ} (hn : 0 ≤ n) (h : 8*y - 2 ≤ n + 1 ∧ -8*y + 2 ≤ n + 1 ∧ 2*x + 6*y - 1 ≤ n + 1 ∧ 2*x - 6*y + 2 ≤ n + 1 ∧ -2*x + 6*y - 2 ≤ n + 1 ∧ -2*x - 6*y + 1 ≤ n + 1 ∧ 3*x + 3*y ≤ n + 1 ∧ 3*x - 3*y + 1 ≤ n + 1 ∧ -3*x + 3*y - 1 ≤ n + 1 ∧ -3*x - 3*y ≤ n + 1) :
    (8*y - 2 ≤ n ∧ -8*y + 2 ≤ n ∧ 2*x + 6*y - 1 ≤ n ∧ 2*x - 6*y + 2 ≤ n ∧ -2*x + 6*y - 2 ≤ n ∧ -2*x - 6*y + 1 ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y ≤ n) ∨
    (8*y - 1 ≤ n ∧ -8*y + 1 ≤ n ∧ x + 7*y ≤ n ∧ -x - 7*y + 1 ≤ n ∧ x - 7*y + 1 ≤ n ∧ -x + 7*y - 1 ≤ n ∧ 2*x + 6*y - 1 ≤ n ∧ 2*x - 6*y + 1 ≤ n ∧ -2*x + 6*y - 1 ≤ n ∧ -2*x - 6*y + 1 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y ≤ n ∧ -3*x + 3*y ≤ n ∧ -3*x - 3*y + 1 ≤ n ∧ (x = y → x < 0 → -8*x + 2 ≤ n)) ∨
    (8*y - 1 ≤ n ∧ -8*y + 1 ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y + 2 ≤ n ∧ -2*x + 6*y - 2 ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y + 1 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y - 1 ≤ n) ∨
    (8*y - 3 ≤ n ∧ -8*y + 3 ≤ n ∧ 2*x + 6*y - 2 ≤ n ∧ 2*x - 6*y + 3 ≤ n ∧ -2*x + 6*y - 3 ≤ n ∧ -2*x - 6*y + 2 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y + 1 ≤ n) := by
  by_cases h0 : 8*y - 2 ≤ n ∧ -8*y + 2 ≤ n ∧ 2*x + 6*y - 1 ≤ n ∧ 2*x - 6*y + 2 ≤ n ∧ -2*x + 6*y - 2 ≤ n ∧ -2*x - 6*y + 1 ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y ≤ n
  · exact Or.inl h0
  by_cases c2 : 0 < y
  · exact Or.inr (Or.inr (Or.inr (by omega)))
  · by_cases c4 : x < 0
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inl (by omega))

lemma down_G {x y n : ℤ} (hn : 0 ≤ n) (h : 8*y - 3 ≤ n + 1 ∧ -8*y + 3 ≤ n + 1 ∧ 2*x + 6*y - 2 ≤ n + 1 ∧ 2*x - 6*y + 3 ≤ n + 1 ∧ -2*x + 6*y - 3 ≤ n + 1 ∧ -2*x - 6*y + 2 ≤ n + 1 ∧ 3*x + 3*y - 1 ≤ n + 1 ∧ 3*x - 3*y + 2 ≤ n + 1 ∧ -3*x + 3*y - 2 ≤ n + 1 ∧ -3*x - 3*y + 1 ≤ n + 1) :
    (8*y - 3 ≤ n ∧ -8*y + 3 ≤ n ∧ 2*x + 6*y - 2 ≤ n ∧ 2*x - 6*y + 3 ≤ n ∧ -2*x + 6*y - 3 ≤ n ∧ -2*x - 6*y + 2 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y + 1 ≤ n) ∨
    (8*y - 2 ≤ n ∧ -8*y + 2 ≤ n ∧ 2*x + 6*y - 1 ≤ n ∧ 2*x - 6*y + 2 ≤ n ∧ -2*x + 6*y - 2 ≤ n ∧ -2*x - 6*y + 1 ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y ≤ n) ∨
    (8*y - 4 ≤ n ∧ -8*y + 4 ≤ n ∧ 2*x + 6*y - 3 ≤ n ∧ 2*x - 6*y + 3 ≤ n ∧ -2*x + 6*y - 3 ≤ n ∧ -2*x - 6*y + 3 ≤ n ∧ 3*x + 3*y - 2 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y + 2 ≤ n) ∨
    (8*y - 4 ≤ n ∧ -8*y + 4 ≤ n ∧ x + 7*y - 2 ≤ n ∧ -x - 7*y + 4 ≤ n ∧ 2*x + 6*y - 2 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 2 ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y + 3 ≤ n ∧ -3*x + 3*y - 3 ≤ n ∧ -3*x - 3*y ≤ n) := by
  by_cases h0 : 8*y - 3 ≤ n ∧ -8*y + 3 ≤ n ∧ 2*x + 6*y - 2 ≤ n ∧ 2*x - 6*y + 3 ≤ n ∧ -2*x + 6*y - 3 ≤ n ∧ -2*x - 6*y + 2 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y + 1 ≤ n
  · exact Or.inl h0
  by_cases c2 : 0 < y
  · by_cases c4 : x < 0
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inl (by omega))

lemma down_H {x y n : ℤ} (hn : 0 ≤ n) (h : 8*y - 4 ≤ n + 1 ∧ -8*y + 4 ≤ n + 1 ∧ 2*x + 6*y - 3 ≤ n + 1 ∧ 2*x - 6*y + 3 ≤ n + 1 ∧ -2*x + 6*y - 3 ≤ n + 1 ∧ -2*x - 6*y + 3 ≤ n + 1 ∧ 3*x + 3*y - 2 ≤ n + 1 ∧ 3*x - 3*y + 1 ≤ n + 1 ∧ -3*x + 3*y - 1 ≤ n + 1 ∧ -3*x - 3*y + 2 ≤ n + 1) :
    (8*y - 4 ≤ n ∧ -8*y + 4 ≤ n ∧ 2*x + 6*y - 3 ≤ n ∧ 2*x - 6*y + 3 ≤ n ∧ -2*x + 6*y - 3 ≤ n ∧ -2*x - 6*y + 3 ≤ n ∧ 3*x + 3*y - 2 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y + 2 ≤ n) ∨
    (8*y - 3 ≤ n ∧ -8*y + 3 ≤ n ∧ 2*x + 6*y - 2 ≤ n ∧ 2*x - 6*y + 3 ≤ n ∧ -2*x + 6*y - 3 ≤ n ∧ -2*x - 6*y + 2 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y + 1 ≤ n) ∨
    (8*y - 4 ≤ n ∧ -8*y + 4 ≤ n ∧ (x - 1) + 7*y - 2 ≤ n ∧ -(x - 1) - 7*y + 4 ≤ n ∧ 2*(x - 1) + 6*y - 2 ≤ n ∧ 2*(x - 1) - 6*y + 4 ≤ n ∧ -2*(x - 1) + 6*y - 4 ≤ n ∧ -2*(x - 1) - 6*y + 2 ≤ n ∧ 3*(x - 1) + 3*y ≤ n ∧ 3*(x - 1) - 3*y + 3 ≤ n ∧ -3*(x - 1) + 3*y - 3 ≤ n ∧ -3*(x - 1) - 3*y ≤ n) ∨
    (8*y - 5 ≤ n ∧ -8*y + 5 ≤ n ∧ 2*x + 6*y - 4 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 4 ≤ n ∧ 3*x + 3*y - 2 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y + 2 ≤ n) := by
  by_cases h0 : 8*y - 4 ≤ n ∧ -8*y + 4 ≤ n ∧ 2*x + 6*y - 3 ≤ n ∧ 2*x - 6*y + 3 ≤ n ∧ -2*x + 6*y - 3 ≤ n ∧ -2*x - 6*y + 3 ≤ n ∧ 3*x + 3*y - 2 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y + 2 ≤ n
  · exact Or.inl h0
  by_cases c2 : 0 < y
  · by_cases c4 : 3*x + 3*y - 2 = n + 1
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  · by_cases c4 : 2*x - 6*y + 3 = n + 1
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · by_cases c6 : 3*x - 3*y + 1 = n + 1
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inl (by omega))

lemma down_I {x y n : ℤ} (hn : 0 ≤ n) (h : 8*y - 4 ≤ n + 1 ∧ -8*y + 4 ≤ n + 1 ∧ x + 7*y - 2 ≤ n + 1 ∧ -x - 7*y + 4 ≤ n + 1 ∧ 2*x + 6*y - 2 ≤ n + 1 ∧ 2*x - 6*y + 4 ≤ n + 1 ∧ -2*x + 6*y - 4 ≤ n + 1 ∧ -2*x - 6*y + 2 ≤ n + 1 ∧ 3*x + 3*y ≤ n + 1 ∧ 3*x - 3*y + 3 ≤ n + 1 ∧ -3*x + 3*y - 3 ≤ n + 1 ∧ -3*x - 3*y ≤ n + 1) :
    (8*y - 4 ≤ n ∧ -8*y + 4 ≤ n ∧ x + 7*y - 2 ≤ n ∧ -x - 7*y + 4 ≤ n ∧ 2*x + 6*y - 2 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 2 ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y + 3 ≤ n ∧ -3*x + 3*y - 3 ≤ n ∧ -3*x - 3*y ≤ n) ∨
    (8*y - 3 ≤ n ∧ -8*y + 3 ≤ n ∧ 2*x + 6*y - 2 ≤ n ∧ 2*x - 6*y + 3 ≤ n ∧ -2*x + 6*y - 3 ≤ n ∧ -2*x - 6*y + 2 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y + 1 ≤ n) ∨
    (8*y - 4 ≤ n ∧ -8*y + 4 ≤ n ∧ 2*(x + 1) + 6*y - 3 ≤ n ∧ 2*(x + 1) - 6*y + 3 ≤ n ∧ -2*(x + 1) + 6*y - 3 ≤ n ∧ -2*(x + 1) - 6*y + 3 ≤ n ∧ 3*(x + 1) + 3*y - 2 ≤ n ∧ 3*(x + 1) - 3*y + 1 ≤ n ∧ -3*(x + 1) + 3*y - 1 ≤ n ∧ -3*(x + 1) - 3*y + 2 ≤ n) ∨
    (8*y - 5 ≤ n ∧ -8*y + 5 ≤ n ∧ x + 7*y - 3 ≤ n ∧ -x - 7*y + 5 ≤ n ∧ 2*x + 6*y - 3 ≤ n ∧ 2*x - 6*y + 5 ≤ n ∧ -2*x + 6*y - 5 ≤ n ∧ -2*x - 6*y + 3 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y + 3 ≤ n ∧ -3*x + 3*y - 3 ≤ n ∧ -3*x - 3*y + 1 ≤ n) := by
  by_cases h0 : 8*y - 4 ≤ n ∧ -8*y + 4 ≤ n ∧ x + 7*y - 2 ≤ n ∧ -x - 7*y + 4 ≤ n ∧ 2*x + 6*y - 2 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 2 ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y + 3 ≤ n ∧ -3*x + 3*y - 3 ≤ n ∧ -3*x - 3*y ≤ n
  · exact Or.inl h0
  by_cases c2 : 0 < y
  · by_cases c4 : -3*x + 3*y - 3 = n + 1
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  · by_cases c4 : -2*x - 6*y + 2 = n + 1
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · by_cases c6 : -3*x - 3*y = n + 1
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inl (by omega))

lemma down_J {x y n : ℤ} (hn : 0 ≤ n) (h : 8*y - 5 ≤ n + 1 ∧ -8*y + 5 ≤ n + 1 ∧ 2*x + 6*y - 4 ≤ n + 1 ∧ 2*x - 6*y + 4 ≤ n + 1 ∧ -2*x + 6*y - 4 ≤ n + 1 ∧ -2*x - 6*y + 4 ≤ n + 1 ∧ 3*x + 3*y - 2 ≤ n + 1 ∧ 3*x - 3*y + 2 ≤ n + 1 ∧ -3*x + 3*y - 2 ≤ n + 1 ∧ -3*x - 3*y + 2 ≤ n + 1) :
    (8*y - 5 ≤ n ∧ -8*y + 5 ≤ n ∧ 2*x + 6*y - 4 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 4 ≤ n ∧ 3*x + 3*y - 2 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y + 2 ≤ n) ∨
    (8*y - 4 ≤ n ∧ -8*y + 4 ≤ n ∧ 2*x + 6*y - 3 ≤ n ∧ 2*x - 6*y + 3 ≤ n ∧ -2*x + 6*y - 3 ≤ n ∧ -2*x - 6*y + 3 ≤ n ∧ 3*x + 3*y - 2 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y + 2 ≤ n) ∨
    (8*y - 6 ≤ n ∧ -8*y + 6 ≤ n ∧ 2*x + 6*y - 5 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 5 ≤ n ∧ 3*x + 3*y - 3 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y + 3 ≤ n) ∨
    (8*y - 5 ≤ n ∧ -8*y + 5 ≤ n ∧ x + 7*y - 3 ≤ n ∧ -x - 7*y + 5 ≤ n ∧ 2*x + 6*y - 3 ≤ n ∧ 2*x - 6*y + 5 ≤ n ∧ -2*x + 6*y - 5 ≤ n ∧ -2*x - 6*y + 3 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y + 3 ≤ n ∧ -3*x + 3*y - 3 ≤ n ∧ -3*x - 3*y + 1 ≤ n) := by
  by_cases h0 : 8*y - 5 ≤ n ∧ -8*y + 5 ≤ n ∧ 2*x + 6*y - 4 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 4 ≤ n ∧ 3*x + 3*y - 2 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y + 2 ≤ n
  · exact Or.inl h0
  by_cases c2 : 0 < y
  · by_cases c4 : -2*x + 6*y - 4 = n + 1
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    · by_cases c6 : -3*x + 3*y - 2 = n + 1
      · exact Or.inr (Or.inr (Or.inr (by omega)))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
  · by_cases c4 : -3*x - 3*y + 2 = n + 1
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    · exact Or.inr (Or.inl (by omega))

lemma down_K {x y n : ℤ} (hn : 0 ≤ n) (h : 8*y - 5 ≤ n + 1 ∧ -8*y + 5 ≤ n + 1 ∧ x + 7*y - 3 ≤ n + 1 ∧ -x - 7*y + 5 ≤ n + 1 ∧ 2*x + 6*y - 3 ≤ n + 1 ∧ 2*x - 6*y + 5 ≤ n + 1 ∧ -2*x + 6*y - 5 ≤ n + 1 ∧ -2*x - 6*y + 3 ≤ n + 1 ∧ 3*x + 3*y - 1 ≤ n + 1 ∧ 3*x - 3*y + 3 ≤ n + 1 ∧ -3*x + 3*y - 3 ≤ n + 1 ∧ -3*x - 3*y + 1 ≤ n + 1) :
    (8*y - 5 ≤ n ∧ -8*y + 5 ≤ n ∧ x + 7*y - 3 ≤ n ∧ -x - 7*y + 5 ≤ n ∧ 2*x + 6*y - 3 ≤ n ∧ 2*x - 6*y + 5 ≤ n ∧ -2*x + 6*y - 5 ≤ n ∧ -2*x - 6*y + 3 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y + 3 ≤ n ∧ -3*x + 3*y - 3 ≤ n ∧ -3*x - 3*y + 1 ≤ n) ∨
    (8*y - 4 ≤ n ∧ -8*y + 4 ≤ n ∧ x + 7*y - 2 ≤ n ∧ -x - 7*y + 4 ≤ n ∧ 2*x + 6*y - 2 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 2 ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y + 3 ≤ n ∧ -3*x + 3*y - 3 ≤ n ∧ -3*x - 3*y ≤ n) ∨
    (8*y - 5 ≤ n ∧ -8*y + 5 ≤ n ∧ 2*x + 6*y - 4 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 4 ≤ n ∧ 3*x + 3*y - 2 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y + 2 ≤ n) ∨
    (8*y - 6 ≤ n ∧ -8*y + 6 ≤ n ∧ 2*(x + 1) + 6*y - 5 ≤ n ∧ 2*(x + 1) - 6*y + 4 ≤ n ∧ -2*(x + 1) + 6*y - 4 ≤ n ∧ -2*(x + 1) - 6*y + 5 ≤ n ∧ 3*(x + 1) + 3*y - 3 ≤ n ∧ 3*(x + 1) - 3*y + 1 ≤ n ∧ -3*(x + 1) + 3*y - 1 ≤ n ∧ -3*(x + 1) - 3*y + 3 ≤ n) := by
  by_cases h0 : 8*y - 5 ≤ n ∧ -8*y + 5 ≤ n ∧ x + 7*y - 3 ≤ n ∧ -x - 7*y + 5 ≤ n ∧ 2*x + 6*y - 3 ≤ n ∧ 2*x - 6*y + 5 ≤ n ∧ -2*x + 6*y - 5 ≤ n ∧ -2*x - 6*y + 3 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y + 3 ≤ n ∧ -3*x + 3*y - 3 ≤ n ∧ -3*x - 3*y + 1 ≤ n
  · exact Or.inl h0
  by_cases c2 : 0 < y
  · by_cases c4 : 2*x + 6*y - 3 = n + 1
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · by_cases c6 : 3*x + 3*y - 1 = n + 1
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
  · by_cases c4 : 3*x - 3*y + 3 = n + 1
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inl (by omega))

lemma down_L {x y n : ℤ} (hn : 0 ≤ n) (h : 8*y - 6 ≤ n + 1 ∧ -8*y + 6 ≤ n + 1 ∧ 2*x + 6*y - 5 ≤ n + 1 ∧ 2*x - 6*y + 4 ≤ n + 1 ∧ -2*x + 6*y - 4 ≤ n + 1 ∧ -2*x - 6*y + 5 ≤ n + 1 ∧ 3*x + 3*y - 3 ≤ n + 1 ∧ 3*x - 3*y + 1 ≤ n + 1 ∧ -3*x + 3*y - 1 ≤ n + 1 ∧ -3*x - 3*y + 3 ≤ n + 1) :
    (8*y - 6 ≤ n ∧ -8*y + 6 ≤ n ∧ 2*x + 6*y - 5 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 5 ≤ n ∧ 3*x + 3*y - 3 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y + 3 ≤ n) ∨
    (8*(y - 1) + 1 ≤ n ∧ -8*(y - 1) - 1 ≤ n ∧ 2*x + 6*(y - 1) ≤ n ∧ 2*x - 6*(y - 1) - 1 ≤ n ∧ -2*x + 6*(y - 1) + 1 ≤ n ∧ -2*x - 6*(y - 1) ≤ n ∧ 3*x + 3*(y - 1) - 1 ≤ n ∧ 3*x - 3*(y - 1) - 1 ≤ n ∧ -3*x + 3*(y - 1) + 1 ≤ n ∧ -3*x - 3*(y - 1) + 1 ≤ n) ∨
    (8*y - 5 ≤ n ∧ -8*y + 5 ≤ n ∧ 2*x + 6*y - 4 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 4 ≤ n ∧ 3*x + 3*y - 2 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y + 2 ≤ n) ∨
    (8*y - 5 ≤ n ∧ -8*y + 5 ≤ n ∧ (x - 1) + 7*y - 3 ≤ n ∧ -(x - 1) - 7*y + 5 ≤ n ∧ 2*(x - 1) + 6*y - 3 ≤ n ∧ 2*(x - 1) - 6*y + 5 ≤ n ∧ -2*(x - 1) + 6*y - 5 ≤ n ∧ -2*(x - 1) - 6*y + 3 ≤ n ∧ 3*(x - 1) + 3*y - 1 ≤ n ∧ 3*(x - 1) - 3*y + 3 ≤ n ∧ -3*(x - 1) + 3*y - 3 ≤ n ∧ -3*(x - 1) - 3*y + 1 ≤ n) := by
  by_cases h0 : 8*y - 6 ≤ n ∧ -8*y + 6 ≤ n ∧ 2*x + 6*y - 5 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 5 ≤ n ∧ 3*x + 3*y - 3 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y + 3 ≤ n
  · exact Or.inl h0
  by_cases c2 : 0 < y
  · exact Or.inr (Or.inl (by omega))
  · by_cases c4 : 0 < x
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    · exact Or.inr (Or.inr (Or.inl (by omega)))

lemma mem_ball (n : ℕ) : ∀ v, v ∈ ball n ↔ Q v n := by
  induction n with
  | zero => intro v; rw [Nat.cast_zero, Q_zero]; simp [ball]
  | succ n ih =>
    intro v
    have h1 : v ∈ ball (n+1) ↔ Q v n ∨ ∃ u ∈ neighbors v, Q u n := by
      simp only [ball, Finset.mem_union, Finset.mem_biUnion, ih, nb_symm _ v]
      simp only [and_comm]
    rw [h1, Nat.cast_succ]
    have hn : (0:ℤ) ≤ n := Int.natCast_nonneg n
    generalize (n:ℤ) = m at hn
    obtain ⟨x, y, s⟩ := v
    cases s
    · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      constructor
      · rintro (h | h | h | h)
        · simp only [Q] at h ⊢; omega
        · exact up_A0 h
        · exact up_A1 h
        · exact up_A2 h
      · exact down_A hn
    · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      constructor
      · rintro (h | h | h | h)
        · simp only [Q] at h ⊢; omega
        · exact up_B0 h
        · exact up_B1 h
        · exact up_B2 h
      · exact down_B hn
    · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      constructor
      · rintro (h | h | h | h)
        · simp only [Q] at h ⊢; omega
        · exact up_C0 h
        · exact up_C1 h
        · exact up_C2 h
      · exact down_C hn
    · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      constructor
      · rintro (h | h | h | h)
        · simp only [Q] at h ⊢; omega
        · exact up_D0 h
        · exact up_D1 h
        · exact up_D2 h
      · exact down_D hn
    · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      constructor
      · rintro (h | h | h | h)
        · simp only [Q] at h ⊢; omega
        · exact up_E0 h
        · exact up_E1 h
        · exact up_E2 h
      · exact down_E hn
    · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      constructor
      · rintro (h | h | h | h)
        · simp only [Q] at h ⊢; omega
        · exact up_F0 h
        · exact up_F1 h
        · exact up_F2 h
      · exact down_F hn
    · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      constructor
      · rintro (h | h | h | h)
        · simp only [Q] at h ⊢; omega
        · exact up_G0 h
        · exact up_G1 h
        · exact up_G2 h
      · exact down_G hn
    · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      constructor
      · rintro (h | h | h | h)
        · simp only [Q] at h ⊢; omega
        · exact up_H0 h
        · exact up_H1 h
        · exact up_H2 h
      · exact down_H hn
    · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      constructor
      · rintro (h | h | h | h)
        · simp only [Q] at h ⊢; omega
        · exact up_I0 h
        · exact up_I1 h
        · exact up_I2 h
      · exact down_I hn
    · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      constructor
      · rintro (h | h | h | h)
        · simp only [Q] at h ⊢; omega
        · exact up_J0 h
        · exact up_J1 h
        · exact up_J2 h
      · exact down_J hn
    · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      constructor
      · rintro (h | h | h | h)
        · simp only [Q] at h ⊢; omega
        · exact up_K0 h
        · exact up_K1 h
        · exact up_K2 h
      · exact down_K hn
    · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      constructor
      · rintro (h | h | h | h)
        · simp only [Q] at h ⊢; omega
        · exact up_L0 h
        · exact up_L1 h
        · exact up_L2 h
      · exact down_L hn

/-- A segment of the sphere with second coordinate (`sy`) or first coordinate (`sx`) free. -/
noncomputable def sy (c : Prop) [Decidable c] (lo hi : ℤ) (f : ℤ → ℤ) : Finset (ℤ × ℤ) :=
  if c then (Finset.Icc lo hi).image fun t => (f t, t) else ∅
noncomputable def sx (c : Prop) [Decidable c] (lo hi z : ℤ) : Finset (ℤ × ℤ) :=
  if c then (Finset.Icc lo hi).image fun t => (t, z) else ∅

lemma mem_sy {c : Prop} [Decidable c] {lo hi : ℤ} {f : ℤ → ℤ} {x y : ℤ} :
    (x, y) ∈ sy c lo hi f ↔ c ∧ lo ≤ y ∧ y ≤ hi ∧ x = f y := by
  unfold sy
  split_ifs with h
  · simp only [Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq, h, true_and]
    constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨h1, h2, rfl⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨y, ⟨h1, h2⟩, h3.symm, rfl⟩
  · simp [h]
lemma mem_sx {c : Prop} [Decidable c] {lo hi z x y : ℤ} :
    (x, y) ∈ sx c lo hi z ↔ c ∧ lo ≤ x ∧ x ≤ hi ∧ y = z := by
  unfold sx
  split_ifs with h
  · simp only [Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq, h, true_and]
    constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨h1, h2, rfl⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨x, ⟨h1, h2⟩, rfl, h3.symm⟩
  · simp [h]
lemma card_sy {c : Prop} [Decidable c] {lo hi : ℤ} {f : ℤ → ℤ} (h : c → lo ≤ hi + 1) :
    ((sy c lo hi f).card : ℤ) = if c then hi + 1 - lo else 0 := by
  unfold sy
  split_ifs with hc
  · rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Int.card_Icc,
      Int.toNat_of_nonneg (by have := h hc; omega)]
  · simp
lemma card_sx {c : Prop} [Decidable c] {lo hi z : ℤ} (h : c → lo ≤ hi + 1) :
    ((sx c lo hi z).card : ℤ) = if c then hi + 1 - lo else 0 := by
  unfold sx
  split_ifs with hc
  · rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Int.card_Icc,
      Int.toNat_of_nonneg (by have := h hc; omega)]
  · simp

/-- The number of points of a segment with data `(c, d, p, q, p', q')`. -/
def cnt (n : ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ → ℤ
  | (c, d, p, q, p', q') =>
    if (n - c) % d = 0 then (p' * n + q') / 24 + 1 - (p * n + q) / 24 else 0

def dA : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(1, 8, -3, 3, 3, -3),
   (-1, 8, -3, 21, 3, 3),
   (0, 2, 2, 16, 3, -6),
   (-1, 2, -3, 21, -2, -2),
   (1, 2, 2, 18, 3, -9),
   (0, 2, -3, 18, -2, -4),
   (-1, 3, 0, 0, 2, -10),
   (-1, 3, -2, 22, 0, -24),
   (1, 3, 0, 0, 2, -8),
   (1, 3, -2, 20, 0, -24)]

noncomputable def T_A (n : ℤ) : Finset (ℤ × ℤ) :=
    sx ((n - (1)) % 8 = 0) (((-3)*n + (3))/24) (((3)*n + (-3))/24) ((n - (1))/8) ∪
    (sx ((n - (-1)) % 8 = 0) (((-3)*n + (21))/24) (((3)*n + (3))/24) (-((n - (-1))/8)) ∪
    (sy ((n - (0)) % 2 = 0) (((2)*n + (16))/24) (((3)*n + (-6))/24) (fun y => (n - (0) - (6)*y)/2) ∪
    (sy ((n - (-1)) % 2 = 0) (((-3)*n + (21))/24) (((-2)*n + (-2))/24) (fun y => (n - (-1) - (-6)*y)/2) ∪
    (sy ((n - (1)) % 2 = 0) (((2)*n + (18))/24) (((3)*n + (-9))/24) (fun y => -((n - (1) - (6)*y)/2)) ∪
    (sy ((n - (0)) % 2 = 0) (((-3)*n + (18))/24) (((-2)*n + (-4))/24) (fun y => -((n - (0) - (-6)*y)/2)) ∪
    (sy ((n - (-1)) % 3 = 0) (((0)*n + (0))/24) (((2)*n + (-10))/24) (fun y => (n - (-1) - (3)*y)/3) ∪
    (sy ((n - (-1)) % 3 = 0) (((-2)*n + (22))/24) (((0)*n + (-24))/24) (fun y => (n - (-1) - (-3)*y)/3) ∪
    (sy ((n - (1)) % 3 = 0) (((0)*n + (0))/24) (((2)*n + (-8))/24) (fun y => -((n - (1) - (3)*y)/3)) ∪
    (sy ((n - (1)) % 3 = 0) (((-2)*n + (20))/24) (((0)*n + (-24))/24) (fun y => -((n - (1) - (-3)*y)/3)))))))))))

lemma mem_A {x y n : ℤ} (hn : 3 ≤ n) :
    (x, y) ∈ T_A n ↔ (8*y + 1 ≤ n ∧ -8*y - 1 ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y - 1 ≤ n ∧ -2*x + 6*y + 1 ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y - 1 ≤ n ∧ -3*x + 3*y + 1 ≤ n ∧ -3*x - 3*y + 1 ≤ n) ∧ ¬(8*y + 1 ≤ n - 1 ∧ -8*y - 1 ≤ n - 1 ∧ 2*x + 6*y ≤ n - 1 ∧ 2*x - 6*y - 1 ≤ n - 1 ∧ -2*x + 6*y + 1 ≤ n - 1 ∧ -2*x - 6*y ≤ n - 1 ∧ 3*x + 3*y - 1 ≤ n - 1 ∧ 3*x - 3*y - 1 ≤ n - 1 ∧ -3*x + 3*y + 1 ≤ n - 1 ∧ -3*x - 3*y + 1 ≤ n - 1) := by
  unfold T_A
  simp only [Finset.mem_union, mem_sx, mem_sy]
  constructor
  · rintro (h | h | h | h | h | h | h | h | h | h)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨h, h1⟩
    by_cases c0 : 8*y + 1 = n
    · clear h1; exact Or.inl (by omega)
    by_cases c1 : -8*y - 1 = n
    · clear h1; exact Or.inr (Or.inl (by omega))
    by_cases c2 : 2*x + 6*y = n
    · clear h1; exact Or.inr (Or.inr (Or.inl (by omega)))
    by_cases c3 : 2*x - 6*y - 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    by_cases c4 : -2*x + 6*y + 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    by_cases c5 : -2*x - 6*y = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    by_cases c6 : 3*x + 3*y - 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    by_cases c7 : 3*x - 3*y - 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    by_cases c8 : -3*x + 3*y + 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    have c9 : -3*x - 3*y + 1 = n := by omega
    clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))

lemma card_A {n : ℤ} (hn : 3 ≤ n) : ((T_A n).card : ℤ) =
    (dA.map (cnt n)).sum := by
  unfold T_A
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [card_sx (by omega), card_sx (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega)]
  simp only [dA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cnt, add_zero]

def dB : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(0, 8, -3, 0, 3, -24),
   (0, 8, -3, 24, 3, 0),
   (1, 8, 3, -3, 3, -3),
   (1, 8, -3, 3, -3, 3),
   (0, 2, 2, 20, 3, -6),
   (0, 2, -3, 24, -2, 0),
   (0, 2, 2, 20, 3, -6),
   (0, 2, -3, 24, -2, 0),
   (0, 3, 0, 0, 2, -6),
   (0, 3, -2, 24, 0, -24),
   (0, 3, 0, 0, 2, -6),
   (0, 3, -2, 24, 0, -24)]

noncomputable def T_B (n : ℤ) : Finset (ℤ × ℤ) :=
    sx ((n - (0)) % 8 = 0) (((-3)*n + (0))/24) (((3)*n + (-24))/24) ((n - (0))/8) ∪
    (sx ((n - (0)) % 8 = 0) (((-3)*n + (24))/24) (((3)*n + (0))/24) (-((n - (0))/8)) ∪
    (sy ((n - (1)) % 8 = 0) (((3)*n + (-3))/24) (((3)*n + (-3))/24) (fun y => y) ∪
    (sy ((n - (1)) % 8 = 0) (((-3)*n + (3))/24) (((-3)*n + (3))/24) (fun y => y) ∪
    (sy ((n - (0)) % 2 = 0) (((2)*n + (20))/24) (((3)*n + (-6))/24) (fun y => (n - (0) - (6)*y)/2) ∪
    (sy ((n - (0)) % 2 = 0) (((-3)*n + (24))/24) (((-2)*n + (0))/24) (fun y => (n - (0) - (-6)*y)/2) ∪
    (sy ((n - (0)) % 2 = 0) (((2)*n + (20))/24) (((3)*n + (-6))/24) (fun y => -((n - (0) - (6)*y)/2)) ∪
    (sy ((n - (0)) % 2 = 0) (((-3)*n + (24))/24) (((-2)*n + (0))/24) (fun y => -((n - (0) - (-6)*y)/2)) ∪
    (sy ((n - (0)) % 3 = 0) (((0)*n + (0))/24) (((2)*n + (-6))/24) (fun y => (n - (0) - (3)*y)/3) ∪
    (sy ((n - (0)) % 3 = 0) (((-2)*n + (24))/24) (((0)*n + (-24))/24) (fun y => (n - (0) - (-3)*y)/3) ∪
    (sy ((n - (0)) % 3 = 0) (((0)*n + (0))/24) (((2)*n + (-6))/24) (fun y => -((n - (0) - (3)*y)/3)) ∪
    (sy ((n - (0)) % 3 = 0) (((-2)*n + (24))/24) (((0)*n + (-24))/24) (fun y => -((n - (0) - (-3)*y)/3)))))))))))))

lemma mem_B {x y n : ℤ} (hn : 3 ≤ n) :
    (x, y) ∈ T_B n ↔ (8*y ≤ n ∧ -8*y ≤ n ∧ x + 7*y ≤ n ∧ -x - 7*y ≤ n ∧ x - 7*y ≤ n ∧ -x + 7*y ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y ≤ n ∧ -2*x + 6*y ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y ≤ n ∧ -3*x + 3*y ≤ n ∧ -3*x - 3*y ≤ n ∧ (x = y → 0 < x → 8*x + 1 ≤ n) ∧ (x = y → x < 0 → -8*x + 1 ≤ n)) ∧ ¬(8*y ≤ n - 1 ∧ -8*y ≤ n - 1 ∧ x + 7*y ≤ n - 1 ∧ -x - 7*y ≤ n - 1 ∧ x - 7*y ≤ n - 1 ∧ -x + 7*y ≤ n - 1 ∧ 2*x + 6*y ≤ n - 1 ∧ 2*x - 6*y ≤ n - 1 ∧ -2*x + 6*y ≤ n - 1 ∧ -2*x - 6*y ≤ n - 1 ∧ 3*x + 3*y ≤ n - 1 ∧ 3*x - 3*y ≤ n - 1 ∧ -3*x + 3*y ≤ n - 1 ∧ -3*x - 3*y ≤ n - 1 ∧ (x = y → 0 < x → 8*x + 1 ≤ n - 1) ∧ (x = y → x < 0 → -8*x + 1 ≤ n - 1)) := by
  unfold T_B
  simp only [Finset.mem_union, mem_sx, mem_sy]
  constructor
  · rintro (h | h | h | h | h | h | h | h | h | h | h | h)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨h, h1⟩
    by_cases c0 : 8*y = n
    · clear h1; exact Or.inl (by omega)
    by_cases c1 : -8*y = n
    · clear h1; exact Or.inr (Or.inl (by omega))
    by_cases c2 : x = y ∧ 0 < x ∧ 8*x + 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inl (by omega)))
    by_cases c3 : x = y ∧ x < 0 ∧ -8*x + 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    by_cases c4 : 2*x + 6*y = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    by_cases c5 : 2*x - 6*y = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    by_cases c6 : -2*x + 6*y = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    by_cases c7 : -2*x - 6*y = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    by_cases c8 : 3*x + 3*y = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    by_cases c9 : 3*x - 3*y = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
    by_cases c10 : -3*x + 3*y = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
    have c11 : -3*x - 3*y = n := by omega
    clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))))

lemma card_B {n : ℤ} (hn : 3 ≤ n) : ((T_B n).card : ℤ) =
    (dB.map (cnt n)).sum := by
  unfold T_B
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [card_sx (by omega), card_sx (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega)]
  simp only [dB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cnt, add_zero]

def dC : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(0, 8, -3, 0, 3, -24),
   (0, 8, -3, 0, 3, -24),
   (1, 2, 2, 18, 3, -3),
   (1, 2, -3, 21, -2, 2),
   (-1, 2, 2, 22, 3, -3),
   (-1, 2, -3, 21, -2, -2),
   (1, 3, 0, 0, 2, -8),
   (1, 3, -2, 26, 0, -24),
   (-1, 3, 0, 0, 2, -4),
   (-1, 3, -2, 22, 0, -24)]

noncomputable def T_C (n : ℤ) : Finset (ℤ × ℤ) :=
    sx ((n - (0)) % 8 = 0) (((-3)*n + (0))/24) (((3)*n + (-24))/24) ((n - (0))/8) ∪
    (sx ((n - (0)) % 8 = 0) (((-3)*n + (0))/24) (((3)*n + (-24))/24) (-((n - (0))/8)) ∪
    (sy ((n - (1)) % 2 = 0) (((2)*n + (18))/24) (((3)*n + (-3))/24) (fun y => (n - (1) - (6)*y)/2) ∪
    (sy ((n - (1)) % 2 = 0) (((-3)*n + (21))/24) (((-2)*n + (2))/24) (fun y => (n - (1) - (-6)*y)/2) ∪
    (sy ((n - (-1)) % 2 = 0) (((2)*n + (22))/24) (((3)*n + (-3))/24) (fun y => -((n - (-1) - (6)*y)/2)) ∪
    (sy ((n - (-1)) % 2 = 0) (((-3)*n + (21))/24) (((-2)*n + (-2))/24) (fun y => -((n - (-1) - (-6)*y)/2)) ∪
    (sy ((n - (1)) % 3 = 0) (((0)*n + (0))/24) (((2)*n + (-8))/24) (fun y => (n - (1) - (3)*y)/3) ∪
    (sy ((n - (1)) % 3 = 0) (((-2)*n + (26))/24) (((0)*n + (-24))/24) (fun y => (n - (1) - (-3)*y)/3) ∪
    (sy ((n - (-1)) % 3 = 0) (((0)*n + (0))/24) (((2)*n + (-4))/24) (fun y => -((n - (-1) - (3)*y)/3)) ∪
    (sy ((n - (-1)) % 3 = 0) (((-2)*n + (22))/24) (((0)*n + (-24))/24) (fun y => -((n - (-1) - (-3)*y)/3)))))))))))

lemma mem_C {x y n : ℤ} (hn : 3 ≤ n) :
    (x, y) ∈ T_C n ↔ (8*y ≤ n ∧ -8*y ≤ n ∧ 2*x + 6*y + 1 ≤ n ∧ 2*x - 6*y + 1 ≤ n ∧ -2*x + 6*y - 1 ≤ n ∧ -2*x - 6*y - 1 ≤ n ∧ 3*x + 3*y + 1 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y - 1 ≤ n) ∧ ¬(8*y ≤ n - 1 ∧ -8*y ≤ n - 1 ∧ 2*x + 6*y + 1 ≤ n - 1 ∧ 2*x - 6*y + 1 ≤ n - 1 ∧ -2*x + 6*y - 1 ≤ n - 1 ∧ -2*x - 6*y - 1 ≤ n - 1 ∧ 3*x + 3*y + 1 ≤ n - 1 ∧ 3*x - 3*y + 1 ≤ n - 1 ∧ -3*x + 3*y - 1 ≤ n - 1 ∧ -3*x - 3*y - 1 ≤ n - 1) := by
  unfold T_C
  simp only [Finset.mem_union, mem_sx, mem_sy]
  constructor
  · rintro (h | h | h | h | h | h | h | h | h | h)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨h, h1⟩
    by_cases c0 : 8*y = n
    · clear h1; exact Or.inl (by omega)
    by_cases c1 : -8*y = n
    · clear h1; exact Or.inr (Or.inl (by omega))
    by_cases c2 : 2*x + 6*y + 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inl (by omega)))
    by_cases c3 : 2*x - 6*y + 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    by_cases c4 : -2*x + 6*y - 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    by_cases c5 : -2*x - 6*y - 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    by_cases c6 : 3*x + 3*y + 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    by_cases c7 : 3*x - 3*y + 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    by_cases c8 : -3*x + 3*y - 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    have c9 : -3*x - 3*y - 1 = n := by omega
    clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))

lemma card_C {n : ℤ} (hn : 3 ≤ n) : ((T_C n).card : ℤ) =
    (dC.map (cnt n)).sum := by
  unfold T_C
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [card_sx (by omega), card_sx (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega)]
  simp only [dC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cnt, add_zero]

def dD : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(-1, 8, -3, -3, 3, -21),
   (1, 8, -3, 27, 3, -3),
   (2, 8, -3, 6, -3, 6),
   (0, 1, 3, 18, 3, 0),
   (-1, 2, 2, 22, 3, -9),
   (1, 2, -3, 27, -2, 6),
   (-1, 2, 2, 26, 3, -3),
   (1, 2, -3, 27, -2, 2),
   (-1, 3, 0, 24, 2, -4),
   (0, 3, -2, 30, 0, 0),
   (0, 3, 0, 24, 2, 0),
   (1, 3, -2, 26, 0, 0)]

noncomputable def T_D (n : ℤ) : Finset (ℤ × ℤ) :=
    sx ((n - (-1)) % 8 = 0) (((-3)*n + (-3))/24) (((3)*n + (-21))/24) ((n - (-1))/8) ∪
    (sx ((n - (1)) % 8 = 0) (((-3)*n + (27))/24) (((3)*n + (-3))/24) (-((n - (1))/8)) ∪
    (sy ((n - (2)) % 8 = 0) (((-3)*n + (6))/24) (((-3)*n + (6))/24) (fun y => y) ∪
    (sy ((n - (0)) % 1 = 0) (((3)*n + (18))/24) (((3)*n + (0))/24) (fun y => (n - (0) - (7)*y)/1) ∪
    (sy ((n - (-1)) % 2 = 0) (((2)*n + (22))/24) (((3)*n + (-9))/24) (fun y => (n - (-1) - (6)*y)/2) ∪
    (sy ((n - (1)) % 2 = 0) (((-3)*n + (27))/24) (((-2)*n + (6))/24) (fun y => (n - (1) - (-6)*y)/2) ∪
    (sy ((n - (-1)) % 2 = 0) (((2)*n + (26))/24) (((3)*n + (-3))/24) (fun y => -((n - (-1) - (6)*y)/2)) ∪
    (sy ((n - (1)) % 2 = 0) (((-3)*n + (27))/24) (((-2)*n + (2))/24) (fun y => -((n - (1) - (-6)*y)/2)) ∪
    (sy ((n - (-1)) % 3 = 0) (((0)*n + (24))/24) (((2)*n + (-4))/24) (fun y => (n - (-1) - (3)*y)/3) ∪
    (sy ((n - (0)) % 3 = 0) (((-2)*n + (30))/24) (((0)*n + (0))/24) (fun y => (n - (0) - (-3)*y)/3) ∪
    (sy ((n - (0)) % 3 = 0) (((0)*n + (24))/24) (((2)*n + (0))/24) (fun y => -((n - (0) - (3)*y)/3)) ∪
    (sy ((n - (1)) % 3 = 0) (((-2)*n + (26))/24) (((0)*n + (0))/24) (fun y => -((n - (1) - (-3)*y)/3)))))))))))))

lemma mem_D {x y n : ℤ} (hn : 3 ≤ n) :
    (x, y) ∈ T_D n ↔ (8*y - 1 ≤ n ∧ -8*y + 1 ≤ n ∧ x + 7*y ≤ n ∧ -x - 7*y + 1 ≤ n ∧ x - 7*y + 1 ≤ n ∧ -x + 7*y - 1 ≤ n ∧ 2*x + 6*y - 1 ≤ n ∧ 2*x - 6*y + 1 ≤ n ∧ -2*x + 6*y - 1 ≤ n ∧ -2*x - 6*y + 1 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y ≤ n ∧ -3*x + 3*y ≤ n ∧ -3*x - 3*y + 1 ≤ n ∧ (x = y → x < 0 → -8*x + 2 ≤ n)) ∧ ¬(8*y - 1 ≤ n - 1 ∧ -8*y + 1 ≤ n - 1 ∧ x + 7*y ≤ n - 1 ∧ -x - 7*y + 1 ≤ n - 1 ∧ x - 7*y + 1 ≤ n - 1 ∧ -x + 7*y - 1 ≤ n - 1 ∧ 2*x + 6*y - 1 ≤ n - 1 ∧ 2*x - 6*y + 1 ≤ n - 1 ∧ -2*x + 6*y - 1 ≤ n - 1 ∧ -2*x - 6*y + 1 ≤ n - 1 ∧ 3*x + 3*y - 1 ≤ n - 1 ∧ 3*x - 3*y ≤ n - 1 ∧ -3*x + 3*y ≤ n - 1 ∧ -3*x - 3*y + 1 ≤ n - 1 ∧ (x = y → x < 0 → -8*x + 2 ≤ n - 1)) := by
  unfold T_D
  simp only [Finset.mem_union, mem_sx, mem_sy]
  constructor
  · rintro (h | h | h | h | h | h | h | h | h | h | h | h)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨h, h1⟩
    by_cases c0 : 8*y - 1 = n
    · clear h1; exact Or.inl (by omega)
    by_cases c1 : -8*y + 1 = n
    · clear h1; exact Or.inr (Or.inl (by omega))
    by_cases c2 : x = y ∧ x < 0 ∧ -8*x + 2 = n
    · clear h1; exact Or.inr (Or.inr (Or.inl (by omega)))
    by_cases c3 : x + 7*y = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    by_cases c4 : 2*x + 6*y - 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    by_cases c5 : 2*x - 6*y + 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    by_cases c6 : -2*x + 6*y - 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    by_cases c7 : -2*x - 6*y + 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    by_cases c8 : 3*x + 3*y - 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    by_cases c9 : 3*x - 3*y = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
    by_cases c10 : -3*x + 3*y = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
    have c11 : -3*x - 3*y + 1 = n := by omega
    clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))))

lemma card_D {n : ℤ} (hn : 3 ≤ n) : ((T_D n).card : ℤ) =
    (dD.map (cnt n)).sum := by
  unfold T_D
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [card_sx (by omega), card_sx (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega)]
  simp only [dD, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cnt, add_zero]

def dE : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(-1, 8, -3, -3, 3, -21),
   (1, 8, -3, 3, 3, -27),
   (0, 2, 2, 24, 3, 0),
   (2, 2, -3, 24, -2, 4),
   (-2, 2, 2, 24, 3, 0),
   (0, 2, -3, 24, -2, 4),
   (1, 3, 0, 24, 2, -2),
   (2, 3, -2, 28, 0, 0),
   (-2, 3, 0, 24, 2, -2),
   (-1, 3, -2, 28, 0, 0)]

noncomputable def T_E (n : ℤ) : Finset (ℤ × ℤ) :=
    sx ((n - (-1)) % 8 = 0) (((-3)*n + (-3))/24) (((3)*n + (-21))/24) ((n - (-1))/8) ∪
    (sx ((n - (1)) % 8 = 0) (((-3)*n + (3))/24) (((3)*n + (-27))/24) (-((n - (1))/8)) ∪
    (sy ((n - (0)) % 2 = 0) (((2)*n + (24))/24) (((3)*n + (0))/24) (fun y => (n - (0) - (6)*y)/2) ∪
    (sy ((n - (2)) % 2 = 0) (((-3)*n + (24))/24) (((-2)*n + (4))/24) (fun y => (n - (2) - (-6)*y)/2) ∪
    (sy ((n - (-2)) % 2 = 0) (((2)*n + (24))/24) (((3)*n + (0))/24) (fun y => -((n - (-2) - (6)*y)/2)) ∪
    (sy ((n - (0)) % 2 = 0) (((-3)*n + (24))/24) (((-2)*n + (4))/24) (fun y => -((n - (0) - (-6)*y)/2)) ∪
    (sy ((n - (1)) % 3 = 0) (((0)*n + (24))/24) (((2)*n + (-2))/24) (fun y => (n - (1) - (3)*y)/3) ∪
    (sy ((n - (2)) % 3 = 0) (((-2)*n + (28))/24) (((0)*n + (0))/24) (fun y => (n - (2) - (-3)*y)/3) ∪
    (sy ((n - (-2)) % 3 = 0) (((0)*n + (24))/24) (((2)*n + (-2))/24) (fun y => -((n - (-2) - (3)*y)/3)) ∪
    (sy ((n - (-1)) % 3 = 0) (((-2)*n + (28))/24) (((0)*n + (0))/24) (fun y => -((n - (-1) - (-3)*y)/3)))))))))))

lemma mem_E {x y n : ℤ} (hn : 3 ≤ n) :
    (x, y) ∈ T_E n ↔ (8*y - 1 ≤ n ∧ -8*y + 1 ≤ n ∧ 2*x + 6*y ≤ n ∧ 2*x - 6*y + 2 ≤ n ∧ -2*x + 6*y - 2 ≤ n ∧ -2*x - 6*y ≤ n ∧ 3*x + 3*y + 1 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y - 1 ≤ n) ∧ ¬(8*y - 1 ≤ n - 1 ∧ -8*y + 1 ≤ n - 1 ∧ 2*x + 6*y ≤ n - 1 ∧ 2*x - 6*y + 2 ≤ n - 1 ∧ -2*x + 6*y - 2 ≤ n - 1 ∧ -2*x - 6*y ≤ n - 1 ∧ 3*x + 3*y + 1 ≤ n - 1 ∧ 3*x - 3*y + 2 ≤ n - 1 ∧ -3*x + 3*y - 2 ≤ n - 1 ∧ -3*x - 3*y - 1 ≤ n - 1) := by
  unfold T_E
  simp only [Finset.mem_union, mem_sx, mem_sy]
  constructor
  · rintro (h | h | h | h | h | h | h | h | h | h)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨h, h1⟩
    by_cases c0 : 8*y - 1 = n
    · clear h1; exact Or.inl (by omega)
    by_cases c1 : -8*y + 1 = n
    · clear h1; exact Or.inr (Or.inl (by omega))
    by_cases c2 : 2*x + 6*y = n
    · clear h1; exact Or.inr (Or.inr (Or.inl (by omega)))
    by_cases c3 : 2*x - 6*y + 2 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    by_cases c4 : -2*x + 6*y - 2 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    by_cases c5 : -2*x - 6*y = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    by_cases c6 : 3*x + 3*y + 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    by_cases c7 : 3*x - 3*y + 2 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    by_cases c8 : -3*x + 3*y - 2 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    have c9 : -3*x - 3*y - 1 = n := by omega
    clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))

lemma card_E {n : ℤ} (hn : 3 ≤ n) : ((T_E n).card : ℤ) =
    (dE.map (cnt n)).sum := by
  unfold T_E
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [card_sx (by omega), card_sx (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega)]
  simp only [dE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cnt, add_zero]

def dF : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(-2, 8, -3, -6, 3, -18),
   (2, 8, -3, 6, 3, -6),
   (-1, 2, 2, 26, 3, 3),
   (2, 2, -3, 30, -2, 8),
   (-2, 2, 2, 28, 3, 0),
   (1, 2, -3, 27, -2, 6),
   (0, 3, 0, 24, 2, 0),
   (1, 3, -2, 32, 0, 0),
   (-1, 3, 0, 24, 2, 2),
   (0, 3, -2, 30, 0, 0)]

noncomputable def T_F (n : ℤ) : Finset (ℤ × ℤ) :=
    sx ((n - (-2)) % 8 = 0) (((-3)*n + (-6))/24) (((3)*n + (-18))/24) ((n - (-2))/8) ∪
    (sx ((n - (2)) % 8 = 0) (((-3)*n + (6))/24) (((3)*n + (-6))/24) (-((n - (2))/8)) ∪
    (sy ((n - (-1)) % 2 = 0) (((2)*n + (26))/24) (((3)*n + (3))/24) (fun y => (n - (-1) - (6)*y)/2) ∪
    (sy ((n - (2)) % 2 = 0) (((-3)*n + (30))/24) (((-2)*n + (8))/24) (fun y => (n - (2) - (-6)*y)/2) ∪
    (sy ((n - (-2)) % 2 = 0) (((2)*n + (28))/24) (((3)*n + (0))/24) (fun y => -((n - (-2) - (6)*y)/2)) ∪
    (sy ((n - (1)) % 2 = 0) (((-3)*n + (27))/24) (((-2)*n + (6))/24) (fun y => -((n - (1) - (-6)*y)/2)) ∪
    (sy ((n - (0)) % 3 = 0) (((0)*n + (24))/24) (((2)*n + (0))/24) (fun y => (n - (0) - (3)*y)/3) ∪
    (sy ((n - (1)) % 3 = 0) (((-2)*n + (32))/24) (((0)*n + (0))/24) (fun y => (n - (1) - (-3)*y)/3) ∪
    (sy ((n - (-1)) % 3 = 0) (((0)*n + (24))/24) (((2)*n + (2))/24) (fun y => -((n - (-1) - (3)*y)/3)) ∪
    (sy ((n - (0)) % 3 = 0) (((-2)*n + (30))/24) (((0)*n + (0))/24) (fun y => -((n - (0) - (-3)*y)/3)))))))))))

lemma mem_F {x y n : ℤ} (hn : 3 ≤ n) :
    (x, y) ∈ T_F n ↔ (8*y - 2 ≤ n ∧ -8*y + 2 ≤ n ∧ 2*x + 6*y - 1 ≤ n ∧ 2*x - 6*y + 2 ≤ n ∧ -2*x + 6*y - 2 ≤ n ∧ -2*x - 6*y + 1 ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y ≤ n) ∧ ¬(8*y - 2 ≤ n - 1 ∧ -8*y + 2 ≤ n - 1 ∧ 2*x + 6*y - 1 ≤ n - 1 ∧ 2*x - 6*y + 2 ≤ n - 1 ∧ -2*x + 6*y - 2 ≤ n - 1 ∧ -2*x - 6*y + 1 ≤ n - 1 ∧ 3*x + 3*y ≤ n - 1 ∧ 3*x - 3*y + 1 ≤ n - 1 ∧ -3*x + 3*y - 1 ≤ n - 1 ∧ -3*x - 3*y ≤ n - 1) := by
  unfold T_F
  simp only [Finset.mem_union, mem_sx, mem_sy]
  constructor
  · rintro (h | h | h | h | h | h | h | h | h | h)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨h, h1⟩
    by_cases c0 : 8*y - 2 = n
    · clear h1; exact Or.inl (by omega)
    by_cases c1 : -8*y + 2 = n
    · clear h1; exact Or.inr (Or.inl (by omega))
    by_cases c2 : 2*x + 6*y - 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inl (by omega)))
    by_cases c3 : 2*x - 6*y + 2 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    by_cases c4 : -2*x + 6*y - 2 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    by_cases c5 : -2*x - 6*y + 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    by_cases c6 : 3*x + 3*y = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    by_cases c7 : 3*x - 3*y + 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    by_cases c8 : -3*x + 3*y - 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    have c9 : -3*x - 3*y = n := by omega
    clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))

lemma card_F {n : ℤ} (hn : 3 ≤ n) : ((T_F n).card : ℤ) =
    (dF.map (cnt n)).sum := by
  unfold T_F
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [card_sx (by omega), card_sx (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega)]
  simp only [dF, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cnt, add_zero]

def dG : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(-3, 8, -3, -9, 3, -15),
   (3, 8, -3, 9, 3, -9),
   (-2, 2, 2, 28, 3, 6),
   (3, 2, -3, 33, -2, 10),
   (-3, 2, 2, 30, 3, 3),
   (2, 2, -3, 30, -2, 8),
   (-1, 3, 0, 24, 2, 2),
   (2, 3, -2, 34, 0, 0),
   (-2, 3, 0, 24, 2, 4),
   (1, 3, -2, 32, 0, 0)]

noncomputable def T_G (n : ℤ) : Finset (ℤ × ℤ) :=
    sx ((n - (-3)) % 8 = 0) (((-3)*n + (-9))/24) (((3)*n + (-15))/24) ((n - (-3))/8) ∪
    (sx ((n - (3)) % 8 = 0) (((-3)*n + (9))/24) (((3)*n + (-9))/24) (-((n - (3))/8)) ∪
    (sy ((n - (-2)) % 2 = 0) (((2)*n + (28))/24) (((3)*n + (6))/24) (fun y => (n - (-2) - (6)*y)/2) ∪
    (sy ((n - (3)) % 2 = 0) (((-3)*n + (33))/24) (((-2)*n + (10))/24) (fun y => (n - (3) - (-6)*y)/2) ∪
    (sy ((n - (-3)) % 2 = 0) (((2)*n + (30))/24) (((3)*n + (3))/24) (fun y => -((n - (-3) - (6)*y)/2)) ∪
    (sy ((n - (2)) % 2 = 0) (((-3)*n + (30))/24) (((-2)*n + (8))/24) (fun y => -((n - (2) - (-6)*y)/2)) ∪
    (sy ((n - (-1)) % 3 = 0) (((0)*n + (24))/24) (((2)*n + (2))/24) (fun y => (n - (-1) - (3)*y)/3) ∪
    (sy ((n - (2)) % 3 = 0) (((-2)*n + (34))/24) (((0)*n + (0))/24) (fun y => (n - (2) - (-3)*y)/3) ∪
    (sy ((n - (-2)) % 3 = 0) (((0)*n + (24))/24) (((2)*n + (4))/24) (fun y => -((n - (-2) - (3)*y)/3)) ∪
    (sy ((n - (1)) % 3 = 0) (((-2)*n + (32))/24) (((0)*n + (0))/24) (fun y => -((n - (1) - (-3)*y)/3)))))))))))

lemma mem_G {x y n : ℤ} (hn : 3 ≤ n) :
    (x, y) ∈ T_G n ↔ (8*y - 3 ≤ n ∧ -8*y + 3 ≤ n ∧ 2*x + 6*y - 2 ≤ n ∧ 2*x - 6*y + 3 ≤ n ∧ -2*x + 6*y - 3 ≤ n ∧ -2*x - 6*y + 2 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y + 1 ≤ n) ∧ ¬(8*y - 3 ≤ n - 1 ∧ -8*y + 3 ≤ n - 1 ∧ 2*x + 6*y - 2 ≤ n - 1 ∧ 2*x - 6*y + 3 ≤ n - 1 ∧ -2*x + 6*y - 3 ≤ n - 1 ∧ -2*x - 6*y + 2 ≤ n - 1 ∧ 3*x + 3*y - 1 ≤ n - 1 ∧ 3*x - 3*y + 2 ≤ n - 1 ∧ -3*x + 3*y - 2 ≤ n - 1 ∧ -3*x - 3*y + 1 ≤ n - 1) := by
  unfold T_G
  simp only [Finset.mem_union, mem_sx, mem_sy]
  constructor
  · rintro (h | h | h | h | h | h | h | h | h | h)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨h, h1⟩
    by_cases c0 : 8*y - 3 = n
    · clear h1; exact Or.inl (by omega)
    by_cases c1 : -8*y + 3 = n
    · clear h1; exact Or.inr (Or.inl (by omega))
    by_cases c2 : 2*x + 6*y - 2 = n
    · clear h1; exact Or.inr (Or.inr (Or.inl (by omega)))
    by_cases c3 : 2*x - 6*y + 3 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    by_cases c4 : -2*x + 6*y - 3 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    by_cases c5 : -2*x - 6*y + 2 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    by_cases c6 : 3*x + 3*y - 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    by_cases c7 : 3*x - 3*y + 2 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    by_cases c8 : -3*x + 3*y - 2 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    have c9 : -3*x - 3*y + 1 = n := by omega
    clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))

lemma card_G {n : ℤ} (hn : 3 ≤ n) : ((T_G n).card : ℤ) =
    (dG.map (cnt n)).sum := by
  unfold T_G
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [card_sx (by omega), card_sx (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega)]
  simp only [dG, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cnt, add_zero]

def dH : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(-4, 8, -3, 12, 3, -12),
   (4, 8, -3, 12, 3, -12),
   (-3, 2, 2, 30, 3, 9),
   (3, 2, -3, 33, -2, 14),
   (-3, 2, 2, 34, 3, 9),
   (3, 2, -3, 33, -2, 10),
   (-2, 3, 0, 24, 2, 4),
   (1, 3, -2, 38, 0, 0),
   (-1, 3, 0, 24, 2, 8),
   (2, 3, -2, 34, 0, 0)]

noncomputable def T_H (n : ℤ) : Finset (ℤ × ℤ) :=
    sx ((n - (-4)) % 8 = 0) (((-3)*n + (12))/24) (((3)*n + (-12))/24) ((n - (-4))/8) ∪
    (sx ((n - (4)) % 8 = 0) (((-3)*n + (12))/24) (((3)*n + (-12))/24) (-((n - (4))/8)) ∪
    (sy ((n - (-3)) % 2 = 0) (((2)*n + (30))/24) (((3)*n + (9))/24) (fun y => (n - (-3) - (6)*y)/2) ∪
    (sy ((n - (3)) % 2 = 0) (((-3)*n + (33))/24) (((-2)*n + (14))/24) (fun y => (n - (3) - (-6)*y)/2) ∪
    (sy ((n - (-3)) % 2 = 0) (((2)*n + (34))/24) (((3)*n + (9))/24) (fun y => -((n - (-3) - (6)*y)/2)) ∪
    (sy ((n - (3)) % 2 = 0) (((-3)*n + (33))/24) (((-2)*n + (10))/24) (fun y => -((n - (3) - (-6)*y)/2)) ∪
    (sy ((n - (-2)) % 3 = 0) (((0)*n + (24))/24) (((2)*n + (4))/24) (fun y => (n - (-2) - (3)*y)/3) ∪
    (sy ((n - (1)) % 3 = 0) (((-2)*n + (38))/24) (((0)*n + (0))/24) (fun y => (n - (1) - (-3)*y)/3) ∪
    (sy ((n - (-1)) % 3 = 0) (((0)*n + (24))/24) (((2)*n + (8))/24) (fun y => -((n - (-1) - (3)*y)/3)) ∪
    (sy ((n - (2)) % 3 = 0) (((-2)*n + (34))/24) (((0)*n + (0))/24) (fun y => -((n - (2) - (-3)*y)/3)))))))))))

lemma mem_H {x y n : ℤ} (hn : 3 ≤ n) :
    (x, y) ∈ T_H n ↔ (8*y - 4 ≤ n ∧ -8*y + 4 ≤ n ∧ 2*x + 6*y - 3 ≤ n ∧ 2*x - 6*y + 3 ≤ n ∧ -2*x + 6*y - 3 ≤ n ∧ -2*x - 6*y + 3 ≤ n ∧ 3*x + 3*y - 2 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y + 2 ≤ n) ∧ ¬(8*y - 4 ≤ n - 1 ∧ -8*y + 4 ≤ n - 1 ∧ 2*x + 6*y - 3 ≤ n - 1 ∧ 2*x - 6*y + 3 ≤ n - 1 ∧ -2*x + 6*y - 3 ≤ n - 1 ∧ -2*x - 6*y + 3 ≤ n - 1 ∧ 3*x + 3*y - 2 ≤ n - 1 ∧ 3*x - 3*y + 1 ≤ n - 1 ∧ -3*x + 3*y - 1 ≤ n - 1 ∧ -3*x - 3*y + 2 ≤ n - 1) := by
  unfold T_H
  simp only [Finset.mem_union, mem_sx, mem_sy]
  constructor
  · rintro (h | h | h | h | h | h | h | h | h | h)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨h, h1⟩
    by_cases c0 : 8*y - 4 = n
    · clear h1; exact Or.inl (by omega)
    by_cases c1 : -8*y + 4 = n
    · clear h1; exact Or.inr (Or.inl (by omega))
    by_cases c2 : 2*x + 6*y - 3 = n
    · clear h1; exact Or.inr (Or.inr (Or.inl (by omega)))
    by_cases c3 : 2*x - 6*y + 3 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    by_cases c4 : -2*x + 6*y - 3 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    by_cases c5 : -2*x - 6*y + 3 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    by_cases c6 : 3*x + 3*y - 2 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    by_cases c7 : 3*x - 3*y + 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    by_cases c8 : -3*x + 3*y - 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    have c9 : -3*x - 3*y + 2 = n := by omega
    clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))

lemma card_H {n : ℤ} (hn : 3 ≤ n) : ((T_H n).card : ℤ) =
    (dH.map (cnt n)).sum := by
  unfold T_H
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [card_sx (by omega), card_sx (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega)]
  simp only [dH, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cnt, add_zero]

def dI : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(-4, 8, -3, -12, 3, -36),
   (4, 8, -3, 12, 3, -12),
   (-2, 1, 3, 27, 3, 9),
   (4, 1, -3, 36, -3, 18),
   (-2, 2, 2, 32, 3, 0),
   (4, 2, -3, 36, -2, 12),
   (-4, 2, 2, 32, 3, 6),
   (2, 2, -3, 42, -2, 12),
   (0, 3, 0, 24, 2, 6),
   (3, 3, -2, 36, 0, 0),
   (-3, 3, 0, 24, 2, 6),
   (0, 3, -2, 36, 0, 0)]

noncomputable def T_I (n : ℤ) : Finset (ℤ × ℤ) :=
    sx ((n - (-4)) % 8 = 0) (((-3)*n + (-12))/24) (((3)*n + (-36))/24) ((n - (-4))/8) ∪
    (sx ((n - (4)) % 8 = 0) (((-3)*n + (12))/24) (((3)*n + (-12))/24) (-((n - (4))/8)) ∪
    (sy ((n - (-2)) % 1 = 0) (((3)*n + (27))/24) (((3)*n + (9))/24) (fun y => (n - (-2) - (7)*y)/1) ∪
    (sy ((n - (4)) % 1 = 0) (((-3)*n + (36))/24) (((-3)*n + (18))/24) (fun y => -((n - (4) - (-7)*y)/1)) ∪
    (sy ((n - (-2)) % 2 = 0) (((2)*n + (32))/24) (((3)*n + (0))/24) (fun y => (n - (-2) - (6)*y)/2) ∪
    (sy ((n - (4)) % 2 = 0) (((-3)*n + (36))/24) (((-2)*n + (12))/24) (fun y => (n - (4) - (-6)*y)/2) ∪
    (sy ((n - (-4)) % 2 = 0) (((2)*n + (32))/24) (((3)*n + (6))/24) (fun y => -((n - (-4) - (6)*y)/2)) ∪
    (sy ((n - (2)) % 2 = 0) (((-3)*n + (42))/24) (((-2)*n + (12))/24) (fun y => -((n - (2) - (-6)*y)/2)) ∪
    (sy ((n - (0)) % 3 = 0) (((0)*n + (24))/24) (((2)*n + (6))/24) (fun y => (n - (0) - (3)*y)/3) ∪
    (sy ((n - (3)) % 3 = 0) (((-2)*n + (36))/24) (((0)*n + (0))/24) (fun y => (n - (3) - (-3)*y)/3) ∪
    (sy ((n - (-3)) % 3 = 0) (((0)*n + (24))/24) (((2)*n + (6))/24) (fun y => -((n - (-3) - (3)*y)/3)) ∪
    (sy ((n - (0)) % 3 = 0) (((-2)*n + (36))/24) (((0)*n + (0))/24) (fun y => -((n - (0) - (-3)*y)/3)))))))))))))

lemma mem_I {x y n : ℤ} (hn : 3 ≤ n) :
    (x, y) ∈ T_I n ↔ (8*y - 4 ≤ n ∧ -8*y + 4 ≤ n ∧ x + 7*y - 2 ≤ n ∧ -x - 7*y + 4 ≤ n ∧ 2*x + 6*y - 2 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 2 ≤ n ∧ 3*x + 3*y ≤ n ∧ 3*x - 3*y + 3 ≤ n ∧ -3*x + 3*y - 3 ≤ n ∧ -3*x - 3*y ≤ n) ∧ ¬(8*y - 4 ≤ n - 1 ∧ -8*y + 4 ≤ n - 1 ∧ x + 7*y - 2 ≤ n - 1 ∧ -x - 7*y + 4 ≤ n - 1 ∧ 2*x + 6*y - 2 ≤ n - 1 ∧ 2*x - 6*y + 4 ≤ n - 1 ∧ -2*x + 6*y - 4 ≤ n - 1 ∧ -2*x - 6*y + 2 ≤ n - 1 ∧ 3*x + 3*y ≤ n - 1 ∧ 3*x - 3*y + 3 ≤ n - 1 ∧ -3*x + 3*y - 3 ≤ n - 1 ∧ -3*x - 3*y ≤ n - 1) := by
  unfold T_I
  simp only [Finset.mem_union, mem_sx, mem_sy]
  constructor
  · rintro (h | h | h | h | h | h | h | h | h | h | h | h)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨h, h1⟩
    by_cases c0 : 8*y - 4 = n
    · clear h1; exact Or.inl (by omega)
    by_cases c1 : -8*y + 4 = n
    · clear h1; exact Or.inr (Or.inl (by omega))
    by_cases c2 : x + 7*y - 2 = n
    · clear h1; exact Or.inr (Or.inr (Or.inl (by omega)))
    by_cases c3 : -x - 7*y + 4 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    by_cases c4 : 2*x + 6*y - 2 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    by_cases c5 : 2*x - 6*y + 4 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    by_cases c6 : -2*x + 6*y - 4 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    by_cases c7 : -2*x - 6*y + 2 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    by_cases c8 : 3*x + 3*y = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    by_cases c9 : 3*x - 3*y + 3 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
    by_cases c10 : -3*x + 3*y - 3 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
    have c11 : -3*x - 3*y = n := by omega
    clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))))

lemma card_I {n : ℤ} (hn : 3 ≤ n) : ((T_I n).card : ℤ) =
    (dI.map (cnt n)).sum := by
  unfold T_I
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [card_sx (by omega), card_sx (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega)]
  simp only [dI, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cnt, add_zero]

def dJ : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(-5, 8, -3, 9, 3, -9),
   (5, 8, -3, 15, 3, -15),
   (-4, 2, 2, 36, 3, 12),
   (4, 2, -3, 36, -2, 16),
   (-4, 2, 2, 36, 3, 12),
   (4, 2, -3, 36, -2, 16),
   (-2, 3, 0, 24, 2, 10),
   (2, 3, -2, 40, 0, 0),
   (-2, 3, 0, 24, 2, 10),
   (2, 3, -2, 40, 0, 0)]

noncomputable def T_J (n : ℤ) : Finset (ℤ × ℤ) :=
    sx ((n - (-5)) % 8 = 0) (((-3)*n + (9))/24) (((3)*n + (-9))/24) ((n - (-5))/8) ∪
    (sx ((n - (5)) % 8 = 0) (((-3)*n + (15))/24) (((3)*n + (-15))/24) (-((n - (5))/8)) ∪
    (sy ((n - (-4)) % 2 = 0) (((2)*n + (36))/24) (((3)*n + (12))/24) (fun y => (n - (-4) - (6)*y)/2) ∪
    (sy ((n - (4)) % 2 = 0) (((-3)*n + (36))/24) (((-2)*n + (16))/24) (fun y => (n - (4) - (-6)*y)/2) ∪
    (sy ((n - (-4)) % 2 = 0) (((2)*n + (36))/24) (((3)*n + (12))/24) (fun y => -((n - (-4) - (6)*y)/2)) ∪
    (sy ((n - (4)) % 2 = 0) (((-3)*n + (36))/24) (((-2)*n + (16))/24) (fun y => -((n - (4) - (-6)*y)/2)) ∪
    (sy ((n - (-2)) % 3 = 0) (((0)*n + (24))/24) (((2)*n + (10))/24) (fun y => (n - (-2) - (3)*y)/3) ∪
    (sy ((n - (2)) % 3 = 0) (((-2)*n + (40))/24) (((0)*n + (0))/24) (fun y => (n - (2) - (-3)*y)/3) ∪
    (sy ((n - (-2)) % 3 = 0) (((0)*n + (24))/24) (((2)*n + (10))/24) (fun y => -((n - (-2) - (3)*y)/3)) ∪
    (sy ((n - (2)) % 3 = 0) (((-2)*n + (40))/24) (((0)*n + (0))/24) (fun y => -((n - (2) - (-3)*y)/3)))))))))))

lemma mem_J {x y n : ℤ} (hn : 3 ≤ n) :
    (x, y) ∈ T_J n ↔ (8*y - 5 ≤ n ∧ -8*y + 5 ≤ n ∧ 2*x + 6*y - 4 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 4 ≤ n ∧ 3*x + 3*y - 2 ≤ n ∧ 3*x - 3*y + 2 ≤ n ∧ -3*x + 3*y - 2 ≤ n ∧ -3*x - 3*y + 2 ≤ n) ∧ ¬(8*y - 5 ≤ n - 1 ∧ -8*y + 5 ≤ n - 1 ∧ 2*x + 6*y - 4 ≤ n - 1 ∧ 2*x - 6*y + 4 ≤ n - 1 ∧ -2*x + 6*y - 4 ≤ n - 1 ∧ -2*x - 6*y + 4 ≤ n - 1 ∧ 3*x + 3*y - 2 ≤ n - 1 ∧ 3*x - 3*y + 2 ≤ n - 1 ∧ -3*x + 3*y - 2 ≤ n - 1 ∧ -3*x - 3*y + 2 ≤ n - 1) := by
  unfold T_J
  simp only [Finset.mem_union, mem_sx, mem_sy]
  constructor
  · rintro (h | h | h | h | h | h | h | h | h | h)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨h, h1⟩
    by_cases c0 : 8*y - 5 = n
    · clear h1; exact Or.inl (by omega)
    by_cases c1 : -8*y + 5 = n
    · clear h1; exact Or.inr (Or.inl (by omega))
    by_cases c2 : 2*x + 6*y - 4 = n
    · clear h1; exact Or.inr (Or.inr (Or.inl (by omega)))
    by_cases c3 : 2*x - 6*y + 4 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    by_cases c4 : -2*x + 6*y - 4 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    by_cases c5 : -2*x - 6*y + 4 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    by_cases c6 : 3*x + 3*y - 2 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    by_cases c7 : 3*x - 3*y + 2 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    by_cases c8 : -3*x + 3*y - 2 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    have c9 : -3*x - 3*y + 2 = n := by omega
    clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))

lemma card_J {n : ℤ} (hn : 3 ≤ n) : ((T_J n).card : ℤ) =
    (dJ.map (cnt n)).sum := by
  unfold T_J
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [card_sx (by omega), card_sx (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega)]
  simp only [dJ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cnt, add_zero]

def dK : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(-5, 8, -3, -15, 3, -33),
   (5, 8, -3, 15, 3, -15),
   (-3, 1, 3, 30, 3, 12),
   (5, 1, -3, 39, -3, 21),
   (-3, 2, 2, 34, 3, 3),
   (5, 2, -3, 39, -2, 18),
   (-5, 2, 2, 38, 3, 9),
   (3, 2, -3, 45, -2, 14),
   (-1, 3, 0, 24, 2, 8),
   (3, 3, -2, 42, 0, 0),
   (-3, 3, 0, 24, 2, 12),
   (1, 3, -2, 38, 0, 0)]

noncomputable def T_K (n : ℤ) : Finset (ℤ × ℤ) :=
    sx ((n - (-5)) % 8 = 0) (((-3)*n + (-15))/24) (((3)*n + (-33))/24) ((n - (-5))/8) ∪
    (sx ((n - (5)) % 8 = 0) (((-3)*n + (15))/24) (((3)*n + (-15))/24) (-((n - (5))/8)) ∪
    (sy ((n - (-3)) % 1 = 0) (((3)*n + (30))/24) (((3)*n + (12))/24) (fun y => (n - (-3) - (7)*y)/1) ∪
    (sy ((n - (5)) % 1 = 0) (((-3)*n + (39))/24) (((-3)*n + (21))/24) (fun y => -((n - (5) - (-7)*y)/1)) ∪
    (sy ((n - (-3)) % 2 = 0) (((2)*n + (34))/24) (((3)*n + (3))/24) (fun y => (n - (-3) - (6)*y)/2) ∪
    (sy ((n - (5)) % 2 = 0) (((-3)*n + (39))/24) (((-2)*n + (18))/24) (fun y => (n - (5) - (-6)*y)/2) ∪
    (sy ((n - (-5)) % 2 = 0) (((2)*n + (38))/24) (((3)*n + (9))/24) (fun y => -((n - (-5) - (6)*y)/2)) ∪
    (sy ((n - (3)) % 2 = 0) (((-3)*n + (45))/24) (((-2)*n + (14))/24) (fun y => -((n - (3) - (-6)*y)/2)) ∪
    (sy ((n - (-1)) % 3 = 0) (((0)*n + (24))/24) (((2)*n + (8))/24) (fun y => (n - (-1) - (3)*y)/3) ∪
    (sy ((n - (3)) % 3 = 0) (((-2)*n + (42))/24) (((0)*n + (0))/24) (fun y => (n - (3) - (-3)*y)/3) ∪
    (sy ((n - (-3)) % 3 = 0) (((0)*n + (24))/24) (((2)*n + (12))/24) (fun y => -((n - (-3) - (3)*y)/3)) ∪
    (sy ((n - (1)) % 3 = 0) (((-2)*n + (38))/24) (((0)*n + (0))/24) (fun y => -((n - (1) - (-3)*y)/3)))))))))))))

lemma mem_K {x y n : ℤ} (hn : 3 ≤ n) :
    (x, y) ∈ T_K n ↔ (8*y - 5 ≤ n ∧ -8*y + 5 ≤ n ∧ x + 7*y - 3 ≤ n ∧ -x - 7*y + 5 ≤ n ∧ 2*x + 6*y - 3 ≤ n ∧ 2*x - 6*y + 5 ≤ n ∧ -2*x + 6*y - 5 ≤ n ∧ -2*x - 6*y + 3 ≤ n ∧ 3*x + 3*y - 1 ≤ n ∧ 3*x - 3*y + 3 ≤ n ∧ -3*x + 3*y - 3 ≤ n ∧ -3*x - 3*y + 1 ≤ n) ∧ ¬(8*y - 5 ≤ n - 1 ∧ -8*y + 5 ≤ n - 1 ∧ x + 7*y - 3 ≤ n - 1 ∧ -x - 7*y + 5 ≤ n - 1 ∧ 2*x + 6*y - 3 ≤ n - 1 ∧ 2*x - 6*y + 5 ≤ n - 1 ∧ -2*x + 6*y - 5 ≤ n - 1 ∧ -2*x - 6*y + 3 ≤ n - 1 ∧ 3*x + 3*y - 1 ≤ n - 1 ∧ 3*x - 3*y + 3 ≤ n - 1 ∧ -3*x + 3*y - 3 ≤ n - 1 ∧ -3*x - 3*y + 1 ≤ n - 1) := by
  unfold T_K
  simp only [Finset.mem_union, mem_sx, mem_sy]
  constructor
  · rintro (h | h | h | h | h | h | h | h | h | h | h | h)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨h, h1⟩
    by_cases c0 : 8*y - 5 = n
    · clear h1; exact Or.inl (by omega)
    by_cases c1 : -8*y + 5 = n
    · clear h1; exact Or.inr (Or.inl (by omega))
    by_cases c2 : x + 7*y - 3 = n
    · clear h1; exact Or.inr (Or.inr (Or.inl (by omega)))
    by_cases c3 : -x - 7*y + 5 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    by_cases c4 : 2*x + 6*y - 3 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    by_cases c5 : 2*x - 6*y + 5 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    by_cases c6 : -2*x + 6*y - 5 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    by_cases c7 : -2*x - 6*y + 3 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    by_cases c8 : 3*x + 3*y - 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    by_cases c9 : 3*x - 3*y + 3 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
    by_cases c10 : -3*x + 3*y - 3 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
    have c11 : -3*x - 3*y + 1 = n := by omega
    clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))))

lemma card_K {n : ℤ} (hn : 3 ≤ n) : ((T_K n).card : ℤ) =
    (dK.map (cnt n)).sum := by
  unfold T_K
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [card_sx (by omega), card_sx (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega)]
  simp only [dK, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cnt, add_zero]

def dL : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(-6, 8, -3, 6, 3, -6),
   (6, 8, -3, 18, 3, 6),
   (-5, 2, 2, 38, 3, 15),
   (4, 2, -3, 42, -2, 20),
   (-4, 2, 2, 40, 3, 12),
   (5, 2, -3, 39, -2, 18),
   (-3, 3, 0, 24, 2, 12),
   (1, 3, -2, 44, 0, 0),
   (-1, 3, 0, 24, 2, 14),
   (3, 3, -2, 42, 0, 0)]

noncomputable def T_L (n : ℤ) : Finset (ℤ × ℤ) :=
    sx ((n - (-6)) % 8 = 0) (((-3)*n + (6))/24) (((3)*n + (-6))/24) ((n - (-6))/8) ∪
    (sx ((n - (6)) % 8 = 0) (((-3)*n + (18))/24) (((3)*n + (6))/24) (-((n - (6))/8)) ∪
    (sy ((n - (-5)) % 2 = 0) (((2)*n + (38))/24) (((3)*n + (15))/24) (fun y => (n - (-5) - (6)*y)/2) ∪
    (sy ((n - (4)) % 2 = 0) (((-3)*n + (42))/24) (((-2)*n + (20))/24) (fun y => (n - (4) - (-6)*y)/2) ∪
    (sy ((n - (-4)) % 2 = 0) (((2)*n + (40))/24) (((3)*n + (12))/24) (fun y => -((n - (-4) - (6)*y)/2)) ∪
    (sy ((n - (5)) % 2 = 0) (((-3)*n + (39))/24) (((-2)*n + (18))/24) (fun y => -((n - (5) - (-6)*y)/2)) ∪
    (sy ((n - (-3)) % 3 = 0) (((0)*n + (24))/24) (((2)*n + (12))/24) (fun y => (n - (-3) - (3)*y)/3) ∪
    (sy ((n - (1)) % 3 = 0) (((-2)*n + (44))/24) (((0)*n + (0))/24) (fun y => (n - (1) - (-3)*y)/3) ∪
    (sy ((n - (-1)) % 3 = 0) (((0)*n + (24))/24) (((2)*n + (14))/24) (fun y => -((n - (-1) - (3)*y)/3)) ∪
    (sy ((n - (3)) % 3 = 0) (((-2)*n + (42))/24) (((0)*n + (0))/24) (fun y => -((n - (3) - (-3)*y)/3)))))))))))

lemma mem_L {x y n : ℤ} (hn : 3 ≤ n) :
    (x, y) ∈ T_L n ↔ (8*y - 6 ≤ n ∧ -8*y + 6 ≤ n ∧ 2*x + 6*y - 5 ≤ n ∧ 2*x - 6*y + 4 ≤ n ∧ -2*x + 6*y - 4 ≤ n ∧ -2*x - 6*y + 5 ≤ n ∧ 3*x + 3*y - 3 ≤ n ∧ 3*x - 3*y + 1 ≤ n ∧ -3*x + 3*y - 1 ≤ n ∧ -3*x - 3*y + 3 ≤ n) ∧ ¬(8*y - 6 ≤ n - 1 ∧ -8*y + 6 ≤ n - 1 ∧ 2*x + 6*y - 5 ≤ n - 1 ∧ 2*x - 6*y + 4 ≤ n - 1 ∧ -2*x + 6*y - 4 ≤ n - 1 ∧ -2*x - 6*y + 5 ≤ n - 1 ∧ 3*x + 3*y - 3 ≤ n - 1 ∧ 3*x - 3*y + 1 ≤ n - 1 ∧ -3*x + 3*y - 1 ≤ n - 1 ∧ -3*x - 3*y + 3 ≤ n - 1) := by
  unfold T_L
  simp only [Finset.mem_union, mem_sx, mem_sy]
  constructor
  · rintro (h | h | h | h | h | h | h | h | h | h)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro ⟨h, h1⟩
    by_cases c0 : 8*y - 6 = n
    · clear h1; exact Or.inl (by omega)
    by_cases c1 : -8*y + 6 = n
    · clear h1; exact Or.inr (Or.inl (by omega))
    by_cases c2 : 2*x + 6*y - 5 = n
    · clear h1; exact Or.inr (Or.inr (Or.inl (by omega)))
    by_cases c3 : 2*x - 6*y + 4 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    by_cases c4 : -2*x + 6*y - 4 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    by_cases c5 : -2*x - 6*y + 5 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    by_cases c6 : 3*x + 3*y - 3 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    by_cases c7 : 3*x - 3*y + 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    by_cases c8 : -3*x + 3*y - 1 = n
    · clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    have c9 : -3*x - 3*y + 3 = n := by omega
    clear h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))

lemma card_L {n : ℤ} (hn : 3 ≤ n) : ((T_L n).card : ℤ) =
    (dL.map (cnt n)).sum := by
  unfold T_L
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩
    simp only [Finset.mem_union, mem_sx, mem_sy]; omega), Nat.cast_add]
  rw [card_sx (by omega), card_sx (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega), card_sy (by omega)]
  simp only [dL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cnt, add_zero]

def data : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  dA ++ dB ++ dC ++ dD ++ dE ++ dF ++ dG ++ dH ++ dI ++ dJ ++ dK ++ dL

noncomputable def T : Site → ℤ → Finset (ℤ × ℤ)
  | .A => T_A
  | .B => T_B
  | .C => T_C
  | .D => T_D
  | .E => T_E
  | .F => T_F
  | .G => T_G
  | .H => T_H
  | .I => T_I
  | .J => T_J
  | .K => T_K
  | .L => T_L

lemma mem_T (s : Site) {x y n : ℤ} (hn : 3 ≤ n) :
    (x, y) ∈ T s n ↔ Q (x, y, s) n ∧ ¬ Q (x, y, s) (n - 1) := by
  cases s
  · exact mem_A hn
  · exact mem_B hn
  · exact mem_C hn
  · exact mem_D hn
  · exact mem_E hn
  · exact mem_F hn
  · exact mem_G hn
  · exact mem_H hn
  · exact mem_I hn
  · exact mem_J hn
  · exact mem_K hn
  · exact mem_L hn

instance : Fintype Site := ⟨{.A,.B,.C,.D,.E,.F,.G,.H,.I,.J,.K,.L}, fun s => by cases s <;> decide⟩

lemma a_count (n : ℕ) (hn : 2 ≤ n) : a (n+1) = (data.map (cnt ((n:ℤ)+1))).sum := by
  have hs : ball n ⊆ ball (n+1) := Finset.subset_union_left
  have h1 : a (n+1) = ((ball (n+1) \ ball n).card : ℤ) := by
    rw [Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs)]; rfl
  have h3 : (3:ℤ) ≤ (n:ℤ)+1 := by omega
  have h2 : ∀ s : Site, ((ball (n+1) \ ball n).filter fun v => v.2.2 = s).card =
      (T s ((n:ℤ)+1)).card := by
    intro s
    rw [← Finset.card_image_of_injective (T s ((n:ℤ)+1))
      (f := fun p : ℤ × ℤ => ((p.1, p.2, s) : Vertex))
      (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)]
    congr 1
    ext ⟨x, y, t⟩
    simp only [Finset.mem_filter, Finset.mem_sdiff, mem_ball, Finset.mem_image, Prod.exists,
      Prod.mk.injEq, mem_T s h3, Nat.cast_succ, add_sub_cancel_right]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨x, y, h, rfl, rfl, rfl⟩
    · rintro ⟨x, y, h, rfl, rfl, rfl⟩; exact ⟨h, rfl⟩
  rw [h1, Finset.card_eq_sum_card_fiberwise (f := fun v : Vertex => v.2.2) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  simp only [h2]
  rw [Nat.cast_sum]
  change (∑ s ∈ ({.A,.B,.C,.D,.E,.F,.G,.H,.I,.J,.K,.L} : Finset Site), ((T s ((n:ℤ)+1)).card : ℤ)) = _
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [T, card_A h3, card_B h3, card_C h3, card_D h3, card_E h3, card_F h3, card_G h3,
    card_H h3, card_I h3, card_J h3, card_K h3, card_L h3, data, List.map_append,
    List.sum_append, add_assoc]

def inc (r : ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ → ℤ
  | (c, d, p, _, p', _) => if (r - c) % d = 0 then p' - p else 0

lemma cnt_shift (n : ℤ) (z : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) (hd : z.2.1 ∣ 24) :
    cnt (n + 24) z = cnt n z + inc (n % 24) z := by
  obtain ⟨c, d, p, q, p', q'⟩ := z
  simp only at hd
  have e1 : (n + 24 - c) % d = (n - c) % d := by
    rw [show n + 24 - c = n - c + 24 by ring, Int.add_emod, Int.emod_eq_zero_of_dvd hd]; simp
  have e2 : (n % 24 - c) % d = (n - c) % d := by
    have : n - c = (n % 24 - c) + 24 * (n / 24) := by have := Int.emod_add_mul_ediv n 24; linarith
    rw [this, Int.add_emod _ (24 * _), Int.emod_eq_zero_of_dvd (hd.mul_right _)]; simp
  have e3 : (p' * (n + 24) + q') / 24 = (p' * n + q') / 24 + p' := by
    rw [show p' * (n + 24) + q' = p' * n + q' + p' * 24 by ring]
    exact Int.add_mul_ediv_right _ _ (by norm_num)
  have e4 : (p * (n + 24) + q) / 24 = (p * n + q) / 24 + p := by
    rw [show p * (n + 24) + q = p * n + q + p * 24 by ring]
    exact Int.add_mul_ediv_right _ _ (by norm_num)
  simp only [cnt, inc, e1, e2, e3, e4]
  split_ifs <;> ring

lemma sum_shift (n : ℤ) : ∀ L : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ), (∀ z ∈ L, z.2.1 ∣ 24) →
    (L.map (cnt (n + 24))).sum = (L.map (cnt n)).sum + (L.map (inc (n % 24))).sum
  | [], _ => by simp
  | z :: L, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [cnt_shift n z (h z (by simp)), sum_shift n L fun w hw => h w (by simp [hw])]
    ring

def e (n : ℕ) : ℤ := match n % 4 with | 0 => 1 | 2 => -1 | _ => 0

/-- Twelve times the closed form. -/
def M (n : ℕ) : ℤ := 37*(n:ℤ) + 4*b n + 3*e n*((n:ℤ)+2) + 3*c n

lemma M_shift (n : ℕ) : M (n+24) = M n + (888 + 72 * e (n % 24)) := by
  have h1 : b (n+24) = b n := by simp only [b, show (n+24) % 3 = n % 3 by omega]
  have h2 : c (n+24) = c n := by simp only [c, show (n+24) % 4 = n % 4 by omega]
  have h3 : e (n+24) = e n := by simp only [e, show (n+24) % 4 = n % 4 by omega]
  have h4 : e (n%24) = e n := by simp only [e, show n % 24 % 4 = n % 4 by omega]
  simp only [M, h1, h2, h3, h4]; push_cast; ring

lemma count_M (n : ℕ) (hn : 3 ≤ n) : 12 * (data.map (cnt (n:ℤ))).sum = M n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 27 with h | h
    · have : ∀ m ∈ Finset.Icc 3 26, 12 * (data.map (cnt ((m:ℕ):ℤ))).sum = M m := by
        decide +kernel
      exact this n (Finset.mem_Icc.mpr ⟨hn, by omega⟩)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 24 ≤ n by omega)
      have h1 := ih m (by omega) (by omega)
      have h2 : ∀ r ∈ Finset.range 24, 12 * (data.map (inc ((r:ℕ):ℤ))).sum = 888 + 72 * e r := by
        decide +kernel
      have h3 := h2 (m % 24) (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
      have h4 : ∀ z ∈ data, z.2.1 ∣ 24 := by decide +kernel
      rw [Nat.cast_add, show ((24:ℕ):ℤ) = 24 from rfl, sum_shift _ _ h4, M_shift, mul_add, h1,
        ← h3]
      push_cast; rfl

lemma a_M (n : ℕ) (hn : 3 ≤ n) : 12 * a n = M n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  rw [a_count m (by omega), ← count_M (m+1) hn]; push_cast; rfl

lemma mathar (n : ℕ) :
    6*(-1:ℤ)^(n/2)*interleaved (n+2) = 3*e n*((n:ℤ)+2) := by
  obtain ⟨k, h | h | h | h⟩ : ∃ k, n = 4*k ∨ n = 4*k+1 ∨ n = 4*k+2 ∨ n = 4*k+3 :=
    ⟨n/4, by omega⟩ <;> subst h
  · rw [show 4*k/2 = 2*k by omega, pow_mul]
    simp only [interleaved, e, show (4*k+2)%2 = 0 by omega, show 4*k%4 = 0 by omega,
      show (4*k+2)/2 = 2*k+1 by omega, if_true]
    push_cast; norm_num; ring
  · simp [interleaved, e, show (4*k+1+2)%2 = 1 by omega, show (4*k+1)%4 = 1 by omega]
  · rw [show (4*k+2)/2 = 2*k+1 by omega, pow_succ, pow_mul]
    simp only [interleaved, e, show (4*k+2+2)%2 = 0 by omega, show (4*k+2)%4 = 2 by omega,
      show (4*k+2+2)/2 = 2*k+2 by omega, if_true]
    push_cast; norm_num; ring
  · simp [interleaved, e, show (4*k+3+2)%2 = 1 by omega, show (4*k+3)%4 = 3 by omega]

lemma val (t j : ℕ) (hj : 3 ≤ j) : 12 * a (12*t+j) =
    37*(12*(t:ℤ)+j) + 4*b j + 3*e j*(12*(t:ℤ)+j+2) + 3*c j := by
  have h1 : b (12*t+j) = b j := by simp only [b, show (12*t+j) % 3 = j % 3 by omega]
  have h2 : c (12*t+j) = c j := by simp only [c, show (12*t+j) % 4 = j % 4 by omega]
  have h3 : e (12*t+j) = e j := by simp only [e, show (12*t+j) % 4 = j % 4 by omega]
  rw [a_M _ (by omega), M, h1, h2, h3]; push_cast; ring

lemma recur (m : ℕ) : a (m+11) = a (m+10) - 2*a (m+9) + 3*a (m+8) - 2*a (m+7) + 3*a (m+6)
    - 2*a (m+5) + a (m+4) - a (m+3) := by
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 12 ∧ m = 12*t+r :=
    ⟨m/12, m%12, Nat.mod_lt _ (by norm_num), by omega⟩
  have H := fun j => val t (r+3+j) (by omega)
  have h0 := H 0
  have h1 := H 1
  have h2 := H 2
  have h3 := H 3
  have h4 := H 4
  have h5 := H 5
  have h6 := H 6
  have h7 := H 7
  have h8 := H 8
  clear H
  simp only [← add_assoc] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  simp only [add_assoc] at *
  interval_cases r <;> norm_num [b, c, e] at * <;> linarith

lemma small : a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 6 ∧ a 3 = 8 ∧ a 4 = 12 ∧ a 5 = 17 ∧ a 6 = 18 ∧
    a 7 = 20 ∧ a 8 = 26 ∧ a 9 = 29 ∧ a 10 = 29 := by
  have h := fun j hj => val 0 j hj
  refine ⟨rfl, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h 3 (by norm_num); norm_num [b, c, e] at this; linarith
  · have := h 4 (by norm_num); norm_num [b, c, e] at this; linarith
  · have := h 5 (by norm_num); norm_num [b, c, e] at this; linarith
  · have := h 6 (by norm_num); norm_num [b, c, e] at this; linarith
  · have := h 7 (by norm_num); norm_num [b, c, e] at this; linarith
  · have := h 8 (by norm_num); norm_num [b, c, e] at this; linarith
  · have := h 9 (by norm_num); norm_num [b, c, e] at this; linarith
  · have := h 10 (by norm_num); norm_num [b, c, e] at this; linarith

open PowerSeries in
lemma gf : (PowerSeries.mk a) * ((1-X)^2*(1+X^2)^2*(1+X+X^2)) =
    1+2*X+5*X^2+5*X^3+9*X^4+6*X^5+6*X^6+3*X^7+X^8-X^10 := by
  have e1 : (PowerSeries.mk a) * ((1-X)^2*(1+X^2)^2*(1+X+X^2)) =
      PowerSeries.mk a * X^0 - PowerSeries.mk a * X^1 + (2:ℤ) • (PowerSeries.mk a * X^2)
      - (3:ℤ) • (PowerSeries.mk a * X^3) + (2:ℤ) • (PowerSeries.mk a * X^4)
      - (3:ℤ) • (PowerSeries.mk a * X^5) + (2:ℤ) • (PowerSeries.mk a * X^6)
      - PowerSeries.mk a * X^7 + PowerSeries.mk a * X^8 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have e2 : (1+2*X+5*X^2+5*X^3+9*X^4+6*X^5+6*X^6+3*X^7+X^8-X^10 : PowerSeries ℤ) =
      X^0 + (2:ℤ)•X^1 + (5:ℤ)•X^2 + (5:ℤ)•X^3 + (9:ℤ)•X^4 + (6:ℤ)•X^5 + (6:ℤ)•X^6 + (3:ℤ)•X^7
      + X^8 - X^10 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [e1, e2]
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := small
  ext n
  simp only [map_add, map_sub, map_zsmul, smul_eq_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 11 with h | h
  · interval_cases n <;> norm_num [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := recur m
    simp [show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega,
      show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega,
      show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega,
      show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega]
    linarith

end OMA.P_oeis_a301283_c2

open OMA.S_oeis_a301283_c2 OMA.P_oeis_a301283_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a301283_c2.main := by
  refine ⟨gf, fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 11 ≤ n by omega)
    exact recur m
  · rw [a_M n (by omega), M, mathar]
