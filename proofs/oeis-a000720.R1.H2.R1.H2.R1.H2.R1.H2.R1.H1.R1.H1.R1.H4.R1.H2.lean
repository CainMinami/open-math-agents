import OMAReductions.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib

def count409 (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => count409 u n + if Nat.gcd (2*(u+n)+1) 200560490130 = 1 then 1 else 0

lemma count409_correct (u n : ℕ) :
    ((Finset.range n).filter fun i => Nat.gcd (2*(u+i)+1) 200560490130 = 1).card =
    count409 u n := by
  rw [Finset.card_filter]
  induction n with
  | zero => simp [count409]
  | succ n ih => rw [Finset.sum_range_succ, ih, count409]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  have h : ([63971880005, 70441573235, 57056001035, 18237841655,
      63525694265, 43224243620, 36754550390, 82042403000,
      36308364650, 29838671420] : List ℕ).all (fun u => decide
      (100280245065-u-410 ∈ ([63971880005, 70441573235, 57056001035, 18237841655,
      63525694265, 43224243620, 36754550390, 82042403000,
      36308364650, 29838671420] : List ℕ) ∧ count409 u 409 ≤ 142)) = true := by decide +kernel
  intro u hu
  rw [count409_correct]
  exact of_decide_eq_true (List.all_eq_true.mp h u hu)

