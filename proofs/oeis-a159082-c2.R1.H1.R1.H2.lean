import OMAReductions.R_oeis_a159082_c2_R1_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a159082_c2_R1_H1_R1.H2 := by
  intro X
  dsimp only
  constructor
  · simp [Nat.card_Ico, two_mul]
  · intro p
    let I := Ico X (2*X)
    let f := fun n : ℕ => (n^2+5040).minFac
    have he := card_filter_add_card_filter_not (s := I.filter (fun n => p ≤ f n))
      (fun n => p+1 ≤ f n)
    rw [filter_filter, filter_filter] at he
    have ha : I.filter (fun n => p ≤ f n ∧ p+1 ≤ f n) = I.filter (fun n => p+1 ≤ f n) :=
      filter_congr (fun n _ => by omega)
    have hb : I.filter (fun n => p ≤ f n ∧ ¬p+1 ≤ f n) = I.filter (fun n => f n = p) :=
      filter_congr (fun n _ => by omega)
    rw [ha,hb] at he
    exact_mod_cast he
