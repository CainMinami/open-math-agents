import OMAReductions.R_oeis_a174682_R2_H1_R1
import Mathlib

open Finset OMA.R_oeis_a174682_R2
open scoped ZMod

theorem OMA.solution : OMA.R_oeis_a174682_R2_H1_R1.H2 := by
  intro N inst U T hsub inv b
  have ht : T.filter (fun x => -x ∈ U) = T := filter_true_of_mem (fun x h => inv x (hsub h))
  have hu : U.filter (fun x => -x ∈ U) = U := filter_true_of_mem inv
  rw [signed_square, show (∑ x, b x * b (-x)) =
    (U.card : ℝ)^2 * (T.filter fun x => -x ∈ T).card -
    2 * U.card * (T.card : ℝ) * (T.filter fun x => -x ∈ U).card +
    (T.card : ℝ)^2 * (U.filter fun x => -x ∈ U).card from centered_identity U T U.card T.card, ht, hu]
  ring
