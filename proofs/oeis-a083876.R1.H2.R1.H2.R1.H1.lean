import OMAReductions.R_oeis_a083876_R1_H2_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a083876_R1_H2_R1_H2_R1.H1 := by
  intro S k
  let H (t : ℕ) : ℕ := (if (6*t+1).Prime then 1 else 0) + (if (12*t+1).Prime then 1 else 0) +
      (if (18*t+1).Prime then 1 else 0)
  have count (j : ℕ) (a : ℤ) : a * ((S.filter fun t => H t = j).card : ℤ) =
      ∑ t ∈ S, if H t = j then a else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  let cnt := fun j : ℕ => ((S.filter fun t =>
    (if (6*t+1).Prime then 1 else 0) + (if (12*t+1).Prime then 1 else 0) +
      (if (18*t+1).Prime then 1 else 0) = j).card : ℤ)
  change (∑ t ∈ S,
    let x : ℤ := if (6*t+1).Prime then k else 0
    let y : ℤ := if (12*t+1).Prime then k else 0
    let z : ℤ := if (18*t+1).Prime then k else 0
    (x-3)*(y-3)*(z-3)) = 9*(k:ℤ)*cnt 1 + (((k:ℤ)-3)^3+27)*cnt 3 + (18*(k:ℤ)-3*(k:ℤ)^2)*cnt 2 - 27*(S.card:ℤ)
  have eq (j : ℕ) (a : ℤ) : a * cnt j = ∑ t ∈ S, if H t = j then a else 0 := count j a
  rw [eq 1,eq 3,eq 2, show 27*(S.card:ℤ) = ∑ _t ∈ S, (27:ℤ) by
    rw [sum_const,nsmul_eq_mul,mul_comm],← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl (fun t _ => ?_)
  by_cases hx : (6*t+1).Prime <;> by_cases hy : (12*t+1).Prime <;>
    by_cases hz : (18*t+1).Prime <;> norm_num [H,hx,hy,hz] <;> ring
