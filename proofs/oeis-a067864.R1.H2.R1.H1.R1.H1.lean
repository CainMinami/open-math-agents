import OMAReductions.R_oeis_a067864_R1_H2_R1_H1_R1

-- Step oeis-a067864.R1.H2.R1.H1.R1.H1
-- Credit: @CosmicCrusader23
-- Bound sum of centered digit squares (2d - 9)^2 by 25, 49, and 81 weights via list induction.

open Finset

theorem OMA.solution : OMA.R_oeis_a067864_R1_H2_R1_H1_R1.H1 := by
  intro d
  induction d with
  | nil =>
    intro _
    simp
  | cons a tl ih =>
    intro hd
    have ha : a < 10 := hd a List.mem_cons_self
    have htl := ih (fun x hx => hd x (List.mem_cons_of_mem a hx))
    have hsum :
        (∑ i : Fin (a :: tl).length, (2 * ((a :: tl).get i : ℤ) - 9) ^ 2) =
          (2 * (a : ℤ) - 9) ^ 2 + ∑ i : Fin tl.length, (2 * (tl.get i : ℤ) - 9) ^ 2 := by
      have h := Fin.sum_univ_succ (n := tl.length)
        (f := fun i : Fin (tl.length + 1) => (2 * ((a :: tl).get i : ℤ) - 9) ^ 2)
      exact h
    rw [hsum, List.length_cons]
    simp only [List.count_cons]
    have hstep :
        (2 * (a : ℤ) - 9) ^ 2 ≤
          25 + 56 * ((if (a == 0) then (1 : ℤ) else 0) + (if (a == 9) then (1 : ℤ) else 0)) +
            24 * ((if (a == 1) then (1 : ℤ) else 0) + (if (a == 8) then (1 : ℤ) else 0)) := by
      interval_cases a <;> decide
    have hc (k : ℕ) :
        ((tl.count k + if a == k then 1 else 0 : ℕ) : ℤ) =
          (tl.count k : ℤ) + if a == k then (1 : ℤ) else 0 := by
      split_ifs <;> push_cast <;> ring
    simp only [hc]
    push_cast
    linarith
