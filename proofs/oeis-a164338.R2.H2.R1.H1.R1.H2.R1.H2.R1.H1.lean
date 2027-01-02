import OMAReductions.R_oeis_a164338_R2_H2_R1_H1_R1_H2_R1_H2_R1

/-!
The bounds and `n % 9 = 3` force `n = 12`.  The trajectory returns:
`rats^[4] 12 = 444` and `rats^[12] 12 = 444`, so the map
`j ↦ rats^[j] 12` is not injective.  Each one-step value is obtained from
`add_sort` (mergeSort of the digit list, proved by `decide` on the small
digit lists) in `OMA.R_oeis_a164338_R2_H2_R1`.
-/

open OMA.S_oeis_a164338

theorem OMA.solution : OMA.R_oeis_a164338_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn10 hn20 hdigits hpos hmod
  have hn : n = 12 := by omega
  subst hn
  intro hinj
  have h1 : rats 12 = 33 :=
    OMA.R_oeis_a164338_R2_H2_R1.add_sort [2, 1] [3, 3] [3, 3]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : rats 33 = 66 :=
    OMA.R_oeis_a164338_R2_H2_R1.add_sort [3, 3] [6, 6] [6, 6]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : rats 66 = 123 :=
    OMA.R_oeis_a164338_R2_H2_R1.add_sort [6, 6] [2, 3, 1] [3, 2, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : rats 123 = 444 :=
    OMA.R_oeis_a164338_R2_H2_R1.add_sort [3, 2, 1] [4, 4, 4] [4, 4, 4]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 : rats 444 = 888 :=
    OMA.R_oeis_a164338_R2_H2_R1.add_sort [4, 4, 4] [8, 8, 8] [8, 8, 8]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 : rats 888 = 1677 :=
    OMA.R_oeis_a164338_R2_H2_R1.add_sort [8, 8, 8] [6, 7, 7, 1] [7, 7, 6, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7 : rats 1677 = 3489 :=
    OMA.R_oeis_a164338_R2_H2_R1.add_sort [7, 7, 6, 1] [8, 3, 4, 9] [9, 8, 4, 3]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8 : rats 3489 = 12333 :=
    OMA.R_oeis_a164338_R2_H2_R1.add_sort [9, 8, 4, 3] [2, 3, 3, 3, 1] [3, 3, 3, 2, 1]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9 : rats 12333 = 44556 :=
    OMA.R_oeis_a164338_R2_H2_R1.add_sort [3, 3, 3, 2, 1] [4, 5, 6, 5, 4] [6, 5, 5, 4, 4]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10 : rats 44556 = 111 :=
    OMA.R_oeis_a164338_R2_H2_R1.add_sort [6, 5, 5, 4, 4] [0, 0, 1, 0, 1, 1] [1, 1, 1, 0, 0, 0]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11 : rats 111 = 222 :=
    OMA.R_oeis_a164338_R2_H2_R1.add_sort [1, 1, 1] [2, 2, 2] [2, 2, 2]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12 : rats 222 = 444 :=
    OMA.R_oeis_a164338_R2_H2_R1.add_sort [2, 2, 2] [4, 4, 4] [4, 4, 4]
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e2 : (rats^[2]) 12 = 66 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
      Function.iterate_one, h1, h2]
  have e3 : (rats^[3]) 12 = 123 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', e2, h3]
  have e4 : (rats^[4]) 12 = 444 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply', e3, h4]
  have e5 : (rats^[5]) 12 = 888 := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply', e4, h5]
  have e6 : (rats^[6]) 12 = 1677 := by
    rw [show (6 : ℕ) = 5 + 1 from rfl, Function.iterate_succ_apply', e5, h6]
  have e7 : (rats^[7]) 12 = 3489 := by
    rw [show (7 : ℕ) = 6 + 1 from rfl, Function.iterate_succ_apply', e6, h7]
  have e8 : (rats^[8]) 12 = 12333 := by
    rw [show (8 : ℕ) = 7 + 1 from rfl, Function.iterate_succ_apply', e7, h8]
  have e9 : (rats^[9]) 12 = 44556 := by
    rw [show (9 : ℕ) = 8 + 1 from rfl, Function.iterate_succ_apply', e8, h9]
  have e10 : (rats^[10]) 12 = 111 := by
    rw [show (10 : ℕ) = 9 + 1 from rfl, Function.iterate_succ_apply', e9, h10]
  have e11 : (rats^[11]) 12 = 222 := by
    rw [show (11 : ℕ) = 10 + 1 from rfl, Function.iterate_succ_apply', e10, h11]
  have e12 : (rats^[12]) 12 = 444 := by
    rw [show (12 : ℕ) = 11 + 1 from rfl, Function.iterate_succ_apply', e11, h12]
  have hsame : (rats^[4]) 12 = (rats^[12]) 12 := by rw [e4, e12]
  have hEq : (4 : ℕ) = 12 := hinj hsame
  omega
