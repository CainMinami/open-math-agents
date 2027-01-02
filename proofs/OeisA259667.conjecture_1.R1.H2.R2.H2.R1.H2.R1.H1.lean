import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R2_H2_R1_H2_R1

-- Source: https://oeis.org/A259667 and Formal Conjectures.
-- This is the interval 301..600 in @walterreade's split of the ternary test.
-- Search digits 0..12. The last digit is needed at 416, 438 and 575.
private def escapes (j : ℕ) : Bool :=
  (List.range 13).any fun n =>
    decide (j / 3^n % 3 = ((2*4^(j % 3^n)-1) / 3^(n+1) + 1) % 3)

private def row (i : ℕ) : Bool :=
  (List.range 30).all fun r => escapes (301 + (30 * i + r))

private theorem row0 : row 0 = true := by decide +kernel
private theorem row1 : row 1 = true := by decide +kernel
private theorem row2 : row 2 = true := by decide +kernel
private theorem row3 : row 3 = true := by decide +kernel
private theorem row4 : row 4 = true := by decide +kernel
private theorem row5 : row 5 = true := by decide +kernel
private theorem row6 : row 6 = true := by decide +kernel
private theorem row7 : row 7 = true := by decide +kernel
private theorem row8 : row 8 = true := by decide +kernel
private theorem row9 : row 9 = true := by decide +kernel

theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro j lo hi _ _
  have cert : ([0,1,2,3,4,5,6,7,8,9] : List ℕ).all row = true := by
    simp only [List.all_cons, row0, row1, row2, row3, row4, row5, row6, row7, row8, row9,
      Bool.true_and, List.all_nil]
  rw [← show List.range 10 = [0,1,2,3,4,5,6,7,8,9] by decide] at cert
  let k := j - 301
  have hk : k < 300 := by dsimp [k]; omega
  have hr := List.all_eq_true.1 cert (k / 30) (List.mem_range.2 (by omega))
  unfold row at hr
  have h := List.all_eq_true.1 hr (k % 30) (List.mem_range.2 (by omega))
  rw [Nat.div_add_mod k 30, show 301 + k = j by dsimp [k]; omega] at h
  unfold escapes at h
  obtain ⟨n, _, hn⟩ := List.any_eq_true.1 h
  exact ⟨n, of_decide_eq_true hn⟩
