import OMAStatements.S_oeis_a026163_c2

open OMA.S_oeis_a026163_c2

private def g : ℕ → ℤ → ℤ
  | 0, j => if j = 0 then 1 else 0
  | t + 1, j => g t (j - 1) + g t j + g t (j + 1)

private theorem symmG (t : ℕ) (j : ℤ) : g t (-j) = g t j := by
  induction t generalizing j with
  | zero => simp [g]
  | succ t ih =>
    rw [g, g, show -j - 1 = -(j + 1) by ring, show -j + 1 = -(j - 1) by ring,
      ih, ih, ih]
    ring

private theorem rel (t : ℕ) (j : ℤ) :
    (t + 1 - j) * g t (j - 1) - j * g t j - (t + 1 + j) * g t (j + 1) = 0 := by
  induction t generalizing j with
  | zero =>
    simp only [g, Nat.cast_zero]
    split_ifs <;> omega
  | succ t ih =>
    have l := ih (j - 1)
    have r := ih (j + 1)
    simp only [g, Nat.cast_succ, sub_add_cancel, add_sub_cancel_right] at l r ⊢
    linear_combination l + ih j + r

private def b (t : ℕ) (j : ℤ) :=
  g t (j-1) - g t (j+1) + (g t (j-2) - g t (j+2)) +
  2 * (g t (j-3) - g t (j+3)) + (g t (j-4) - g t (j+4)) +
  (g t (j-5) - g t (j+5))

set_option maxHeartbeats 1000000 in
private theorem reflectRow (t : ℕ) (j : ℤ) (hj : 0 ≤ j) : row t j = b t j := by
  induction t generalizing j with
  | zero =>
    by_cases h : j ≤ 5
    · interval_cases j <;> decide
    · simp only [row, b, g]
      repeat rw [if_neg (by omega)]
      norm_num
  | succ t ih =>
    rw [row]
    split
    · have : j = 0 := by omega
      subst j
      simp [b, symmG]
    · rw [ih _ (by omega), ih _ hj, ih _ (by omega)]
      simp only [b, g]
      ring_nf

private def c (t : ℕ) :=
  2*g t 0 + 4*g t 1 + 2*g t 2 + g t 3 - g t 5 - 2*g t 6 -
  3*g t 7 - 2*g t 8 - g t 9

private theorem diag (t : ℕ) : a (t+2) = c t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [a, ih, T, reflectRow _ _ (by omega)]
    rw [show ((↑(t+1) : ℤ) + 5 - ↑(t+2)) = 4 by omega]
    norm_num [c, b, g, symmG]
    ring

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026163_c2.main := by
  intro n hn
  by_cases h : n = 5
  · subst n
    decide
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 6 := ⟨n-6, by omega⟩
  change _ * a (t+4+2) - _ * a (t+3+2) + _ * a (t+2+2) +
    _ * a (t+1+2) - _ * a (t+2) = 0
  rw [diag, diag, diag, diag, diag]
  norm_num [c, g, symmG]
  have r1 := rel t 1
  have r2 := rel t 2
  have r3 := rel t 3
  have r4 := rel t 4
  have r5 := rel t 5
  have r6 := rel t 6
  have r7 := rel t 7
  have r8 := rel t 8
  have r9 := rel t 9
  have r10 := rel t 10
  have r11 := rel t 11
  have r12 := rel t 12
  norm_num at r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
  linear_combination
    (7*(t : ℤ)-51) * r1 + (9*(t : ℤ)-155) * r2 +
    (49*(t : ℤ)-80) * r3 + (37*(t : ℤ)-11) * r4 +
    (28*(t : ℤ)+79) * r5 - 8*((t : ℤ)+5) * r6 -
    47 * r7 + 11*((t : ℤ)+1) * r8 +
    (36-7*(t : ℤ)) * r9 + (35-17*(t : ℤ)) * r10 -
    3*(7*(t : ℤ)+3) * r11 + (13-3*(t : ℤ)) * r12
