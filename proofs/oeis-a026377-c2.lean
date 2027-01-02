import OMAStatements.S_oeis_a026377_c2

open OMA.S_oeis_a026377_c2

private lemma oddRow (m : ℕ) (k : ℤ) :
    T (2*m+1) k = T (2*m) (k-1) + T (2*m) k := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [Nat.mul_succ, T, if_neg (by omega)]
    ring

private def C (m : ℕ) (j : ℤ) := T (2*m) (m+j)

private lemma step (m : ℕ) (j : ℤ) :
    C (m+1) j = C m (j-1) + 3*C m j + C m (j+1) := by
  unfold C
  rw [Nat.mul_succ, T, if_pos (by omega), oddRow, oddRow]
  push_cast
  ring_nf

-- 对偶数行的 Laurent 多项式施加 x d/dx 后的系数恒等式。
private lemma moment (m : ℕ) (j : ℤ) :
    j * C (m+1) j = (m+1 : ℤ) * (C m (j-1) - C m (j+1)) := by
  induction m generalizing j with
  | zero =>
    rw [step]
    simp [C, T]
    split_ifs <;> first | omega | ring
  | succ m ih =>
    rw [step (m+1)]
    push_cast
    linear_combination (norm := (simp only [sub_add_cancel, add_sub_cancel]; ring))
      ih (j-1) + 3 * ih j + ih (j+1) -
      ((m : ℤ)+1) * step m (j-1) + ((m : ℤ)+1) * step m (j+1)

private lemma diagonal (n : ℕ) : a n = C (n+2) (-2) := by
  simp [a, C]

theorem OMA.solution : type_of% @OMA.S_oeis_a026377_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m]
  simp only [Nat.add_sub_cancel, show m+2-1 = m+1 by omega, diagonal]
  have h := moment (m+3) (-2)
  have l := moment (m+2) (-2-1)
  have r := moment (m+2) (-2+1)
  simp only [show m+4 = (m+3)+1 by rfl, step] at h l r ⊢
  push_cast at *
  linear_combination 2 * h - ((m : ℤ)+4) * l + ((m : ℤ)+4) * r
