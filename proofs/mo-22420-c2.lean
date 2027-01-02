import OMAStatements.S_mo_22420_c2

open OMA.S_mo_22420_c2
variable {R : Type} [CommRing R]

private theorem advance (c : R) (p i j : ℕ) (z : ℤ) :
    walk c (p+1) i j z =
      walk c p i j (z-1) + c * walk c p i j z + walk c p i j (z+1) := by
  unfold walk
  rw [← Equiv.sum_comp (Fin.consEquiv (n := p) (fun _ => Fin 3)),
    Fintype.sum_prod_type]
  simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.consEquiv_apply,
    Fin.cons_zero, Fin.cons_succ, mul_assoc, ← add_assoc]
  norm_num [show (2 : Fin 3) ≠ 1 by decide, step, Finset.mul_sum, sub_eq_add_neg, add_assoc]

private theorem reflectWalk (c : R) (p i j : ℕ) (z : ℤ) :
    walk c p i j (-2-z) = -walk c p i j z := by
  induction p generalizing z with
  | zero => simp [walk, sub_sub_cancel, neg_sub]
  | succ p ih =>
    rw [advance, advance, show -2-z-1 = -2-(z+1) by omega,
      show -2-z+1 = -2-(z-1) by omega, ih, ih, ih]
    ring

private theorem wall (c : R) (p i j : ℕ) : walk c p i j (-1) = 0 := by
  induction p with
  | zero => norm_num [walk]
  | succ p ih =>
    rw [advance, ih, show (-1:ℤ)-1 = -2-0 by decide, reflectWalk]
    simp

private theorem entry (n : ℕ) (c : R) (p k : ℕ) (i j : Fin n) :
    H n c p k i j = walk c p i.val j.val k := by
  induction p generalizing k with
  | zero =>
    change base n k i j = _
    have neg : (band i.val j.val (-2 - (k : ℤ)) : R) = 0 :=
      if_neg (fun h => (show ¬ (0 : ℤ) ≤ -2 - (k : ℤ) by omega) h.1)
    simp [walk, neg]
    simp [base, band]
  | succ p ih =>
    rw [advance]
    cases k with
    | zero =>
      change c * H n c p 0 i j + H n c p 1 i j = _
      simp [ih, wall]
    | succ k =>
      change H n c p k i j + c * H n c p (k+1) i j + H n c p (k+2) i j = _
      simp only [ih, Nat.cast_succ, add_sub_cancel_right]

private theorem vanish (n : ℕ) (hn : 0 < n) (c : R) (p k : ℕ)
    (hk : n+p ≤ k) (j : Fin n) : H n c p k ⟨0,hn⟩ j = 0 := by
  induction p generalizing k with
  | zero =>
    change base n k ⟨0,hn⟩ j = _
    simp [base, show ¬ k ≤ j.val by omega]
  | succ p ih =>
    cases k with
    | zero => omega
    | succ k =>
      change H n c p k ⟨0,hn⟩ j + c * H n c p (k+1) ⟨0,hn⟩ j +
        H n c p (k+2) ⟨0,hn⟩ j = _
      rw [ih k (by omega), ih (k+1) (by omega), ih (k+2) (by omega)]
      simp

theorem OMA.solution : type_of% @OMA.S_mo_22420_c2.main := by
  intro R inst n p k c
  split
  · next h => exact Matrix.det_eq_zero_of_row_eq_zero ⟨0,h.1⟩ (vanish n h.1 c p k h.2)
  · simp only [Matrix.det_apply, entry]
