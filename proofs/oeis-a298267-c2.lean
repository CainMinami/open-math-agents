import OMAStatements.S_oeis_a298267_c2
open OMA.S_oeis_a298267_c2 PowerSeries

private lemma stepEdge (m x : ℕ) (h : x + 1 < start m) : edge x (x+1) := by
  induction m with
  | zero => simp [start] at h
  | succ r ih =>
    by_cases hx : start r ≤ x
    · exact ⟨r, Or.inl ⟨hx,h,rfl⟩⟩
    by_cases he : x + 1 < start r
    · exact ih he
    cases r with
    | zero => simp [start] at hx
    | succ t =>
      refine ⟨t, Or.inr (Or.inr ⟨0,0,by decide,Nat.zero_le _,?_,?_⟩)⟩
      · simp [outerCell]
        omega
      · simp
        omega

private lemma countPacking (n : ℕ) : a n = ↑(start (n+1) / 7) := by
  unfold a
  congr 1
  apply IsGreatest.csSup_eq
  constructor
  · let f : Fin (start (n+1) / 7) × Fin 7 → Fin (start (n+1)) :=
      fun p => ⟨7*p.1.val + p.2.val, by omega⟩
    refine ⟨f, ?_, ?_⟩
    · intro p q hp
      have H := congrArg Fin.val hp
      simp only [f] at H
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro i j
      induction j using Fin.induction with
      | zero => exact .refl
      | succ j ih =>
        apply Relation.ReflTransGen.tail ih
        left
        exact stepEdge (n+1) (7*i.val+j.val) (by omega)
  · rintro k ⟨f,hf,_⟩
    have H := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_prod, Fintype.card_fin] at H
    change k ≤ start (n+1) / 7
    omega

private lemma shiftSeven (n : ℕ) : a (n+7) = a n + 12 * (n : ℤ) + 54 := by
  rw [countPacking, countPacking]
  have h : start (n+7+1) = start (n+1) + 7*(12*n+54) := by unfold start; ring
  rw [h]
  omega

private lemma recNine (n : ℕ) : a (n+9) = 2*a (n+8) - a (n+7) + a (n+2) - 2*a (n+1) + a n := by
  have h := shiftSeven (n+2)
  have g := shiftSeven (n+1)
  change a (n+9) = a (n+2) + 12 * (↑(n+2 : ℕ) : ℤ) + 54 at h
  change a (n+8) = a (n+1) + 12 * (↑(n+1 : ℕ) : ℤ) + 54 at g
  have k := shiftSeven n
  omega

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a298267_c2.main := by
  constructor
  · let P : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ))
    change P * _ * _ = _
    suffices H : P - P*X^1 - P*X^1 + P*X^2 - P*X^7 + P*X^8 + P*X^8 - P*X^9 =
        X^1 + X^1 + X^1 + X^2 + X^3 + X^3 + X^4 + X^4 + X^5 + X^6 + X^6 + X^6 by
      linear_combination H
    ext n
    simp only [map_add, map_sub, coeff_mul_X_pow', coeff_X_pow, P, coeff_mk]
    by_cases hn : n < 9
    · interval_cases n <;> norm_num [countPacking, start]
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ n by omega)
      have hr : (a (m+9) : ℚ) = 2*a (m+8) - a (m+7) + a (m+2) - 2*a (m+1) + a m := by
        exact_mod_cast recNine m
      rw [Nat.add_comm 9 m]
      simp only [if_pos (show 1 ≤ m+9 by omega), if_pos (show 2 ≤ m+9 by omega),
        if_pos (show 7 ≤ m+9 by omega), if_pos (show 8 ≤ m+9 by omega),
        if_pos (show 9 ≤ m+9 by omega), if_neg (show m+9 ≠ 1 by omega),
        if_neg (show m+9 ≠ 2 by omega), if_neg (show m+9 ≠ 3 by omega),
        if_neg (show m+9 ≠ 4 by omega), if_neg (show m+9 ≠ 5 by omega),
        if_neg (show m+9 ≠ 6 by omega), Nat.add_sub_cancel,
        show m+9-1 = m+8 by omega, show m+9-2 = m+7 by omega,
        show m+9-7 = m+2 by omega, show m+9-8 = m+1 by omega]
      linarith
  · intro n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 9 m]
    exact recNine m

