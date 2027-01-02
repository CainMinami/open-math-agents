import OMAStatements.S_oeis_a082250_c2

open OMA.S_oeis_a082250_c2

private theorem shiftRange (n s k : ℕ) :
    List.range' (s+n) k = (List.range' s k).map (fun x => x+n) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [List.range'_succ, List.map_cons, add_right_comm s n 1, ih]

private theorem shiftFold (n r : ℕ) (xs : List ℕ) (a t : ℕ) :
    ∃ u : ℕ, (xs.map (fun x => x+n)).foldl (fun b x => b * 10^r + x) (a+n*t) =
      xs.foldl (fun b x => b * 10^r + x) a + n*u := by
  induction xs generalizing a t with
  | nil => exact ⟨t, rfl⟩
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [show (a+n*t) * 10^r + (x+n) = a * 10^r + x + n*(t * 10^r + 1) by ring]
    exact ih _ _

theorem OMA.solution : type_of% @OMA.S_oeis_a082250_c2.main := by
  intro n r s _ _ _ _
  have transfer (xs : List ℕ) (h : n ∣ concat r xs) :
      n ∣ concat r (xs.map (fun x => x+n)) := by
    obtain ⟨u, hu⟩ := shiftFold n r xs 0 0
    simp only [mul_zero, zero_add] at hu
    unfold concat
    rw [hu]
    exact dvd_add h (dvd_mul_right n u)
  dsimp only
  rw [shiftRange, ← List.map_reverse]
  exact ⟨transfer _, transfer _⟩
