import OMAStatements.S_mo_403399_c2

open Finset OMA.S_mo_403399_c2

private theorem count_eq (f : ℕ → ℕ) (n : ℕ) :
    ((Icc 1 n).image f).card = countFormula f n := by
  unfold countFormula
  induction n with
  | zero => simp
  | succ n ih =>
    have interval : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    have prev : Ico 1 (n + 1) = Icc 1 n := by
      ext i
      simp only [mem_Ico, mem_Icc]
      omega
    rw [interval, image_insert, sum_insert (by simp), prev, ← ih]
    by_cases h : f (n + 1) ∈ (Icc 1 n).image f
    · rw [insert_eq_of_mem h]
      obtain ⟨j, hj, he⟩ := mem_image.mp h
      have hz : (∏ i ∈ Icc 1 n, Nat.dist (f (n + 1)) (f i)) = 0 :=
        prod_eq_zero hj (by simp [he, Nat.dist])
      simp [hz]
    · rw [card_insert_of_notMem h]
      have hp : (∏ i ∈ Icc 1 n, Nat.dist (f (n + 1)) (f i)) ≠ 0 := by
        apply prod_ne_zero_iff.mpr
        intro i hi hz
        apply h
        refine mem_image.mpr ⟨i, hi, ?_⟩
        unfold Nat.dist at hz
        omega
      rw [min_eq_left (Nat.pos_of_ne_zero hp), Nat.add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_403399_c2.main := by
  intro n _
  exact ⟨count_eq _ n, count_eq _ n, count_eq _ n⟩
