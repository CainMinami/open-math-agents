import OMAStatements.S_oeis_a285137_c2

open OMA.S_oeis_a285137_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285137_c2.main) := by
  intro h
  have hblk :
      block 1 = [true, false, true, false, true] ++ (false :: [false, false, false, true]) := by
    decide
  have h1 := (h 1 [true, false, true, false, true] [false, false, false, true] hblk).1
  have hrz : rankZero [true, false, true, false, true] = 3 := by decide
  have hlen : ([true, false, true, false, true] : List Bool).length = 5 := rfl
  unfold errorAt at h1
  rw [hrz, hlen] at h1
  have hsq : Real.sqrt (1 / 3) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt (1 / 3) := Real.sqrt_nonneg (1 / 3)
  nlinarith
