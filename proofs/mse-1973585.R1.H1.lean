import OMAReductions.R_mse_1973585_R1

open OMA.S_mse_1973585

theorem OMA.solution : OMA.R_mse_1973585_R1.H1 := by
  intro b hb
  refine (Set.finite_Iio (b ^ 2)).subset ?_
  rintro p ⟨_, _, hlen⟩
  rw [Set.mem_Iio]
  calc p = Nat.ofDigits b (Nat.digits b p) := (Nat.ofDigits_digits b p).symm
    _ < b ^ (Nat.digits b p).length :=
        Nat.ofDigits_lt_base_pow_length (by omega) (fun d hd => Nat.digits_lt_base (by omega) hd)
    _ ≤ b ^ 2 := Nat.pow_le_pow_right (by omega) hlen
