import OMAReductions.R_oeis_a200324_c2_R1

open OMA.S_oeis_a200324_c2

theorem OMA.solution : OMA.R_oeis_a200324_c2_R1.H2 := by
  intro n m q hm hq hu hp
  have mono : StrictMono prime := Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime
  have eq : prime (Nat.count Nat.Prime q) = q := Nat.nth_count hp
  have hn : prime (n+1) ≤ q := by
    rw [← eq] at hq ⊢
    exact mono.monotone (Nat.succ_le_of_lt (mono.lt_iff_lt.mp hq))
  have h1 : (5 : ℝ) * m ≤ Real.sqrt (prime n) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hm)
  have h2 : (prime (n+1) : ℝ) ≤ (prime n : ℝ) + 2*m := by exact_mod_cast hn.trans hu
  have hh : Real.sqrt (prime (n+1)) < Real.sqrt (prime n) + 1/5 := by
    apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ prime n by positivity)]
  change ⌊(10:ℝ) * (Real.sqrt (prime (n+1)) - Real.sqrt (prime n))⌋ ≤ (1:ℤ)
  apply Int.le_of_lt_add_one
  apply Int.floor_lt.mpr
  norm_num
  linarith

