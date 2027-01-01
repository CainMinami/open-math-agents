import OMAReductions.R_oeis_a111489_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a111489_R1.H2 := by
  intro p q hc hp
  have hq : 1 < q - p := hc.1
  have h : ¬ (q - p).Prime := hc.2
  change Nat.count Nat.Prime (p + 1 + 1) + Nat.count Nat.Prime (q - (p + 1) + 1) =
    Nat.count Nat.Prime (p + 1) + Nat.count Nat.Prime (q - p + 1)
  rw [Nat.count_succ_eq_count_iff.mpr hp, Nat.count_succ_eq_count_iff.mpr h,
    show q - (p + 1) + 1 = q - p by omega]
