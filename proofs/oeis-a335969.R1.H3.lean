import OMAReductions.R_oeis_a335969_R1

-- Credit: @sashaMSU
-- Use the three evaluations suggested in the parent reduction.
theorem OMA.solution : OMA.R_oeis_a335969_R1.H3 := by
  intro ℓ hℓ
  by_contra! h
  have hd := Nat.dvd_gcd (h 0) (Nat.dvd_gcd (h 1) (h 2))
  exact hℓ.not_dvd_one (show ℓ ∣ 1 from hd)
