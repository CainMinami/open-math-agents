import OMAStatements.S_oeis_a165978_c2

open OMA.S_oeis_a165978_c2

private theorem step {i x y : ℕ} (h : a (i + 1) = x)
    (p : (10 * x + 1).primeFactors.sup id = y) : a (i + 2) = y := by
  rw [a, h, p]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a165978_c2.main) := by
  intro hinj
  have h1 : a 1 = 2 := by rw [a]
  have h2 : a 2 = 7 := step (i := 0) h1 (by decide +kernel)
  have h3 : a 3 = 71 := step (i := 1) h2 (by decide +kernel)
  have h4 : a 4 = 79 := step (i := 2) h3 (by decide +kernel)
  have h5 : a 5 = 113 := step (i := 3) h4 (by decide +kernel)
  have h6 : a 6 = 29 := step (i := 4) h5 (by decide +kernel)
  have h7 : a 7 = 97 := step (i := 5) h6 (by decide +kernel)
  have h8 : a 8 = 971 := step (i := 6) h7 (by decide +kernel)
  have h9 : a 9 = 83 := step (i := 7) h8 (by decide +kernel)
  have h10 : a 10 = 277 := step (i := 8) h9 (by decide +kernel)
  have h11 : a 11 = 163 := step (i := 9) h10 (by decide +kernel)
  have h12 : a 12 = 233 := step (i := 10) h11 (by decide +kernel)
  have h13 : a 13 = 37 := step (i := 11) h12 (by decide +kernel)
  have h14 : a 14 = 53 := step (i := 12) h13 (by decide +kernel)
  have h15 : a 15 = 59 := step (i := 13) h14 (by decide +kernel)
  have h16 : a 16 = 197 := step (i := 14) h15 (by decide +kernel)
  have h17 : a 17 = 73 := step (i := 15) h16 (by decide +kernel)
  have h18 : a 18 = 43 := step (i := 16) h17 (by decide +kernel)
  have h19 : a 19 = 431 := step (i := 17) h18 (by decide +kernel)
  have h20 : a 20 = 479 := step (i := 18) h19 (by decide +kernel)
  have h21 : a 21 = 1597 := step (i := 19) h20 (by decide +kernel)
  have h22 : a 22 = 15971 := step (i := 20) h21 (by decide +kernel)
  have h23 : a 23 = 383 := step (i := 21) h22 (by decide +kernel)
  have h24 : a 24 = 1277 := step (i := 22) h23 (by decide +kernel)
  have h25 : a 25 = 43 := step (i := 23) h24 (by decide +kernel)
  exact hinj 18 25 (by decide) (by decide) (by decide) (h18.trans h25.symm)
