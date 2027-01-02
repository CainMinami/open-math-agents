import OMAReductions.R_oeis_a260882_R1

/-!
Specialise the general `(a, b)` premise to `a = 2, b = 1`; the three side conditions
`1 < 2`, `Odd (2 + 1)` and `Int.gcd 2 1 = 1` are immediate, and the integer equality is
the required natural-number one.
-/

theorem OMA.solution : OMA.R_oeis_a260882_R1.H1 := by
  intro h n hn
  obtain ⟨p, q, hp, hq, he⟩ := h 2 1 (by norm_num) (by norm_num) (by norm_num) n hn
  refine ⟨p, q, hp, hq, ?_⟩
  omega
