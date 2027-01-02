import OMAReductions.R_oeis_a260886_R1

/-!
Adapted from the hint for this step: specialize the general statement (hypothesis H1)
to a = 5, b = 4, c = 3, which satisfies all the small side conditions; the two primes
are then exchanged and the integer equality cast back to ℕ.
-/

open OMA.S_oeis_a260886

theorem OMA.solution : OMA.R_oeis_a260886_R1.H1 := by
  intro h1 n hn
  obtain ⟨p, q, hp, hq, he⟩ := h1 5 4 3 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) n hn
  refine ⟨q, p, hq, hp, ?_⟩
  push_cast at he
  have h2 : ((3 + 4 * prime (q * n) : ℕ) : ℤ) = ((5 * prime (p * n) : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast h2
