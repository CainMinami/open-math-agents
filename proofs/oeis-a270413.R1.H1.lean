import OMAReductions.R_oeis_a270413_R1

-- Credit: @charlesbreeze (GPT-6 review).
-- Parent: @adavidzh
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/425155

open scoped BigOperators

theorem OMA.solution : OMA.R_oeis_a270413_R1.H1 := by
  intro p x y he hp hx hy hxy hs ht
  have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero he
  have hp2 : p = 2 := by
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  rw [hp2] at hs ht
  have aux (z : ℕ) (hz : 1 ≤ z) (hs : ∑ d ∈ (z - 1).divisors, d = 2) : z = 3 := by
    have hn : z - 1 ≠ 0 := by
      intro he
      rw [he] at hs
      norm_num at hs
    have hb : z - 1 ≤ 2 := by
      calc
        z - 1 ≤ ∑ d ∈ (z - 1).divisors, d :=
          Finset.single_le_sum (fun i hi => Nat.zero_le i) (Nat.mem_divisors_self (z - 1) hn)
        _ = 2 := hs
    have hz' : z ≤ 3 := by omega
    interval_cases z <;> norm_num at *
  have hx' := aux x hx hs
  have hy' := aux y hy ht
  exact (hxy (hx'.trans hy'.symm)).elim
