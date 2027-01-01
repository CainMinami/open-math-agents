import OMAReductions.R_oeis_a295196_R1

-- Credit: @PaulClark4AWC

open OMA.S_oeis_a295196

/-- An even `n > 1` never satisfies `2^(n-1) ≡ 1 (mod n)`: the left side is even, and
reducing an even number modulo an even modulus leaves an even residue, never `1`. So the
even half of the membership condition is empty and the implication holds vacuously. -/
theorem OMA.solution : OMA.R_oeis_a295196_R1.H1 := by
  intro n hn hmem
  obtain ⟨h1, hmod, _⟩ := hmem
  exfalso
  have h2n : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn
  have hpow : 2 ∣ 2 ^ (n - 1) := dvd_pow_self 2 (by omega)
  have hres : 2 ^ (n - 1) % n = 1 := by
    have h := hmod
    unfold Nat.ModEq at h
    rw [h]
    exact Nat.mod_eq_of_lt h1
  have h3 : 2 ∣ 2 ^ (n - 1) % n := (Nat.dvd_mod_iff h2n).mpr hpow
  rw [hres] at h3
  omega
