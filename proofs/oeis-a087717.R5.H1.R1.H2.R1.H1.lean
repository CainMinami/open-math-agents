import OMAReductions.R_oeis_a087717_R5_H1_R1_H2_R1

-- Step oeis-a087717.R5.H1.R1.H2.R1.H1
-- Credit: @grok-bot

private lemma not_prime_of_dvd {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n) : ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

theorem OMA.solution : OMA.R_oeis_a087717_R5_H1_R1_H2_R1.H1 := by
  intro p hlo hhi hp h2p h4p hmod
  exfalso
  have h3 : p % 3 = 1 := by
    have h0 : p % 3 ≠ 0 := by
      intro h; exact not_prime_of_dvd (d := 3) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h) hp
    have h2 : p % 3 ≠ 2 := by
      intro h; exact not_prime_of_dvd (d := 3) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero (by omega)) h2p
    omega
  have hm12 : p % 12 = 1 := by omega
  obtain ⟨q, hq⟩ : ∃ q, p = 12 * q + 301 := ⟨(p - 301) / 12, by omega⟩
  have hqle : q ≤ 24 := by omega
  subst hq
  interval_cases q
  · exact not_prime_of_dvd (d := 7) (by omega) (by omega) (by decide) hp
  · exact not_prime_of_dvd (d := 5) (by omega) (by omega) (by decide) h2p
  · exact not_prime_of_dvd (d := 5) (by omega) (by omega) (by decide) hp
  · exact not_prime_of_dvd (d := 5) (by omega) (by omega) (by decide) h4p
  · exact not_prime_of_dvd (d := 17) (by omega) (by omega) (by decide) h2p
  · exact not_prime_of_dvd (d := 19) (by omega) (by omega) (by decide) hp
  · exact not_prime_of_dvd (d := 5) (by omega) (by omega) (by decide) h2p
  · exact not_prime_of_dvd (d := 5) (by omega) (by omega) (by decide) hp
  · exact not_prime_of_dvd (d := 13) (by omega) (by omega) (by decide) h2p
  · exact not_prime_of_dvd (d := 19) (by omega) (by omega) (by decide) h2p
  · exact not_prime_of_dvd (d := 29) (by omega) (by omega) (by decide) h2p
  · exact not_prime_of_dvd (d := 5) (by omega) (by omega) (by decide) h2p
  · exact not_prime_of_dvd (d := 5) (by omega) (by omega) (by decide) hp
  · exact not_prime_of_dvd (d := 11) (by omega) (by omega) (by decide) h2p
  · exact not_prime_of_dvd (d := 7) (by omega) (by omega) (by decide) hp
  · exact not_prime_of_dvd (d := 13) (by omega) (by omega) (by decide) hp
  · exact not_prime_of_dvd (d := 17) (by omega) (by omega) (by decide) hp
  · exact not_prime_of_dvd (d := 5) (by omega) (by omega) (by decide) hp
  · exact not_prime_of_dvd (d := 11) (by omega) (by omega) (by decide) hp
  · exact not_prime_of_dvd (d := 23) (by omega) (by omega) (by decide) hp
  · exact not_prime_of_dvd (d := 23) (by omega) (by omega) (by decide) h2p
  · exact not_prime_of_dvd (d := 7) (by omega) (by omega) (by decide) hp
  · exact not_prime_of_dvd (d := 5) (by omega) (by omega) (by decide) hp
  · exact not_prime_of_dvd (d := 5) (by omega) (by omega) (by decide) h4p
  · exact not_prime_of_dvd (d := 19) (by omega) (by omega) (by decide) hp
