import OMAReductions.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hodd _ hnsq hd hpcond _
  have hn0 : n ≠ 0 := by omega
  have hnot5 : ¬ (5 ∣ n) := by
    intro h5
    have ⟨_, h3, h5'⟩ := hpcond 5 (by decide) h5
    rcases hodd with ⟨k, rfl⟩
    by_cases hk : k % 2 = 0
    · exact h5' ⟨(2 * k + 1 - 5) / 4, by omega⟩
    · exact h3 ⟨(2 * k + 1 - 3) / 4, by omega⟩
  have hprime_ge7 : ∀ p : ℕ, p.Prime → p ∣ n → 7 ≤ p := by
    intro p hp hpn
    have hge5 := (hpcond p hp hpn).1
    have hne5 : p ≠ 5 := fun h => hnot5 (h ▸ hpn)
    have hne6 : p ≠ 6 := fun h => by subst h; exact absurd hp (by decide)
    omega
  rw [Nat.squarefree_iff_prime_squarefree] at hnsq
  push Not at hnsq
  obtain ⟨p, hp, hp2⟩ := hnsq
  have hpn : p ∣ n := dvd_trans (dvd_mul_left p p) hp2
  have hp7 : 7 ≤ p := hprime_ge7 p hp hpn
  obtain ⟨q, hq⟩ := hp2
  have hq1 : q = 1 := by
    by_contra hqne
    have hq0 : q ≠ 0 := fun h => hn0 (by rw [hq, h, mul_zero])
    have hq2 : 2 ≤ q := by omega
    have hmf := Nat.minFac_prime (by omega : q ≠ 1)
    have hmfd : q.minFac ∣ n := dvd_trans (Nat.minFac_dvd q) ⟨p * p, by rw [hq, mul_comm]⟩
    have hmf7 : 7 ≤ q.minFac := hprime_ge7 _ hmf hmfd
    have hq7 : 7 ≤ q := le_trans hmf7 (Nat.minFac_le (by omega))
    nlinarith
  have hnp2 : n = p * p := by rw [hq, hq1, mul_one]
  refine hd p hp.one_lt hpn (by nlinarith) ?_
  intro r hr hrp
  have hr_eq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
  subst hr_eq
  rw [Nat.Prime.factorization_self hr, mul_one, Nat.totient_prime_pow hr (by decide)]
  simp only [Nat.reduceSub, pow_one]
  rw [Nat.ModEq, hnp2]
  have : r * r = r + r * (r - 1) := by
    cases r with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel]; ring
  rw [this, Nat.add_mod_right]
