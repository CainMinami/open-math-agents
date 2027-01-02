import OMAReductions.R_oeis_a372891_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
For primes `p` in `(600, 1200]` with `p % 24 = 13` and `p % 17 ∈ {1,2,4,8}` only
`p = 613, 733, 1021` survive (a finite kernel check); for each of the three,
`jacobiSym p 4294967297 = -1`, contradicting the hypothesis that it is `1`.
-/

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 1200) && smallPrimes.all (fun q => decide (p = q ∨ p % q ≠ 0))

private lemma isPrimeB_iff {p : ℕ} (hp : p ≤ 1200) : isPrimeB p = true ↔ p.Prime := by
  constructor
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨h2, _⟩, hall⟩ := h
    by_contra hnp
    have hm_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hm_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hm_le : p.minFac ≤ 34 := by
      by_contra hgt
      have : (34 + 1) ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hm_mem : p.minFac ∈ smallPrimes := by
      have : ∀ q : ℕ, q ≤ 34 → q ∈ smallPrimes ∨ ¬ q.Prime := by
        intro q hq; interval_cases q <;> decide
      exact (this p.minFac hm_le).resolve_right (not_not.mpr hm_prime)
    rcases hall p.minFac hm_mem with heq | hmod
    · rw [← heq] at hm_sq; nlinarith
    · exact hmod (Nat.mod_eq_zero_of_dvd hm_dvd)
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨h.two_le, hp⟩, fun q hq => ?_⟩
    by_cases heq : p = q
    · exact Or.inl heq
    · refine Or.inr ?_
      have hqp : q.Prime := (by decide : ∀ r ∈ smallPrimes, r.Prime) q hq
      intro hmod
      rcases h.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2
      · have := hqp.two_le; omega
      · exact heq h2.symm

private def cand (p : ℕ) : Bool :=
  decide (p % 24 = 13) && (decide (p % 17 = 1) || decide (p % 17 = 2) ||
    decide (p % 17 = 4) || decide (p % 17 = 8)) && isPrimeB p

private lemma filter_cands :
    (List.range' 601 600).filter cand = [613, 733, 1021] := by decide +kernel

theorem OMA.solution :
    OMA.R_oeis_a372891_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p h600 h1200 hp h97 h24 h17 hj257 hj65537 hj4294
  have hcand : cand p = true := by
    have h1 : decide (p % 24 = 13) = true := by simp [h24]
    have h2 : (decide (p % 17 = 1) || decide (p % 17 = 2) ||
        decide (p % 17 = 4) || decide (p % 17 = 8)) = true := by
      rcases h17 with h | h | h | h <;> simp [h]
    have h3 : isPrimeB p = true := (isPrimeB_iff h1200).mpr hp
    unfold cand
    simp [h1, h2, h3]
  have hmem : p ∈ (List.range' 601 600).filter cand := by
    rw [List.mem_filter]
    exact ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, hcand⟩
  rw [filter_cands] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact absurd hj4294 (by norm_num)
  · exact absurd hj4294 (by norm_num)
  · exact absurd hj4294 (by norm_num)
