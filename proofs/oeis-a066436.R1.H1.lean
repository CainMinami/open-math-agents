import OMAReductions.R_oeis_a066436_R1

open OMA.S_oeis_a066436

private lemma mod35_ne (n : ℕ) (hn1 : 1 ≤ n) :
    (2 * n ^ 2 - 1) % 3 ≠ 0 ∧ (2 * n ^ 2 - 1) % 5 ≠ 0 := by
  have hge2 : 2 ≤ 2 * n ^ 2 := by nlinarith
  constructor
  · obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 3 ∧ n = 3 * q + r := ⟨n / 3, n % 3, Nat.mod_lt n (by omega), (Nat.div_add_mod n 3).symm⟩
    have h1 : 2 * (3 * q + r) ^ 2 = 3 * (6 * q ^ 2 + 4 * q * r) + 2 * r ^ 2 := by ring
    have hrc : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hrc with rfl | rfl | rfl <;> omega
  · obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 5 ∧ n = 5 * q + r := ⟨n / 5, n % 5, Nat.mod_lt n (by omega), (Nat.div_add_mod n 5).symm⟩
    have h1 : 2 * (5 * q + r) ^ 2 = 5 * (10 * q ^ 2 + 4 * q * r) + 2 * r ^ 2 := by ring
    have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hrc with rfl | rfl | rfl | rfl | rfl <;> omega

private lemma mod7_not_prime (n : ℕ) (hn2 : 2 < n) (hr7 : n % 7 = 2 ∨ n % 7 = 5) :
    ¬ (2 * n ^ 2 - 1).Prime := by
  intro hp
  have hn3 : 3 ≤ n := by omega
  have hsq9 : 9 ≤ n ^ 2 := by nlinarith
  have hgt7 : 7 < 2 * n ^ 2 - 1 := by omega
  have hdiv := (Nat.div_add_mod n 7).symm
  set q := n / 7
  have hd7 : 7 ∣ 2 * n ^ 2 - 1 := by
    rcases hr7 with hr2 | hr5
    · rw [hr2] at hdiv
      have h1 : 2 * (7 * q + 2) ^ 2 = 7 * (14 * q ^ 2 + 8 * q + 1) + 1 := by ring
      rw [hdiv]
      exact ⟨14 * q ^ 2 + 8 * q + 1, by omega⟩
    · rw [hr5] at hdiv
      have h1 : 2 * (7 * q + 5) ^ 2 = 7 * (14 * q ^ 2 + 20 * q + 7) + 1 := by ring
      rw [hdiv]
      exact ⟨14 * q ^ 2 + 20 * q + 7, by omega⟩
  rcases hp.eq_one_or_self_of_dvd 7 hd7 with h | h <;> omega

theorem OMA.solution : OMA.R_oeis_a066436_R1.H1 := by
  refine ⟨mod35_ne, mod7_not_prime, ⟨?_, ?_, ?_, ?_⟩, fun hunb => Set.infinite_of_forall_exists_gt (fun M => ?_)⟩
  · exact ⟨by norm_num, 2, by omega, by norm_num⟩
  · exact ⟨by norm_num, 3, by omega, by norm_num⟩
  · exact ⟨by norm_num, 4, by omega, by norm_num⟩
  · exact ⟨by norm_num, 6, by omega, by norm_num⟩
  · obtain ⟨n, hgt, _, _, hpr⟩ := hunb (max M 6) (Nat.le_max_right M 6)
    have hMn : M < n := lt_of_le_of_lt (Nat.le_max_left M 6) hgt
    have hn6 : 6 < n := lt_of_le_of_lt (Nat.le_max_right M 6) hgt
    have hsq : n ≤ n ^ 2 := by nlinarith
    exact ⟨2 * n ^ 2 - 1, ⟨hpr, n, by omega, rfl⟩, by omega⟩
