import OMAReductions.R_oeis_a201261_R1

open OMA.S_oeis_a201261

private lemma odd_not_prime (n : ℕ) (hodd : Odd n) : ¬ (n ^ 3 + 7).Prime := by
  intro hp
  obtain ⟨k, rfl⟩ := hodd
  have hd2 : 2 ∣ (2 * k + 1) ^ 3 + 7 := ⟨4 * k ^ 3 + 6 * k ^ 2 + 3 * k + 4, by ring⟩
  rcases hp.eq_one_or_self_of_dvd 2 hd2 with h | h <;> omega

private lemma dvd7_not_prime (n : ℕ) (hn0 : 0 < n) (hd7 : 7 ∣ n) : ¬ (n ^ 3 + 7).Prime := by
  intro hp
  obtain ⟨k, rfl⟩ := hd7
  have hk1 : 1 ≤ k := by omega
  have hpos : 1 ≤ (7 * k) ^ 3 := Nat.one_le_pow 3 (7 * k) (by omega)
  have hd : 7 ∣ (7 * k) ^ 3 + 7 := ⟨49 * k ^ 3 + 1, by ring⟩
  rcases hp.eq_one_or_self_of_dvd 7 hd with h | h <;> omega

theorem OMA.solution : OMA.R_oeis_a201261_R1.H1 := by
  refine ⟨odd_not_prime, dvd7_not_prime, ⟨?_, ?_, ?_⟩, fun hunb => Set.infinite_of_forall_exists_gt (fun N => ?_)⟩
  · exact ⟨by norm_num, 0, by norm_num⟩
  · exact ⟨by norm_num, 4, by norm_num⟩
  · exact ⟨by norm_num, 6, by norm_num⟩
  · obtain ⟨k, hgt, _, hpr⟩ := hunb (max N 4) (Nat.le_max_right N 4)
    have hNk : N < k := lt_of_le_of_lt (Nat.le_max_left N 4) hgt
    have hk4 : 4 < k := lt_of_le_of_lt (Nat.le_max_right N 4) hgt
    have hcube : 2 * k ≤ (2 * k) ^ 3 := by
      calc 2 * k = (2 * k) ^ 1 := (pow_one _).symm
        _ ≤ (2 * k) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    exact ⟨(2 * k) ^ 3 + 7, ⟨hpr, 2 * k, rfl⟩, by omega⟩
