import OMAReductions.R_oeis_a073825_R1

open OMA.S_oeis_a073825

private lemma pow_self_mod2 (m : ℕ) (hm : 1 ≤ m) : m ^ m % 2 = m % 2 := by
  rw [Nat.pow_mod]
  have hc : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hc with h | h <;> rw [h]
  · rw [zero_pow (by omega)]; rfl
  · simp

private lemma sum_mod2 : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, k ^ k) % 2 = ((n + 1) / 2) % 2
  | 0 => by simp
  | n + 1 => by
    have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hset, Finset.sum_insert hnot, Nat.add_mod, pow_self_mod2 (n + 1) (by omega), sum_mod2 n]
    omega

private lemma mod4_not_prime (n : ℕ) (hn3 : 3 ≤ n) (h4 : n % 4 = 0 ∨ n % 4 = 3) :
    ¬ Nat.Prime (∑ k ∈ Finset.Icc 1 n, k ^ k) := by
  intro hp
  have hsub : ({1, 2, 3} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_Icc]
    rcases hx with rfl | rfl | rfl <;> omega
  have hge32 : 32 ≤ ∑ k ∈ Finset.Icc 1 n, k ^ k := by
    calc (32 : ℕ) = ∑ k ∈ ({1, 2, 3} : Finset ℕ), k ^ k := by decide
      _ ≤ ∑ k ∈ Finset.Icc 1 n, k ^ k := Finset.sum_le_sum_of_subset hsub
  have heven : (∑ k ∈ Finset.Icc 1 n, k ^ k) % 2 = 0 := by
    rw [sum_mod2 n]; omega
  rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero heven) with h | h <;> omega

theorem OMA.solution : OMA.R_oeis_a073825_R1.H1 := by
  refine ⟨sum_mod2, mod4_not_prime, fun n hn4 => ?_, fun hunb => Set.infinite_of_forall_exists_gt (fun M => ?_)⟩
  · have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> norm_num [Finset.sum_Icc_succ_top]
  · obtain ⟨n, hgt, _, hpr⟩ := hunb (max M 5) (Nat.le_max_right M 5)
    exact ⟨n, hpr, lt_of_le_of_lt (Nat.le_max_left M 5) hgt⟩
