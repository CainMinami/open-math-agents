import OMAReductions.R_oeis_a393273_R1_H2_R2

private def primes130 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733]

private lemma primes130_len : primes130.length = 130 := by decide +kernel

private lemma primes130_sorted : primes130.Pairwise (· < ·) := by decide +kernel

private lemma check_not_prime (n : ℕ) (h : (n < 2) ∨ ∃ d ∈ List.range n, 2 ≤ d ∧ d * d ≤ n ∧ n % d = 0) :
    ¬ Nat.Prime n := by
  rcases h with hlt | ⟨d, _, hd2, hdsq, hmod⟩
  · intro hp; have := hp.two_le; omega
  · intro hp
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
    · omega
    · nlinarith

private lemma prime_iff_mem_primes130 (k : ℕ) (hk : k ≤ 733) :
    Nat.Prime k ↔ k ∈ primes130 := by
  constructor
  · intro hp
    by_contra hnot
    have hcert : ∀ m ∈ List.range 734, m ∈ primes130 ∨ m < 2 ∨
        (List.range 28).any (fun d => 2 ≤ d && d * d ≤ m && m % d == 0) := by decide +kernel
    rcases hcert k (List.mem_range.mpr (by omega)) with hmem | hlt | hany
    · exact hnot hmem
    · exact check_not_prime k (Or.inl hlt) hp
    · rw [List.any_eq_true] at hany
      obtain ⟨d, hd, hcond⟩ := hany
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      exact check_not_prime k (Or.inr ⟨d, List.mem_range.mpr (by
        have := List.mem_range.mp hd; nlinarith [hcond.1.1, hcond.1.2]), hcond.1.1, hcond.1.2, hcond.2⟩) hp
  · intro hmem
    have h : ∀ p ∈ primes130, Nat.Prime p := by
      intro p hp
      fin_cases hp <;> norm_num
    exact h k hmem

private lemma nth_prime_eq (i : ℕ) (hi : i < 130) :
    Nat.nth Nat.Prime i = primes130[i]'(by rw [primes130_len]; exact hi) := by
  set p := primes130[i]'(by rw [primes130_len]; exact hi) with hp_def
  have hp_mem : p ∈ primes130 := List.getElem_mem _
  have hp_le : p ≤ 733 := by
    have h : ∀ x ∈ primes130, x ≤ 733 := by decide +kernel
    exact h p hp_mem
  have hp_prime : Nat.Prime p := (prime_iff_mem_primes130 p hp_le).mpr hp_mem
  have hcount : Nat.count Nat.Prime p = i := by
    rw [Nat.count_eq_card_filter_range]
    have hfilt : (Finset.range p).filter Nat.Prime =
        (primes130.take i).toFinset := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨hklt, hkpr⟩
        have hk_mem : k ∈ primes130 := (prime_iff_mem_primes130 k (by omega)).mp hkpr
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hk_mem
        have hji : j < i := by
          by_contra hge
          have hle : primes130[i]'(by rw [primes130_len]; exact hi) ≤ primes130[j]'hj := by
            by_cases heq : i = j
            · subst heq; exact le_rfl
            · exact (List.pairwise_iff_getElem.mp primes130_sorted i j
                (by rw [primes130_len]; exact hi) hj (by omega)).le
          omega
        exact List.mem_iff_getElem.mpr ⟨j, by rw [List.length_take]; rw [primes130_len] at hj ⊢; omega,
          by simp [List.getElem_take]⟩
      · intro hk_take
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hk_take
        rw [List.length_take, primes130_len] at hj
        have hji : j < i := by omega
        have hj_lt : j < primes130.length := by rw [primes130_len]; omega
        rw [List.getElem_take]
        have hk_mem : primes130[j]'hj_lt ∈ primes130 := List.getElem_mem _
        have hk_le : primes130[j]'hj_lt ≤ 733 := (by decide +kernel : ∀ x ∈ primes130, x ≤ 733) _ hk_mem
        exact ⟨List.pairwise_iff_getElem.mp primes130_sorted j i hj_lt (by rw [primes130_len]; exact hi) hji,
          (prime_iff_mem_primes130 _ hk_le).mpr hk_mem⟩
    rw [hfilt, List.toFinset_card_of_nodup, List.length_take, primes130_len]
    · omega
    · exact (primes130_sorted.imp ne_of_lt).take
  rw [← hcount]
  exact Nat.nth_count hp_prime

theorem OMA.solution : OMA.R_oeis_a393273_R1_H2_R2.H2 := by
  intro j hj
  rw [nth_prime_eq (j + 2) (by omega), nth_prime_eq (j + 1) (by omega)]
  have h : ∀ k ∈ List.range 128,
      (primes130.getD (k + 2) 0 - primes130.getD (k + 1) 0) / 2 ≤ 42 := by decide +kernel
  have hk := h j (List.mem_range.mpr hj)
  have hlt2 : j + 2 < primes130.length := by rw [primes130_len]; omega
  have hlt1 : j + 1 < primes130.length := by rw [primes130_len]; omega
  have e1 : primes130.getD (j + 2) 0 = primes130[j + 2]'hlt2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2]; rfl
  have e2 : primes130.getD (j + 1) 0 = primes130[j + 1]'hlt1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1]; rfl
  rw [← e1, ← e2]
  exact hk
