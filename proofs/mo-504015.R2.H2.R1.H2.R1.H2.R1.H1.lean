import OMAReductions.R_mo_504015_R2_H2_R1_H2_R1_H2_R1

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_mo_504015_R2_H2_R1_H2_R1_H2_R1.H1 := by
  have key : ∀ q p : ℕ, p.Prime → q ^ (p - 1) % p = 1 →
      (∀ r < p, r.Prime → r ∣ p - 1 → q ^ ((p - 1) / r) % p ≠ 1) →
      orderOf (q : ZMod p) = p - 1 := by
    intro q p hp h1 h2
    have hp1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
    have hp2 := hp.two_le
    have hlt : p - 1 < p := by omega
    have hm : 0 < p - 1 := by omega
    generalize p - 1 = m at h1 h2 hlt hm ⊢
    apply orderOf_eq_of_pow_and_pow_div_prime
    · exact hm
    · rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', h1, hp1]
    · intro r hr hrd
      rw [← Nat.cast_pow, ← Nat.cast_one, Ne, ZMod.natCast_eq_natCast_iff', hp1]
      exact h2 r (lt_of_le_of_lt (Nat.le_of_dvd hm hrd) hlt) hr hrd
  intro q hlo hhi hp h4 hs
  have hall : ∀ i : Fin 601, 300 < i.val → i.val.Prime → i.val % 4 = 3 →
      (2 * i.val + 1).Prime ∨
        i.val ∈ ([307,311,331,347,367,379,383,439,463,467,479,487,499,503,523,547,563,571,587,599] : List ℕ) := by
    decide +kernel
  have hm := hall ⟨q, by omega⟩ hlo hp h4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hm hs
  · exact ⟨311, by norm_num, by norm_num, key 307 311 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨331, by norm_num, by norm_num, key 311 331 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨347, by norm_num, by norm_num, key 331 347 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨349, by norm_num, by norm_num, key 347 349 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨373, by norm_num, by norm_num, key 367 373 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨383, by norm_num, by norm_num, key 379 383 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨409, by norm_num, by norm_num, key 383 409 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨443, by norm_num, by norm_num, key 439 443 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨467, by norm_num, by norm_num, key 463 467 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨479, by norm_num, by norm_num, key 467 479 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨499, by norm_num, by norm_num, key 479 499 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨491, by norm_num, by norm_num, key 487 491 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨503, by norm_num, by norm_num, key 499 503 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨577, by norm_num, by norm_num, key 503 577 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨541, by norm_num, by norm_num, key 523 541 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨563, by norm_num, by norm_num, key 547 563 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨569, by norm_num, by norm_num, key 563 569 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨587, by norm_num, by norm_num, key 571 587 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨593, by norm_num, by norm_num, key 587 593 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨613, by norm_num, by norm_num, key 599 613 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
