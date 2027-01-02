import OMAReductions.R_mo_504015_R2_H2_R1_H1_R1_H2_R1

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_mo_504015_R2_H2_R1_H1_R1_H2_R1.H1 := by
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
  intro q hlo hhi hp h4
  have hall : ∀ i : Fin 601, 300 < i.val → i.val.Prime → i.val % 4 = 1 →
      i.val ∈ ([313,317,337,349,353,373,389,397,401,409,421,433,449,457,461,509,521,541,557,569,577,593] : List ℕ) := by
    decide +kernel
  have hm := hall ⟨q, by omega⟩ hlo hp h4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨347, by norm_num, by norm_num, key 313 347 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨331, by norm_num, by norm_num, key 317 331 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨347, by norm_num, by norm_num, key 337 347 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨359, by norm_num, by norm_num, key 349 359 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨359, by norm_num, by norm_num, key 353 359 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨397, by norm_num, by norm_num, key 373 397 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨401, by norm_num, by norm_num, key 389 401 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨419, by norm_num, by norm_num, key 397 419 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨431, by norm_num, by norm_num, key 401 431 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨431, by norm_num, by norm_num, key 409 431 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨431, by norm_num, by norm_num, key 421 431 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨443, by norm_num, by norm_num, key 433 443 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨461, by norm_num, by norm_num, key 449 461 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨467, by norm_num, by norm_num, key 457 467 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨463, by norm_num, by norm_num, key 461 463 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨557, by norm_num, by norm_num, key 509 557 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨569, by norm_num, by norm_num, key 521 569 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨547, by norm_num, by norm_num, key 541 547 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨569, by norm_num, by norm_num, key 557 569 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨593, by norm_num, by norm_num, key 569 593 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨587, by norm_num, by norm_num, key 577 587 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨599, by norm_num, by norm_num, key 593 599 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
