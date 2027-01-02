import OMAStatements.S_mse_4767550_c2

open OMA.S_mse_4767550_c2

theorem OMA.solution : type_of% @OMA.S_mse_4767550_c2.main := by
  refine ⟨{1, 2, 8}, ?_, ⟨2, by simp, by decide⟩, ?_⟩
  · unfold IsLcmClosed
    decide
  · rintro p hp ⟨m, hm, hd⟩
    have h : p ∣ 2 ^ 3 := by
      apply hd.trans
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> decide
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
    subst p
    unfold nu
    decide +kernel
