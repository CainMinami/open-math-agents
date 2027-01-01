import OMAStatements.S_oeis_a258899

open OMA.S_oeis_a258899 Nat Finset

-- Power periodicity as in A052895. Only the two endpoint divisors survive.
lemma P : ∀ n k d, k ≤ n → φ k ∣ d → ∀ a, a ^ (n + d) ≡ a ^ n [MOD k]
  | 0, _, _, _, _, _ => by simp_all
  | n + 1, k, _, _, ⟨t, rfl⟩, a => by
    by_cases h : a.Coprime k
    simpa [pow_add, pow_mul] using ((ModEq.pow_totient h).pow t).mul_left _
    obtain ⟨p, q, ⟨b, e⟩, c, rfl⟩ := Prime.not_coprime_iff_dvd.1 h
    have := ((P n c _ (by nlinarith [q.two_le])
      ((totient_dvd_of_dvd ⟨p, mul_comm ..⟩).mul_right t) a).mul_left b).mul_left' p
    grind

theorem OMA.solution : type_of% @OMA.S_oeis_a258899.main := by
  intro k u
  have f (n d e : ℕ) (hn : 2*k+4 ≤ n) (h : d*e = n) (hd : d ≠ 1) (he : e ≠ 1) :
      d ! * e ! * k ∣ n ! := by
    have g : d+e+k ≤ n := by
      have ⟨_,_⟩ := mul_ne_zero_iff.mp (show d*e ≠ 0 by lia)
      obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ d by lia)
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ e by lia)
      nlinarith
    exact (Nat.mul_dvd_mul (factorial_mul_factorial_dvd_factorial_add d e)
      (dvd_factorial u le_rfl)).trans ((factorial_mul_factorial_dvd_factorial_add _ _).trans
      (factorial_dvd_factorial g))
  refine ⟨2*k+4,fun n hn => ?_⟩
  have g : ∀ m, 2*k+4 ≤ m → a m ≡ 2+2^m [MOD k] := by
    rintro (_|m) hm
    · lia
    rw [← ZMod.natCast_eq_natCast_iff,a]
    push_cast
    have sub : ({1,m+1} : Finset ℕ) ⊆ (m+1).divisors := by
      simp [insert_subset_iff,mem_divisors]
    rw [← sum_subset sub]
    · rw [sum_pair (by lia : 1 ≠ m+1)]
      simp [Nat.div_self (succ_pos _), Nat.div_self (factorial_pos _)]
    intro d hd hx
    have h := Nat.mul_div_cancel' (mem_divisors.mp hd).1
    simp at hx
    have t := f _ _ _ hm h hx.1 (by intro e; rw [e,mul_one] at h; exact hx.2 h)
    exact mul_eq_zero_of_right _ ((ZMod.natCast_eq_zero_iff _ _).2
      ((Nat.dvd_div_iff_mul_dvd ((dvd_mul_right _ _).trans t)).2 t))
  exact (g _ (by lia)).trans (((ModEq.refl _).add (P n k _ (by lia) dvd_rfl 2)).trans (g n hn).symm)
