import OMAStatements.S_mo_365623_c2

open OMA.S_mo_365623_c2

theorem OMA.solution : type_of% @OMA.S_mo_365623_c2.main := by
  have n {p r : ℕ} (hp : p.Prime) : ¬ AdmitsOne (p ^ r) := by
    rintro ⟨S, hS, hs⟩
    have : (p : ℤ) ∣ signedSum (p ^ r) S := by
      rw [signedSum]
      refine Finset.dvd_sum fun k hk => ?_
      have hk' := Finset.mem_Ico.1 (hS hk)
      exact dvd_mul_of_dvd_right (Int.ofNat_dvd.2 <|
        hp.dvd_choose_pow (Nat.ne_of_gt hk'.1) hk'.2.ne) _
    rw [hs] at this
    exact hp.not_dvd_one (Int.ofNat_dvd.1 this)
  refine ⟨fun _ _ hp _ => n hp, fun h => ?_⟩
  have h3 := n (p := 3) (r := 1) Nat.prime_three
  rw [pow_one] at h3
  exact h3 (h 3 (by decide) ⟨1, rfl⟩)
