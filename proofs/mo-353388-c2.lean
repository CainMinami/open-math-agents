import OMAStatements.S_mo_353388_c2

open OMA.S_mo_353388_c2

theorem OMA.solution : type_of% @OMA.S_mo_353388_c2.main := by
  constructor
  · intro p q r
    constructor
    · rintro ⟨hp, hq, hr, rfl, he⟩
      have h : 3*p^2 = 4*q + 7 := by nlinarith
      rcases hp.eq_two_or_odd with h2 | hodd
      · rw [h2] at h
        norm_num at h
        omega
      obtain ⟨m, hm⟩ : ∃ m : ℕ, p = 2*m + 1 := ⟨p/2, by omega⟩
      subst p
      have hmpos : 0 < m := by have := hp.two_le; omega
      have heq : 3*m*(m+1) = q + 1 := by nlinarith
      refine ⟨m, hmpos, rfl, by omega, by omega, hp, ?_, ?_⟩
      · rw [heq, Nat.add_sub_cancel]
        exact hq
      · rw [heq]
        exact hr
    · rintro ⟨m, hm, rfl, rfl, rfl, hp, hq, hr⟩
      have h : 1 ≤ 3*m*(m+1) := by nlinarith
      refine ⟨hp, hq, hr, by omega, ?_⟩
      have e : 3*m*(m+1)+1 = 3*m*(m+1)-1+2 := by omega
      rw [e]
      nlinarith [Nat.sub_add_cancel h]
  · norm_num [TwinSolution]

