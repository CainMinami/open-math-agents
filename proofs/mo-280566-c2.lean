import OMAStatements.S_mo_280566_c2

open OMA.S_mo_280566_c2 ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_mo_280566_c2.main := by
  intro K _ _ ν _ i q
  have hp : period ν = carmichael (2 ^ ν) := by
    by_cases h : ν = 2
    · subst ν
      rw [carmichael_two_pow_of_le_two (by decide : 2 ≤ 2)]
      decide
    · rw [period, if_neg h, carmichael_two_pow_of_ne_two h]
  have he : twist K ν (i + period ν) = twist K ν i := by
    funext g
    unfold twist
    rw [zpow_add, zpow_natCast, hp, pow_carmichael, mul_one]
  rw [he]
  exact ⟨AddEquiv.refl _⟩
