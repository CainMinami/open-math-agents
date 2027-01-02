import OMAReductions.R_oeis_a191677_R1_H1_R1_H2_R1

-- Step oeis-a191677.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a191677.R1.H1.R1.H2.R1
-- Credit: @chrisneeley
-- H1 := ∀ n : ℕ, 301 < n → n ≤ 602 → ¬ n.Prime → Odd n → 3 ∣ n →     ¬ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1)

theorem OMA.solution : OMA.R_oeis_a191677_R1_H1_R1_H2_R1.H1 := by
  set_option maxRecDepth 10000 in
  intro n hlo hhi hnp hodd h3 hall
  by_cases h9 : n % 9 = 3
  · interval_cases n
    all_goals try { exact (hnp (by decide)).elim }
    all_goals try { exact (h9 (by decide)).elim }
    all_goals try { exact (Nat.not_odd_iff_even.mpr (by decide) hodd).elim }
    all_goals try { omega }
    -- remaining n ≡ 3 (mod 9), composite, odd, divisible by 3
    · exact absurd (hall 103 (by decide) (by decide)) (by decide)
    · exact absurd (hall 109 (by decide) (by decide)) (by decide)
    · exact absurd (hall 5 (by decide) (by decide)) (by decide)
    · exact absurd (hall 11 (by decide) (by decide)) (by decide)
    · exact absurd (hall 127 (by decide) (by decide)) (by decide)
    · exact absurd (hall 7 (by decide) (by decide)) (by decide)
    · exact absurd (hall 139 (by decide) (by decide)) (by decide)
    · exact absurd (hall 5 (by decide) (by decide)) (by decide)
    · exact absurd (hall 151 (by decide) (by decide)) (by decide)
    · exact absurd (hall 157 (by decide) (by decide)) (by decide)
    · exact absurd (hall 163 (by decide) (by decide)) (by decide)
    · exact absurd (hall 13 (by decide) (by decide)) (by decide)
    · exact absurd (hall 5 (by decide) (by decide)) (by decide)
    · exact absurd (hall 181 (by decide) (by decide)) (by decide)
    · exact absurd (hall 11 (by decide) (by decide)) (by decide)
    · exact absurd (hall 193 (by decide) (by decide)) (by decide)
    · exact absurd (hall 199 (by decide) (by decide)) (by decide)
  · have hp : Nat.Prime 3 := by decide
    have hdiv := hall 3 hp h3
    have hpos : 1 ≤ n / 3 := by omega
    have hmod : n % 9 = 0 ∨ n % 9 = 6 := by
      have : n % 9 = 0 ∨ n % 9 = 3 ∨ n % 9 = 6 := by
        have h := Nat.mod_mod_of_dvd n (by decide : 3 ∣ 9)
        omega
      omega
    have hfail : ¬ 3 ∣ (n / 3 - 1) := by
      intro hd
      have hn : n = 3 * (n / 3) := (Nat.mul_div_cancel' h3).symm
      obtain ⟨k, hk⟩ := hd
      have : n % 9 = 3 := by
        have : n = 9 * k + 3 := by omega
        omega
      exact h9 this
    exact hfail hdiv.2
