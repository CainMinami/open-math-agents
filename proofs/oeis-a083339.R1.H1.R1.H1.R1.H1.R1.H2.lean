import OMAReductions.R_oeis_a083339_R1_H1_R1_H1_R1_H1_R1

-- Credit: @AmbiguousBazooka
-- Source: https://oeis.org/A083339
-- Each positive multiple of four up to 300 has a prime summand at most 23.
theorem OMA.solution : OMA.R_oeis_a083339_R1_H1_R1_H1_R1_H1_R1.H2 := by
  have tab : ∀ i : Fin 75, ∃ q : Fin 24,
      q.val ≤ 4 * (i.val + 1) ∧ q.val.Prime ∧ (4 * (i.val + 1) - q.val).Prime := by
    decide +kernel
  intro n p _ hle _ _ _ hlt hmod
  have ht := tab ⟨(n - p) / 4 - 1, by omega⟩
  dsimp only at ht
  have hm : 4 * ((n - p) / 4 - 1 + 1) = n - p := by omega
  rw [hm] at ht
  obtain ⟨q, hq, h1, h2⟩ := ht
  exact ⟨q.val, n - p - q.val, h1, h2, by omega⟩
