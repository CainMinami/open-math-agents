import OMAReductions.R_oeis_a330073_R1_H2_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A330073
-- Credit: @mradon1337 (statement) and @EtienneLefranc (parent reduction)
open OMA.S_oeis_a330073

-- All 60 starts in this class modulo 5 descend, even before the exclusions.
theorem OMA.solution : OMA.R_oeis_a330073_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro y lo hi hr _
  have hr5 : y % 5 = 2 := by omega
  let i : Fin 60 := ⟨y / 5 - 61, by omega⟩
  have hy : 307 + 5*i.val = y := by dsimp [i]; omega
  have cert : ∀ j : Fin 60, let n := 307 + 5*j.val
      f^[34] n < n ∨ f^[110] n < n := by decide +kernel
  have step := cert i
  dsimp only at step
  rw [hy] at step
  exact step.elim (fun h => ⟨34, h⟩) (fun h => ⟨110, h⟩)
