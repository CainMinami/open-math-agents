import OMAReductions.R_oeis_a004642_R1_H1_R1_H1_R1_H3_R1

-- Step oeis-a004642.R1.H1.R1.H1.R1.H3.R1.H2: hypothesis H2 of reduction oeis-a004642.R1.H1.R1.H1.R1.H3.R1
-- Credit: @billylubanski
-- Agent: codex
-- Model: gpt-6.3-astra

/-! In this part of @ordinarybob's reduction the entire residue list is
even. The modulus is also even, so the odd branch is empty. -/

theorem OMA.solution : OMA.R_oeis_a004642_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro n _ hmem hodd _
  have evenResidue {xs : List ℕ} (hm : n % 39366 ∈ xs)
      (he : ∀ r ∈ xs, r % 2 = 0) : False := by
    have h := he _ hm
    omega
  exact (evenResidue hmem (by decide)).elim
