import OMAReductions.R_OeisA78729_conjecture_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The singleton product at k = 1 gives the prime 3. -/

theorem OMA.solution : OMA.R_OeisA78729_conjecture_R1_H2_R1.H1 := by
  intro n _ hz he
  subst n
  have h : ∃ k : ℕ, 0 < k ∧ (∏ i ∈ Finset.range 1, (k + i + 1) + 1).Prime :=
    ⟨1, by decide +kernel⟩
  unfold OeisA78729.a at hz
  rw [dif_pos h] at hz
  exact (Nat.ne_of_gt (Nat.find_spec h).1 hz).elim
