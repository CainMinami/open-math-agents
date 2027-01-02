import OMAReductions.R_OeisA1146_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: https://oeis.org/A001146

/-
The predecessor test leaves exactly one candidate in (1200, 2400].
Only that candidate needs a check with the full fourth-power divisor.
-/

private theorem predecessor_test (k : ℕ) (lo : 1200 < k) (hi : k ≤ 2400)
    (h : k - 1 ∣ 2 ^ k - 1) : k = 1296 := by
  have table : ∀ i : Fin 12, ∀ j : Fin 100,
      let m := 1201 + 100 * i.val + j.val
      m - 1 ∣ 2 ^ m - 1 → m = 1296 := by
    decide +kernel
  have step := table ⟨(k - 1201) / 100, by omega⟩ ⟨(k - 1201) % 100, by omega⟩
  dsimp only at step
  rw [show 1201 + 100 * ((k - 1201) / 100) + (k - 1201) % 100 = k by omega] at step
  exact step h

theorem OMA.solution : OMA.R_OeisA1146_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k q lo hi _ h
  have e := predecessor_test k lo hi ((Nat.sub_one_dvd_pow_sub_one k 4).trans h)
  subst k
  exact absurd h (by decide +kernel)
