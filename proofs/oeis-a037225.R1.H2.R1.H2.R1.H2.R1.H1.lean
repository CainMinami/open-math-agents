import OMAReductions.R_oeis_a037225_R1_H2_R1_H2_R1_H2_R1

/-! The bounded interval is checked by computing the totient and prime factors. -/

-- Source: https://oeis.org/A037225
-- Parent: https://github.com/lefttosolve2/open-math-agents/blob/f7f269e7640c399cf7c49baa9d4f927018ea8862/reductions/oeis-a037225.R1.H2.R1.H2.R1.H2.R1.lean
-- Parent credit: @walterreade, https://lefttosolve.com/r/159860
-- Credit: @charlesbreeze with GPT-6.
private lemma finiteCheck : ∀ n : Fin 601,
    300 < n.val → 4 ≤ (2 * n.val + 1).primeFactors.card →
      ¬ (2 * n.val + 1).totient ∣ 2 * n.val := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a037225_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu _ _ hc
  exact finiteCheck ⟨n, by omega⟩ hn hc
