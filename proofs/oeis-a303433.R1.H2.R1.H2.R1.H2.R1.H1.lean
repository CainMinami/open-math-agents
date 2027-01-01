import OMAReductions.R_oeis_a303433_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a303433.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @huurou
-- Source: https://lefttosolve.com/r/194530#proofs/oeis-a303433.R1.H1.R1.H2.R1.H2.R1.H1.lean
-- Credit: @jdehorty
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/407540

namespace CollatzDescent1200
open OMA.S_oeis_a303433

-- 現在の値xが初期値mを下回るか、残り回数内に下回れば成功とする
private def drops (m : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < m)
  | k+1, x => decide (x < m) || drops m k (collatz x)

private lemma sound {m k x : ℕ} (h : drops m k x = true) :
    ∃ r : ℕ, collatz^[r] x < m := by
  induction k generalizing x with
  | zero =>
    simp only [drops, decide_eq_true_eq] at h
    exact ⟨0, h⟩
  | succ k ih =>
    simp only [drops, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hx | go
    · exact ⟨0, hx⟩
    · obtain ⟨r, hr⟩ := ih go
      refine ⟨r+1, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hr

-- 剰余条件を外した全600件を60個ずつ検証する
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem descent {m : ℕ} (lo : 600 < m) (hi : m ≤ 1200) :
    ∃ r : ℕ, collatz^[r] m < m := by
  have check : ∀ i : Fin 10, ∀ j : Fin 60,
      let n := 601 + i.val * 60 + j.val
      drops n 132 n = true := by
    intro i
    fin_cases i <;> decide +kernel
  have h := check ⟨(m-601)/60, by omega⟩ ⟨(m-601)%60, by omega⟩
  dsimp only at h
  rw [show 601 + (m-601)/60 * 60 + (m-601)%60 = m by omega] at h
  exact sound h

end CollatzDescent1200

theorem OMA.solution : OMA.R_oeis_a303433_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi _ hmin
  obtain ⟨r, hr⟩ := CollatzDescent1200.descent lo hi
  exact (not_le_of_gt hr (hmin r)).elim
