import OMAReductions.R_oeis_a392329_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a392329.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a392329.R2.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou with OpenAI Codex
-- H1 := ∀ n : ℕ, 1200 < n → n ≤ 2400 → ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405305
-- Credit: @qwe75983 with OpenAI Codex

namespace OMA.A392329Bound

open OMA.S_oeis_a392329

-- 次の集合は g で閉じており、1201〜2400から始まる軌道は19回以内にこの集合に入る
private def core : List ℕ := [
  7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
  53, 59, 61, 67, 71, 73, 79, 97, 103, 107, 109, 113,
  127, 131, 139, 167, 181, 197, 223, 227, 239, 283, 367, 439,
  523, 547, 593, 619, 643, 743, 787, 863, 1087, 1373, 1429, 1543,
  1667, 1699, 2039, 2203, 2447, 3559, 4271, 4723, 5179, 8009, 13219, 14683]

private lemma stable (x : ℕ) (hx : x ∈ core) : x ≤ 2443219 ∧ g x ∈ core := by
  have h : core.all (fun y => decide (y ≤ 2443219) && core.contains (g y)) = true := by
    decide +kernel
  simpa only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] using
    List.all_eq_true.mp h x hx

private lemma bounded_core (x : ℕ) (hx : x ∈ core) (k : ℕ) : g^[k] x ≤ 2443219 := by
  induction k generalizing x with
  | zero => exact (stable x hx).1
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (stable x hx).2

-- 集合に入る前の値についても、各段階で同じ上界を確かめる
private def enters : ℕ → ℕ → Bool
  | 0, x => core.contains x
  | t + 1, x => core.contains x || (decide (x ≤ 2443219) && enters t (g x))

private lemma bounded (t x : ℕ) (h : enters t x = true) :
    ∀ k : ℕ, g^[k] x ≤ 2443219 := by
  induction t generalizing x with
  | zero =>
    simp only [enters, List.contains_iff_mem] at h
    exact bounded_core x h
  | succ t ih =>
    simp only [enters, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem,
      decide_eq_true_eq] at h
    rcases h with hx | ⟨hx, hnext⟩
    · exact bounded_core x hx
    intro k
    cases k with
    | zero => exact hx
    | succ k =>
      rw [Function.iterate_succ_apply]
      exact ih _ hnext k

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
private theorem checked (b : ℕ) (hb : b < 24) :
    ∀ i : Fin 50, enters 19 (1201 + 50 * b + i.val) = true := by
  interval_cases b <;> decide +kernel

end OMA.A392329Bound

open OMA.A392329Bound in
theorem OMA.solution : OMA.R_oeis_a392329_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  let i : Fin 50 := ⟨(n - 1201) % 50, Nat.mod_lt _ (by decide)⟩
  have h := checked ((n - 1201) / 50) (by omega) i
  rw [show 1201 + 50 * ((n - 1201) / 50) + i.val = n by dsimp [i]; omega] at h
  exact ⟨2443219, bounded 19 n h⟩
