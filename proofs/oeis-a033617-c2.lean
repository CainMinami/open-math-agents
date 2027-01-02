import OMAStatements.S_oeis_a033617_c2

open OMA.S_oeis_a033617_c2


-- The denominator with the factor (1-x)^3 removed.
private def b (n : ℕ) : ℤ :=
  a (n + 0) + a (n + 1) + 2 * a (n + 2) + 3 * a (n + 3) + 4 * a (n + 4) + 5 * a (n + 5) + 7 * a (n + 6) + 7 * a (n + 7) + 9 * a (n + 8) + 9 * a (n + 9) + 9 * a (n + 10) + 9 * a (n + 11) + 9 * a (n + 12) + 7 * a (n + 13) + 7 * a (n + 14) + 5 * a (n + 15) + 4 * a (n + 16) + 3 * a (n + 17) + 2 * a (n + 18) + a (n + 19) + a (n + 20)

set_option maxHeartbeats 4000000 in
private lemma third (n : ℕ) :
    b (n+4) = 3*b (n+3) - 3*b (n+2) + b (n+1) := by
  unfold b
  simp only [Nat.add_assoc, Nat.reduceAdd]
  rw [a.eq_25]
  ring

private def f (x : ℤ) := 152*x^2 + 3040*x + 18276

set_option maxHeartbeats 4000000 in
private lemma triple (n : ℕ) :
    b (n+1) = f (n+1) ∧ b (n+2) = f (n+2) ∧ b (n+3) = f (n+3) := by
  induction n with
  | zero => norm_num [b, f, a]
  | succ n ih =>
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · rw [ih.2.1]; congr 1
    · rw [ih.2.2]; congr 1
    · change b (n+4) = _
      rw [third, ih.2.2, ih.2.1, ih.1]
      unfold f
      ring

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a033617_c2.main := by
  intro n
  dsimp only
  cases n with
  | zero => simp
  | succ n =>
    have h := (triple n).1
    have k := (triple n).2.1
    unfold b f at h k
    simp only [Nat.add_assoc, Nat.reduceAdd, Nat.cast_add, Nat.cast_one] at h k ⊢
    set z : ℤ := (n : ℤ) + 1
    linear_combination
      (38*z^3 + 836*z^2 + 5367*z) * h - (38*z^3 + 760*z^2 + 4569*z) * k
