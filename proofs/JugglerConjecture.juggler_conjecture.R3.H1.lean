import OMAReductions.R_JugglerConjecture_juggler_conjecture_R3

/- Along the tower `2 ^ (2 ^ k)` every term is even and a perfect square, so the juggler step halves
the exponent: `k` steps reach `2`, and one more step gives `⌊√2⌋ = 1`. -/

open JugglerConjecture

namespace OMA.JugglerR3H1

lemma step_sq (k : ℕ) : jugglerStep (2 ^ (2 ^ (k + 1))) = 2 ^ (2 ^ k) := by
  have hev : Even (2 ^ (2 ^ (k + 1)) : ℕ) := by
    rw [Nat.even_pow]
    exact ⟨even_two, by positivity⟩
  unfold jugglerStep
  rw [if_pos hev]
  have h : ((2 ^ (2 ^ (k + 1)) : ℕ) : ℝ) = ((2 ^ (2 ^ k) : ℕ) : ℝ) ^ 2 := by
    push_cast
    ring
  rw [h, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity), Nat.floor_natCast]

lemma step_two : jugglerStep 2 = 1 := by
  unfold jugglerStep
  rw [if_pos even_two, ← Real.sqrt_eq_rpow, Nat.floor_eq_iff (Real.sqrt_nonneg _)]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  push_cast
  constructor <;> nlinarith

lemma iter (k : ℕ) : jugglerStep^[k] (2 ^ (2 ^ k)) = 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, step_sq, ih]

end OMA.JugglerR3H1

theorem OMA.solution : OMA.R_JugglerConjecture_juggler_conjecture_R3.H1 := by
  intro k
  exact ⟨k + 1, by
    rw [Function.iterate_succ_apply', OMA.JugglerR3H1.iter, OMA.JugglerR3H1.step_two]⟩
