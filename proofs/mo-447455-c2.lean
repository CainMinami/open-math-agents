import OMAStatements.S_mo_447455_c2
import Mathlib

namespace MO447455C2

open OMA.S_mo_447455_c2

lemma delta_step (n : ℕ) :
    ((n : ℚ) + 2) ^ 7 * (((n : ℚ) + 2 + 1) ^ 2 + ((n : ℚ) + 2) ^ 2) =
      (2 * ((n : ℚ) + 1) + 1) * Q7 ((n : ℚ) + 1) * (((n : ℚ) + 1 + 1) ^ 2 + ((n : ℚ) + 1) ^ 2)
        - ((n : ℚ) + 1) ^ 7 * (((n : ℚ) + 1) ^ 2 + (n : ℚ) ^ 2) := by
  unfold Q7; ring

lemma delta_unique (u : ℕ → ℚ) (h0 : u 0 = 1) (h1 : u 1 = 5 * u 0)
    (hr : ∀ n : ℕ, ((n : ℚ) + 2) ^ 7 * u (n + 2) =
        (2 * ((n : ℚ) + 1) + 1) * Q7 ((n : ℚ) + 1) * u (n + 1) - ((n : ℚ) + 1) ^ 7 * u n) :
    ∀ n : ℕ, u n = ((n : ℚ) + 1) ^ 2 + (n : ℚ) ^ 2 ∧
      u (n + 1) = ((n : ℚ) + 1 + 1) ^ 2 + ((n : ℚ) + 1) ^ 2 := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_⟩ <;> norm_num [h0, h1]
  | succ k ih =>
    obtain ⟨ha, hb⟩ := ih
    refine ⟨by push_cast; exact hb, ?_⟩
    have hk := hr k
    rw [ha, hb] at hk
    have hpos : ((k : ℚ) + 2) ^ 7 ≠ 0 := by positivity
    have := delta_step k
    have h2 : u (k + 2) = ((k : ℚ) + 2 + 1) ^ 2 + ((k : ℚ) + 2) ^ 2 := by
      apply mul_left_cancel₀ hpos
      rw [hk, this]
    have e : k + 1 + 1 = k + 2 := rfl
    rw [e, h2]; push_cast; ring

end MO447455C2

theorem OMA.solution : type_of% @OMA.S_mo_447455_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u h0 h1 hr n
    exact (MO447455C2.delta_unique u h0 h1 hr n).1
  · intro n
    unfold OMA.S_mo_447455_c2.fa
    rw [show n + 2 = (n + 1) + 1 from rfl, Nat.factorial_succ (n + 1), Nat.factorial_succ n]
    push_cast
    ring
  · intro x
    have h6 : Real.sqrt (1 / 6) ^ 2 = 1 / 6 := Real.sq_sqrt (by norm_num)
    have h12 : Real.sqrt (1 / 12) ^ 2 = 1 / 12 := Real.sq_sqrt (by norm_num)
    refine ⟨by ring, by ring, by ring, ?_, ?_⟩
    · ring_nf; rw [h6]; ring
    · ring_nf; rw [h12]; ring
