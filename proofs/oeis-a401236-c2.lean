import OMAStatements.S_oeis_a401236_c2
import Mathlib.Init

open OMA.S_oeis_a401236_c2


private theorem growth (P : Nat → Nat) (h : ∀ k, 2 ≤ P k) (k : Nat) :
    k < weight P k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [weight]
    have e := Nat.mul_le_mul_left (weight P k) (h k)
    omega

private theorem reconstruct (P : Nat → Nat) (m k : Nat) :
    total P m k + weight P k * (m / weight P k) = m := by
  induction k with
  | zero => simp [total,weight]
  | succ k ih =>
    rw [total, weight, ← Nat.div_div_eq_div_mul, Nat.add_assoc, Nat.mul_assoc,
      ← Nat.mul_add]
    unfold digit
    rw [Nat.mod_add_div]
    exact ih

theorem OMA.solution : type_of% @OMA.S_oeis_a401236_c2.main := by
  intro P hp m
  have h := reconstruct P m m
  rw [Nat.div_eq_of_lt (growth P hp m), Nat.mul_zero, Nat.add_zero] at h
  refine ⟨reconstruct P m, h, ?_⟩
  intro hm
  rw [h]
  exact hm
