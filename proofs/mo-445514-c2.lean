import OMAStatements.S_mo_445514_c2
import Mathlib.Init

open OMA.S_mo_445514_c2

private theorem twoBlocks (a b : Nat) :
    fac a * fac b * interleave a b = fac (a + b) := by
  induction a generalizing b with
  | zero => simp [fac, interleave]
  | succ a ha =>
    induction b with
    | zero => simp [fac, interleave]
    | succ b hb =>
      rw [interleave, Nat.mul_add]
      calc
        _ = (a + 1) * (fac a * fac (b + 1) * interleave a (b + 1)) +
              (b + 1) * (fac (a + 1) * fac b * interleave (a + 1) b) := by
              simp only [fac]
              ac_rfl
        _ = (a + 1) * fac (a + (b + 1)) +
              (b + 1) * fac (a + 1 + b) := by rw [ha, hb]
        _ = fac (a + 1 + (b + 1)) := by
              rw [show a + 1 + b = a + (b + 1) by omega, ← Nat.add_mul,
                show a + 1 + (b + 1) = (a + (b + 1)) + 1 by omega, fac]

private theorem allBlocks (s : List Nat) :
    0 < divisor s ∧ divisor s * shuffles s = fac s.sum := by
  have hpos (k : Nat) : 0 < fac k := by
    induction k with
    | zero => exact Nat.zero_lt_one
    | succ k ih => exact Nat.mul_pos (Nat.succ_pos _) ih
  induction s with
  | nil => exact ⟨Nat.zero_lt_one, rfl⟩
  | cons a t ih =>
    refine ⟨Nat.mul_pos (hpos a) ih.1, ?_⟩
    rw [divisor, shuffles, List.sum_cons, ← twoBlocks, ← ih.2]
    ac_rfl

theorem OMA.solution : type_of% @OMA.S_mo_445514_c2.main := by
  intro s N P
  obtain ⟨hp, h⟩ := allBlocks s
  refine ⟨h, ?_⟩
  rw [← h, Nat.mul_assoc]
  exact ⟨Nat.eq_of_mul_eq_mul_left hp, congrArg (fun z => divisor s * z)⟩
