import OMAStatements.S_mo_509682_c2
import Mathlib.Data.Set.Basic

open OMA.S_mo_509682_c2

private theorem countIdentity {α : Type} (p q : Trace α) (xs : List α) :
    distance p q xs + 2 * shared p q xs = shared p p xs + shared q q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [distance, shared]
    cases used p x <;> cases used q x <;> simp <;> omega

private theorem used_append {α : Type} (p q : Trace α) (x : α) :
    used (p ++ q) x = (used p x || used q x) := by
  simp [used]

theorem OMA.solution : type_of% @OMA.S_mo_509682_c2.main := by
  intro α xs p q r
  refine ⟨?_, ?_, ?_, ?_, ?_, countIdentity p q xs, ?_⟩
  · induction xs with
    | nil => simp [distance]
    | cons x xs ih =>
      simp [distance, ih]
  · induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [distance, ih, eq_comm (a := used p x)]
  · induction xs with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      simp only [distance]
      cases used p x <;> cases used q x <;> cases used r x <;> simp <;> omega
  · induction xs with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      simp only [distance, used_append]
      cases used p x <;> cases used q x <;> cases used r x <;> simp <;> omega
  · induction xs with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      simp only [distance, used_append]
      cases used p x <;> cases used q x <;> cases used r x <;> simp <;> omega
  · intro h
    have hpq := countIdentity p q xs
    have hpr := countIdentity p r xs
    omega
