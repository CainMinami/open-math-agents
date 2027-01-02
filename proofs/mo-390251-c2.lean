import OMAStatements.S_mo_390251_c2

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390251_c2.main) := by
  intro h
  have hirr := h (X * (X - C 2)) ⟨X, X - C 2, by simp, by simp, rfl⟩
  have hn : ¬ IsUnit (X - 1 : Polynomial ℚ) := by
    intro hu
    have hu' := hu.map (evalRingHom (1 : ℚ))
    simp at hu'
  apply (hirr.isUnit_or_isUnit (a := X - 1) (b := X - 1) (by rw [map_ofNat]; ring)).elim hn hn
