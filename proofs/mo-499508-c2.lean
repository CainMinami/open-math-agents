import OMAStatements.S_mo_499508_c2
import Mathlib.Init

open OMA.S_mo_499508_c2

private theorem squareBound (x : Rat) (l : -11 ≤ x) (u : x ≤ 11) :
    x*x ≤ 121 := by
  have h₁ : 0 ≤ 11 - x := (Rat.le_iff_sub_nonneg _ _).mp u
  have h₂ : 0 ≤ x - -11 := (Rat.le_iff_sub_nonneg _ _).mp l
  apply (Rat.le_iff_sub_nonneg _ _).mpr
  rw [show (121 : Rat) - x*x = (11-x)*(x - -11) by grind]
  exact Rat.mul_nonneg h₁ h₂

private theorem coordinate (x : Rat) (l : -20 ≤ x) (u : x ≤ 20) :
    ∃ c : Rat, (c = 11 ∨ c = -11) ∧ (x-c)*(x-c) ≤ 121 := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · refine ⟨11, Or.inl rfl, squareBound _ ?_ ?_⟩
    · exact Rat.le_sub_iff.mpr (Rat.le_trans (by decide +kernel) h)
    · exact Rat.sub_right_le_iff_le_add.mpr (Rat.le_trans u (by decide +kernel))
  · refine ⟨-11, Or.inr rfl, squareBound _ ?_ ?_⟩
    · exact Rat.le_sub_iff.mpr (Rat.le_trans (by decide +kernel) l)
    · exact Rat.sub_right_le_iff_le_add.mpr (Rat.le_trans h (by decide +kernel))

theorem OMA.solution : type_of% @OMA.S_mo_499508_c2.main := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro x y lx ux ly uy
  obtain ⟨a, ha, hax⟩ := coordinate x lx ux
  obtain ⟨b, hb, hby⟩ := coordinate y ly uy
  refine ⟨(a,b), ?_, ?_⟩
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  · have h : distSq (x,y) (a,b) ≤ 121 + 121 :=
      Rat.le_trans (Rat.add_le_add_right.mpr hax) (Rat.add_le_add_left.mpr hby)
    apply Rat.not_le.mp
    intro bad
    exact (by decide +kernel : ¬ (400 : Rat) ≤ 121 + 121) (Rat.le_trans bad h)
