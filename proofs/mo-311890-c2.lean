import OMAStatements.S_mo_311890_c2
import Mathlib.Init

open OMA.S_mo_311890_c2

private theorem ratSquare (x : Rat) : 0 ≤ x*x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have hp := Rat.mul_nonneg h' h'
    grind

theorem OMA.solution : type_of% @OMA.S_mo_311890_c2.main := by
  intro p m c hp hm
  have hsub (z : Rat) : z - 0 = z := by grind
  constructor
  · rintro ⟨he, hr, hi⟩
    have hbound := Nat.mul_le_mul_left m hp
    have hc : m = 1 ∨ m = 2 := by omega
    obtain ⟨a,b⟩ := c
    rcases hc with rfl | rfl
    · have hp3 : p = 3 := by omega
      subst p
      refine Or.inr ⟨rfl, rfl, ?_⟩
      change (2 : Rat) + 2 * (cpow (a,b) 2).1 = 0 at hr
      change (cpow (a,b) 2).2 = 0 at hi
      simp only [cpow, Rat.one_mul, Rat.zero_mul, Rat.add_zero, hsub] at hr hi
      have hz : a * b = 0 := by grind
      have ha : a = 0 := by
        rcases Rat.mul_eq_zero.mp hz with h | h
        · exact h
        · subst b
          have := ratSquare a
          grind
      subst a
      have hs : (b-1)*(b+1) = 0 := by grind
      rcases Rat.mul_eq_zero.mp hs with h | h
      · have hb : b = 1 := by grind
        exact Or.inl (by rw [hb])
      · have hb : b = -1 := by grind
        exact Or.inr (by rw [hb])
    · have hp2 : p = 2 := by omega
      subst p
      refine Or.inl ⟨rfl, rfl, ?_⟩
      change (6 : Rat) + 2 * (cpow (a,b) 1).1 = 0 at hr
      change (cpow (a,b) 1).2 = 0 at hi
      simp only [cpow, Rat.one_mul, Rat.zero_mul, Rat.add_zero, hsub] at hr hi
      apply Prod.ext <;> simp only <;> grind
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩) <;> unfold balance <;> decide +kernel
