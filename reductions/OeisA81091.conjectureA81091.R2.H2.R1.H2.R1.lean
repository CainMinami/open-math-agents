import OMAReductions.R_OeisA81091_conjectureA81091_R2_H2_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_OeisA81091_conjectureA81091_R2_H2_R1_H2_R1

open Filter Asymptotics OeisA81091

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 600 → ∃ N : ℕ, m ≤ (({p : ℕ | A p}) ∩ Set.Iio N).ncard

def H2 : Prop :=
  ∀ m : ℕ, 600 < m → ∃ N : ℕ, m ≤ (({p : ℕ | A p}) ∩ Set.Iio N).ncard

theorem main : H1 → H2 → OMA.R_OeisA81091_conjectureA81091_R2_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 600
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA81091_conjectureA81091_R2_H2_R1_H2_R1
