import OMAReductions.R_Erdos761_erdos_761_parts_i_R2_H3_R1

/-!
Refine H2 at k = 610.
-/

namespace OMA.R_Erdos761_erdos_761_parts_i_R2_H3_R1_H2_R1

open Erdos761
open scoped ENat
open Erdos761
open scoped ENat

def H1 : Prop :=
  ∀ k : ℕ, 305 < k → k ≤ 610 → ∀ w : ℕ, ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree w →
    (m : ℕ∞) ≤ G.chromaticNumber → (k : ℕ∞) ≤ Erdos761.dichromaticNumber G

def H2 : Prop :=
  ∀ k : ℕ, 610 < k → ∀ w : ℕ, ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree w →
    (m : ℕ∞) ≤ G.chromaticNumber → (k : ℕ∞) ≤ Erdos761.dichromaticNumber G

theorem main : H1 → H2 → OMA.R_Erdos761_erdos_761_parts_i_R2_H3_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 610
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos761_erdos_761_parts_i_R2_H3_R1_H2_R1
