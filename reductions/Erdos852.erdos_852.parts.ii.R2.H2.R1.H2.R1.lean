import OMAReductions.R_Erdos852_erdos_852_parts_ii_R2_H2_R1

/-!
Refine H2 at j = 602.
-/

namespace OMA.R_Erdos852_erdos_852_parts_ii_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ j : ℕ, 301 < j → j ≤ 602 → ∃ X : ℕ, ∀ x : ℕ, X ≤ x → ∀ n : ℕ, n < x → ∀ H : ℕ,
    Erdos852.DistinctGapRun n H → j * H ≤ Nat.log 2 x

def H2 : Prop :=
  ∀ j : ℕ, 602 < j → ∃ X : ℕ, ∀ x : ℕ, X ≤ x → ∀ n : ℕ, n < x → ∀ H : ℕ,
    Erdos852.DistinctGapRun n H → j * H ≤ Nat.log 2 x

theorem main : H1 → H2 → OMA.R_Erdos852_erdos_852_parts_ii_R2_H2_R1.H2 := by
  intro h1 h2 j hlo
  by_cases h : j ≤ 602
  · exact h1 j hlo h
  · exact h2 j (Nat.lt_of_not_ge h)

end OMA.R_Erdos852_erdos_852_parts_ii_R2_H2_R1_H2_R1
