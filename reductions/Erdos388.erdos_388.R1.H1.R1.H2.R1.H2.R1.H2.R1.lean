import OMAReductions.R_Erdos388_erdos_388_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at d = 20.
-/

namespace OMA.R_Erdos388_erdos_388_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, 10 < d → d ≤ 20 → {x : ℕ | ∃ z : ℕ, (∏ i ∈ Finset.Icc 1 (2*d+1), (x + i)) + 1 = z^2}.Finite

def H2 : Prop :=
  ∀ d : ℕ, 20 < d → {x : ℕ | ∃ z : ℕ, (∏ i ∈ Finset.Icc 1 (2*d+1), (x + i)) + 1 = z^2}.Finite

theorem main : H1 → H2 → OMA.R_Erdos388_erdos_388_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 20
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_Erdos388_erdos_388_R1_H1_R1_H2_R1_H2_R1_H2_R1
