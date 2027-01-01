import OMAReductions.R_wpc_prouhet_tarry_escott_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (612, 1224] at m = 918.
-/

namespace OMA.R_wpc_prouhet_tarry_escott_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_wpc_prouhet_tarry_escott (IsIdealSolution)

def H1 : Prop :=
  ∀ m : ℕ, 612 < m → m ≤ 918 → ∃ A : Multiset ℤ, A.card = 2 * m + 1 ∧ (∀ a ∈ A, -a ∉ A) ∧
    ∀ j ∈ Finset.range m, (A.map (fun a => a ^ (2 * j + 1))).sum = 0

def H2 : Prop :=
  ∀ m : ℕ, 918 < m → m ≤ 1224 → ∃ A : Multiset ℤ, A.card = 2 * m + 1 ∧ (∀ a ∈ A, -a ∉ A) ∧
    ∀ j ∈ Finset.range m, (A.map (fun a => a ^ (2 * j + 1))).sum = 0

theorem main : H1 → H2 → OMA.R_wpc_prouhet_tarry_escott_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 918
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_wpc_prouhet_tarry_escott_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
