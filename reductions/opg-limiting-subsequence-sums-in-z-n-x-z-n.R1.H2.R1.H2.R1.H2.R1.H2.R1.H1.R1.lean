import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (606, 1212] at n = 909.
-/

namespace OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

def H1 : Prop :=
  ∀ n : ℕ, 606 < n → n ≤ 909 → ∀ a : Fin (n - 1 + 2) → ZMod n × ZMod n,
    0 ∉ subseqSums a → n * 3 - 1 ≤ (subseqSums a).card

def H2 : Prop :=
  ∀ n : ℕ, 909 < n → n ≤ 1212 → ∀ a : Fin (n - 1 + 2) → ZMod n × ZMod n,
    0 ∉ subseqSums a → n * 3 - 1 ≤ (subseqSums a).card

theorem main : H1 → H2 → OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 909
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
