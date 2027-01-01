import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_even_R3_H2_R1

/-!
Refine H2 at N = 600.
-/

namespace OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∀ N : ℕ, 300 < N → N ≤ 600 → ∃ n > N, ∃ k : ℕ, (fun m : ℤ => 3 * m / 2)^[k] (3 ^ n / 2 ^ (n + 1) + 1) % 4 = 1

def H2 : Prop :=
  ∀ N : ℕ, 600 < N → ∃ n > N, ∃ k : ℕ, (fun m : ℤ => 3 * m / 2)^[k] (3 ^ n / 2 ^ (n + 1) + 1) % 4 = 1

theorem main : H1 → H2 → OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R3_H2_R1.H2 := by
  intro h1 h2 N hlo
  by_cases h : N ≤ 600
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R3_H2_R1_H2_R1
