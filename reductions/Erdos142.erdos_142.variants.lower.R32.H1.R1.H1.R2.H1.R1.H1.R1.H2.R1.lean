import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R2_H1_R1_H1_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → 5 ∣ k → ∃ C J : ℕ, ∀ j ≥ J, ∀ q : ℕ,
    2 ^ (j ^ C) ≤ q → ∀ B : Finset (ZMod q), q < 3 * B.card * 2 ^ j →
    ∃ a d : ZMod q, Function.Injective (fun i : Fin k ↦ a + (i.val : ZMod q) * d) ∧
      ∀ i : Fin k, a + (i.val : ZMod q) * d ∈ B

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → 5 ∣ k → ∃ C J : ℕ, ∀ j ≥ J, ∀ q : ℕ,
    2 ^ (j ^ C) ≤ q → ∀ B : Finset (ZMod q), q < 3 * B.card * 2 ^ j →
    ∃ a d : ZMod q, Function.Injective (fun i : Fin k ↦ a + (i.val : ZMod q) * d) ∧
      ∀ i : Fin k, a + (i.val : ZMod q) * d ∈ B

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1
