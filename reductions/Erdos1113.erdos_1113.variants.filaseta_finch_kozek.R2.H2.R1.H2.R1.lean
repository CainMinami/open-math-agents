import OMAReductions.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R2_H2_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R2_H2_R1_H2_R1

open Erdos1113

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 600 → k.IsSierpinskiNumber → ¬ k.IsPerfectPower →
    ¬ (k ≡ 78557 [MOD 70050435]) → HasFinitePrimeCoveringSet k

def H2 : Prop :=
  ∀ k : ℕ, 600 < k → k.IsSierpinskiNumber → ¬ k.IsPerfectPower →
    ¬ (k ≡ 78557 [MOD 70050435]) → HasFinitePrimeCoveringSet k

theorem main : H1 → H2 → OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R2_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 600
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R2_H2_R1_H2_R1
