import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R4_H1_R1

/-!
# Proof of Erdos287.erdos_287.variants.prime_conjecture.R4.H1.R1.H1

Every `B ≤ 249` is witnessed by the safe prime `p = 277` (since `277` and `(277 + 1) / 2 = 139`
are both prime and `B ≤ 249 ≤ 277`).
-/

theorem OMA.solution : OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R4_H1_R1.H1 := by
  intro B hB
  exact ⟨277, by omega, by norm_num, by norm_num⟩
