import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1_H2_R2_H2_R1

/-!
Refine H2 at k = 608.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 608 → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N r : ℕ, 2 ≤ r → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N : ℝ) → 2 * k < N →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → A.Nonempty → N ≤ r * A.card →
        (∀ t M : ℕ, N ≤ 2 * r * M → r * (A ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        r * A.card ^ 2 < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
        ((A ×ˢ A).image (fun p => p.1 + p.2)).card < 2 * N →
        (((A ×ˢ A).image (fun p => p.1 + p.2)).card ≤
            2 * (((A ×ˢ A).image (fun p => p.1 + p.2)) ∩ Finset.range N).card ∨
          ((A ×ˢ A).image (fun p => p.1 + p.2)).card ≤
            2 * (((A ×ˢ A).image (fun p => p.1 + p.2)) ∩ Finset.Icc N (2 * N - 2)).card) →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ i : Fin k, a + i.val * d ∈ A

def H2 : Prop :=
  ∀ k : ℕ, 608 < k → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N r : ℕ, 2 ≤ r → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N : ℝ) → 2 * k < N →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → A.Nonempty → N ≤ r * A.card →
        (∀ t M : ℕ, N ≤ 2 * r * M → r * (A ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        r * A.card ^ 2 < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
        ((A ×ˢ A).image (fun p => p.1 + p.2)).card < 2 * N →
        (((A ×ˢ A).image (fun p => p.1 + p.2)).card ≤
            2 * (((A ×ˢ A).image (fun p => p.1 + p.2)) ∩ Finset.range N).card ∨
          ((A ×ˢ A).image (fun p => p.1 + p.2)).card ≤
            2 * (((A ×ˢ A).image (fun p => p.1 + p.2)) ∩ Finset.Icc N (2 * N - 2)).card) →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ i : Fin k, a + i.val * d ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 608
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R1_H2_R2_H2_R1_H2_R1
