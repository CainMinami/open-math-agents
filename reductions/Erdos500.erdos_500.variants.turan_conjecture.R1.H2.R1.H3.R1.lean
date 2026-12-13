import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1

/-!
# Unit-Fraction Tolerance Reduction and Mod-3 Residue Split (`3 ∣ n` vs. `¬ 3 ∣ n`) for `Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H3`

Unconditionally proves monotonicity of `Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H3`
in both real tolerances `ε > 0` and `δ > 0`, reducing to unit fractions `1 / k` and `1 / m`
(`1 ≤ k, 1 ≤ m`).

Splits the vertex count `n` cleanly according to divisibility by `3` (matching the 3-partite
extremal Turán blowup):
- `H1`: vertex counts divisible by `3` (`n % 3 = 0`);
- `H2`: vertex counts not divisible by `3` (`n % 3 ≠ 0`).
-/

namespace OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H3_R1

open Filter

/-- Unit-fraction tolerances on vertex counts divisible by `3` (`n % 3 = 0`). -/
def H1 : Prop :=
  ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → ∀ᶠ n : ℕ in atTop,
    n % 3 = 0 →
    ∀ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 →
    ¬ H.ContainsCompleteHypergraph 3 4 →
    (1 / (m : ℝ)) * (n.choose 4 : ℝ) ≤ ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
      (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) →
    (H.card : ℝ) ≤ (5 / 9 + 1 / (k : ℝ)) * (n.choose 3 : ℝ)

/-- Unit-fraction tolerances on vertex counts not divisible by `3` (`n % 3 ≠ 0`). -/
def H2 : Prop :=
  ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → ∀ᶠ n : ℕ in atTop,
    n % 3 ≠ 0 →
    ∀ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 →
    ¬ H.ContainsCompleteHypergraph 3 4 →
    (1 / (m : ℝ)) * (n.choose 4 : ℝ) ≤ ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
      (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) →
    (H.card : ℝ) ≤ (5 / 9 + 1 / (k : ℝ)) * (n.choose 3 : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1.H3 := by
  intro h1 h2 ε δ hε hδ
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hε
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hδ
  have hε_le : 1 / ((k₀ + 1 : ℕ) : ℝ) ≤ ε := by push_cast; exact le_of_lt hk₀
  have hδ_le : 1 / ((m₀ + 1 : ℕ) : ℝ) ≤ δ := by push_cast; exact le_of_lt hm₀
  filter_upwards [h1 (k₀ + 1) (m₀ + 1) (by omega) (by omega),
      h2 (k₀ + 1) (m₀ + 1) (by omega) (by omega)] with n hn1 hn2 H hsub hfree hfrac
  have hfrac' : (1 / ((m₀ + 1 : ℕ) : ℝ)) * (n.choose 4 : ℝ) ≤
      ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hδ_le (Nat.cast_nonneg _)) hfrac
  have hbound : (H.card : ℝ) ≤ (5 / 9 + 1 / ((k₀ + 1 : ℕ) : ℝ)) * (n.choose 3 : ℝ) := by
    by_cases hmod : n % 3 = 0
    · exact hn1 hmod H hsub hfree hfrac'
    · exact hn2 hmod H hsub hfree hfrac'
  exact le_trans hbound (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

end OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1_H3_R1
