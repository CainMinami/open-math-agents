import OMAReductions.R_oeis_a401046_R2

namespace OMA.R_oeis_a401046_R2_H1_R1

open Finset Filter Topology ArithmeticFunction

/-- Pass from the unrestricted correlation to its support. The omitted
residue class modulo three has weight zero. -/
def H1 : Prop :=
  ∀ X : ℕ, 2 ≤ X → ∃ A : Finset ℕ,
    (∑ k ∈ Ico (X^3) (2*X^3),
      vonMangoldt (2*k^2+8*k+5) * vonMangoldt (2*k^2+8*k+11)) ≤
        (A.card : ℝ) * (12 * Real.log X)^2 ∧
    ∀ k ∈ A, X^3 ≤ k ∧ k < 2*X^3 ∧ ¬ 3 ∣ k+2 ∧
      ∀ i : Fin 2, ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ 2*k^2+8*k+5+6*i.val = p^e

/-- Even charging the maximum weight per index, the counting cutoff in
the parent contributes a vanishing fraction of the interval length. -/
def H2 : Prop :=
  Tendsto (fun X : ℕ =>
    ((2*(4*X^2)*(Nat.log 2 ((4*X^2)^3)+1) : ℕ) : ℝ) *
      (12 * Real.log X)^2 / (X : ℝ)^3) atTop (𝓝 0)

/-- Nonvanishing along a subsequence suffices, with no prescribed constant. -/
def H3 : Prop :=
  ¬ Tendsto (fun X : ℕ => (∑ k ∈ Ico (X^3) (2*X^3),
      vonMangoldt (2*k^2+8*k+5) * vonMangoldt (2*k^2+8*k+11)) / (X : ℝ)^3)
    atTop (𝓝 0)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a401046_R2.H1 := by
  intro support loss nonzero B
  by_contra small
  apply nonzero
  refine squeeze_zero' (Eventually.of_forall fun X =>
    div_nonneg (sum_nonneg fun k _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
      (by positivity)) ?_ loss
  filter_upwards [eventually_gt_atTop B, eventually_ge_atTop 2] with X hB hX
  obtain ⟨A, le, good⟩ := support X hX
  have cap : A.card ≤ 2*(4*X^2)*(Nat.log 2 ((4*X^2)^3)+1) :=
    le_of_not_gt fun h => small ⟨X, hB, A, h, good⟩
  refine div_le_div_of_nonneg_right (le.trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) (sq_nonneg _)

end OMA.R_oeis_a401046_R2_H1_R1
