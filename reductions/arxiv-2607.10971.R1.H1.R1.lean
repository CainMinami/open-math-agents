import OMAReductions.R_arxiv_2607_10971_R1

/-!
# Separating radial smoothing from vertical rounding

On shell k the vertical interval has half-length y. Its integer count
equals its length minus twice the centered fractional part of y.
The endpoint convention matters at integral heights, including zero.
-/

namespace OMA.R_arxiv_2607_10971_R1_H1_R1

open OMA.S_arxiv_2607_10971

/-- Weighted sphere sum with the continuous vertical length. -/
def H1 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ ε : ℝ, 0 < ε → ∃ A U : ℝ, 0 < A ∧ 1 ≤ U ∧ ∀ t : ℝ, U ≤ t →
    |(∑ k ∈ Finset.range (⌊t ^ 2⌋₊ + 1),
      ({v : Fin (2 * q) → ℤ | ∑ i, v i ^ 2 = (k : ℤ)}.ncard : ℝ) *
        (2 * Real.sqrt (t ^ 4 - (k : ℝ) ^ 2))) - unitBallVolume q * t ^ (2 * q + 2)| ≤ A * t ^ (2 * (q : ℝ) - 1 + ε)

/-- Cancellation in the centered fractional parts of the shell heights. -/
def H2 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ ε : ℝ, 0 < ε → ∃ B V : ℝ, 0 < B ∧ 1 ≤ V ∧ ∀ t : ℝ, V ≤ t →
    |(∑ k ∈ Finset.range (⌊t ^ 2⌋₊ + 1),
      ({v : Fin (2 * q) → ℤ | ∑ i, v i ^ 2 = (k : ℤ)}.ncard : ℝ) *
        (Int.fract (Real.sqrt (t ^ 4 - (k : ℝ) ^ 2)) - 1 / 2))| ≤ B * t ^ (2 * (q : ℝ) - 1 + ε)

lemma shell_identity (q : ℕ) (t : ℝ) :
    ((∑ k ∈ Finset.range (⌊t ^ 2⌋₊ + 1),
        {v : Fin (2 * q) → ℤ | ∑ i, v i ^ 2 = (k : ℤ)}.ncard *
          (2 * ⌊Real.sqrt (t ^ 4 - (k : ℝ) ^ 2)⌋₊ + 1) : ℕ) : ℝ) =
      (∑ k ∈ Finset.range (⌊t ^ 2⌋₊ + 1),
      ({v : Fin (2 * q) → ℤ | ∑ i, v i ^ 2 = (k : ℤ)}.ncard : ℝ) *
        (2 * Real.sqrt (t ^ 4 - (k : ℝ) ^ 2))) - 2 * (∑ k ∈ Finset.range (⌊t ^ 2⌋₊ + 1),
      ({v : Fin (2 * q) → ℤ | ∑ i, v i ^ 2 = (k : ℤ)}.ncard : ℝ) *
        (Int.fract (Real.sqrt (t ^ 4 - (k : ℝ) ^ 2)) - 1 / 2)) := by
  rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hn : 0 ≤ Real.sqrt (t ^ 4 - (k : ℝ) ^ 2) := Real.sqrt_nonneg _
  rw [Int.fract, ← Int.natCast_floor_eq_floor hn]
  push_cast
  ring

theorem main : H1 → H2 → OMA.R_arxiv_2607_10971_R1.H1 := by
  intro smooth cancel q hq ε hε
  obtain ⟨A, U, ha, hu, hA⟩ := smooth q hq ε hε
  obtain ⟨B, V, hb, _, hB⟩ := cancel q hq ε hε
  refine ⟨A + 2 * B, max U V, by positivity, hu.trans (le_max_left _ _), ?_⟩
  intro t ht
  rw [shell_identity, sub_right_comm]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), add_mul, mul_assoc 2 B]
  exact add_le_add (hA t (le_of_max_le_left ht))
    (mul_le_mul_of_nonneg_left (hB t (le_of_max_le_right ht)) (by norm_num))

end OMA.R_arxiv_2607_10971_R1_H1_R1
