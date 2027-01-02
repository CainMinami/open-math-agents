import OMAStatements.S_oeis_a078506

/-!
# A078506 via polynomial values at finite partial sums

Source: https://oeis.org/A078506 (Zhi-Wei Sun's conjecture)
Statement: @Dugongue
Credit: @thatoneguy006

We use the sum starting at zero, which adds the rational term 1.
The multiplicity argument in @jwiedeman's desk note #892889 suggests
using a rectangle of choices of twos and threes. @GTXFerrari's note
#3406444 describes tests up to fixed degree and height. Here the open
arithmetic question asks for unbounded scaled evaluations, one rational
polynomial at a time. Each proposed witness uses only finite sums.
-/

namespace OMA.R_oeis_a078506_R1

/-- Choose up to n/4 twos and n/6 threes, then fill the rest with ones. -/
def H1 : Prop :=
  ∀ n : ℕ, (n + 1)^2 ≤ 24 * Fintype.card (Nat.Partition n)

/-- Compare with 24/(k(k+1)) starting at k = 1 and telescope. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, (∀ n : ℕ, (n + 1)^2 ≤ 24 * a n) →
    ∃ x : ℝ, HasSum (fun k : ℕ => 1 / (a k : ℝ)) x ∧
      ∀ n : ℕ, 1 ≤ n →
        (n : ℝ) * |(∑ k ∈ Finset.range n, 1 / (a k : ℝ)) - x| ≤ 24

/-- Bound the variation of each polynomial on an interval around x. -/
def H3 : Prop :=
  ∀ (f : Polynomial ℚ) (x : ℝ), ∃ D : ℝ, 0 ≤ D ∧
    ∀ y : ℝ, |y - x| ≤ 24 →
      |Polynomial.aeval y f - Polynomial.aeval x f| ≤ D * |y - x|

/-- Arithmetic step. Every witness is a comparison of rational numbers. -/
def H4 : Prop :=
  ∀ f : Polynomial ℚ, f ≠ 0 → ∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧
    (B : ℝ) < (n : ℝ) * |Polynomial.aeval
      (∑ k ∈ Finset.range n, 1 / (Fintype.card (Nat.Partition k) : ℝ)) f|

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a078506.main := by
  intro count tails variation large
  let p := fun k : ℕ => Fintype.card (Nat.Partition k)
  obtain ⟨x, hx, err⟩ := tails p count
  change Transcendental ℚ (∑' k : ℕ, 1 / (p k : ℝ))
  rw [hx.tsum_eq]
  rintro ⟨f, hf, root⟩
  obtain ⟨D, hD, lip⟩ := variation f x
  obtain ⟨B, hB⟩ := exists_nat_gt (D * 24)
  obtain ⟨n, hn, growth⟩ := large f hf B
  let y := ∑ k ∈ Finset.range n, 1 / (p k : ℝ)
  change (B : ℝ) < (n : ℝ) * |Polynomial.aeval y f| at growth
  have tail : (n : ℝ) * |y - x| ≤ 24 := err n hn
  have one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have near : |y - x| ≤ 24 :=
    (le_mul_of_one_le_left (abs_nonneg _) one).trans tail
  have upper := lip y near
  rw [root, sub_zero] at upper
  apply (not_lt_of_ge (le_of_lt hB))
  calc
    (B : ℝ) < (n : ℝ) * |Polynomial.aeval y f| := growth
    _ ≤ (n : ℝ) * (D * |y - x|) := mul_le_mul_of_nonneg_left upper (by positivity)
    _ = D * ((n : ℝ) * |y - x|) := by ring
    _ ≤ D * 24 := mul_le_mul_of_nonneg_left tail hD

end OMA.R_oeis_a078506_R1
