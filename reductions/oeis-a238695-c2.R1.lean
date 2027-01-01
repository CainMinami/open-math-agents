import OMAStatements.S_oeis_a238695_c2

/-!
# Factorial scaling of the finite products in A238695

Source: https://oeis.org/A238695
Credit: @thatoneguy006
Statement: Sudharsan Rajendiran

Let P n contain the factors indexed from 0 to n - 1. Clearing the
denominator of P n would require a very large multiplier. Instead,
multiply by n! to clear a putative fixed denominator of the limit.
The first omitted factor contributes exactly P n to the scaled error.
The rest contributes at most 2c / (n + 1). Thus for large n the
scaled error lies strictly between 7 and 7.5, so a rational limit
would force n! P n into the upper half of a unit interval.
-/

namespace OMA.R_oeis_a238695_c2_R1

open Filter

/-- Finite telescoping bound. The increment at k is P k divided by k!. -/
def H1 : Prop :=
  let P := fun n : ℕ => ∏ k ∈ Finset.range n, (1 + 1 / (k.factorial : ℝ))
  ∀ n m : ℕ, n ≤ m →
    P n ≤ P m ∧
    P m - P n ≤ P m * ∑ k ∈ Finset.Ico n m, (1 / (k.factorial : ℝ))

/-- Uniform geometric majorant for a finite reciprocal factorial tail. -/
def H2 : Prop :=
  ∀ n m : ℕ, 0 < n → n ≤ m →
    (n.factorial : ℝ) * (∑ k ∈ Finset.Ico n m, (1 / (k.factorial : ℝ))) ≤ 2

/-- The open arithmetic step. No limiting constant occurs in this test
on the fractional parts of the scaled finite products. -/
def H3 : Prop :=
  let P := fun n : ℕ => ∏ k ∈ Finset.range n, (1 + 1 / (k.factorial : ℝ))
  ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ ∃ z : ℤ,
    (z : ℝ) ≤ (n.factorial : ℝ) * P n ∧
    (n.factorial : ℝ) * P n < (z : ℝ) + 1 / 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a238695_c2.main := by
  intro bounds series visit c hc
  let P := fun n : ℕ => ∏ k ∈ Finset.range n, (1 + 1 / (k.factorial : ℝ))
  change Tendsto P atTop (nhds c) at hc
  have tail (n : ℕ) (hn : 0 < n) :
      P n ≤ c ∧ (n.factorial : ℝ) * (c - P n) ≤ 2 * c := by
    constructor
    · apply ge_of_tendsto hc
      filter_upwards [eventually_ge_atTop n] with m hm
      exact (bounds n m hm).1
    · apply le_of_tendsto_of_tendsto ((hc.sub_const (P n)).const_mul (n.factorial : ℝ))
        (hc.const_mul 2)
      filter_upwards [eventually_ge_atTop n] with m hm
      have nonneg : 0 ≤ P m := by unfold P; positivity
      have t := mul_le_mul_of_nonneg_left (bounds n m hm).2
        (show 0 ≤ (n.factorial : ℝ) by positivity)
      have u := mul_le_mul_of_nonneg_left (series n m hn hm) nonneg
      change (n.factorial : ℝ) * (P m - P n) ≤ 2 * P m
      exact t.trans (by convert u using 1 <;> ring)
  have six : P 6 = 4235 / 576 := by
    norm_num [P, Finset.prod_range_succ, Nat.factorial]
  have top : c < 37 / 5 := by
    have t := (tail 6 (by decide)).2
    rw [six] at t
    norm_num [Nat.factorial] at t
    linarith
  rintro ⟨q, hq⟩
  obtain ⟨n, hn, z, hz, hz'⟩ := visit (max 200 q.den)
  obtain ⟨w, hw⟩ := Nat.dvd_factorial q.den_pos (show q.den ≤ n by omega)
  have integer : (n.factorial : ℝ) * c = (((w : ℤ) * q.num : ℤ) : ℝ) := by
    have den : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    rw [← hq, Rat.cast_def, hw]
    push_cast
    field_simp
  have pLow : 7 < P n := by
    have t : P 6 ≤ P n := (bounds 6 n (by omega)).1
    rw [six] at t
    linarith
  have pHigh := (tail n (by omega)).1
  have first : (n.factorial : ℝ) * P (n + 1) = (n.factorial : ℝ) * P n + P n := by
    have pos : (n.factorial : ℝ) ≠ 0 := by positivity
    unfold P
    rw [Finset.prod_range_succ]
    field_simp
  obtain ⟨low, high⟩ := tail (n + 1) (by omega)
  have nonneg := mul_nonneg (show 0 ≤ (n.factorial : ℝ) by positivity) (sub_nonneg.mpr low)
  have scale : (200 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 200 ≤ n + 1 by omega)
  rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc] at high
  have small : (n.factorial : ℝ) * (c - P (n + 1)) < 1 / 10 := by
    linarith [mul_le_mul_of_nonneg_right scale nonneg]
  change (z : ℝ) ≤ (n.factorial : ℝ) * P n at hz
  change (n.factorial : ℝ) * P n < (z : ℝ) + 1 / 2 at hz'
  have upper : (w : ℤ) * q.num < z + 8 := by
    suffices (((w : ℤ) * q.num : ℤ) : ℝ) < (z : ℝ) + 8 by exact_mod_cast this
    linarith
  have lower : z + 7 < (w : ℤ) * q.num := by
    suffices (z : ℝ) + 7 < (((w : ℤ) * q.num : ℤ) : ℝ) by exact_mod_cast this
    linarith
  omega

end OMA.R_oeis_a238695_c2_R1
