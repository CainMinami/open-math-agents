import OMAReductions.R_oeis_a390549_R1
import Mathlib

/-!
# A390549. Harmonic estimates for the one-sided sign bound

Source: https://oeis.org/A390549 (Davide Oliveri).
Credit: @ckpxgfnksd-max. Statement by @luciusacarr, sign estimate by
@MonMothma1ABY in https://github.com/lefttosolve2/open-math-agents/pull/424946.

The two estimates use separate sums with weights 1/b. The upper estimate
is required only along a subsequence, which may depend on the coefficient.
The lower estimate has to hold eventually. Its additive margin absorbs an
arbitrary initial segment in Abel summation.
-/

namespace OMA.R_oeis_a390549_R1_H1_R1

open Finset OMA.S_oeis_a390549

/-- If the ordinary sums are eventually nonnegative, the harmonic sums
are bounded below. Subtract the endpoint term to get a monotone tail. -/
private lemma harmonic_floor (f : ℕ → ℝ) (m : ℕ) (hm : 2 ≤ m)
    (h : ∀ k ≥ m, 0 ≤ ∑ b ∈ Icc 2 k, f b) :
    ∃ C : ℝ, ∀ k ≥ m, C ≤ ∑ b ∈ Icc 2 k, f b / b := by
  let S := fun k : ℕ => ∑ b ∈ Icc 2 k, f b
  let T := fun k : ℕ => ∑ b ∈ Icc 2 k, f b / b
  refine ⟨T m - S m / m, ?_⟩
  have mono : ∀ k ≥ m, T m - S m / m ≤ T k - S k / k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hS : S (k+1) = S k + f (k+1) := by
        unfold S
        rw [sum_Icc_succ_top (by omega : 2 ≤ k+1)]
      have hT : T (k+1) = T k + f (k+1) / (↑(k+1 : ℕ) : ℝ) := by
        unfold T
        rw [sum_Icc_succ_top (by omega : 2 ≤ k+1)]
      have pos : 0 < k := by omega
      have drop : S k / (↑(k+1 : ℕ) : ℝ) ≤ S k / k :=
        div_le_div_of_nonneg_left (h k hk) (by positivity) (by exact_mod_cast k.le_succ)
      rw [hT, hS, add_div]
      linarith only [drop, ih]
  intro k hk
  exact (mono k hk).trans (sub_le_self _ (div_nonneg (h k hk) (Nat.cast_nonneg k)))

/-- The harmonic Liouville sum has cofinal upper bounds on every
positive multiple of the log-log scale. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ c : ℝ, 0 < c → ∀ Y : ℕ, ∃ X : ℕ, Y ≤ X ∧
    (∑ b ∈ Icc 2 X, (-1 : ℝ) ^ (Q n b).primeFactorsList.length / b) ≤
      c * Real.log (Real.log X)

/-- The retained bases supply at least one positive log-log slope
with an arbitrarily large additive margin. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, ∃ Y : ℕ, ∀ X ≥ Y,
    A + c * Real.log (Real.log X) ≤
      ∑ b ∈ Icc 2 X, (if Q n b < (Q n b).minFac ^ 5 then (1 : ℝ) else 0) / b

theorem main : H1 → H2 → OMA.R_oeis_a390549_R1.H1 := by
  intro upper lower n hn Y
  let L := fun b => (-1 : ℝ) ^ (Q n b).primeFactorsList.length
  let R := fun b => if Q n b < (Q n b).minFac ^ 5 then (1 : ℝ) else 0
  let f := fun b => 10 * L b - R b
  by_contra fail
  have tail : ∀ k ≥ Y + 2, 0 ≤ ∑ b ∈ Icc 2 k, f b := by
    intro k hk
    by_contra! neg
    apply fail
    refine ⟨k, by omega, ?_⟩
    simp only [f, R, L, sum_sub_distrib, ← mul_sum, sum_boole] at neg
    exact (sub_neg.mp neg).le
  obtain ⟨C, hC⟩ := harmonic_floor f (Y + 2) (by omega) tail
  obtain ⟨c, hc, hl⟩ := lower n hn
  obtain ⟨Z, hz⟩ := hl (1 - C)
  obtain ⟨X, hx, hu⟩ := upper n hn (c / 10) (by positivity) (max Z (Y + 2))
  have hs := hC X ((le_max_right _ _).trans hx)
  have hr := hz X ((le_max_left _ _).trans hx)
  have split_sum : (∑ b ∈ Icc 2 X, f b / b) =
      10 * (∑ b ∈ Icc 2 X, L b / b) - ∑ b ∈ Icc 2 X, R b / b := by
    simp only [f, sub_div, mul_div_assoc, sum_sub_distrib, mul_sum]
  rw [split_sum] at hs
  unfold L R at hs
  linarith only [hs, hr, hu]

end OMA.R_oeis_a390549_R1_H1_R1
