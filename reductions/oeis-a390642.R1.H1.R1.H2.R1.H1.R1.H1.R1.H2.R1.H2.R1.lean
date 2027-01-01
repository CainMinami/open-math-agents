import OMAReductions.R_oeis_a390642_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Two midpoint tests for A390642

Credit: @ckpxgfnksd-max
Source: https://oeis.org/A390642
Statement by @max-otc. The dyadic prefix target and the estimate
from greedy_invariants are from @Zihanbubu in #403908.

Use the actual endpoint average for the slope. At a prefix of maximal
absolute error, double the distance to the nearer endpoint. Twice the
error is bounded by the error at the new point plus one midpoint defect.
This gives a uniform bound without a loss depending on the scale.
-/

namespace OMA.R_oeis_a390642_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a390642
open Filter Finset

private lemma midpoints (S : ℕ → ℝ) (N : ℕ) (c E : ℝ)
    (endpoint : S N = (N : ℝ)*c)
    (left : ∀ j : ℕ, 2*j ≤ N → |2*S j - S (2*j)| ≤ E)
    (right : ∀ j : ℕ, N ≤ 2*j → j ≤ N → |2*S j - S N - S (2*j-N)| ≤ E) :
    ∀ i ≤ N, |S i - (i : ℝ)*c| ≤ E := by
  let f := fun j : ℕ => S j - (j : ℝ)*c
  obtain ⟨j, hj, largest⟩ := Finset.exists_max_image (range (N+1)) (fun j => |f j|)
    ⟨0, mem_range.mpr (by omega)⟩
  have bound : j ≤ N := Nat.le_of_lt_succ (mem_range.mp hj)
  have reduce (k : ℕ) (hk : k ≤ N) (defect : |2*f j - f k| ≤ E) : |f j| ≤ E := by
    have comp : |f k| ≤ |f j| := largest k (mem_range.mpr (by omega))
    have step : 2*|f j| ≤ E + |f j| := calc
      _ = |2*f j| := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      _ = |2*f j - f k + f k| := by rw [sub_add_cancel]
      _ ≤ |2*f j - f k| + |f k| := abs_add_le _ _
      _ ≤ _ := add_le_add defect comp
    linarith
  intro i hi
  refine (largest i (mem_range.mpr (by omega))).trans ?_
  rcases le_total (2*j) N with le | ge
  · apply reduce (2*j) le
    rw [show 2*f j - f (2*j) = 2*S j - S (2*j) by unfold f; push_cast; ring]
    exact left j le
  · apply reduce (2*j-N) (by omega)
    rw [show 2*f j - f (2*j-N) = 2*S j - S N - S (2*j-N) by
      unfold f
      rw [Nat.cast_sub ge, endpoint]
      push_cast
      ring]
    exact right j ge bound

private lemma unit_bound (k : ℕ) : (a k : ℝ) / (k : ℝ)^2 ≤ 1 := by
  cases k with
  | zero => simp
  | succ k =>
    have h := card_filter_le (range k ×ˢ range k)
      (fun ij : ℕ × ℕ => ij.1 ≤ ij.2 ∧ a (ij.1+1) + a (ij.2+1) ≤ a (k+1))
    rw [card_product, card_range] at h
    have ha : a (k+1) ≤ (k+1)^2 := by
      nlinarith [OMA.R_oeis_a390642_R1.greedy_invariants.2 k]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast ha

/-- Compare the two halves of each even-length prefix. -/
def H1 : Prop :=
  let S := fun j : ℕ => ∑ i ∈ range j, (a i : ℝ) / (i : ℝ)^2
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, 2*j ≤ 2^k →
    |2*S j - S (2*j)| ≤ δ * (2:ℝ)^k

/-- Compare the two halves of each even-length suffix. -/
def H2 : Prop :=
  let S := fun j : ℕ => ∑ i ∈ range j, (a i : ℝ) / (i : ℝ)^2
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, 2^k ≤ 2*j → j ≤ 2^k →
    |2*S j - S (2^k) - S (2*j-2^k)| ≤ δ * (2:ℝ)^k

theorem main : H1 → H2 → OMA.R_oeis_a390642_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro left right
  let S := fun j : ℕ => ∑ i ∈ range j, (a i : ℝ) / (i : ℝ)^2
  dsimp only [OMA.R_oeis_a390642_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2]
  intro δ pos
  filter_upwards [left δ pos, right δ pos] with k hl hr
  let N : ℕ := 2^k
  have hp : (0:ℝ) < (N : ℕ) := by unfold N; positivity
  have lower : 0 ≤ S N := by unfold S; positivity
  have upper : S N ≤ (N : ℝ) := calc
    _ ≤ ∑ _i ∈ range N, (1:ℝ) := sum_le_sum (fun i _ => unit_bound i)
    _ = _ := by simp
  refine ⟨S N / N, div_nonneg lower hp.le, (div_le_iff₀ hp).mpr (by simpa using upper), ?_⟩
  exact midpoints S N _ _ (by rw [mul_div_cancel₀ _ hp.ne']) hl hr

end OMA.R_oeis_a390642_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
