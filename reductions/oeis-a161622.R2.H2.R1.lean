import OMAReductions.R_oeis_a161622_R2

namespace OMA.R_oeis_a161622_R2_H2_R1

open Finset Filter

/-- Four distinct primes have positive sign if an even number come from
the first block. All terms with repeated primes can be absorbed using
a quadratic error and half of the fourth power on the left. -/
def H1 : Prop :=
  let Q := fun x y : ℕ => (x.choose 4 : ℝ) + y.choose 4 +
      (x.choose 2 : ℝ) * y.choose 2 - (x.choose 3 : ℝ) * y - (x : ℝ) * y.choose 3
  ∀ x y : ℕ, ((x : ℝ) - y)^4 ≤ 48 * Q x y + 42 * ((x : ℝ) + y)^2

/-- A global prime counting upper bound suffices for the quadratic error. -/
def H2 : Prop :=
  let d := fun i : ℕ => Nat.primeCounting ((i+1)^2) - Nat.primeCounting (i^2)
  ∀ᶠ N : ℕ in atTop, 84 * (∑ i ∈ range (N+1),
    ((d i : ℝ) + d (i+1))^2) ≤ (N : ℝ)^3

/-- Only a one-sided estimate for signed sets of four distinct primes remains. -/
def H3 : Prop :=
  let d := fun i : ℕ => Nat.primeCounting ((i+1)^2) - Nat.primeCounting (i^2)
  let Q := fun x y : ℕ => (x.choose 4 : ℝ) + y.choose 4 +
      (x.choose 2 : ℝ) * y.choose 2 - (x.choose 3 : ℝ) * y - (x : ℝ) * y.choose 3
  ∀ᶠ N : ℕ in atTop, 96 * (∑ i ∈ range (N+1), Q (d i) (d (i+1))) ≤ (N : ℝ)^3

theorem main : H1 → H2 → H3 → OMA.R_oeis_a161622_R2.H2 := by
  intro point diag distinct
  let d := fun i : ℕ => Nat.primeCounting ((i+1)^2) - Nat.primeCounting (i^2)
  let Q := fun x y : ℕ => (x.choose 4 : ℝ) + y.choose 4 +
      (x.choose 2 : ℝ) * y.choose 2 - (x.choose 3 : ℝ) * y - (x : ℝ) * y.choose 3
  unfold H2 at diag
  unfold H3 at distinct
  unfold OMA.R_oeis_a161622_R2.H2
  filter_upwards [diag, distinct] with N hd hq
  change 84 * (∑ i ∈ range (N+1), ((d i : ℝ) + d (i+1))^2) ≤ (N : ℝ)^3 at hd
  change 96 * (∑ i ∈ range (N+1), Q (d i) (d (i+1))) ≤ (N : ℝ)^3 at hq
  change (∑ i ∈ range (N+1), ((d i : ℝ) - d (i+1))^4) ≤ (N : ℝ)^3
  have h : (∑ i ∈ range (N+1), ((d i : ℝ) - d (i+1))^4) ≤
      ∑ i ∈ range (N+1), (48 * Q (d i) (d (i+1)) +
        42 * ((d i : ℝ) + d (i+1))^2) := sum_le_sum fun i _ => point _ _
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  linarith

end OMA.R_oeis_a161622_R2_H2_R1
