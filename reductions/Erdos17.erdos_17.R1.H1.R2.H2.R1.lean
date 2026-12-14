import OMAReductions.R_Erdos17_erdos_17_R1_H1_R2
import Mathlib

/-!
# Finite Fourier detection of signed index differences

Shift both index sets into a common interval shorter than the period.
If they are disjoint, geometric cancellation kills their full correlation.
Thus a major arc lower bound only needs a one-sided minor arc estimate.
-/

namespace OMA.R_Erdos17_erdos_17_R1_H1_R2_H2_R1

open Finset
open scoped Classical

private lemma cancel {N x y : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z N)
    (hx : x < N) (hy : y < N) (h : x ≠ y) :
    ∑ j ∈ range N, (z^x / z^y)^j = 0 := by
  have hn : z^x / z^y ≠ 1 := by
    intro he
    exact h (hz.pow_inj hx hy ((div_eq_one_iff_eq (pow_ne_zero y
      (hz.ne_zero (by omega)))).mp he))
  have eq := geom_sum_mul (z^x / z^y) N
  rw [div_pow, pow_right_comm z x N, pow_right_comm z y N, hz.pow_eq_one,
    one_pow, one_pow, div_one, sub_self] at eq
  exact (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr hn)

/-- Positive main term on frequencies close to small-denominator rationals. -/
def H1 : Prop := ∀ t : ℤ, ∀ M : ℕ, ∃ m ≥ M,
  let X : ℕ := 2^m
  let N := 4*X+1
  let z := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  let A := (range X).filter fun a => (6*a+5).Prime
  let B := (range X).filter fun b => (6*b+1).Prime
  let F := fun j : ℕ => ∑ a ∈ A, ∑ b ∈ B, (z^(a+(-t).toNat) / z^(b+t.toNat))^j
  let arc := fun j : ℕ => ∃ q : ℕ, 1 ≤ q ∧ q ≤ m ∧ ∃ r : ℕ, Nat.dist (j*q) (r*N) ≤ m
  (X : ℝ)^2 < (m : ℝ)^2 * (∑ j ∈ range N with arc j, F j).re

/-- The complementary frequencies cannot cancel the entire main term. -/
def H2 : Prop := ∀ t : ℤ, ∃ M : ℕ, ∀ m ≥ M,
  let X : ℕ := 2^m
  let N := 4*X+1
  let z := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  let A := (range X).filter fun a => (6*a+5).Prime
  let B := (range X).filter fun b => (6*b+1).Prime
  let F := fun j : ℕ => ∑ a ∈ A, ∑ b ∈ B, (z^(a+(-t).toNat) / z^(b+t.toNat))^j
  let arc := fun j : ℕ => ∃ q : ℕ, 1 ≤ q ∧ q ≤ m ∧ ∃ r : ℕ, Nat.dist (j*q) (r*N) ≤ m
  (0 : ℝ) - (X : ℝ)^2 ≤ (m : ℝ)^2 * (∑ j ∈ range N with ¬ arc j, F j).re

theorem main : H1 → H2 → OMA.R_Erdos17_erdos_17_R1_H1_R2.H2 := by
  intro major minor t _
  obtain ⟨M, hm⟩ := minor t
  obtain ⟨m, h, big⟩ := major t (max M t.natAbs)
  let X : ℕ := 2^m
  let N := 4*X+1
  let z := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  let A := (range X).filter fun a => (6*a+5).Prime
  let B := (range X).filter fun b => (6*b+1).Prime
  let F := fun j : ℕ => ∑ a ∈ A, ∑ b ∈ B, (z^(a+(-t).toNat) / z^(b+t.toNat))^j
  let arc := fun j : ℕ => ∃ q : ℕ, 1 ≤ q ∧ q ≤ m ∧ ∃ r : ℕ, Nat.dist (j*q) (r*N) ≤ m
  have small : (0 : ℝ) - (X : ℝ)^2 ≤ (m : ℝ)^2 * (∑ j ∈ range N with ¬ arc j, F j).re :=
    hm m (by omega)
  change (X : ℝ)^2 < (m : ℝ)^2 * (∑ j ∈ range N with arc j, F j).re at big
  have ht : t.natAbs < X := lt_of_le_of_lt (by omega : t.natAbs ≤ m) Nat.lt_two_pow_self
  have hz : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N (by unfold N; omega)
  by_contra bad
  have zero : ∑ j ∈ range N, F j = 0 := by
    unfold F
    rw [sum_comm]
    apply sum_eq_zero
    intro a ha
    rw [sum_comm]
    apply sum_eq_zero
    intro b hb
    obtain ⟨ha, pa⟩ := mem_filter.mp ha
    obtain ⟨hb, pb⟩ := mem_filter.mp hb
    have ax := mem_range.mp ha
    have bx := mem_range.mp hb
    apply cancel hz (by unfold N; omega) (by unfold N; omega)
    exact fun eq => bad ⟨a, b, pa, pb, by omega⟩
  rw [← sum_filter_add_sum_filter_not (range N) arc F] at zero
  have e := congrArg Complex.re zero
  rw [Complex.add_re, Complex.zero_re] at e
  rw [show (∑ j ∈ range N with arc j, F j).re =
    -(∑ j ∈ range N with ¬ arc j, F j).re from eq_neg_of_add_eq_zero_left e, mul_neg] at big
  linarith

end OMA.R_Erdos17_erdos_17_R1_H1_R2_H2_R1
