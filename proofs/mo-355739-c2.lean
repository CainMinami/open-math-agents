import OMAStatements.S_mo_355739_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_355739_c2
open Finset

private lemma bound {n : ℕ} (U : Mat n) (hu : pair U U ≤ 1) (v : Fin n → ℝ) :
    -(∑ i, v i ^ 2) ≤ pair U (outer v) ∧ pair U (outer v) ≤ ∑ i, v i ^ 2 := by
  let q := pair U (outer v)
  let r := ∑ i, v i ^ 2
  have hr : 0 ≤ r := sum_nonneg fun _ _ => sq_nonneg _
  have h : 0 ≤ r ^ 2 - 2 * q * pair U (outer v) + q ^ 2 * pair U U := by
    calc
      0 ≤ ∑ i, ∑ j, (v i * v j - q * U i j) ^ 2 :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
      _ = _ := by
        unfold r pair outer
        rw [sq, sum_mul_sum]
        simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        ring
  change 0 ≤ r ^ 2 - 2 * q * q + q ^ 2 * pair U U at h
  have hq : q ^ 2 ≤ r ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg q)]
  change -r ≤ q ∧ q ≤ r
  constructor <;> nlinarith

private lemma scale_pair {n : ℕ} (u : ℝ) (A H : Mat n) :
    pair (fun i j => u * A i j) H = u * pair A H := by
  simp only [pair, mul_sum, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_355739_c2.main := by
  intro n a b A H s ha hab hA hE hH hs hs2
  let U : Mat n := fun i j => s⁻¹ * H i j
  have uu : pair U U ≤ 1 := by
    have e : pair U U = (s⁻¹)^2 * pair H H := by
      unfold U pair
      simp only [mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    rw [e, ← hs2, ← mul_pow]
    by_cases h : s = 0
    · simp [h]
    · simp [h]
  have uh : pair U H = s := by
    rw [show U = (fun i j => s⁻¹ * H i j) from rfl, scale_pair, ← hs2, sq]
    by_cases h : s = 0
    · simp [h]
    · rw [← mul_assoc, inv_mul_cancel₀ h, one_mul]
  let B : Mat n := fun i j => A i j + a / 2 * U i j
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i j
    simp only [B, U, hA i j, hH i j]
  · intro v
    have e : pair B (outer v) = pair A (outer v) + a / 2 * pair U (outer v) := by
      simp only [B, pair, add_mul, mul_assoc, sum_add_distrib, mul_sum]
    rw [e]
    obtain ⟨lo, hi⟩ := hE v
    obtain ⟨l, u⟩ := bound U uu v
    have hn : 0 ≤ ∑ i, v i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left l ha.le]
    · nlinarith [mul_le_mul_of_nonneg_left u ha.le, mul_le_mul_of_nonneg_right hab hn]
  · simp only [B, add_sub_cancel_left]
    rw [scale_pair, uh]
