import OMAReductions.R_oeis_a379153_R2_H2_R1
import Mathlib

open Finset OMA.S_oeis_a379153 OMA.R_oeis_a379153_R2

theorem OMA.solution : OMA.R_oeis_a379153_R2_H2_R1.H1 := by
  intro n hn
  let D := Nat.digits 2 (apery n)
  let w := fun j : Fin (D.length + 1) =>
    if h : j.val < D.length then 2 * (D.get ⟨j.val, h⟩ : ℝ) - 1 else 0
  change (D.length : ℝ) + 1 ≤ 10*n ∧ (∀ j, (w j)^2 ≤ 1) ∧
    ∑ j, w j = 2 * (D.sum : ℝ) - D.length
  refine ⟨?_, ?_, ?_⟩
  · have hA : apery n ≠ 0 := by
      intro hz
      have h := (bounds n).2
      rw [hz, Nat.cast_zero, mul_zero] at h
      exact (not_lt.mpr h) (by positivity)
    have hroot : Real.sqrt 2 + 1 ≤ (2 : ℝ)^2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hb : (apery n : ℝ) ≤ (2 : ℝ)^(8*n) := by
      refine (bounds n).1.trans ?_
      rw [show 8*n = 2*n*4 by ring, pow_mul, pow_mul]
      gcongr
    have hnat : apery n ≤ 2^(8*n) := by exact_mod_cast hb
    have hu : apery n < 2^(8*n+1) :=
      lt_of_le_of_lt hnat (pow_lt_pow_right₀ (by decide) (by omega))
    have hl : D.length + 1 ≤ 10*n := by
      dsimp only [D]
      rw [Nat.length_digits _ _ (by decide) hA]
      have := Nat.log_lt_of_lt_pow hA hu
      omega
    exact_mod_cast hl
  · intro j
    dsimp only [w]
    split
    next h =>
      have hd : D.get ⟨j.val,h⟩ < 2 :=
        Nat.digits_lt_base (by decide) (List.get_mem D _)
      rcases (show D.get ⟨j.val,h⟩ = 0 ∨ D.get ⟨j.val,h⟩ = 1 by omega) with h0 | h1
      · rw [h0]
        norm_num
      · rw [h1]
        norm_num
    next => norm_num
  · have hsum : (∑ i : Fin D.length, (D.get i : ℝ)) = D.sum := by
      have h : (∑ i : Fin D.length, D.get i) = D.sum := by
        rw [← List.sum_ofFn, List.ofFn_get]
      exact_mod_cast h
    have hcast (i : Fin D.length) : w i.castSucc = 2 * (D.get i : ℝ) - 1 := by
      simp [w, i.isLt]
    rw [Fin.sum_univ_castSucc]
    simp only [hcast, sum_sub_distrib, ← mul_sum, hsum]
    simp [w]
