import OMAStatements.S_arxiv_2609_01496_c2
import Mathlib

namespace OMA.P_arxiv_2609_01496_c2

open OMA.S_arxiv_2609_01496_c2

theorem cos_sum_eq_zero (n t : ℕ) (ht0 : 0 < t) (htn : t < n) :
    ∑ m ∈ Finset.range n, Real.cos (2 * Real.pi * t * m / n) = 0 := by
  have hn : n ≠ 0 := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hζ := Complex.isPrimitiveRoot_exp n hn
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) with hζdef
  have hz1 : ζ ^ t ≠ 1 := hζ.pow_ne_one_of_pos_of_lt ht0.ne' htn
  have hzn : (ζ ^ t) ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hsum : ∑ m ∈ Finset.range n, (ζ ^ t) ^ m = 0 := by
    rw [geom_sum_eq hz1, hzn]
    simp
  have hre : ∀ m : ℕ, ((ζ ^ t) ^ m).re = Real.cos (2 * Real.pi * t * m / n) := by
    intro m
    have h1 : (ζ ^ t) ^ m = Complex.exp (((2 * Real.pi * t * m / n : ℝ) : ℂ) * Complex.I) := by
      rw [hζdef, ← pow_mul, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    rw [h1, Complex.exp_ofReal_mul_I_re]
  have h2 : ∑ m ∈ Finset.range n, ((ζ ^ t) ^ m).re = 0 := by
    rw [← Complex.re_sum, hsum, Complex.zero_re]
  rw [← h2]
  exact Finset.sum_congr rfl fun m _ => (hre m).symm

theorem sin_sq_sum (k j : ℕ) (hj : j ≤ k) :
    ∑ i ∈ Finset.range (k + 1),
        Real.sin (Real.pi * (i + 1) * (j + 1) / (k + 2)) ^ 2 = ((k : ℝ) + 2) / 2 := by
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hcos : ∑ i ∈ Finset.range (k + 1),
      Real.cos (2 * Real.pi * ((j : ℝ) + 1) * ((i : ℕ) + 1) / (k + 2)) = -1 := by
    have hfull := cos_sum_eq_zero (k + 2) (j + 1) (Nat.succ_pos j) (by omega)
    rw [Finset.sum_range_succ' (fun m => Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ)
      * ((m : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ))) (k + 1)] at hfull
    push_cast at hfull ⊢
    simp only [mul_zero, zero_div, Real.cos_zero] at hfull
    linarith [hfull]
  calc ∑ i ∈ Finset.range (k + 1), Real.sin (Real.pi * (i + 1) * (j + 1) / (k + 2)) ^ 2
      = ∑ i ∈ Finset.range (k + 1),
          (1 / 2 - Real.cos (2 * Real.pi * ((j : ℝ) + 1) * ((i : ℕ) + 1) / (k + 2)) / 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.sin_sq_eq_half_sub]
        have h3 : 2 * (Real.pi * ((i : ℝ) + 1) * (j + 1) / (k + 2))
            = 2 * Real.pi * ((j : ℝ) + 1) * (i + 1) / (k + 2) := by ring
        rw [h3]
    _ = ((k : ℝ) + 2) / 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.sum_div, hcos]
        simp only [Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

end OMA.P_arxiv_2609_01496_c2

open OMA.P_arxiv_2609_01496_c2 OMA.S_arxiv_2609_01496_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_01496_c2.main := by
  intro k
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have h : Real.pi * ((i.val : ℝ) + 1) * ((j.val : ℝ) + 1) / (k + 2)
        = Real.pi * ((j.val : ℝ) + 1) * ((i.val : ℝ) + 1) / (k + 2) := by ring
    simp only [sMat, h]
  · intro i j
    simp [sCol, sMat]
  · intro j
    constructor
    · simp [sCol]
    · have harg : Real.pi * ((((k : ℤ) + 1 : ℤ) : ℝ) + 1) * ((j.val : ℝ) + 1) / (k + 2)
          = ((j.val + 1 : ℕ) : ℝ) * Real.pi := by
        push_cast
        field_simp
        ring
      simp only [sCol, harg, Real.sin_nat_mul_pi, mul_zero]
  · intro j i
    have h1 : Real.pi * (((i - 1 : ℤ) : ℝ) + 1) * ((j.val : ℝ) + 1) / (k + 2)
        = Real.pi * ((i : ℝ) + 1) * ((j.val : ℝ) + 1) / (k + 2)
          - Real.pi * ((j.val : ℝ) + 1) / (k + 2) := by
      push_cast
      field_simp
      ring
    have h2 : Real.pi * (((i + 1 : ℤ) : ℝ) + 1) * ((j.val : ℝ) + 1) / (k + 2)
        = Real.pi * ((i : ℝ) + 1) * ((j.val : ℝ) + 1) / (k + 2)
          + Real.pi * ((j.val : ℝ) + 1) / (k + 2) := by
      push_cast
      field_simp
    simp only [sCol, h1, h2, Real.sin_sub, Real.sin_add]
    ring
  · intro j
    have hsq : Real.sqrt (2 / ((k : ℝ) + 2)) ^ 2 = 2 / ((k : ℝ) + 2) :=
      Real.sq_sqrt (by positivity)
    have hfun : ∀ i : Fin (k + 1), sMat k i j ^ 2
        = (2 / ((k : ℝ) + 2))
          * Real.sin (Real.pi * ((i.val : ℝ) + 1) * ((j.val : ℝ) + 1) / (k + 2)) ^ 2 := by
      intro i
      simp only [sMat, mul_pow, hsq]
    rw [Finset.sum_congr rfl (fun i _ => hfun i), ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range
        (fun m => Real.sin (Real.pi * ((m : ℝ) + 1) * ((j.val : ℝ) + 1) / (k + 2)) ^ 2) (k + 1),
      sin_sq_sum k j.val (Nat.lt_succ_iff.1 j.isLt)]
    field_simp
