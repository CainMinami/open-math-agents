import OMAStatements.S_mo_441480_c2
import Mathlib

open Complex OMA.S_mo_441480_c2

namespace W3aMo441480

theorem z5 : ζ ^ 5 = 1 := by
  rw [ζ, ← Complex.exp_nat_mul]
  have : ((5 : ℕ) : ℂ) * (((2 * Real.pi / 5 : ℝ) : ℂ) * I) = 2 * Real.pi * I := by
    push_cast
    ring
  rw [this, Complex.exp_two_pi_mul_I]

theorem nsq : normSq ζ = 1 := by
  rw [Complex.normSq_eq_norm_sq, ζ, Complex.norm_exp_ofReal_mul_I, one_pow]

theorem zconj : starRingEnd ℂ ζ = ζ ^ 4 := by
  have h1 : ζ * starRingEnd ℂ ζ = 1 := by
    rw [Complex.mul_conj, nsq, Complex.ofReal_one]
  calc starRingEnd ℂ ζ = (ζ * starRingEnd ℂ ζ) * ζ ^ 4 - starRingEnd ℂ ζ * (ζ ^ 5 - 1) := by ring
    _ = ζ ^ 4 := by rw [h1, z5]; ring

theorem zsum : ζ ^ 2 + ζ ^ 3 = -(Real.goldenRatio : ℂ) := by
  have hc : starRingEnd ℂ (ζ ^ 2) = ζ ^ 3 := by
    rw [map_pow, zconj]
    calc (ζ ^ 4) ^ 2 = ζ ^ 3 * ζ ^ 5 := by ring
      _ = ζ ^ 3 := by rw [z5, mul_one]
  have hre : (ζ ^ 2).re = Real.cos (4 * Real.pi / 5) := by
    rw [ζ, ← Complex.exp_nat_mul]
    have : ((2 : ℕ) : ℂ) * (((2 * Real.pi / 5 : ℝ) : ℂ) * I) =
        (((4 * Real.pi / 5 : ℝ)) : ℂ) * I := by
      push_cast
      ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  have hcos : Real.cos (4 * Real.pi / 5) = -((1 + √5) / 4) := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_five]
  rw [← hc, Complex.add_conj, hre, hcos, Real.goldenRatio]
  push_cast
  ring

theorem zne : ζ ≠ 1 := by
  intro h
  have h2 := zsum
  rw [h] at h2
  have h3 := congrArg Complex.re h2
  simp at h3
  have := Real.sqrt_nonneg 5
  linarith

theorem hsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
  have h : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = 0 := by
    have := z5
    linear_combination this
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (sub_eq_zero.mp h) zne
  · exact h

theorem gsq : (Real.goldenRatio : ℂ) ^ 2 = Real.goldenRatio + 1 := by
  rw [← Complex.ofReal_pow, Real.goldenRatio_sq, Complex.ofReal_add, Complex.ofReal_one]

theorem nsq_one_add : normSq (1 + ζ) = Real.goldenRatio ^ 2 := by
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj, map_add, map_one, zconj, Complex.ofReal_pow]
  linear_combination z5 + hsum - zsum - gsq

/-- Norms of elements of `CE` are even powers of the golden ratio. -/
theorem norm_even (u : ℂˣ) (hu : u ∈ CE) :
    ∃ k : ℤ, normSq (u : ℂ) = Real.goldenRatio ^ (2 * k) := by
  have hne : (1 : ℂ) - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm zne)
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    rcases hu with h | h | ⟨a, ha, h⟩
    · exact ⟨0, by rw [h]; simp⟩
    · exact ⟨0, by rw [h, nsq]; simp⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · have hv : (u : ℂ) = 1 + ζ :=
          mul_right_cancel₀ hne (by rw [h]; ring)
        exact ⟨1, by rw [hv, nsq_one_add, show (2 : ℤ) * 1 = ((2 : ℕ) : ℤ) by norm_num,
          zpow_natCast]⟩
      · have hv : (u : ℂ) = -1 * ζ ^ 3 * (1 + ζ) := by
          apply mul_right_cancel₀ hne
          rw [h]
          linear_combination - z5
        refine ⟨1, ?_⟩
        rw [hv, map_mul, map_mul, map_pow, nsq, nsq_one_add, Complex.normSq_neg,
          Complex.normSq_one, show (2 : ℤ) * 1 = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast]
        ring
      · have hv : (u : ℂ) = -1 * ζ ^ 4 := by
          apply mul_right_cancel₀ hne
          rw [h]
          linear_combination - z5
        refine ⟨0, ?_⟩
        rw [hv, map_mul, map_pow, nsq, Complex.normSq_neg, Complex.normSq_one, mul_zero,
          zpow_zero]
        ring
  | one => exact ⟨0, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    refine ⟨k + l, ?_⟩
    rw [Units.val_mul, map_mul, hk, hl, mul_add,
      zpow_add₀ Real.goldenRatio_ne_zero]
  | inv x _ hx =>
    obtain ⟨k, hk⟩ := hx
    refine ⟨-k, ?_⟩
    rw [Units.val_inv_eq_inv_val, map_inv₀, hk, mul_neg, zpow_neg]

end W3aMo441480

theorem OMA.solution : type_of% @OMA.S_mo_441480_c2.main := by
  have hz0 : ζ ≠ 0 := fun h => by
    have := W3aMo441480.nsq
    rw [h, map_zero] at this
    exact zero_ne_one this
  have h1 : (1 : ℂ) + ζ ≠ 0 := by
    intro h
    have : ζ = -1 := by linear_combination h
    have h5 := W3aMo441480.z5
    rw [this] at h5
    norm_num at h5
  have hne : (1 : ℂ) - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm W3aMo441480.zne)
  have hz : Units.mk0 ζ hz0 ∈ CE := Subgroup.subset_closure (Or.inr (Or.inl rfl))
  have hm : (-1 : ℂˣ) ∈ CE := Subgroup.subset_closure (Or.inl (by simp))
  have hx : Units.mk0 (1 + ζ) h1 ∈ CE :=
    Subgroup.subset_closure (Or.inr (Or.inr ⟨2, by simp, by simp; ring⟩))
  refine ⟨⟨-1 * Units.mk0 ζ hz0 ^ 2 * Units.mk0 (1 + ζ) h1,
    CE.mul_mem (CE.mul_mem hm (CE.pow_mem hz 2)) hx, ?_⟩, ?_, ?_⟩
  · simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_neg,
      Units.val_one]
    linear_combination - W3aMo441480.zsum
  · intro u hu
    obtain ⟨k, hk⟩ := W3aMo441480.norm_even u hu
    exact ⟨k, by rw [Complex.mul_conj, hk]⟩
  · intro u hu m hm heq
    obtain ⟨k, hk⟩ := W3aMo441480.norm_even u hu
    rw [Complex.mul_conj, Complex.ofReal_inj, hk] at heq
    have := zpow_right_injective₀ Real.goldenRatio_pos (ne_of_gt Real.one_lt_goldenRatio) heq
    obtain ⟨j, hj⟩ := hm
    omega
