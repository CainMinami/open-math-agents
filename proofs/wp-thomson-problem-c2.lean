import OMAStatements.S_wp_thomson_problem_c2
import Mathlib

namespace Thom
open OMA.S_wp_thomson_problem_c2 Finset

noncomputable def T {N : ℕ} (g : Fin N → Fin N → ℝ) : ℝ := ∑ i, ∑ j, if i < j then g i j else 0

lemma sym {N : ℕ} (g : Fin N → Fin N → ℝ) (hg : ∀ i j, g i j = g j i) :
    2 * T g + ∑ i, g i i = ∑ i, ∑ j, g i j := by
  have h1 : ∀ i j, g i j = (if i < j then g i j else 0) + (if j < i then g i j else 0) +
      (if i = j then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.2 h.le]
  have h2 : ∑ i, ∑ j, (if j < i then g i j else 0) = T g := by
    rw [Finset.sum_comm]
    unfold T
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    rw [hg]
  have h3 : ∑ i, ∑ j, (if i = j then g i j else 0) = ∑ i, g i i := by
    refine sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_ite_eq]
    simp
  calc 2 * T g + ∑ i, g i i = T g + ∑ i, ∑ j, (if j < i then g i j else 0) +
        ∑ i, ∑ j, (if i = j then g i j else 0) := by rw [h2, h3]; ring
    _ = ∑ i, ∑ j, g i j := by
        unfold T
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl (fun i _ => ?_)
        rw [← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl (fun j _ => (h1 i j).symm)

lemma T_eq {N : ℕ} (g : Fin N → Fin N → ℝ) :
    T g = ∑ p ∈ (univ ×ˢ univ).filter (fun p : Fin N × Fin N => p.1 < p.2), g p.1 p.2 := by
  rw [sum_filter, sum_product]
  rfl

end Thom

open Thom OMA.S_wp_thomson_problem_c2 Finset in
theorem OMA.solution : type_of% @OMA.S_wp_thomson_problem_c2.main := by
  intro N x ⟨hinj, hx⟩
  set P := (univ ×ˢ univ).filter (fun p : Fin N × Fin N => p.1 < p.2)
  set d : Fin N → Fin N → ℝ := fun i j => dist (x i) (x j)
  have hdpos : ∀ p ∈ P, 0 < d p.1 p.2 := by
    intro p hp
    simp only [P, mem_filter] at hp
    exact dist_pos.2 (hinj.ne hp.2.ne)
  have hE : energy x = ∑ p ∈ P, 1 / d p.1 p.2 := T_eq (fun i j => 1 / d i j)
  -- number of pairs
  have hM : (P.card : ℝ) = (N : ℝ) * (N - 1) / 2 := by
    have := sym (N := N) (fun _ _ => (1 : ℝ)) (fun _ _ => rfl)
    rw [T_eq] at this
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    linarith
  -- sum of squared distances
  have hS2 : ∑ p ∈ P, d p.1 p.2 ^ 2 ≤ (N : ℝ) ^ 2 := by
    have h := sym (fun i j => d i j ^ 2) (fun i j => by simp only [d]; rw [dist_comm])
    rw [T_eq] at h
    have hfull : ∑ i, ∑ j, d i j ^ 2 = 2 * (N : ℝ) ^ 2 - 2 * ‖∑ i, x i‖ ^ 2 := by
      have e : ∀ i j, d i j ^ 2 = 2 - 2 * inner ℝ (x i) (x j) := by
        intro i j
        simp only [d, dist_eq_norm]
        rw [norm_sub_sq_real, hx i, hx j]
        ring
      simp only [e, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [inner_sum]
      ring
    simp only [d, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_const_zero, add_zero] at h
    simp only [d] at hfull ⊢
    nlinarith [sq_nonneg ‖∑ i, x i‖]
  set M : ℝ := (P.card : ℝ)
  set S1 := ∑ p ∈ P, d p.1 p.2
  set E := energy x
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact sum_nonneg (fun p hp => (one_div_pos.2 (hdpos p hp)).le)
  have c1 : M ^ 2 ≤ S1 * E := by
    have := sum_mul_sq_le_sq_mul_sq P (fun p => Real.sqrt (d p.1 p.2))
      (fun p => 1 / Real.sqrt (d p.1 p.2))
    have e1 : ∑ p ∈ P, Real.sqrt (d p.1 p.2) * (1 / Real.sqrt (d p.1 p.2)) = M := by
      rw [sum_congr rfl (fun p hp => by
        rw [mul_one_div_cancel (Real.sqrt_pos.2 (hdpos p hp)).ne']), sum_const, nsmul_eq_mul,
        mul_one]
    have e2 : ∑ p ∈ P, Real.sqrt (d p.1 p.2) ^ 2 = S1 :=
      sum_congr rfl (fun p hp => Real.sq_sqrt (hdpos p hp).le)
    have e3 : ∑ p ∈ P, (1 / Real.sqrt (d p.1 p.2)) ^ 2 = E := by
      rw [hE]
      refine sum_congr rfl (fun p hp => ?_)
      rw [div_pow, Real.sq_sqrt (hdpos p hp).le, one_pow]
    rwa [e1, e2, e3] at this
  have c2 : S1 ^ 2 ≤ M * (N : ℝ) ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℝ)) (fun p => d p.1 p.2)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at this
    calc S1 ^ 2 ≤ _ := this
      _ ≤ M * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hS2 (by positivity)
  have hM0 : 0 ≤ M := by positivity
  have hS1 : 0 ≤ S1 := sum_nonneg (fun p hp => (hdpos p hp).le)
  have key : M ^ 3 ≤ ((N : ℝ) * E) ^ 2 := by
    rcases hM0.eq_or_lt with h | h
    · rw [← h]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
    · have h4 : M ^ 4 ≤ M * (N : ℝ) ^ 2 * E ^ 2 := by
        calc M ^ 4 = (M ^ 2) ^ 2 := by ring
          _ ≤ (S1 * E) ^ 2 := pow_le_pow_left₀ (by positivity) c1 2
          _ = S1 ^ 2 * E ^ 2 := by ring
          _ ≤ M * (N : ℝ) ^ 2 * E ^ 2 := mul_le_mul_of_nonneg_right c2 (by positivity)
      have : M * M ^ 3 ≤ M * (((N : ℝ) * E) ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left this h
  rw [← hM]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simpa using hE0
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hNr, mul_comm E]
    have hsq : (M * Real.sqrt M) ^ 2 = M ^ 3 := by
      rw [mul_pow, Real.sq_sqrt hM0]; ring
    rw [← hsq] at key
    exact (pow_le_pow_iff_left₀ (mul_nonneg hM0 (Real.sqrt_nonneg M))
      (mul_nonneg hNr.le hE0) two_ne_zero).1 key
