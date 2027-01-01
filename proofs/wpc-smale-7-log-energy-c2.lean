import OMAStatements.S_wpc_smale_7_log_energy_c2
import Mathlib

namespace Smale7Aux

lemma symm_sum {N : ℕ} (f : Fin N → Fin N → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = 2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j
      + ∑ i, f i i := by
  have hsplit : ∀ i j, f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0)
      + (if i = j then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.mpr h.le]
  have e1 : ∑ i, ∑ j, f i j = ∑ i, ∑ j, (if i < j then f i j else 0)
      + ∑ i, ∑ j, (if j < i then f i j else 0) + ∑ i, ∑ j, (if i = j then f i j else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hsplit i j
  have e2 : ∑ i, ∑ j, (if j < i then f i j else 0) = ∑ i, ∑ j, (if i < j then f i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hf]
  have e3 : ∀ i, ∑ j, (if i = j then f i j else 0) = f i i := by
    intro i; simp
  rw [e1, e2]
  simp only [e3, Finset.sum_filter]
  ring

open OMA.S_wpc_smale_7_log_energy_c2

end Smale7Aux

open OMA.S_wpc_smale_7_log_energy_c2 in
theorem OMA.solution : type_of% @OMA.S_wpc_smale_7_log_energy_c2.main := by
  intro N hN x hx hnorm
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set a : ℝ := 2 * N / (N - 1) with ha
  have ha0 : 0 < a := by rw [ha]; apply div_pos <;> linarith
  -- sums over pairs
  set P := ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), dist (x i) (x j) ^ 2
  set M := ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), (1 : ℝ)
  have hM : (N : ℝ) ^ 2 = 2 * M + N := by
    have := Smale7Aux.symm_sum (N := N) (fun _ _ => (1 : ℝ)) (fun _ _ => rfl)
    have e : M = ∑ i : Fin N, (((Finset.univ.filter (fun j : Fin N => i < j)).card : ℕ) : ℝ) := by
      simp [M]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    rw [e, sq]; linarith
  have hP : P ≤ (N : ℝ) ^ 2 := by
    have h1 := Smale7Aux.symm_sum (N := N) (fun i j => dist (x i) (x j) ^ 2)
      (fun i j => by rw [dist_comm])
    simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero] at h1
    have h2 : ∑ i : Fin N, ∑ j : Fin N, dist (x i) (x j) ^ 2
        = 2 * N * N - 2 * ‖∑ i, x i‖ ^ 2 := by
      simp_rw [dist_eq_norm, norm_sub_sq_real, hnorm]
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    have : 0 ≤ ‖∑ i, x i‖ ^ 2 := sq_nonneg _
    nlinarith
  -- termwise bound
  have hterm : ∀ i j : Fin N, i < j →
      -(1 / (2 * a)) * dist (x i) (x j) ^ 2 + (1 - Real.log a) / 2
        ≤ -Real.log (dist (x i) (x j)) := by
    intro i j hij
    have hd : 0 < dist (x i) (x j) := dist_pos.mpr (hx.ne hij.ne)
    have h1 : Real.log (dist (x i) (x j) ^ 2 / a) ≤ dist (x i) (x j) ^ 2 / a - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) ha0.ne', Real.log_pow] at h1
    have : dist (x i) (x j) ^ 2 / a = (1 / (2 * a)) * dist (x i) (x j) ^ 2 * 2 := by
      field_simp
    push_cast at h1
    nlinarith
  have hsum : -(1 / (2 * a)) * P + (1 - Real.log a) / 2 * M ≤ logEnergy x := by
    unfold logEnergy
    simp only [P, M, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    have := hterm i j (Finset.mem_filter.mp hj).2
    linarith
  have hM' : M = (N : ℝ) * (N - 1) / 2 := by linarith
  have hPa : (1 / (2 * a)) * P ≤ (1 / (2 * a)) * (N : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hP (by positivity)
  have hNa : (1 / (2 * a)) * (N : ℝ) ^ 2 = (N : ℝ) * (N - 1) / 4 := by
    rw [ha]; field_simp; ring
  rw [hM'] at hsum
  nlinarith
