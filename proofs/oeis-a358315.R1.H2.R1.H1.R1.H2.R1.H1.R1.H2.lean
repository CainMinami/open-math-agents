import OMAReductions.R_oeis_a358315_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
At a count m at least T+r the contribution satisfies
T * choose(m,r) ≤ m^d. This estimate is uniform in the finite
sample and still holds for an empty sample with division by zero.
-/

open Finset Filter Topology

private def part (r T n : ℕ) : ℝ :=
  ∑ k ∈ range T, if n = k+r then ((k+r).choose r:ℝ) else 0

private theorem single_bound {r d : ℕ} (hr : r < d) (T n : ℕ) :
    0 ≤ (n.choose r:ℝ) - part r T n ∧
    T * ((n.choose r:ℝ) - part r T n) ≤ (n:ℝ)^d := by
  by_cases sm : n < r
  · have z : part r T n = 0 := by
      apply sum_eq_zero
      intro k _
      exact if_neg (by omega)
    rw [z,Nat.choose_eq_zero_of_lt sm]
    simp only [Nat.cast_zero,sub_zero,mul_zero,le_refl,true_and]
    positivity
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (not_lt.mp sm)
  rw [Nat.add_comm] at eq
  subst n
  by_cases lt : k < T
  · have exactSum : part r T (k+r) = ((k+r).choose r:ℝ) := by
      unfold part
      rw [sum_eq_single_of_mem k (mem_range.mpr lt)]
      · simp
      · intro i _ ne
        exact if_neg (by omega)
    rw [exactSum,sub_self,mul_zero]
    exact ⟨le_rfl,by positivity⟩
  · have z : part r T (k+r) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      exact if_neg (by omega)
    rw [z,sub_zero]
    refine ⟨by positivity,?_⟩
    have h : T * (k+r).choose r ≤ (k+r)^d := by
      by_cases p : 0 < k+r
      · calc
          _ ≤ (k+r)*(k+r)^r := Nat.mul_le_mul (by omega) (Nat.choose_le_pow _ _)
          _ = (k+r)^(r+1) := by rw [pow_succ,mul_comm]
          _ ≤ (k+r)^d := Nat.pow_le_pow_right p hr
      · rw [show T = 0 by omega,zero_mul]
        exact Nat.zero_le _
    exact_mod_cast h

private noncomputable def approxM (A : Finset ℕ) (f : ℕ → ℕ) (r T : ℕ) : ℝ :=
  ∑ k ∈ range T, ((k+r).choose r:ℝ) *
    (((A.filter (fun p => f p = k+r)).card:ℝ) / A.card)

private theorem group_by_count (A : Finset ℕ) (f : ℕ → ℕ) (r T : ℕ) :
    approxM A f r T = (∑ p ∈ A, part r T (f p)) / A.card := by
  unfold approxM part
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro k _
  rw [← mul_div_assoc,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

private theorem truncation {r d : ℕ} (hr : r < d) {T : ℕ} (ht : 0 < T)
    (A : Finset ℕ) (f : ℕ → ℕ) {C : ℝ} (cap : (∑ p ∈ A, (f p:ℝ)^d) / A.card ≤ C) :
    dist ((∑ p ∈ A, ((f p).choose r:ℝ)) / (A.card:ℝ)) (approxM A f r T) ≤ C / T := by
  rw [Real.dist_eq,group_by_count,← sub_div,← sum_sub_distrib]
  have low : 0 ≤ ∑ p ∈ A, (((f p).choose r:ℝ) - part r T (f p)) :=
    sum_nonneg fun p _ => (single_bound hr T (f p)).1
  rw [abs_of_nonneg (div_nonneg low (by positivity))]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < T)).mpr
  rw [mul_comm,← mul_div_assoc,mul_sum]
  exact (div_le_div_of_nonneg_right (sum_le_sum (fun p _ =>
    (single_bound hr T (f p)).2)) (by positivity)).trans cap

theorem OMA.solution : OMA.R_oeis_a358315_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro A f r d P L hr freq bound lim
  obtain ⟨C,cap⟩ := bound
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have third : 0 < ε/3 := by linarith
  have tc := tendsto_const_div_atTop_nhds_zero_nat C
  obtain ⟨T,ht,close,small⟩ := ((eventually_gt_atTop 0).and
    ((Metric.tendsto_nhds.mp lim _ third).and
     (tc.eventually (gt_mem_nhds third)))).exists
  have localLim : Tendsto (fun N => approxM (A N) f r T) atTop
      (𝓝 (∑ k ∈ range T, ((k+r).choose r:ℝ) * P k)) :=
    tendsto_finsetSum (range T) fun k _ => (freq k).const_mul _
  filter_upwards [Metric.tendsto_nhds.mp localLim _ third] with N near
  have trunc := truncation hr ht (A N) f (cap N)
  have h := dist_triangle (approxM (A N) f r T)
    (∑ k ∈ range T, ((k+r).choose r:ℝ) * P k) L
  refine lt_of_le_of_lt (dist_triangle _ (approxM (A N) f r T) L) ?_
  change C / (T:ℝ) < ε/3 at small
  linarith only [trunc,small,near,h,close]
