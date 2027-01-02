import OMAReductions.R_OeisA117027_conjecture_R1_H1_R2_H1_R1
import Mathlib

/-! Recover odd moments by finite sums of differences of opposite tails. -/

open Filter Finset
open scoped Topology

namespace TailApprox

noncomputable def coeff (k K i : ℕ) : ℝ := (((i:ℝ)+1)/K)^k - ((i:ℝ)/K)^k

noncomputable def approx (k K : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range K, coeff k K i * (if (i:ℝ)+1 ≤ K*x then (1:ℝ) else 0)

theorem close (k K : ℕ) (hk : 0 < k) (hK : 0 < K) (x : ℝ) (hx : x ≤ 1) :
    |approx k K x - (max x 0)^k| ≤ (k:ℝ)/K := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  by_cases hx0 : x ≤ 0
  · have hz : approx k K x = 0 := by
      refine sum_eq_zero fun i _ => ?_
      have hlt : (K:ℝ)*x < i+1 := lt_of_le_of_lt
        (mul_nonpos_of_nonneg_of_nonpos hK'.le hx0) (by positivity)
      rw [if_neg (not_le.mpr hlt), mul_zero]
    rw [hz, max_eq_right hx0, zero_pow hk.ne', sub_zero, abs_zero]
    positivity
  have h0 := not_le.mp hx0
  let t := ⌊(K:ℝ)*x⌋₊
  have hfloor : (t:ℝ) ≤ K*x := Nat.floor_le (by positivity)
  have ht : t ≤ K := by
    exact_mod_cast (hfloor.trans (mul_le_of_le_one_right hK'.le hx))
  have he : approx k K x = ((t:ℝ)/K)^k := by
    have hs : approx k K x = ∑ i ∈ range t, coeff k K i := by
      unfold approx
      rw [← sum_subset (range_mono ht) (by
        intro i _ hi
        have hi' : ¬(i:ℝ)+1 ≤ K*x := by
          intro h
          have hi'' : i+1 ≤ t := (Nat.le_floor_iff (by positivity : 0 ≤ (K:ℝ)*x)).mpr
            (by push_cast; exact h)
          exact hi (mem_range.mpr (by omega))
        rw [if_neg hi', mul_zero])]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      have h : (i:ℝ)+1 ≤ K*x := le_trans (by exact_mod_cast (show i+1 ≤ t by omega) : (i:ℝ)+1 ≤ t) hfloor
      rw [if_pos h, mul_one]
    rw [hs]
    simpa [coeff, zero_pow hk.ne'] using sum_range_sub (fun i : ℕ => ((i:ℝ)/K)^k) t
  rw [he, max_eq_left h0.le]
  have hle : (t:ℝ)/K ≤ x := (div_le_iff₀ hK').mpr (by rwa [mul_comm])
  have hlt : x < (t:ℝ)/K + 1/K := by
    rw [← add_div, lt_div_iff₀ hK', mul_comm]
    exact Nat.lt_floor_add_one _
  have haux (j : ℕ) : x^j - ((t:ℝ)/K)^j ≤ j / (K:ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ, Nat.cast_succ, add_div]
      have hterm := mul_le_mul_of_nonneg_right
        (pow_le_one₀ h0.le hx (n := j)) (sub_nonneg.mpr hle)
      have hnext := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (t:ℝ)/K)
      have hlast := mul_le_of_le_one_right (by positivity : 0 ≤ (j:ℝ)/K) (hle.trans hx)
      nlinarith
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hle k))]
  exact haux k

theorem recover : ∀ x : ℕ → ℝ, (∀ n, |x n| ≤ 1) →
    (∀ K i : ℕ, i < K → Tendsto (fun N : ℕ =>
      (∑ n ∈ range N, ((if (i:ℝ)+1 ≤ K*x n then (1:ℝ) else 0) -
        (if (i:ℝ)+1 ≤ K*(-x n) then (1:ℝ) else 0))) / N) atTop (𝓝 0)) →
    ∀ j : ℕ, Tendsto (fun N : ℕ =>
      (∑ n ∈ range N, x n ^ (2*j+1)) / (N:ℝ)) atTop (𝓝 0) := by
  intro x hx htail j
  let k := 2*j+1
  have hk : 0 < k := by unfold k; omega
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨K,hK⟩ := exists_nat_gt (4*(k:ℝ)/ε)
  have hK' : (0:ℝ) < K := lt_trans (by positivity) hK
  have hsmall : (k:ℝ)/K < ε/4 := by
    rw [div_lt_iff₀ he] at hK
    rw [div_lt_iff₀ hK']
    linarith
  let y := fun n => approx k K (x n) - approx k K (-x n)
  let g := fun (i n : ℕ) => (if (i:ℝ)+1 ≤ K*x n then (1:ℝ) else 0) -
    (if (i:ℝ)+1 ≤ K*(-x n) then (1:ℝ) else 0)
  have hy (n : ℕ) : y n = ∑ i ∈ range K, coeff k K i * g i n := by
    simp only [y, approx, g, mul_sub, sum_sub_distrib]
  have hlim : Tendsto (fun N : ℕ => (∑ n ∈ range N, y n)/(N:ℝ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℕ =>
        ∑ i ∈ range K, coeff k K i * ((∑ n ∈ range N, g i n) / N))
        atTop (𝓝 (∑ _i ∈ range K, (0:ℝ))) := by
      refine tendsto_finsetSum _ fun i hi => ?_
      simpa only [mul_zero] using (htail K i (mem_range.mp hi)).const_mul (coeff k K i)
    rw [sum_const_zero] at ht
    apply ht.congr' (Eventually.of_forall ?_)
    intro N
    simp_rw [hy]
    rw [sum_comm (s := range N), Finset.sum_div]
    exact sum_congr rfl fun i _ => by rw [← Finset.mul_sum, mul_div_assoc]
  have hdiff (n : ℕ) : |x n ^ k - y n| ≤ 2 * ((k:ℝ)/K) := by
    have hp := (abs_le.mp (close k K hk (by exact_mod_cast hK') (x n) (abs_le.mp (hx n)).2))
    have hm := (abs_le.mp (close k K hk (by exact_mod_cast hK') (-x n)
      (by linarith [(abs_le.mp (hx n)).1])))
    have hdecomp : x n ^ k = (max (x n) 0)^k - (max (-x n) 0)^k := by
      rcases le_total 0 (x n) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), zero_pow hk.ne', sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_pow hk.ne',
          (show Odd k from ⟨j, by unfold k; omega⟩).neg_pow, zero_sub, neg_neg]
    unfold y
    rw [hdecomp, abs_le]
    constructor <;> linarith only [hp.1, hp.2, hm.1, hm.2]
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε/2) (by positivity),
    eventually_gt_atTop (0:ℕ)] with N hm hN
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hd : |(∑ n ∈ range N, x n^k) - ∑ n ∈ range N, y n| ≤ N * (2*((k:ℝ)/K)) := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum (fun n _ => hdiff n)).trans (by simp))
  have hd' := div_le_div_of_nonneg_right hd hN'.le
  rw [← abs_of_pos hN', ← abs_div, sub_div, abs_of_pos hN',
      mul_div_cancel_left₀ _ hN'.ne'] at hd'
  rw [Real.dist_eq, sub_zero] at hm ⊢
  change |(∑ n ∈ range N, x n^k) / (N:ℝ)| < ε
  obtain ⟨hl,hu⟩ := abs_le.mp hd'
  obtain ⟨hl',hu'⟩ := abs_lt.mp hm
  exact abs_lt.mpr ⟨by linarith only [hl,hl',hsmall], by linarith only [hu,hu',hsmall]⟩

end TailApprox

theorem OMA.solution : OMA.R_OeisA117027_conjecture_R1_H1_R2_H1_R1.H1 := TailApprox.recover
