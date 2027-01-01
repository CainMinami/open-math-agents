import OMAReductions.R_oeis_a216094_R1

open Finset Filter
open scoped Topology

namespace GapLayer216

private lemma layer :
  ∀ (n K : ℕ) (f : ℕ → ℕ) (h : ℝ) (w : ℕ → ℝ), 0 < n → 0 < h →
    (∀ j ∈ range K, w j * n ≤
      (((range n).filter fun i => h*(j+1) ≤ (n:ℝ)*f i).card : ℝ)) →
    h * (∑ j ∈ range K, w j) ≤ ((∑ i ∈ range n, f i : ℕ) : ℝ) := by
  intro n K f h w hn hh lower
  classical
  let P := fun j i : ℕ => h*(j+1) ≤ (n:ℝ)*f i
  have bound (i : ℕ) :
      (∑ j ∈ range K, if P j i then h else 0) ≤ (n:ℝ)*f i := by
    let S := (range K).filter fun j => P j i
    have eq : (∑ j ∈ range K, if P j i then h else 0) = h * S.card := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rw [eq]
    by_cases e : S.Nonempty
    · let m := S.max' e
      have sub : S ⊆ range (m+1) :=
        fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hj))
      have sz := card_le_card sub
      rw [card_range] at sz
      have hx : P m i := (mem_filter.mp (show m ∈ S from max'_mem _ _)).2
      exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast sz) hh.le) hx
    · rw [not_nonempty_iff_eq_empty.mp e,card_empty]
      simp
      positivity
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hn : (0:ℝ)<n)
  calc
    _ = ∑ j ∈ range K, h * (w j * n) := by rw [← mul_sum,← sum_mul,mul_assoc]
    _ ≤ ∑ j ∈ range K, ∑ i ∈ range n, if P j i then h else 0 := by
      refine sum_le_sum fun j hj => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm (h:ℝ)]
      exact mul_le_mul_of_nonneg_right (lower j hj) hh.le
    _ ≤ ∑ i ∈ range n, (n:ℝ)*f i := by
      rw [sum_comm]
      exact sum_le_sum fun i _ => bound i
    _ = _ := by rw [← mul_sum,Nat.cast_sum,mul_comm]

private lemma areas :
  ∀ ε : ℝ, 0 < ε → ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ K : ℕ,
    1/2-ε ≤ (1-q)*(∑ j ∈ range K, (q^2)^(j+1)) ∧
    3/2-ε ≤ (1-q)*(∑ j ∈ range K, (2*q^(j+1)-(q^2)^(j+1))) := by
  intro ε pos
  let d := min (ε/8) (1/4)
  have pd : 0 < d := by unfold d; positivity
  have b : d ≤ ε/8 := min_le_left _ _
  have t : d ≤ 1/4 := min_le_right _ _
  let q := 1-d
  have pq : 0 < q := by unfold q; linarith
  have hq : q < 1 := by unfold q; linarith
  have qq : q^2 < 1 := by nlinarith
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one pq.le hq).eventually
    (gt_mem_nhds pd)
  have smaller := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q) qq).eventually
    (gt_mem_nhds pd)
  obtain ⟨K,hk,hk'⟩ := (small.and smaller).exists
  change q^K < d at hk
  change (q^2)^K < d at hk'
  refine ⟨q,pq,hq,K,?_⟩
  have geo (x : ℝ) :
      (1-x)*(∑ j ∈ range K, x^(j+1)) = x*(1-x^K) := by
    simp_rw [pow_succ]
    rw [← sum_mul,← mul_assoc,mul_comm (1-x),geom_sum_mul_neg,mul_comm]
  let A := (1-q)*(∑ j ∈ range K, q^(j+1))
  let B := (1-q)*(∑ j ∈ range K, (q^2)^(j+1))
  have qd : q = 1-d := rfl
  have a : 1-2*d ≤ A := by
    unfold A
    rw [geo]
    nlinarith [mul_le_of_le_one_left (pow_nonneg pq.le K) hq.le]
  have prod : (1+q)*B = q^2*(1-(q^2)^K) := by
    unfold B
    rw [← mul_assoc,show (1+q)*(1-q)=1-q^2 by ring,geo]
  have lim : 0 ≤ B := by
    unfold B
    exact mul_nonneg (by linarith) (by positivity)
  have lo : 1/2-ε ≤ B := by
    have low : 1-3*d ≤ (1+q)*B := by
      rw [prod]
      nlinarith [mul_le_of_le_one_left (pow_nonneg (sq_nonneg q) K) qq.le]
    nlinarith
  have hi : B ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+q by positivity)
    rw [prod]
    nlinarith [mul_nonneg (sq_nonneg q) (pow_nonneg (sq_nonneg q) K)]
  refine ⟨lo,?_⟩
  rw [sum_sub_distrib,← mul_sum,mul_sub,mul_left_comm (1-q) 2]
  change 3/2-ε ≤ 2*A-B
  linarith


end GapLayer216

theorem OMA.solution : OMA.R_oeis_a216094_R1.H2 := by
  intro ε hε
  obtain ⟨q,hq,hu,K,low,high⟩ := GapLayer216.areas ε hε
  refine ⟨q,⟨hq,hu⟩,K,?_⟩
  intro n P f F hn0 PP hn
  let W := fun j : ℕ => (q^2)^(j+1)
  let V := fun j : ℕ => 2*q^(j+1) - (q^2)^(j+1)
  have hpos : 0 < (1-q)*P := mul_pos (by linarith) PP
  constructor
  · apply (le_trans (mul_le_mul_of_nonneg_right low PP.le))
    rw [mul_right_comm]
    exact GapLayer216.layer n K f _ W hn0 hpos (fun j hj => (hn j hj).1)
  · apply (le_trans (mul_le_mul_of_nonneg_right high PP.le))
    rw [mul_right_comm]
    exact GapLayer216.layer n K F _ V hn0 hpos (fun j hj => (hn j hj).2)

