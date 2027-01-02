import OMAReductions.R_oeis_a384618_R2_H2_R1
import Mathlib

open Finset Filter
open scoped Topology

private theorem alt (m r : ℕ) :
    (∑ k ∈ range (2*r+1+1), (-1:ℝ)^k * (m.choose k : ℝ)) ≤
      (if m = 0 then (1:ℝ) else 0) ∧
    (if m = 0 then (1:ℝ) else 0) ≤
      (∑ k ∈ range (2*r+1), (-1:ℝ)^k * (m.choose k : ℝ)) := by
  cases m with
  | zero =>
    have eq (s : ℕ) : (∑ k ∈ range (s+1), (-1:ℝ)^k * ((0:ℕ).choose k : ℝ)) = 1 := by
      rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
      · simp
      · intro k _ h
        simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero h)]
    rw [eq,eq,if_pos rfl]
    exact ⟨le_rfl,le_rfl⟩
  | succ m =>
    have eq (j : ℕ) :
        (∑ k ∈ range (j+1), (-1:ℝ)^k * ((m+1).choose k : ℝ)) =
        (-1:ℝ)^j * (m.choose j : ℝ) := by
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n:=m) (m:=j))
    rw [eq,eq,pow_succ,pow_mul]
    simp

private theorem aggregate (S : Finset ℕ) (a : ℕ → ℕ) (b : ℕ) (r : ℕ) :
    let F := fun k => (∑ p ∈ S, ((a p).choose k : ℝ)) / b
    let V := (∑ p ∈ S, if a p = 0 then (1:ℝ) else 0) / b
    (∑ k ∈ range (2*r+1+1), (-1:ℝ)^k * F k) ≤ V ∧
      V ≤ (∑ k ∈ range (2*r+1), (-1:ℝ)^k * F k) := by
  dsimp only
  simp only [← mul_div_assoc,← sum_div,mul_sum]
  constructor
  · rw [sum_comm]
    exact div_le_div_of_nonneg_right (sum_le_sum (fun p _ => (alt (a p) r).1)) (by positivity)
  · rw [sum_comm (s := range (2*r+1))]
    exact div_le_div_of_nonneg_right (sum_le_sum (fun p _ => (alt (a p) r).2)) (by positivity)

theorem OMA.solution : OMA.R_oeis_a384618_R2_H2_R1.H2 := by
  intro S a b u moments
  let M := fun k x : ℕ => (∑ p ∈ S x, ((a x p).choose k : ℝ)) / b x
  let V := fun x => (∑ p ∈ S x, if a x p = 0 then (1:ℝ) else 0) / b x
  let F := fun j x => ∑ k ∈ range j, (-1:ℝ)^k * M k x
  let G := fun j => ∑ k ∈ range j, (-1:ℝ)^k * (u^k / k.factorial)
  have fixed (j) : Tendsto (F j) atTop (𝓝 (G j)) := by
    apply tendsto_finsetSum
    intro k _
    exact (moments k).const_mul _
  have hg : Tendsto G atTop (𝓝 (Real.exp (-u))) := by
    simpa only [G, ← mul_div_assoc, ← mul_pow,neg_one_mul,Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (-u)).tendsto_sum_nat
  change Tendsto V atTop _
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨r,hr⟩ := eventually_atTop.1 (hg.eventually (lt_mem_nhds hl))
    filter_upwards [(fixed (2*r+1+1)).eventually (lt_mem_nhds (hr _ (by omega :
        r ≤ 2*r+1+1)))] with x hx
    exact lt_of_lt_of_le hx (aggregate (S x) (a x) (b x) r).1
  · intro l hl
    obtain ⟨r,hr⟩ := eventually_atTop.1 (hg.eventually (gt_mem_nhds hl))
    filter_upwards [(fixed (2*r+1)).eventually (gt_mem_nhds (hr _ (by omega :
        r ≤ 2*r+1)))] with x hx
    exact lt_of_le_of_lt (aggregate (S x) (a x) (b x) r).2 hx
