import OMAReductions.R_oeis_a341685_R1_H2_R1
import Mathlib

open Finset Filter Topology

namespace CollisionB

lemma excess (b n a : ℕ) (hb : 0 < b) (ha : a < b) (f : ℕ → ℕ) (hf : ∀ i, f i < b) :
    let C := fun x : ℕ => (((range n).filter fun j => f j = x).card : ℝ)
    (C a - (1 / (b:ℝ)) * n)^2 + (1 / (b:ℝ)) * n^2 ≤
      ∑ i ∈ range n, C (f i) := by
  intro C
  have sub : Set.MapsTo f ↑(range n) ↑(range b) := fun {i} _ => mem_range.mpr (hf i)
  have sumC : ∑ x ∈ range b, C x = n := by
    unfold C
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise sub, card_range]
  have sumC2 : ∑ i ∈ range n, C (f i) = ∑ x ∈ range b, (C x)^2 := by
    rw [← sum_fiberwise_of_maps_to sub]
    apply sum_congr rfl
    intro x _
    calc
      _ = ∑ _i ∈ (range n).filter (fun i => f i = x), C x := by
        exact sum_congr rfl fun i hi => congrArg C (mem_filter.mp hi).2
      _ = _ := by rw [sum_const,nsmul_eq_mul,pow_two]
  let t := (1/(b:ℝ))*n
  have le := single_le_sum (f:=fun j => (C j - t)^2) (fun _ _ => sq_nonneg _)
    (mem_range.mpr ha)
  change (C a - t)^2 + _ ≤ _
  rw [sumC2]
  have v : ∑ x ∈ range b, (C x - t)^2 =
      (∑ x ∈ range b, (C x)^2) - (1 / (b:ℝ)) * n^2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sumC,
      sum_const,card_range,nsmul_eq_mul]
    have : (b:ℝ) ≠ 0 := by positivity
    unfold t
    field_simp
    ring
  rw [v] at le
  linarith only [le]

lemma edge (f : ℕ → ℕ) (n a k : ℕ) :
    let hits := ((range n).filter fun i => f i = a).card
    let trim := ((range n).filter fun i => i+k ≤ n ∧ f i = a).card
    trim ≤ hits ∧ hits ≤ trim+k := by
  intro hits trim
  constructor
  · exact card_le_card (fun i hi => mem_filter.mpr
      ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.2⟩)
  · let s := (range n).filter fun i => i+k ≤ n ∧ f i = a
    have sub : ((range n).filter fun i => f i = a) ⊆ s ∪ Ico (n-k) n := by
      intro i hi
      obtain ⟨mem,eq⟩ := mem_filter.mp hi
      by_cases h : i+k ≤ n
      · exact mem_union_left _ (mem_filter.mpr ⟨mem,h,eq⟩)
      · exact mem_union_right _ (mem_Ico.mpr ⟨by omega,mem_range.mp mem⟩)
    have t := (card_le_card sub).trans (card_union_le ..)
    rw [Nat.card_Ico] at t
    exact t.trans (Nat.add_le_add_left (by omega) _)

theorem distLaw : OMA.R_oeis_a341685_R1_H2_R1.H2 := by
  intro b hb f hf pairs a ha k
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt ((k:ℝ)/(ε/2))
  filter_upwards [pairs ((ε/2)^2) (by positivity), eventually_ge_atTop N,
    eventually_gt_atTop 0] with n h hn pos
  have np : 0 < (n:ℝ) := by exact_mod_cast pos
  have tail : (k:ℝ) < ε/2*n := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < ε/2)).mp
      (hN.trans_le (Nat.cast_le.mpr hn))
  let all := ((range n).filter fun i => f i = a).card
  let seen := ((range n).filter fun i => i+k ≤ n ∧ f i = a).card
  have bd : ((all:ℝ) - (1/(b:ℝ))*n)^2 ≤ (ε/2*n)^2 := by
    have g := (excess b n a hb ha f hf).trans h
    rw [mul_pow]
    unfold all
    linarith only [g]
  have small := abs_le.mp (abs_le_of_sq_le_sq bd (by positivity))
  have lt : (seen:ℝ) ≤ all := Nat.cast_le.mpr (edge f n a k).1
  have le : (all:ℝ) ≤ (seen:ℝ) + k := by exact_mod_cast (edge f n a k).2
  change dist ((seen:ℝ)/n) (1/(b:ℝ)) < ε
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ np,div_lt_iff₀ np]
  constructor <;> linarith [small.1,small.2]

end CollisionB

theorem OMA.solution : OMA.R_oeis_a341685_R1_H2_R1.H2 := CollisionB.distLaw
