import OMAReductions.R_oeis_a257882_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/423787
-- Adapt the small-displacement argument of block in this reduction.
-- For the other pairs we exploit injectivity within each column.

open Finset
open scoped Classical

/-- The least possible sum is attained on the first m integers above t. -/
private lemma packed (f : ℕ → ℤ) (inj : Function.Injective f) (t : ℤ)
    (s : Finset ℕ) (lo : ∀ i ∈ s, t < f i) :
    (s.card : ℤ) * (2*t+1+s.card) ≤ 2 * ∑ i ∈ s, f i := by
  induction s using Finset.induction_on_max_value f with
  | empty => simp
  | insert a s ha top ih =>
    have h := ih (fun i hi => lo i (mem_insert_of_mem hi))
    have count : (insert a s).card ≤ (Icc (t+1) (f a)).card := by
      apply card_le_card_of_injOn f _ inj.injOn
      intro i hi
      have l := lo i hi
      refine mem_Icc.mpr ⟨by omega, ?_⟩
      rcases mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · exact top i hi
    rw [Int.card_Icc, card_insert_of_notMem ha] at count
    have mx : (s.card : ℤ) + 1 + t ≤ f a := by omega
    rw [sum_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    linarith

/-- For m pairs of drops, each larger than t, every column contributes
at least m*t + m*(m+1)/2. Adjacent pairs are allowed to overlap. -/
private lemma pairEnergy (X Y : ℕ → ℤ) (inj : Function.Injective Y)
    (step : ∀ i, X (i+1) = X i + Y (i+1)) (t : ℤ) (ht : 0 ≤ t)
    (s : Finset ℕ) (lo : ∀ i ∈ s, t < -Y (i+1) ∧ t < -Y (i+2)) :
    (s.card : ℤ) * (2*t+1+s.card)^2 ≤ ∑ i ∈ s, (X (i+2)-X i)^2 := by
  let c : ℤ := 2*t+1+s.card
  have inj' (r : ℕ) : Function.Injective (fun i => -Y (i+r)) := by
    intro i j h
    exact Nat.add_right_cancel (inj (neg_injective h))
  have first := packed _ (inj' 1) t s (fun i hi => (lo i hi).1)
  have second := packed _ (inj' 2) t s (fun i hi => (lo i hi).2)
  have total : (s.card : ℤ) * c ≤ ∑ i ∈ s, (X i-X (i+2)) := by
    have e : ∑ i ∈ s, (X i-X (i+2)) = ∑ i ∈ s, (-Y (i+1) + -Y (i+2)) := by
      apply sum_congr rfl
      intro i _
      have h : X (i+2) = X (i+1) + Y (i+2) := step (i+1)
      rw [h, step i]
      ring
    rw [e, sum_add_distrib]
    unfold c
    linarith
  have low := mul_le_mul_of_nonneg_left total (show 0 ≤ 2*c by unfold c; positivity)
  have upper : (∑ i ∈ s, 2*c*(X i-X (i+2))) ≤
      ∑ i ∈ s, ((X (i+2)-X i)^2 + c^2) := by
    apply sum_le_sum
    intro i _
    nlinarith [sq_nonneg (X i-X (i+2)-c)]
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at upper
  change (s.card : ℤ) * c^2 ≤ _
  linarith

/-- At any cutoff t at least D(2n)-D(n)-2H pairs survive, where H counts
unused negative increments of magnitude at most t. Their energy has a
cubic lower bound in the number m of surviving pairs. -/
private theorem blockPacked (X Y : ℕ → ℤ) (inj : Function.Injective Y)
    (step : ∀ i, X (i+1) = X i + Y (i+1)) (n : ℕ) (t : ℤ) (ht : 0 ≤ t) :
    let D := fun (N : ℕ) => (((range N).filter fun i =>
      Y (i+1) < 0 ∧ Y (i+2) < 0).card : ℤ)
    let H := ((Icc (1:ℤ) t).filter fun q => ¬∃ j ≤ n, Y j = -q)
    ∃ m : ℕ, D (2*n) - D n - 2*H.card ≤ (m:ℤ) ∧
      (m:ℤ)*(2*t+1+m)^2 ≤ ∑ i ∈ range (2*n), (X (i+2) - X i)^2 := by
  intro D H
  let P := fun i => Y (i+1) < 0 ∧ Y (i+2) < 0
  let G := (range (2*n)).filter fun i => t < -Y (i+1) ∧ t < -Y (i+2)
  let S := fun (r : ℕ) => (range (2*n)).filter fun i =>
    n ≤ i ∧ Y (i+r+1) < 0 ∧ -Y (i+r+1) ≤ t
  have small (r : ℕ) : (S r).card ≤ H.card := by
    apply card_le_card_of_injOn (fun i => -Y (i+r+1))
    · intro i hi
      obtain ⟨_,lo,neg,h⟩ := mem_filter.mp hi
      change -Y (i+r+1) ∈ H
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      rintro ⟨j,hj,eq⟩
      have := inj (show Y j = Y (i+r+1) by omega)
      omega
    · intro i _ j _ he
      have := inj (neg_injective he)
      omega
  have sub : (range (2*n)).filter P ⊆
      ((range n).filter P ∪ S 0) ∪ (S 1 ∪ G) := by
    intro i hi
    obtain ⟨hi,neg,neg'⟩ := mem_filter.mp hi
    by_cases old : i < n
    · exact mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨mem_range.mpr old,neg,neg'⟩))
    by_cases a : -Y (i+1) ≤ t
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,by omega,neg,a⟩))
    apply mem_union_right
    by_cases b : -Y (i+2) ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,by omega,neg',b⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨hi,?_⟩
    exact ⟨lt_of_not_ge a, lt_of_not_ge b⟩
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have count : D (2*n) - D n - 2*H.card ≤ G.card := by
    have r := small 0
    have u := small 1
    unfold D
    unfold P at h
    omega
  refine ⟨G.card, count, ?_⟩
  apply (pairEnergy X Y inj step t ht G (fun _ hi => (mem_filter.mp hi).2)).trans
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

theorem OMA.solution : OMA.R_oeis_a257882_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro X Y inj step n D H
  let t := 2*(n:ℤ)/5
  obtain ⟨m, count, energy⟩ := blockPacked X Y inj step n t (by unfold t; omega)
  apply (mul_le_mul_of_nonneg_left count (by positivity : 0 ≤ 16*(n:ℤ)^2)).trans
  by_cases z : m = 0
  · rw [z, Nat.cast_zero, zero_mul] at energy
    rw [z, Nat.cast_zero, mul_zero]
    exact mul_nonneg (by decide) energy
  have h : 4*(n:ℤ) ≤ 5*(2*t+1+m) := by unfold t; omega
  have hs := mul_self_le_mul_self (show 0 ≤ 4*(n:ℤ) by positivity) h
  have q := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℤ) m)
  linarith
