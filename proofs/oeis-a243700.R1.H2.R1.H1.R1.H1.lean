import OMAReductions.R_oeis_a243700_R1_H2_R1_H1_R1

/-!
A sharp bound for the sum of a prefix in terms of the cardinality and
excess of its upper tail. Shift the low values by the number of holes.
Positive shifts remain distinct and are bounded by n minus this number.
-/

open Finset

private lemma triangle (m : ℕ) :
    2 * (∑ z ∈ Icc 1 m, z) = m * (m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m+1),mul_add,ih]
    ring

theorem OMA.solution : OMA.R_oeis_a243700_R1_H2_R1_H1_R1.H1 := by
  intro a n hinj
  let s := Icc 1 n
  let t := (s.filter fun k => n < a k).card
  let low := s.filter fun k => t < a k ∧ a k ≤ n
  have cs : s.card = n := by simp [s]
  have ht : t ≤ n := (card_filter_le _ _).trans_eq cs
  let f := fun k => a k - t
  have hi : Set.InjOn f low := by
    intro i hi j hj he
    obtain ⟨hsi,hit,_⟩ := mem_filter.mp hi
    obtain ⟨hsj,hjt,_⟩ := mem_filter.mp hj
    exact hinj hsi hsj (by unfold f at he; omega)
  have hs : low.image f ⊆ Icc 1 (n-t) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hi
    exact mem_Icc.mpr (by unfold f; omega)
  have lo : 2 * (∑ k ∈ low, f k) ≤ (n-t)*(n-t+1) := by
    have e : ∑ z ∈ low.image f, z = ∑ k ∈ low, f k := sum_image hi
    rw [← e, ← triangle]
    exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg hs (by intros; omega))
  have ub : (∑ k ∈ s, a k) ≤ n*t + (∑ k ∈ low, f k) + t*(n-t) +
      ∑ k ∈ s, (a k-n) := by
    calc
      _ ≤ ∑ k ∈ s, (t + (if t < a k ∧ a k ≤ n then f k else 0) +
            (if n < a k then n-t else 0) + (a k-n)) := by
        apply sum_le_sum
        intro i _
        unfold f
        split_ifs <;> omega
      _ = _ := by
        simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, cs]
        rfl
  change 2 * (∑ k ∈ s, a k) + t*(t+1) ≤ n*(n+1) + 2*n*t + 2 * ∑ k ∈ s, (a k-n)
  have h : n = n-t+t := (Nat.sub_add_cancel ht).symm
  have e : 2*(n*t+t*(n-t))+(n-t)*(n-t+1)+t*(t+1) = n*(n+1)+2*n*t := by
    generalize hd : n-t = b at *
    rw [h]
    ring
  omega

