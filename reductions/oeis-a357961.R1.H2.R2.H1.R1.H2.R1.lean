import OMAReductions.R_oeis_a357961_R1_H2_R2_H1_R1

/-!
# Counting crowded levels of A357961

Credit: @ckpxgfnksd-max
Source: https://oeis.org/A357961
First-visit record test by @Zihanbubu in PR #403083 after @flash631.

Put strict records in [2^k, 2^(k+1)). Distinctness bounds the cost of
a level by 2. If its occupancy times (k+1)(k+2) is at most 2^k, its
cost is at most 2/(k+1) − 2/(k+2). These costs telescope even when
the crowded levels are scattered. The open count asks only how many
levels exceed the threshold, with no restriction on their positions.
-/

namespace OMA.R_oeis_a357961_R1_H2_R2_H1_R1_H2_R1
open Finset OMA.S_oeis_a357961
open scoped Classical

private lemma level (z : ℕ → ℕ) (k : ℕ) (s : Finset ℕ)
    (bounds : ∀ i ∈ s, (∀ j ≤ i, z j < z (i+1)) ∧ 2^k ≤ z (i+1) ∧ z (i+1) < 2^(k+1)) :
    (∑ i ∈ s, 2 / (z (i+1) : ℝ)) ≤
      2/((k:ℝ)+1) - 2/((k:ℝ)+2) +
      (if 2^k < s.card*(k+1)*(k+2) then 2 else 0) := by
  have cap : s.card ≤ 2^k := by
    have le : s.card ≤ (Ico (2^k) (2^(k+1)) : Finset ℕ).card := by
      apply card_le_card_of_injOn (fun i => z (i+1))
      · intro i hi
        exact mem_Ico.mpr (bounds i hi).2
      · intro i hi j hj eq
        rcases lt_trichotomy i j with l|l|l
        · exact ((bounds j hj).1 (i+1) l).ne eq |>.elim
        · exact l
        · exact ((bounds i hi).1 (j+1) l).ne eq.symm |>.elim
    rw [Nat.card_Ico, pow_succ] at le
    omega
  have price : (∑ i ∈ s, 2 / (z (i+1) : ℝ)) ≤ (s.card:ℝ) * (2 / 2^k) := calc
    _ ≤ ∑ _i ∈ s, (2:ℝ) / 2^k := by
      refine sum_le_sum fun i hi => div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      exact_mod_cast (bounds i hi).2.1
    _ = _ := by rw [sum_const, nsmul_eq_mul]
  have tel : (2:ℝ)/(k+1:ℝ) - 2/(k+2:ℝ) = 2/(((k:ℝ)+1)*(k+2)) := by
    field_simp
    ring
  apply price.trans
  rw [tel, ← mul_div_assoc]
  split
  · have c : (s.card:ℝ) ≤ 2^k := by exact_mod_cast cap
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [div_le_iff₀ (by positivity)]
    linarith
  · rename_i h
    have c : (s.card:ℝ)*(k+1:ℝ)*(k+2:ℝ) ≤ 2^k := by exact_mod_cast le_of_not_gt h
    rw [add_zero, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [c]

/-- A finite cost bound valid for every sequence. -/
def H1 : Prop :=
  ∀ (z : ℕ → ℕ) (t N : ℕ), (∀ i < t, z (i+1) < 2^N) →
    let S := (range t).filter fun i => ∀ j ≤ i, z j < z (i+1)
    let L := fun k : ℕ => S.filter fun i => 2^k ≤ z (i+1) ∧ z (i+1) < 2^(k+1)
    let B := (range N).filter fun k => 2^k < (L k).card*(k+1)*(k+2)
    (∑ i ∈ S, 2 / (z (i+1):ℝ)) ≤ 2 + 2*(B.card:ℝ)

/-- Only a uniform bound on the number of crowded levels is needed. -/
def H2 : Prop :=
  ∀ e : ℕ, ∃ C : ℕ, ∀ t m N : ℕ,
    let z := fun j => a^[j] (2^e)
    z t = 2^m → (∀ j < t, z j ≠ z t) →
    let S := (range t).filter fun i => ∀ j ≤ i, z j < z (i+1)
    let L := fun k : ℕ => S.filter fun i => 2^k ≤ z (i+1) ∧ z (i+1) < 2^(k+1)
    ((range N).filter fun k => 2^k < (L k).card*(k+1)*(k+2)).card ≤ C

theorem charge : H1 := by
  unfold H1
  intro z t N hi S L B
  let U := fun k : ℕ => S.filter fun i => z (i+1) < 2^k
  let E := fun k : ℕ => 2^k < (L k).card*(k+1)*(k+2)
  have aux (k : ℕ) :
      (∑ i ∈ U k, 2 / (z (i+1):ℝ)) ≤
        2 - 2/((k:ℝ)+1) + 2*(((range k).filter E).card:ℝ) := by
    induction k with
    | zero =>
      have empty : U 0 = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i h
        obtain ⟨hs,small⟩ := mem_filter.mp h
        have := (mem_filter.mp hs).2 i le_rfl
        simp only [pow_zero] at small
        omega
      simp [empty]
    | succ k ih =>
      have pass := level z k (L k) (by
        intro i h
        obtain ⟨hs,b⟩ := mem_filter.mp h
        exact ⟨(mem_filter.mp hs).2,b⟩)
      have union : U (k+1) = U k ∪ L k := by
        ext i
        simp only [U,L,mem_filter,mem_union]
        have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ k)
        by_cases h : i ∈ S
        · simp only [h, true_and]
          omega
        · simp [h]
      have disj : Disjoint (U k) (L k) := by
        refine disjoint_left.mpr fun i hi hj => ?_
        exact (mem_filter.mp hi).2.not_ge (mem_filter.mp hj).2.1
      have fresh : k ∉ (range k).filter E := by simp
      rw [union, sum_union disj, range_add_one, filter_insert, Nat.cast_succ]
      have h : (k:ℝ)+1+1 = k+2 := by ring
      rw [h]
      by_cases crowded : E k
      · rw [if_pos crowded, card_insert_of_notMem fresh, Nat.cast_succ]
        rw [if_pos crowded] at pass
        linarith
      · rw [if_neg crowded]
        rw [if_neg crowded] at pass
        linarith
  have total : U N = S := filter_eq_self.mpr fun i h => hi i (mem_range.mp (mem_filter.mp h).1)
  have bound := aux N
  rw [total] at bound
  change _ ≤ 2 + 2*(((range N).filter E).card:ℝ)
  have nn : (0:ℝ) ≤ 2 / ((N:ℝ)+1) := by positivity
  linarith only [bound, nn]

theorem main : H1 → H2 → OMA.R_oeis_a357961_R1_H2_R2_H1_R1.H2 := by
  intro cost count e
  obtain ⟨C,hC⟩ := count e
  refine ⟨2 + 2*(C:ℝ), ?_⟩
  intro t m z hit first
  let N := ∑ i ∈ range t, z (i+1)
  have hi (i : ℕ) (h : i < t) : z (i+1) < 2^N := by
    have le : z (i+1) ≤ N := single_le_sum (f := fun i => z (i+1))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr h)
    exact le.trans_lt (Nat.lt_two_pow_self)
  rw [← sum_filter]
  apply (cost z t N hi).trans
  gcongr
  exact hC t m N hit first

end OMA.R_oeis_a357961_R1_H2_R2_H1_R1_H2_R1