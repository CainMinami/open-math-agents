import OMAReductions.R_oeis_a284189_R1_H4_R1_H2_R1
import Mathlib

namespace Strip284
open OMA.R_oeis_a284189_R1_H4_R1
open OMA.S_oeis_a284189
open Finset hiding val
open scoped Classical

private noncomputable def rows (u v k p m : ℕ) :=
  (range (m+1)).filter fun z => ∃ i : ℕ, p ∣ val i ∧
    (pos i).2+u < (pos i).1+v ∧ (pos i).1+k = z

private noncomputable def cols (u v n p m : ℕ) :=
  (range (m+1)).filter fun z => ∃ i : ℕ, p ∣ val i ∧
    (pos i).1+v ≤ (pos i).2+u ∧ (pos i).2+n = z

private noncomputable def sums (u v d p m : ℕ) :=
  (range (m+1)).filter fun z => ∃ i : ℕ, p ∣ val i ∧
    (pos i).2+u < (pos i).1+v ∧ (pos i).1+(pos i).2+d = 2*z

private theorem tail (n k p : ℕ) (hp : p.Prime) :
    ∃ C : ℕ, ∀ i : ℕ, p ∣ val i →
      C ≤ (pos i).1 + (pos i).2 + n + k →
      ((pos i).2 < (pos i).1 ↔ (pos i).2 + n < (pos i).1 + k) := by
  let S := {i : ℕ | p ∣ val i ∧ (pos i).1 ≤ (pos i).2+n ∧ (pos i).2 ≤ (pos i).1+k}
  let f := fun i : ℕ => (pos i).1+k-(pos i).2
  have hi : Set.InjOn f S := by
    rintro i ⟨di,_,hi⟩ j ⟨dj,_,hj⟩ e
    apply nonattacking hp di dj
    right; right; left
    unfold f at e
    omega
  have hs : S.Finite := by
    apply (Set.finite_Iic (n+k)).of_injOn (f:=f) _ hi
    rintro i ⟨_,h,_⟩
    change (pos i).1+k-(pos i).2 ≤ n+k
    omega
  obtain ⟨C,hC⟩ := (hs.image (fun i => (pos i).1+(pos i).2+n+k)).bddAbove
  refine ⟨C+1,fun i di h => ?_⟩
  by_contra bad
  have ii : i ∈ S := ⟨di,by omega,by omega⟩
  have : (pos i).1+(pos i).2+n+k ≤ C := hC (Set.mem_image_of_mem _ ii)
  omega

private theorem cmp {X Y : Finset ℕ} {C : ℕ} (h : ∀ z ∈ X, C ≤ z → z ∈ Y) :
    X.card ≤ Y.card+C := by
  have hi : X ⊆ Y ∪ range C := by
    intro z hz
    by_cases ht : z < C
    · exact mem_union_right _ (mem_range.mpr ht)
    · exact mem_union_left _ (h z hz (by omega))
  simpa using (card_le_card hi).trans (card_union_le _ _)

private theorem goal : ∀ n k p : ℕ, p.Prime → ∃ C : ℕ, ∀ m : ℕ,
  let D := sums n k (n+k) p m
  let E := sums 0 0 (n+k) p m
  D.card ≤ E.card+C ∧
    (rows 0 0 k p m ∩ E).card ≤ (rows n k k p m ∩ D).card+C ∧
    (cols 0 0 n p m ∩ E).card ≤ (cols n k n p m ∩ D).card+C := by
  intro n k p hp
  obtain ⟨C,hC⟩ := tail n k p hp
  refine ⟨C,fun m => ?_⟩
  dsimp only
  have hs (z : ℕ) (h : C ≤ z) : z ∈ sums n k (n+k) p m ↔ z ∈ sums 0 0 (n+k) p m := by
    simp only [sums,mem_filter,add_zero]
    constructor
    · rintro ⟨hm,i,di,hi,e⟩
      exact ⟨hm,i,di,(hC i di (by omega)).mpr hi,e⟩
    · rintro ⟨hm,i,di,hi,e⟩
      exact ⟨hm,i,di,(hC i di (by omega)).mp hi,e⟩
  refine ⟨cmp (fun z hz h => (hs z h).mp hz),cmp ?_,cmp ?_⟩
  · intro z hz h
    obtain ⟨hr,hd⟩ := mem_inter.mp hz
    refine mem_inter.mpr ⟨?_,(hs z h).mpr hd⟩
    simp only [rows,mem_filter,add_zero] at hr ⊢
    obtain ⟨hm,i,di,hi,e⟩ := hr
    exact ⟨hm,i,di,(hC i di (by omega)).mp hi,e⟩
  · intro z hz h
    obtain ⟨hr,hd⟩ := mem_inter.mp hz
    refine mem_inter.mpr ⟨?_,(hs z h).mpr hd⟩
    simp only [cols,mem_filter,add_zero] at hr ⊢
    obtain ⟨hm,i,di,hi,e⟩ := hr
    have := hC i di (by omega)
    exact ⟨hm,i,di,by omega,e⟩

end Strip284

theorem OMA.solution : OMA.R_oeis_a284189_R1_H4_R1_H2_R1.H2 := by
  exact Strip284.goal

