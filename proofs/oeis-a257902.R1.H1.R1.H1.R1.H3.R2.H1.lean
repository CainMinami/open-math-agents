import OMAReductions.R_oeis_a257902_R1_H1_R1_H1_R1_H3_R2
import Mathlib

open Finset OMA.S_oeis_a257902 OMA.R_oeis_a257902_R1

namespace KimberlingChains

/-- Each blocked launch has an earlier endpoint. -/
lemma redirect {d z : ℤ} (hz : 0 < z) {N i : ℕ} (hi : i < N)
    (miss : ∀ j ≤ N, y 0 d j ≠ z) (hy : z ≤ y 0 d (i+1)) :
    ∃ j < i, x 0 d (j+1) = x 0 d i + z := by
  have hx : 0 ≤ x 0 d i := by
    cases i with
    | zero => exact le_rfl
    | succ i => exact (x_pos 0 d i).le
  by_contra! h
  have hle := (spec 0 d i).2 z (by omega) (fun j hj => miss j (by omega)) (by
    intro j hj
    cases j with
    | zero => change (0 : ℤ) ≠ _; omega
    | succ j => exact h j (by omega))
  exact miss (i+1) hi (le_antisymm hle hy)

/-- Telescope the excess jump lengths along all chains in one strip.
Only endpoints with no incoming edge need to pay the remaining length. -/
lemma balance {d z L U : ℤ} {N : ℕ} (hz : 0 < z)
    (miss : ∀ j ≤ N, y 0 d j ≠ z)
    (S : Finset ℕ) (hs : S = (range N).filter (fun i => L ≤ x 0 d (i+1) ∧ x 0 d (i+1) ≤ U))
    (A : Finset ℕ) (ha : A = S.filter (fun i => z < y 0 d (i+1) ∧ L ≤ x 0 d i + z)) :
    (∑ i ∈ A, (y 0 d (i+1) - z)) ≤ ∑ j ∈ S \ A, (U - x 0 d (j+1)) := by
  have hsub : A ⊆ S := ha ▸ filter_subset _ _
  have hmap : A.image (fun i => x 0 d i + z) ⊆ S.image (fun j => x 0 d (j+1)) := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    rw [ha] at hi
    obtain ⟨his,hy,hl⟩ := mem_filter.mp hi
    rw [hs] at his
    obtain ⟨hin,_,hu⟩ := mem_filter.mp his
    obtain ⟨j,hj,he⟩ := redirect hz (mem_range.mp hin) miss hy.le
    refine mem_image.mpr ⟨j,?_,he⟩
    rw [hs]
    rw [x_succ] at hu
    exact mem_filter.mpr ⟨mem_range.mpr (hj.trans (mem_range.mp hin)),by omega⟩
  have hinj : Function.Injective (fun i => x 0 d i + z) :=
    fun _ _ he => x_inj 0 d (add_right_cancel he)
  have hend : Function.Injective (fun i => x 0 d (i+1)) :=
    fun _ _ he => Nat.succ.inj (x_inj 0 d he)
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun v => U-v) hmap (by
    intro v hv _
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    rw [hs] at hi
    exact sub_nonneg.mpr (mem_filter.mp hi).2.2)
  rw [sum_image hinj.injOn, sum_image hend.injOn, ← sum_sdiff hsub] at hh
  have e : (∑ i ∈ A, (U - (x 0 d i + z))) =
      (∑ i ∈ A, (y 0 d (i+1) - z)) + ∑ i ∈ A, (U - x 0 d (i+1)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [x_succ]
    ring
  rw [e] at hh
  exact le_of_add_le_add_right hh


lemma triangular (s : Finset ℤ) (hp : ∀ x ∈ s, 0 < x) :
    (s.card : ℤ) * (s.card+1 : ℤ) ≤ 2 * ∑ x ∈ s, x := by
  induction s using Finset.strongInductionOn
  rename_i s ih
  · by_cases hne : s.Nonempty
    · let m := s.max' hne
      have hm : m ∈ s := max'_mem s hne
      have pos := hp m hm
      have sub : s ⊆ Icc (1:ℤ) m := by
        intro x hx
        exact mem_Icc.mpr ⟨hp x hx, le_max' s x hx⟩
      have hc : (s.card : ℤ) ≤ m := by
        have := card_le_card sub
        rw [Int.card_Icc] at this
        omega
      have hh := ih (s.erase m) (erase_ssubset hm) (fun x hx => hp _ (mem_of_mem_erase hx))
      have hcard := card_erase_add_one hm
      have e : (s.card : ℤ) = ((s.erase m).card : ℤ) + 1 := by omega
      rw [← add_sum_erase s (fun x => x) hm]
      nlinarith
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

theorem limit (d z L U : ℤ) (N : ℕ) (hz : 0 < z)
    (miss : ∀ j ≤ N, y 0 d j ≠ z)
    (S : Finset ℕ) (hs : S = (range N).filter (fun i => L ≤ x 0 d (i+1) ∧ x 0 d (i+1) ≤ U))
    (A : Finset ℕ) (ha : A = S.filter (fun i => z < y 0 d (i+1) ∧ L ≤ x 0 d i + z)) :
    (A.card : ℤ) * (A.card+1 : ℤ) ≤ 2 * ∑ j ∈ S \ A, (U - x 0 d (j+1)) := by
  have hinj : Function.Injective (fun i => y 0 d (i+1) - z) :=
    fun _ _ he => Nat.succ.inj (y_inj 0 d (sub_left_inj.mp he))
  have ht := triangular (A.image (fun i => y 0 d (i+1) - z)) (by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    rw [ha] at hi
    exact sub_pos.mpr (mem_filter.mp hi).2.1)
  rw [card_image_of_injective _ hinj, sum_image hinj.injOn] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (balance hz miss S hs A ha) (by decide))

end KimberlingChains
theorem OMA.solution : OMA.R_oeis_a257902_R1_H1_R1_H1_R1_H3_R2.H1 :=
  KimberlingChains.limit

