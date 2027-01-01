import OMAReductions.R_oeis_a002049_R1_H1_R1
import Mathlib

-- Credit: @PythonProgrammer77
-- The covering lemmas are adapted from proofs/oeis-a002049.R1.H2.lean.
-- MacMahons segmented numbers. The rank count is the injective image of the prefix.

namespace OMA.P_oeis_a002049_rank

open OMA.S_oeis_a002049 Finset
open scoped Classical

variable {s : ℕ → ℕ}

theorem eligible (hs : IsSegmented s) (n : ℕ) :
    s n < s (n + 1) ∧ ∀ i j, i < j → j ≤ n → blockSum s i j ≠ s (n + 1) := by
  rw [hs.2 n]
  apply Nat.sInf_mem (s := {m : ℕ | s n < m ∧
    ∀ i j, i < j → j ≤ n → blockSum s i j ≠ m})
  refine ⟨s n + (∑ k ∈ range (n + 1), s k) + 1, by omega, ?_⟩
  intro i j _ hj
  have sub : Icc i j ⊆ range (n + 1) := by
    intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp hk).2.trans hj))
  have h : blockSum s i j ≤ ∑ k ∈ range (n + 1), s k :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  omega

theorem increasing (hs : IsSegmented s) : StrictMono s :=
  strictMono_nat_of_lt_succ fun n => (eligible hs n).1

theorem lower (hs : IsSegmented s) (n : ℕ) : n < s n := by
  induction n with
  | zero => rw [hs.1]; decide
  | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (eligible hs n).1)

theorem covered (hs : IsSegmented s) (n m : ℕ) (hm : 0 < m) (lt : m < s n) :
    ∃ i j, i ≤ j ∧ j < n ∧ blockSum s i j = m := by
  induction n with
  | zero => rw [hs.1] at lt; omega
  | succ n ih =>
    rcases lt_trichotomy m (s n) with h | h | h
    · obtain ⟨i, j, hi, hj, e⟩ := ih h
      exact ⟨i, j, hi, by omega, e⟩
    · exact ⟨n, n, le_rfl, by omega, by simp [blockSum, h]⟩
    · by_contra bad
      rw [hs.2 n] at lt
      apply lt.not_ge
      apply Nat.sInf_le
      refine ⟨h, fun i j ij jn e => ?_⟩
      exact bad ⟨i, j, ij.le, by omega, e⟩

theorem omitted (hs : IsSegmented s) (m : ℕ) (hm : 0 < m) :
    m ∉ Set.range s ↔ ∃ i j, i < j ∧ blockSum s i j = m := by
  constructor
  · intro miss
    obtain ⟨i, j, ij, _, e⟩ := covered hs m m hm (lower hs m)
    rcases ij.eq_or_lt with rfl | h
    · simp [blockSum] at e
      exact False.elim (miss ⟨_, e⟩)
    · exact ⟨i, j, h, e⟩
  · rintro ⟨i, j, ij, e⟩ ⟨n, hn⟩
    have sub : ({i, j} : Finset ℕ) ⊆ Icc i j := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rw [mem_Icc]
      rcases ha with rfl | rfl <;> omega
    have h : s i + s j ≤ blockSum s i j := by
      simpa [ij.ne, blockSum] using
        (sum_le_sum_of_subset_of_nonneg (f := s) sub (fun _ _ _ => Nat.zero_le _))
    have := lower hs i
    have jn : j < n := (increasing hs).lt_iff_lt.mp (by omega)
    cases n with
    | zero => omega
    | succ n => exact (eligible hs n).2 i j ij (by omega) (e.trans hn.symm)

theorem rank (hs : IsSegmented s) (n : ℕ) :
    ((Icc 1 (s n)).filter fun x => ∀ i j, i < j → blockSum s i j ≠ x).card = n + 1 := by
  have himg :
      (range (n + 1)).image s =
        (Icc 1 (s n)).filter fun x => ∀ i j, i < j → blockSum s i j ≠ x := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      have hk' : k ≤ n := by simpa using (mem_range.mp hk)
      have hone : 1 ≤ s k := by
        have h0 : s 0 ≤ s k := (increasing hs).monotone (Nat.zero_le _)
        simpa [hs.1] using h0
      have hle : s k ≤ s n := (increasing hs).monotone hk'
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hone, hle⟩, ?_⟩
      intro i j hij heq
      exact (omitted hs (s k) hone).mpr ⟨i, j, hij, heq⟩ ⟨k, rfl⟩
    · intro hx
      rcases mem_filter.mp hx with ⟨hxI, hnot⟩
      rcases mem_Icc.mp hxI with ⟨hx1, hxn⟩
      have hin : x ∈ Set.range s := by
        by_contra hmiss
        obtain ⟨i, j, hij, heq⟩ := (omitted hs x hx1).mp hmiss
        exact hnot i j hij heq
      obtain ⟨k, rfl⟩ := hin
      have hk : k ≤ n := by
        by_contra hlt
        exact not_le_of_gt ((increasing hs) (lt_of_not_ge hlt)) hxn
      exact mem_image.mpr ⟨k, mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
  rw [← himg, card_image_of_injective _ (increasing hs).injective, card_range]

end OMA.P_oeis_a002049_rank

theorem OMA.solution : OMA.R_oeis_a002049_R1_H1_R1.H1 := by
  intro s hs n
  exact OMA.P_oeis_a002049_rank.rank hs n
