import OMAReductions.R_oeis_a002049_R1

-- Step oeis-a002049.R1.H2
-- Credit: @PythonProgrammer77
-- MacMahon's segmented numbers, https://oeis.org/A002048 and A002049.
-- The earlier parent note by @huynd2210 also observes strict increase.
-- The arguments here were derived directly from the recursion.
-- Statement by @Dugongue. The split by @adavidzh asks about sequences
-- with repetitions. We rule these out and prove two covering properties
-- for the injective case. Andrews' asymptotic remains open.

namespace OMA.P_oeis_a002049_R1_H2
open OMA.S_oeis_a002049 Finset

variable {s : ℕ → ℕ}

/-- A number larger than the whole prefix and the last term witnesses
nonemptiness of the set defining the next term. -/
theorem eligible (hs : IsSegmented s) (n : ℕ) :
    s n < s (n+1) ∧ ∀ i j, i < j → j ≤ n → blockSum s i j ≠ s (n+1) := by
  rw [hs.2 n]
  apply Nat.sInf_mem (s := {m : ℕ | s n < m ∧
    ∀ i j, i < j → j ≤ n → blockSum s i j ≠ m})
  refine ⟨s n + (∑ k ∈ range (n+1), s k) + 1, by omega, ?_⟩
  intro i j _ hj
  have sub : Icc i j ⊆ range (n+1) := by
    intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp hk).2.trans hj))
  have h : blockSum s i j ≤ ∑ k ∈ range (n+1), s k :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  omega

theorem increasing (hs : IsSegmented s) : StrictMono s :=
  strictMono_nat_of_lt_succ fun n => (eligible hs n).1

theorem lower (hs : IsSegmented s) (n : ℕ) : n < s n := by
  induction n with
  | zero => rw [hs.1]; decide
  | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (eligible hs n).1)

/-- Every positive integer below the next term is already represented
by a nonempty interval of the prefix, including singleton intervals. -/
theorem covered (hs : IsSegmented s) (n m : ℕ) (hm : 0 < m) (lt : m < s n) :
    ∃ i j, i ≤ j ∧ j < n ∧ blockSum s i j = m := by
  induction n with
  | zero => rw [hs.1] at lt; omega
  | succ n ih =>
    rcases lt_trichotomy m (s n) with h|h|h
    · obtain ⟨i,j,hi,hj,e⟩ := ih h
      exact ⟨i,j,hi,by omega,e⟩
    · exact ⟨n,n,le_rfl,by omega,by simp [blockSum,h]⟩
    · by_contra bad
      rw [hs.2 n] at lt
      apply lt.not_ge
      apply Nat.sInf_le
      refine ⟨h,fun i j ij jn e => ?_⟩
      exact bad ⟨i,j,ij.le,by omega,e⟩

/-- The omitted positive integers are exactly the sums of two or more
consecutive terms. No later term is needed to explain an earlier gap. -/
theorem omitted (hs : IsSegmented s) (m : ℕ) (hm : 0 < m) :
    m ∉ Set.range s ↔ ∃ i j, i < j ∧ blockSum s i j = m := by
  constructor
  · intro miss
    obtain ⟨i,j,ij,_,e⟩ := covered hs m m hm (lower hs m)
    rcases ij.eq_or_lt with rfl|h
    · simp [blockSum] at e
      exact False.elim (miss ⟨_,e⟩)
    · exact ⟨i,j,h,e⟩
  · rintro ⟨i,j,ij,e⟩ ⟨n,hn⟩
    have sub : ({i,j} : Finset ℕ) ⊆ Icc i j := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rw [mem_Icc]
      rcases ha with rfl|rfl <;> omega
    have h : s i + s j ≤ blockSum s i j := by
      simpa [ij.ne,blockSum] using
        (sum_le_sum_of_subset_of_nonneg (f := s) sub (fun _ _ _ => Nat.zero_le _))
    have := lower hs i
    have jn : j < n := (increasing hs).lt_iff_lt.mp (by omega)
    cases n with
    | zero => omega
    | succ n => exact (eligible hs n).2 i j ij (by omega) (e.trans hn.symm)

/-- In zero-based indexing, s(n) is at most 1 + n(n+1)/2. -/
theorem quadratic (hs : IsSegmented s) (n : ℕ) :
    2 * (s n - 1) ≤ n*(n+1) := by
  let blocks := fun j => (range (j+1)).image (fun i => blockSum s i j)
  have sub : Ico 1 (s n) ⊆ (range n).biUnion blocks := by
    intro m hm
    obtain ⟨i,j,ij,jn,e⟩ := covered hs n m (mem_Ico.mp hm).1 (mem_Ico.mp hm).2
    exact mem_biUnion.mpr ⟨j,mem_range.mpr jn,
      mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le ij),e⟩⟩
  have upper : s n - 1 ≤ ∑ j ∈ range n, (j+1) := by
    rw [← Nat.card_Ico]
    exact (card_le_card sub).trans (card_biUnion_le.trans
      (sum_le_sum (fun j _ => card_image_le.trans (card_range _).le)))
  have dbl : 2 * (∑ j ∈ range n, (j+1)) = n*(n+1) := by
    clear sub upper
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,mul_add,ih]; ring
  exact (Nat.mul_le_mul_left 2 upper).trans dbl.le

end OMA.P_oeis_a002049_R1_H2

theorem OMA.solution : OMA.R_oeis_a002049_R1.H2 := by
  intro s repeats hs
  exact (repeats (OMA.P_oeis_a002049_R1_H2.increasing hs).injective).elim
