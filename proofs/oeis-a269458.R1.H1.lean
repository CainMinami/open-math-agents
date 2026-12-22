import OMAReductions.R_oeis_a269458_R1

open OMA.S_oeis_a269458

private lemma evil_add_odious (p : ℕ) :
    evilCount p + odiousCount p = ((Finset.range (p + 1)).filter Nat.Prime).card := by
  classical
  unfold evilCount odiousCount
  set s1 := (Finset.range (p + 1)).filter (fun q => q.Prime ∧ Even (nbWeight q))
  set s2 := (Finset.range (p + 1)).filter (fun q => q.Prime ∧ ¬ Even (nbWeight q))
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [s1, s2, Finset.mem_filter] at hq1 hq2
    exact hq2.2.2 hq1.2.2
  have hunion : s1 ∪ s2 = (Finset.range (p + 1)).filter Nat.Prime := by
    ext q
    simp only [s1, s2, Finset.mem_union, Finset.mem_filter]
    by_cases he : Even (nbWeight q) <;> simp [he]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

theorem OMA.solution : OMA.R_oeis_a269458_R1.H1 := by
  refine ⟨evil_add_odious, ⟨by decide, by decide, by decide, by decide⟩,
    fun hunb => Set.infinite_of_forall_exists_gt (fun N => ?_)⟩
  obtain ⟨p, hgt, hp, heq⟩ := hunb (max N 7) (Nat.le_max_right N 7)
  exact ⟨p, ⟨hp, heq⟩, lt_of_le_of_lt (Nat.le_max_left N 7) hgt⟩
