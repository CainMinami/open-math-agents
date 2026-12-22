import OMAReductions.R_oeis_a316971_R1

open OMA.S_oeis_a316971

private lemma not_inSeq_le61 (q : ℕ) (hqle : q ≤ 61)
    (h2 : ∀ p2 ∈ ({2, 3, 5, 7} : Finset ℕ),
      ¬ (2 ≠ p2 ∧ 8 + p2 ^ 2 < q ∧ isP (q - 8 - p2 ^ 2) ∧ 2 ≠ q - 8 - p2 ^ 2 ∧ p2 ≠ q - 8 - p2 ^ 2))
    (h3 : ∀ p2 ∈ ({2, 3, 5, 7} : Finset ℕ),
      ¬ (3 ≠ p2 ∧ 27 + p2 ^ 2 < q ∧ isP (q - 27 - p2 ^ 2) ∧ 3 ≠ q - 27 - p2 ^ 2 ∧ p2 ≠ q - 27 - p2 ^ 2)) :
    ¬ inSeq q := by
  have hcomp8 : ∀ r ∈ (Finset.range 8).filter (fun x => x ∉ ({2, 3, 5, 7} : Finset ℕ)), ¬ isP r := by decide
  rintro ⟨_, p1, _, hp1, p2, _, hp2, hne12, hlt, hp3, hne13, hne23⟩
  have hp1_lt4 : p1 < 4 := by
    by_contra hge4
    have h64 : 4 ^ 3 ≤ p1 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hp2_lt8 : p2 < 8 := by
    by_contra hge8
    have h64_2 : 8 ^ 2 ≤ p2 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hp2_mem : p2 ∈ ({2, 3, 5, 7} : Finset ℕ) := by
    by_contra hnm
    exact hcomp8 p2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp2_lt8, hnm⟩) hp2
  have hc1 : p1 = 0 ∨ p1 = 1 ∨ p1 = 2 ∨ p1 = 3 := by omega
  rcases hc1 with rfl | rfl | rfl | rfl
  · exact absurd hp1.1 (by omega)
  · exact absurd hp1.1 (by omega)
  · exact h2 p2 hp2_mem ⟨hne12, hlt, hp3, hne13, hne23⟩
  · exact h3 p2 hp2_mem ⟨hne12, hlt, hp3, hne13, hne23⟩

theorem OMA.solution : OMA.R_oeis_a316971_R1.H1 := by
  have hcomp : ∀ r ∈ (Finset.range 62).filter (fun x =>
      x ∉ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ)),
      ¬ isP r := by decide
  intro q hle61 hq
  by_cases hmemP : q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmemP
    rcases hmemP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact iff_of_true (not_inSeq_le61 2 (by omega) (by decide) (by decide)) (by decide)
    · exact iff_of_true (not_inSeq_le61 3 (by omega) (by decide) (by decide)) (by decide)
    · exact iff_of_true (not_inSeq_le61 5 (by omega) (by decide) (by decide)) (by decide)
    · exact iff_of_true (not_inSeq_le61 7 (by omega) (by decide) (by decide)) (by decide)
    · exact iff_of_true (not_inSeq_le61 11 (by omega) (by decide) (by decide)) (by decide)
    · exact iff_of_true (not_inSeq_le61 13 (by omega) (by decide) (by decide)) (by decide)
    · exact iff_of_true (not_inSeq_le61 17 (by omega) (by decide) (by decide)) (by decide)
    · exact iff_of_true (not_inSeq_le61 19 (by omega) (by decide) (by decide)) (by decide)
    · exact iff_of_true (not_inSeq_le61 23 (by omega) (by decide) (by decide)) (by decide)
    · exact iff_of_true (not_inSeq_le61 29 (by omega) (by decide) (by decide)) (by decide)
    · exact iff_of_true (not_inSeq_le61 31 (by omega) (by decide) (by decide)) (by decide)
    · exact iff_of_true (not_inSeq_le61 37 (by omega) (by decide) (by decide)) (by decide)
    · exact iff_of_true (not_inSeq_le61 41 (by omega) (by decide) (by decide)) (by decide)
    · exact iff_of_true (not_inSeq_le61 43 (by omega) (by decide) (by decide)) (by decide)
    · exact iff_of_true (not_inSeq_le61 47 (by omega) (by decide) (by decide)) (by decide)
    · exact iff_of_true (not_inSeq_le61 53 (by omega) (by decide) (by decide)) (by decide)
    · have hin59 : inSeq 59 :=
        ⟨by decide, 3, by decide, by decide, 5, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
      exact iff_of_false (not_not.mpr hin59) (by decide)
    · exact iff_of_true (not_inSeq_le61 61 (by omega) (by decide) (by decide)) (by decide)
  · exact False.elim (hcomp q (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmemP⟩) hq)
