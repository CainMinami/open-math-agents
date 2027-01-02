import OMAReductions.R_OeisA228425_conjecture_2_R2_H1_R1_H2_R1

-- Step OeisA228425.conjecture_2.R2.H1.R1.H2.R1.H1
-- Twelve values of k in 2001..4000 meet the prime hypotheses.
-- For each, one n at most 14 makes every polygonal split composite.

namespace PolySplit

theorem works_2025 :
    ∃ m : ℕ, 1 < m ∧ ∀ x y : ℕ, 0 < x → 0 < y → x + y = m →
      ¬ Nat.Prime (Nat.polygonalNumber 2025 x + Nat.polygonalNumber 2026 y) := by
  refine ⟨11, by norm_num, ?_⟩
  intro x y hx hy hxy
  have hx1 : 1 ≤ x := by omega
  have hx2 : x ≤ 10 := by omega
  have hy1 : 1 ≤ y := by omega
  have hy2 : y ≤ 10 := by omega
  interval_cases x <;> interval_cases y <;> first | (refine absurd hxy ?_; norm_num; done) | (norm_num [Nat.polygonalNumber]; done)

theorem works_2079 :
    ∃ m : ℕ, 1 < m ∧ ∀ x y : ℕ, 0 < x → 0 < y → x + y = m →
      ¬ Nat.Prime (Nat.polygonalNumber 2079 x + Nat.polygonalNumber 2080 y) := by
  refine ⟨8, by norm_num, ?_⟩
  intro x y hx hy hxy
  have hx1 : 1 ≤ x := by omega
  have hx2 : x ≤ 7 := by omega
  have hy1 : 1 ≤ y := by omega
  have hy2 : y ≤ 7 := by omega
  interval_cases x <;> interval_cases y <;> first | (refine absurd hxy ?_; norm_num; done) | (norm_num [Nat.polygonalNumber]; done)

theorem works_2295 :
    ∃ m : ℕ, 1 < m ∧ ∀ x y : ℕ, 0 < x → 0 < y → x + y = m →
      ¬ Nat.Prime (Nat.polygonalNumber 2295 x + Nat.polygonalNumber 2296 y) := by
  refine ⟨7, by norm_num, ?_⟩
  intro x y hx hy hxy
  have hx1 : 1 ≤ x := by omega
  have hx2 : x ≤ 6 := by omega
  have hy1 : 1 ≤ y := by omega
  have hy2 : y ≤ 6 := by omega
  interval_cases x <;> interval_cases y <;> first | (refine absurd hxy ?_; norm_num; done) | (norm_num [Nat.polygonalNumber]; done)

theorem works_2415 :
    ∃ m : ℕ, 1 < m ∧ ∀ x y : ℕ, 0 < x → 0 < y → x + y = m →
      ¬ Nat.Prime (Nat.polygonalNumber 2415 x + Nat.polygonalNumber 2416 y) := by
  refine ⟨12, by norm_num, ?_⟩
  intro x y hx hy hxy
  have hx1 : 1 ≤ x := by omega
  have hx2 : x ≤ 11 := by omega
  have hy1 : 1 ≤ y := by omega
  have hy2 : y ≤ 11 := by omega
  interval_cases x <;> interval_cases y <;> first | (refine absurd hxy ?_; norm_num; done) | (norm_num [Nat.polygonalNumber]; done)

theorem works_2589 :
    ∃ m : ℕ, 1 < m ∧ ∀ x y : ℕ, 0 < x → 0 < y → x + y = m →
      ¬ Nat.Prime (Nat.polygonalNumber 2589 x + Nat.polygonalNumber 2590 y) := by
  refine ⟨8, by norm_num, ?_⟩
  intro x y hx hy hxy
  have hx1 : 1 ≤ x := by omega
  have hx2 : x ≤ 7 := by omega
  have hy1 : 1 ≤ y := by omega
  have hy2 : y ≤ 7 := by omega
  interval_cases x <;> interval_cases y <;> first | (refine absurd hxy ?_; norm_num; done) | (norm_num [Nat.polygonalNumber]; done)

theorem works_2655 :
    ∃ m : ℕ, 1 < m ∧ ∀ x y : ℕ, 0 < x → 0 < y → x + y = m →
      ¬ Nat.Prime (Nat.polygonalNumber 2655 x + Nat.polygonalNumber 2656 y) := by
  refine ⟨13, by norm_num, ?_⟩
  intro x y hx hy hxy
  have hx1 : 1 ≤ x := by omega
  have hx2 : x ≤ 12 := by omega
  have hy1 : 1 ≤ y := by omega
  have hy2 : y ≤ 12 := by omega
  interval_cases x <;> interval_cases y <;> first | (refine absurd hxy ?_; norm_num; done) | (norm_num [Nat.polygonalNumber]; done)

theorem works_2685 :
    ∃ m : ℕ, 1 < m ∧ ∀ x y : ℕ, 0 < x → 0 < y → x + y = m →
      ¬ Nat.Prime (Nat.polygonalNumber 2685 x + Nat.polygonalNumber 2686 y) := by
  refine ⟨7, by norm_num, ?_⟩
  intro x y hx hy hxy
  have hx1 : 1 ≤ x := by omega
  have hx2 : x ≤ 6 := by omega
  have hy1 : 1 ≤ y := by omega
  have hy2 : y ≤ 6 := by omega
  interval_cases x <;> interval_cases y <;> first | (refine absurd hxy ?_; norm_num; done) | (norm_num [Nat.polygonalNumber]; done)

theorem works_2727 :
    ∃ m : ℕ, 1 < m ∧ ∀ x y : ℕ, 0 < x → 0 < y → x + y = m →
      ¬ Nat.Prime (Nat.polygonalNumber 2727 x + Nat.polygonalNumber 2728 y) := by
  refine ⟨9, by norm_num, ?_⟩
  intro x y hx hy hxy
  have hx1 : 1 ≤ x := by omega
  have hx2 : x ≤ 8 := by omega
  have hy1 : 1 ≤ y := by omega
  have hy2 : y ≤ 8 := by omega
  interval_cases x <;> interval_cases y <;> first | (refine absurd hxy ?_; norm_num; done) | (norm_num [Nat.polygonalNumber]; done)

theorem works_3117 :
    ∃ m : ℕ, 1 < m ∧ ∀ x y : ℕ, 0 < x → 0 < y → x + y = m →
      ¬ Nat.Prime (Nat.polygonalNumber 3117 x + Nat.polygonalNumber 3118 y) := by
  refine ⟨14, by norm_num, ?_⟩
  intro x y hx hy hxy
  have hx1 : 1 ≤ x := by omega
  have hx2 : x ≤ 13 := by omega
  have hy1 : 1 ≤ y := by omega
  have hy2 : y ≤ 13 := by omega
  interval_cases x <;> interval_cases y <;> first | (refine absurd hxy ?_; norm_num; done) | (norm_num [Nat.polygonalNumber]; done)

theorem works_3135 :
    ∃ m : ℕ, 1 < m ∧ ∀ x y : ℕ, 0 < x → 0 < y → x + y = m →
      ¬ Nat.Prime (Nat.polygonalNumber 3135 x + Nat.polygonalNumber 3136 y) := by
  refine ⟨8, by norm_num, ?_⟩
  intro x y hx hy hxy
  have hx1 : 1 ≤ x := by omega
  have hx2 : x ≤ 7 := by omega
  have hy1 : 1 ≤ y := by omega
  have hy2 : y ≤ 7 := by omega
  interval_cases x <;> interval_cases y <;> first | (refine absurd hxy ?_; norm_num; done) | (norm_num [Nat.polygonalNumber]; done)

theorem works_3819 :
    ∃ m : ℕ, 1 < m ∧ ∀ x y : ℕ, 0 < x → 0 < y → x + y = m →
      ¬ Nat.Prime (Nat.polygonalNumber 3819 x + Nat.polygonalNumber 3820 y) := by
  refine ⟨7, by norm_num, ?_⟩
  intro x y hx hy hxy
  have hx1 : 1 ≤ x := by omega
  have hx2 : x ≤ 6 := by omega
  have hy1 : 1 ≤ y := by omega
  have hy2 : y ≤ 6 := by omega
  interval_cases x <;> interval_cases y <;> first | (refine absurd hxy ?_; norm_num; done) | (norm_num [Nat.polygonalNumber]; done)

theorem works_3927 :
    ∃ m : ℕ, 1 < m ∧ ∀ x y : ℕ, 0 < x → 0 < y → x + y = m →
      ¬ Nat.Prime (Nat.polygonalNumber 3927 x + Nat.polygonalNumber 3928 y) := by
  refine ⟨10, by norm_num, ?_⟩
  intro x y hx hy hxy
  have hx1 : 1 ≤ x := by omega
  have hx2 : x ≤ 9 := by omega
  have hy1 : 1 ≤ y := by omega
  have hy2 : y ≤ 9 := by omega
  interval_cases x <;> interval_cases y <;> first | (refine absurd hxy ?_; norm_num; done) | (norm_num [Nat.polygonalNumber]; done)

end PolySplit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem OMA.solution : OMA.R_OeisA228425_conjecture_2_R2_H1_R1_H2_R1.H1 := by
  intro k hlo hhi hmod hp1 hp2 ho1 ho2
  obtain ⟨t, rfl⟩ : ∃ t, k = 6 * t + 3 := ⟨k / 6, by omega⟩
  have ht1 : 333 ≤ t := by omega
  have ht2 : t ≤ 666 := by omega
  interval_cases t <;> first | (refine absurd hp1 ?_; norm_num; done) | (refine absurd hp2 ?_; norm_num; done) | (cases ho1 with | inl h => (refine absurd h ?_; norm_num; done) | inr h => (refine absurd h ?_; norm_num; done)) | (cases ho2 with | inl h => (refine absurd h ?_; norm_num; done) | inr h => (refine absurd h ?_; norm_num; done)) | (rw [show (6 * 337 + 3) = 2025 by norm_num]; exact PolySplit.works_2025) | (rw [show (6 * 346 + 3) = 2079 by norm_num]; exact PolySplit.works_2079) | (rw [show (6 * 382 + 3) = 2295 by norm_num]; exact PolySplit.works_2295) | (rw [show (6 * 402 + 3) = 2415 by norm_num]; exact PolySplit.works_2415) | (rw [show (6 * 431 + 3) = 2589 by norm_num]; exact PolySplit.works_2589) | (rw [show (6 * 442 + 3) = 2655 by norm_num]; exact PolySplit.works_2655) | (rw [show (6 * 447 + 3) = 2685 by norm_num]; exact PolySplit.works_2685) | (rw [show (6 * 454 + 3) = 2727 by norm_num]; exact PolySplit.works_2727) | (rw [show (6 * 519 + 3) = 3117 by norm_num]; exact PolySplit.works_3117) | (rw [show (6 * 522 + 3) = 3135 by norm_num]; exact PolySplit.works_3135) | (rw [show (6 * 636 + 3) = 3819 by norm_num]; exact PolySplit.works_3819) | (rw [show (6 * 654 + 3) = 3927 by norm_num]; exact PolySplit.works_3927)

