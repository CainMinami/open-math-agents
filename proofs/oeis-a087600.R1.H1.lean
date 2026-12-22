import OMAReductions.R_oeis_a087600_R1

open OMA.S_oeis_a087600

private lemma isTri_of_sq {m s : ℕ} (h : 8 * m + 1 = s ^ 2) : isTriangular m := by
  unfold isTriangular
  rw [h, sq s, Nat.sqrt_eq]
  ring

private lemma a_pos_of_witness {n k : ℕ}
    (hk_range : k < Nat.sqrt (2 * 10 ^ n) + 1)
    (hlo : 10 ^ (n - 1) ≤ triangular k) (hhi : triangular k < 10 ^ n)
    (hin : inA087597 (triangular k)) (htpos : 0 < triangular k) : a n ≠ 0 := by
  unfold a
  have hmem : k ∈ (Finset.range (Nat.sqrt (2 * 10 ^ n) + 1)).filter (fun k =>
      10 ^ (n - 1) ≤ triangular k ∧ triangular k < 10 ^ n ∧ inA087597 (triangular k)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_range, hlo, hhi, hin⟩
  have hle : triangular k ≤ ((Finset.range (Nat.sqrt (2 * 10 ^ n) + 1)).filter (fun k =>
      10 ^ (n - 1) ≤ triangular k ∧ triangular k < 10 ^ n ∧ inA087597 (triangular k))).sup triangular :=
    Finset.le_sup (f := triangular) hmem
  omega

theorem OMA.solution : OMA.R_oeis_a087600_R1.H1 := by
  intro n hn1 hn3
  have hc : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hc with rfl | rfl | rfl
  · refine a_pos_of_witness (k := 1) ?_ (by decide) (by decide) ?_ (by decide)
    · have h4 : 2 ^ 2 ≤ 2 * 10 ^ 1 := by norm_num
      have hs : 2 ≤ Nat.sqrt (2 * 10 ^ 1) := Nat.le_sqrt.mpr (by norm_num)
      omega
    · refine ⟨isTri_of_sq (s := 3) (by decide), ?_⟩
      have had : adjacentDifferences (triangular 1) = 0 := by decide
      rw [had]; exact isTri_of_sq (s := 1) (by norm_num)
  · refine a_pos_of_witness (k := 6) ?_ (by decide) (by decide) ?_ (by decide)
    · have hs : 14 ≤ Nat.sqrt (2 * 10 ^ 2) := Nat.le_sqrt.mpr (by norm_num)
      omega
    · refine ⟨isTri_of_sq (s := 13) (by decide), ?_⟩
      have had : adjacentDifferences (triangular 6) = 1 := by decide
      rw [had]; exact isTri_of_sq (s := 3) (by norm_num)
  · refine a_pos_of_witness (k := 18) ?_ (by decide) (by decide) ?_ (by decide)
    · have hs : 44 ≤ Nat.sqrt (2 * 10 ^ 3) := Nat.le_sqrt.mpr (by norm_num)
      omega
    · refine ⟨isTri_of_sq (s := 37) (by decide), ?_⟩
      have had : adjacentDifferences (triangular 18) = 66 := by decide
      rw [had]; exact isTri_of_sq (s := 23) (by norm_num)
