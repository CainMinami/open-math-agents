import OMAStatements.S_arxiv_2610_33897_c2

namespace Lane_arxiv_2610_33897_c2

open OMA.S_arxiv_2610_33897_c2

theorem budget (x : ℕ → ℤ) (N L : ℕ) :
    ∑ k ∈ Finset.Icc 1 L, visits x k N ≤ N + 1 := by
  classical
  have hdisj : ∀ i ∈ Finset.Icc 1 L, ∀ j ∈ Finset.Icc 1 L, i ≠ j →
      Disjoint ((Finset.range (N + 1)).filter (fun n => x n = (i : ℤ)))
        ((Finset.range (N + 1)).filter (fun n => x n = (j : ℤ))) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.2 ?_
    intro n hn hn'
    rw [Finset.mem_filter] at hn hn'
    exact hij (by exact_mod_cast hn.2.symm.trans hn'.2)
  have hcard := Finset.card_biUnion hdisj
  have hsub : ((Finset.Icc 1 L).biUnion
      (fun k => (Finset.range (N + 1)).filter (fun n => x n = (k : ℤ))))
      ⊆ Finset.range (N + 1) := by
    refine Finset.biUnion_subset.2 ?_
    intro k _
    exact Finset.filter_subset _ _
  have := Finset.card_le_card hsub
  rw [hcard] at this
  simpa [visits, Finset.card_range] using this

theorem cube_le (m : ℕ) : (m : ℝ) ^ 3 / 3 ≤ ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      push_cast
      nlinarith [ih, sq_nonneg ((m : ℝ)), Nat.cast_nonneg (α := ℝ) m]

theorem pos_le (x : ℕ → ℤ) (h0 : x 0 = 0) (hstep : ∀ n, x (n + 1) ≤ x n + 1) (n : ℕ) :
    x n ≤ (n : ℤ) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
      have := hstep n
      push_cast
      linarith


end Lane_arxiv_2610_33897_c2

open Lane_arxiv_2610_33897_c2 OMA.S_arxiv_2610_33897_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_33897_c2.main := by
  intro x N L c h0 hstep hL hocc
  have hbud : ∑ k ∈ Finset.Icc 1 L, (visits x k N : ℝ) ≤ (N : ℝ) + 1 := by
    have := budget x N L
    have hc : ((∑ k ∈ Finset.Icc 1 L, visits x k N : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) :=
      Nat.cast_le.2 this
    push_cast at hc
    exact hc
  have hone : c * ∑ k ∈ Finset.Icc 1 L, (k : ℝ) ^ 2 ≤ (N : ℝ) + 1 := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum ?_) hbud
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact hocc k hk.1 hk.2
  refine ⟨hone, ?_, ?_⟩
  · intro hc
    have h := mul_le_mul_of_nonneg_left (cube_le L) hc
    calc c * (L : ℝ) ^ 3 / 3 = c * ((L : ℝ) ^ 3 / 3) := by ring
      _ ≤ c * ∑ k ∈ Finset.Icc 1 L, (k : ℝ) ^ 2 := h
      _ ≤ (N : ℝ) + 1 := hone
  · intro hNL
    have hzero : visits x L N = 0 := by
      simp only [visits, Finset.card_eq_zero]
      refine Finset.filter_eq_empty_iff.2 ?_
      intro n hn
      rw [Finset.mem_range] at hn
      have h1 : x n ≤ (n : ℤ) := pos_le x h0 hstep n
      have h2 : (n : ℤ) < (L : ℤ) := by exact_mod_cast by omega
      omega
    have hnp := hocc L hL le_rfl
    rw [hzero] at hnp
    norm_num at hnp
    have hL2 : (0:ℝ) < (L : ℝ) ^ 2 := by positivity
    nlinarith [hnp, hL2]

