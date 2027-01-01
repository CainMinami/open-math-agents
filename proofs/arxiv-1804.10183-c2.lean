import OMAStatements.S_arxiv_1804_10183_c2
import Mathlib

open OMA.S_arxiv_1804_10183_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_10183_c2.main := by
  classical
  intro x hx k n hn
  have hex : ∃ t, walk x t ≤ -(k : ℤ) := ⟨n, hn⟩
  let t := Nat.find hex
  have ht : walk x t ≤ -(k : ℤ) := Nat.find_spec hex
  have hmin : ∀ s < t, -(k : ℤ) < walk x s := by
    intro s hs
    have := Nat.find_min hex hs
    push_neg at this
    exact this
  have htn : t ≤ n := Nat.find_min' hex hn
  refine ⟨t, htn, ?_, hmin⟩
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · have hw : walk x t = 0 := by rw [h0]; simp [walk]
    have : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    omega
  · obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [hs] at ht ⊢
    have hprev := hmin s (by omega)
    have hstep : walk x (s + 1) = walk x s + x s := by
      simp [walk, Finset.sum_range_succ]
    have := hx s
    omega
