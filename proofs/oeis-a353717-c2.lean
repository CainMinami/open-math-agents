import OMAStatements.S_oeis_a353717_c2
import Mathlib

open OMA.S_oeis_a353717_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a353717_c2.main := by
  classical
  intro a ha
  have fresh (i j : Nat) (h : i < j) : a i ≠ a j := by
    cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero =>
        have hi : i = 0 := by omega
        subst i
        rw [ha.1, ha.2.1]
        decide
      | succ j =>
        exact (ha.2.2 j).1.1 i h
  have inj (i j : Nat) (h : a i = a j) : i = j := by
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (fresh i j hlt h).elim
    · exact heq
    · exact (fresh j i hgt h.symm).elim
  refine ⟨inj, ?_, ?_, ?_⟩
  · intro n
    have h : ∃ k, a k = a n := ⟨n, rfl⟩
    unfold index
    rw [dif_pos h, inj _ _ (Classical.choose_spec h)]
  · intro m
    unfold index
    by_cases h : ∃ n, a n = m
    · rw [dif_pos h]
      simp [h]
    · simp [dif_neg h, h]
  · intro hs m
    unfold index
    rw [dif_pos (hs m), Int.toNat_natCast]
    exact Classical.choose_spec (hs m)
