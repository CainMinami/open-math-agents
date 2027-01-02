import OMAStatements.S_mo_511601_c2
import Mathlib

-- Problem: mo-511601-c2: acyclicity and even-iterate coloring
-- Upstream: statements/mo-511601-c2.lean (declaration OMA.S_mo_511601_c2.main)
-- Credit: @taka12167
theorem OMA.solution : type_of% @OMA.S_mo_511601_c2.main := by
  intro V E
  refine ⟨fun hwf v => ?_, fun s v₀ hs hac => ?_⟩
  · exact hwf.transGen.induction v (C := fun v => ¬ Relation.TransGen E v v)
      (fun x ih hx => ih x hx hx)
  · have chain : ∀ m d, Relation.TransGen E (s^[m] v₀) (s^[m + d + 1] v₀) := by
      intro m d
      induction d with
      | zero =>
        have e : s^[m + 0 + 1] v₀ = s (s^[m] v₀) := by
          rw [show m + 0 + 1 = m + 1 by omega, Function.iterate_succ_apply']
        rw [e]
        exact Relation.TransGen.single (hs _)
      | succ d ih =>
        have e : s^[m + (d + 1) + 1] v₀ = s (s^[m + d + 1] v₀) := by
          rw [show m + (d + 1) + 1 = (m + d + 1) + 1 by omega, Function.iterate_succ_apply']
        rw [e]
        exact ih.tail (hs _)
    have inj : ∀ m n, m < n → s^[m] v₀ ≠ s^[n] v₀ := by
      intro m n hmn heq
      obtain ⟨d, rfl⟩ : ∃ d, n = m + d + 1 := ⟨n - m - 1, by omega⟩
      have h := chain m d
      rw [← heq] at h
      exact hac _ h
    refine ⟨⟨v₀, 0, rfl⟩, ?_⟩
    rintro v ⟨k, rfl⟩
    refine ⟨s^[2 * k + 1] v₀, ?_, ?_, s^[2 * k + 2] v₀, ?_, ⟨k + 1, ?_⟩⟩
    · rw [Function.iterate_succ_apply']
      exact hs _
    · rintro ⟨j, hj⟩
      rcases lt_or_gt_of_ne (show 2 * k + 1 ≠ 2 * j by omega) with h | h
      · exact inj _ _ h hj
      · exact inj _ _ h hj.symm
    · have e : s^[2 * k + 2] v₀ = s (s^[2 * k + 1] v₀) := by
        rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply']
      rw [e]
      exact hs _
    · rw [show 2 * (k + 1) = 2 * k + 2 by ring]
