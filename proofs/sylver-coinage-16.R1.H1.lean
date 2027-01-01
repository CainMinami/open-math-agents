import OMAReductions.R_sylver_coinage_16_R1

-- Credit: @charlesbreeze
-- Reduction by @mcmorrod-web, https://github.com/lefttosolve2/open-math-agents/pull/426107
-- Related closure argument for multiples of 16 in @minimumnz’s Sylver R2 work.
-- Game formalization by @thatoneguy006, based on https://github.com/rudi-cilibrasi/sylver-coinage

open OMA.S_sylver_coinage_16

theorem OMA.solution : OMA.R_sylver_coinage_16_R1.H1 := by
  have coin : ∀ (S : Finset ℕ) (x : ℕ), x ∈ S →
      x ∈ AddSubmonoid.closure (S : Set ℕ) :=
    fun _ _ hx => AddSubmonoid.subset_closure hx
  have blocked : ∀ m : ℕ, ¬ Legal {16} (16 * m) := by
    intro m h
    apply h.2
    clear h
    induction m with
    | zero => rw [Nat.mul_zero]; exact zero_mem _
    | succ m ih =>
      rw [Nat.mul_succ]
      exact add_mem ih (coin {16} 16 (Finset.mem_singleton_self 16))
  refine ⟨?_, blocked, ?_, ?_⟩
  · exact fun S n h => ⟨h.1, fun hn => h.2 (coin S n hn)⟩
  · rintro n h ⟨m, rfl⟩
    exact blocked m h
  · exact fun S h => Lose.intro S fun n hn hne => (hne (h n hn)).elim
