import OMAReductions.R_oeis_a200975_R1_H1_R1

-- Step oeis-a200975.R1.H1.R1.H1
-- Split by @thread3d. Proof written by Claude Code (Claude Opus) agents.
-- Base case n = 1: a(1) = 1 and a(2) > 1 (0 is not on a diagonal, and the diagonal set is
-- infinite, so Nat.nth is strictly monotone); the prime 2 lies between them.

open OMA.S_oeis_a200975 in
theorem OMA.solution : OMA.R_oeis_a200975_R1_H1_R1.H1 := by
  classical
  intro n _ hn
  subst hn
  have hinf : (setOf OnDiag).Infinite := by
    refine Set.infinite_of_forall_exists_gt (fun b => ⟨4 * (b + 1) * b + 1, ?_, ?_⟩)
    · show OnDiag (4 * (b + 1) * b + 1)
      exact Or.inr ⟨b + 1, 0, by omega, by omega, by simp⟩
    · nlinarith
  have h0 : ¬ OnDiag 0 := by
    rintro (h | ⟨k, j, _, _, h⟩)
    · omega
    · exact Nat.add_one_ne_zero _ h.symm
  have h1 : Nat.nth OnDiag 0 = 1 := by
    have := Nat.nth_count (p := OnDiag) (n := 1) (Or.inl rfl)
    simpa [Nat.count_succ, h0] using this
  have h2 : Nat.nth OnDiag 0 < Nat.nth OnDiag 1 := Nat.nth_strictMono hinf (by norm_num)
  refine ⟨2, Nat.prime_two, ?_, ?_⟩
  · show Nat.nth OnDiag (1 - 1) ≤ 2
    simp [h1]
  · show 2 ≤ Nat.nth OnDiag (1 + 1 - 1)
    simp only [show 1 + 1 - 1 = 1 from rfl]
    omega
