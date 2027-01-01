import OMAReductions.R_sylver_coinage_16_R1
import Mathlib

open OMA.S_sylver_coinage_16
open OMA.R_sylver_coinage_16_R1

private theorem mul_mem_closure_16 (m : ℕ) :
    16 * m ∈ AddSubmonoid.closure (({16} : Finset ℕ) : Set ℕ) := by
  have h16 : (16 : ℕ) ∈ AddSubmonoid.closure (({16} : Finset ℕ) : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  simpa [nsmul_eq_mul, mul_comm] using AddSubmonoid.nsmul_mem (AddSubmonoid.closure _) h16 m

theorem OMA.solution : OMA.R_sylver_coinage_16_R1.H1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S n ⟨hpos, hnot⟩
    exact ⟨hpos, fun hmem => hnot (AddSubmonoid.subset_closure hmem)⟩
  · intro m ⟨_, hnot⟩
    exact hnot (mul_mem_closure_16 m)
  · intro n ⟨_, hnot⟩ ⟨m, hm⟩
    exact hnot (hm ▸ mul_mem_closure_16 m)
  · intro S hterm
    exact Lose.intro S fun m hleg hne => absurd (hterm m hleg) hne
