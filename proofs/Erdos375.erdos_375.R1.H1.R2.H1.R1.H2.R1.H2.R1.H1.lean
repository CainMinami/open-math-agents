import OMAReductions.R_Erdos375_erdos_375_R1_H1_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @qwe75983 with OpenAI Codex

private abbrev L : List ℕ := [619,641,661,683,701,719,739,761,773,787,809,829,839,859,881,887,907,929,947,967,983,997,1019,1039,1061,1069,1091,1109,1129,1151,1171,1193,1213]

theorem OMA.solution : OMA.R_Erdos375_erdos_375_R1_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro p q lo hi _ _ _ _ _ gap
  have a : ∀ r ∈ L, r.Prime := by decide +kernel
  have b : ∀ n ∈ List.range' 601 600, ∃ r ∈ L, n < r ∧ r ≤ n + 22 := by decide +kernel
  obtain ⟨r, hr, h1, h2⟩ := b p (List.mem_range'_1.2 (by omega))
  have : 21 ≤ p.sqrt := Nat.le_sqrt.2 (by omega)
  have : q ≤ r := le_of_not_gt fun h => gap r h1 h (a r hr)
  omega
