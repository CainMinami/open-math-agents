import OMAReductions.R_oeis_a230667_R1_H1_R1_H2_R1

-- OEIS A230667, conjecture by Shyam Sunder Gupta.
-- Statement by @JeremyDevs, mod-20 reduction by @DevinWatson,
-- interval split by @walterreade.
open OMA.S_oeis_a230667

-- A failure among the first three terms suffices on this interval.
private def earlyFailure (m : ℕ) : Bool :=
  (List.range 3).any fun i =>
    let x := m + 2 * i
    decide (¬ (x.Prime ∨ (1 < x ∧ 2 ^ (x - 1) % x = 1)))

private theorem check19 : (List.range 16).all (fun i => earlyFailure (319 + 20*i)) = true := by
  decide +kernel

private theorem check1 : (List.range 16).all (fun i => earlyFailure (321 + 20*i)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a230667_R1_H1_R1_H2_R1.H1 := by
  intro m lo hi residue good
  have h : earlyFailure m = true := by
    rcases residue with h1 | h19
    · have he := List.all_eq_true.1 check1 (m / 20 - 16) (List.mem_range.2 (by omega))
      change earlyFailure (321 + 20 * (m / 20 - 16)) = true at he
      rwa [show 321 + 20 * (m / 20 - 16) = m by omega] at he
    · have he := List.all_eq_true.1 check19 (m / 20 - 15) (List.mem_range.2 (by omega))
      change earlyFailure (319 + 20 * (m / 20 - 15)) = true at he
      rwa [show 319 + 20 * (m / 20 - 15) = m by omega] at he
  unfold earlyFailure at h
  obtain ⟨i, hi', bad⟩ := List.any_eq_true.1 h
  have hi3 := List.mem_range.1 hi'
  exact of_decide_eq_true bad (good i (by omega))
