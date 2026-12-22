import OMAReductions.R_oeis_a272303_R1

open OMA.S_oeis_a272303

private def sq136 : Fin 4 → Fin 4 → ℕ
  | 0, 0 => 23 | 0, 1 => 29 | 0, 2 => 41 | 0, 3 => 43
  | 1, 0 => 5  | 1, 1 => 17 | 1, 2 => 31 | 1, 3 => 83
  | 2, 0 => 47 | 2, 1 => 71 | 2, 2 => 11 | 2, 3 => 7
  | 3, 0 => 61 | 3, 1 => 19 | 3, 2 => 53 | 3, 3 => 3

private def sq138 : Fin 4 → Fin 4 → ℕ
  | 0, 0 => 29 | 0, 1 => 31 | 0, 2 => 37 | 0, 3 => 41
  | 1, 0 => 3  | 1, 1 => 11 | 1, 2 => 53 | 1, 3 => 71
  | 2, 0 => 47 | 2, 1 => 79 | 2, 2 => 5  | 2, 3 => 7
  | 3, 0 => 59 | 3, 1 => 17 | 3, 2 => 43 | 3, 3 => 19

theorem OMA.solution : OMA.R_oeis_a272303_R1.H1 :=
  ⟨⟨sq136, by decide, by decide, by decide, by decide⟩,
   ⟨sq138, by decide, by decide, by decide, by decide⟩⟩
