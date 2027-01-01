import OMAStatements.S_oeis_a138551_c2

open OMA.S_oeis_a138551_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a138551_c2.main := by
  intro μ _ family _ h
  filter_upwards [h] with C hC
  intro n
  exact hC (fun v => v 3 ^ n) ((continuous_apply (3 : Fin 7)).pow n)
