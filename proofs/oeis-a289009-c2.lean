import OMAStatements.S_oeis_a289009_c2

open OMA.S_oeis_a289009_c2


private def pre := (word 18).take 3867

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem cert : word 18 = pre ++ [true] ∧ pre.count true = 2216 ∧
    pre.length = 3867 := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289009_c2.main) := by
  rintro ⟨a, m, ha, hm, _, _, h⟩
  have e := ha 18 pre [] cert.1
  rw [cert.2.1, cert.2.2] at e
  have u := (h 2217 (by decide)).2
  change a 2217 = 3868 at e
  rw [e] at u
  norm_num at u
  linarith
