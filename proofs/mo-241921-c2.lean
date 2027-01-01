import OMAStatements.S_mo_241921_c2

open CategoryTheory Opposite OMA.S_mo_241921_c2

theorem OMA.solution : type_of% @OMA.S_mo_241921_c2.main := by
  intro D instD Γ Δ h C instC F hΓ q hq X
  -- 在 X 处求值后，项的作用就是后复合，见证元组及其唯一性都逐字保留。
  exact h (F ⋙ coyoneda.obj (op X)) (fun p hp => hΓ p hp X) q hq
