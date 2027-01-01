import OMAStatements.S_mo_231953_c2

open OMA.S_mo_231953_c2 TopologicalSpace

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231953_c2.main) := by
  intro hyp
  obtain ⟨family, _⟩ := hyp 1
  let U : Opens ℝ := ⊤
  let e := family U
  let v : Jets 1 U := ![1, 0]
  let w : Jets 1 U := ![0, 1]
  obtain ⟨x,hx⟩ := e.surjective v
  obtain ⟨y,hy⟩ := e.surjective w
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have eq : b • v = a • w := by
    rw [← hx, ← hy, ← e.map_smul, ← e.map_smul]
    exact congrArg e (congrArg (Ideal.Quotient.mk (imageIdeal 1 U)) (mul_comm b a))
  have ha : a = 0 := by
    have t := congrFun eq 1
    change b * 0 = a * 1 at t
    simpa using t.symm
  rw [ha, map_zero, map_zero] at hx
  have t := congrFun hx 0
  change (0 : B U) = 1 at t
  exact zero_ne_one (congrFun (congrArg Subtype.val t) ⟨0, Set.mem_univ _⟩ : (0 : ℝ) = 1)
