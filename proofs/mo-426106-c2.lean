import OMAStatements.S_mo_426106_c2

open OMA.S_mo_426106_c2

theorem OMA.solution : type_of% @OMA.S_mo_426106_c2.main := by
  intro D i j k A B R _ _ _
  unfold ChoiceT
  refine ⟨D.lam _ (fun h => ?_)⟩
  let p := fun x : D.Tm A => D.fst (D.app h x)
  let g := fun x : D.Tm A => D.fst (p x)
  refine D.inc (D.pair _ (D.lam (fun _ : D.Tm A => B) g) (D.lam _ (fun x => ?_)))
  rw [D.beta]
  exact D.snd (p x)
