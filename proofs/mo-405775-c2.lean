import OMAStatements.S_mo_405775_c2

open OMA.S_mo_405775_c2

private def discreteV (X : Type) : VCat (Set Bool) X where
  hom x y := { _p : Bool | x = y }
  ident x := by ext; simp
  comp x y z := by
    intro p hp
    exact Eq.trans hp.1 hp.2

private def exampleData : Data (discreteV Unit) (discreteV Bool) where
  W _ := {true}
  D _ := true
  weight _ _ := inf_le_right
  diagram _ _ := by intro p _; exact Eq.refl true

theorem OMA.solution : type_of% @OMA.S_mo_405775_c2.main := by
  constructor
  · intro V inst _ I C A B F L h
    have c : Cone F L := by
      intro i
      simpa using (h L ⊤).mp (by rw [B.ident]) i
    refine ⟨c, ?_⟩
    intro S
    change B.hom S.val L = ⊤
    apply top_unique
    apply (h S.val ⊤).mpr
    intro i
    exact inf_le_right.trans (S.property i)
  · refine ⟨discreteV Unit, discreteV Bool, exampleData, ?_, ?_, ?_⟩
    · intro a b
      refine ⟨{p | p ∈ a → p ∈ b}, fun u => ⟨?_, ?_⟩⟩
      · intro h p hp
        exact h hp.1 hp.2
      · intro h p hp ha
        exact h ⟨hp, ha⟩
    · have c : Cone exampleData true := by intro i p _; exact Eq.refl true
      refine ⟨⟨true, c⟩, ?_⟩
      intro S
      have e : S.val = true := S.property () (show true ∈ ({true} : Set Bool) from rfl)
      change (discreteV Bool).hom S.val true = ⊤
      rw [e, (discreteV Bool).ident]
    · rintro ⟨L, h⟩
      -- The probe {false} is disjoint from the weight at every index.
      have allTips (T : Bool) : T = L := by
        have sub := (h T {false}).mpr (by
          intro i p hp
          have e : p = false := hp.1
          have f : p = true := hp.2
          exact False.elim (Bool.false_ne_true (e.symm.trans f)))
        exact sub (show false ∈ ({false} : Set Bool) from rfl)
      exact Bool.false_ne_true ((allTips false).trans (allTips true).symm)
