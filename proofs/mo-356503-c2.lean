import OMAStatements.S_mo_356503_c2

open CategoryTheory CategoryTheory.Limits OMA.S_mo_356503_c2

theorem OMA.solution : type_of% @OMA.S_mo_356503_c2.main := by
  intro C cat A B J K cJ cK hJ hK commute P closed generate s
  refine ⟨fun F => ?_⟩
  let D := completion K P
  have h : D (limit (F ⋙ D.ι)) := by
    intro Q hPQ hQ
    apply generate s (F ⋙ D.ι) (fun j => (F.obj j).property)
      (fun G => Q (limit G))
    · intro G hG
      exact hPQ _ (P.prop_limit G hG)
    · intro t
      constructor
      rintro G ⟨p⟩
      exact Q.prop_of_isColimit (isColimitOfPreserves (lim (J := J s) (C := C))
        p.isColimit) p.prop_diag_obj
  letI : CreatesLimit F D.ι := createsLimitFullSubcategoryInclusion F h
  exact hasLimit_of_created F D.ι
