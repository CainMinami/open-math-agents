import OMAStatements.S_mo_255706_c2

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_255706_c2.main := by
  intro Ω ι E m _ _ _ _ _ _ μ _ X Y hx hy H F G
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a, b, fun t => integrable_condExp.congr (h t).2, X, fun t => (h t).1, ?_⟩
    intro t
    filter_upwards [(h t).2] with ω hw
    simp only [Pi.add_apply, Pi.sub_apply, hw]
    abel
  · rintro ⟨a, b, iy, Z, iz, eq⟩
    refine ⟨a, b, fun t => ?_⟩
    have sm : StronglyMeasurable[H t] (Y t) :=
      (Filtration.stronglyAdapted_natural (u := Y) hy t).mono (a t)
    have ir := (iz t).sub (integrable_condExp (m := H t) (f := Z t) (μ := μ))
    refine ⟨((iy t).add ir).congr (eq t).symm, ?_⟩
    refine (condExp_congr_ae (m := H t) (eq t)).trans ?_
    refine (condExp_add (iy t) ir (H t)).trans ?_
    rw [condExp_of_stronglyMeasurable (H.le t) sm (iy t)]
    have sub := condExp_sub (iz t) (integrable_condExp (m := H t) (f := Z t) (μ := μ)) (H t)
    rw [condExp_of_stronglyMeasurable (H.le t) stronglyMeasurable_condExp integrable_condExp] at sub
    filter_upwards [sub] with ω hw
    simp only [Pi.add_apply, hw, Pi.sub_apply, sub_self, add_zero]
