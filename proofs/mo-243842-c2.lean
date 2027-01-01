import OMAStatements.S_mo_243842_c2

theorem OMA.solution : type_of% @OMA.S_mo_243842_c2.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro X Y f epi
    -- The characteristic predicate of the range agrees with True on the image.
    have hr : Set.range f = (fun _ : Y => True) := by
      apply epi Prop
      funext x
      exact propext ⟨fun _ => trivial, fun _ => ⟨x, rfl⟩⟩
    have hs : Function.Surjective f := by
      intro y
      exact (congrFun hr y).mpr trivial
    choose s h using hs
    exact ⟨s, funext h⟩
  · intro split
    obtain ⟨s, _⟩ := split Unit Empty Empty.elim (by
      intro Z g h _
      funext z
      exact (g z).elim)
    exact (s ()).elim
  · intro A B _ _ g h agree
    apply AddMonoidHom.ext
    intro a
    let u : ℤ →+ A :=
      { toFun := fun n => n • a
        map_zero' := zero_zsmul a
        map_add' := fun m n => add_zsmul a m n }
    have e := DFunLike.congr_fun (agree u) 1
    change g ((1 : ℤ) • a) = h ((1 : ℤ) • a) at e
    simpa using e
  · intro separate
    have he := separate (ZMod 2) (ZMod 2) (AddMonoidHom.id _) 0 (by
      intro u
      apply AddMonoidHom.ext
      intro x
      change u x = u 0
      have hx : x + x = 0 := by
        rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
      have hu := congrArg u hx
      rw [map_add, map_zero] at hu
      rw [map_zero]
      omega)
    exact one_ne_zero (α := ZMod 2) (DFunLike.congr_fun he 1)
