import OMAStatements.S_oeis_a386840_c2

open OMA.S_oeis_a386840_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a386840_c2.main := by
  intro n _
  let r := Finset.range (2 * n - 6 + 1)
  apply Set.Finite.of_finite_image (f := Prod.fst)
  · apply ((r ×ˢ r).powerset.finite_toSet).subset
    rintro _ ⟨m, hm, rfl⟩
    apply Finset.mem_powerset.mpr
    intro e he
    have h := hm.2.1.1 e he
    apply Finset.mem_product.mpr
    unfold r
    simp only [Finset.mem_range]
    omega
  · rintro ⟨s, c⟩ hc ⟨u, b⟩ hb (h : s = u)
    subst u
    exact Prod.ext rfl (hb.2.2.2.2 c hc.2.2.2.1)
