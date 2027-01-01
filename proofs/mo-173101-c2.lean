import OMAStatements.S_mo_173101_c2

theorem OMA.solution : type_of% @OMA.S_mo_173101_c2.main := by
  intro m n d X Y R nx cx kx ny cy ky hR hl hu hc hd
  have saddle (z : OMA.S_mo_173101_c2.Space d) :=
    Sion.exists_isSaddlePointOn (f := fun x y => Metric.infDist z (R x y))
      nx cx kx (hl z) (fun y hy r => hc z r y hy)
      cy ny ky (hu z) (fun x hx r => hd z r x hx)
  constructor
  · intro r _
    ext z
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, hx, h⟩ y hy
      exact ⟨x, hx, h y hy⟩
    · intro h
      obtain ⟨a, ha, b, hb, hab⟩ := saddle z
      obtain ⟨x, hx, hxb⟩ := h b hb
      exact ⟨a, ha, fun y hy => (hab x hx y hy).trans hxb⟩
  · ext z
    simp only [Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨x, hx, h⟩ y hy
      exact ⟨x, hx, h y hy⟩
    · intro h
      obtain ⟨a, ha, b, hb, hab⟩ := saddle z
      obtain ⟨x, hx, hxb⟩ := h b hb
      refine ⟨a, ha, fun y hy => ?_⟩
      obtain ⟨hne, hk⟩ := hR a ha y hy
      exact (hk.isClosed.mem_iff_infDist_zero hne).mpr
        (le_antisymm ((hab x hx y hy).trans_eq (Metric.infDist_zero_of_mem hxb))
          Metric.infDist_nonneg)
