import OMAStatements.S_mo_271912_c2

theorem OMA.solution : type_of% @OMA.S_mo_271912_c2.main := by
  intro X _ _ _ A B C D
  constructor
  · rintro ⟨T, E, F, G, h⟩
    -- Pull the invariant diagonal back through diag(I,T).
    let W : Submodule ℝ (X × X) :=
      { carrier := {p | T p.2 = p.1}
        zero_mem' := map_zero T
        add_mem' := by
          intro p q hp hq
          change T p.2 = p.1 at hp
          change T q.2 = q.1 at hq
          exact (map_add T p.2 q.2).trans (congrArg₂ (· + ·) hp hq)
        smul_mem' := by
          intro r p hp
          change T p.2 = p.1 at hp
          exact (map_smul T r p.2).trans (congrArg (r • ·) hp) }
    have graph (p : W) : T p.val.2 = p.val.1 := p.property
    refine ⟨W, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro x y hy
      change T y = x at hy
      subst x
      change T (C (T y) + D y) = A (T y) + B y
      have e := h (T y) (T y)
      simp only [LinearEquiv.symm_apply_apply, Prod.mk.injEq,
        LinearMap.sub_apply, LinearMap.add_apply] at e
      rw [e.2, e.1]
      abel
    · intro p q hp
      exact Subtype.ext (Prod.ext hp (T.injective
        ((graph p).trans (hp.trans (graph q).symm))))
    · intro x
      exact ⟨⟨(x, T.symm x), T.apply_symm_apply x⟩, rfl⟩
    · intro p q hp
      exact Subtype.ext (Prod.ext
        ((graph p).symm.trans ((congrArg T hp).trans (graph q))) hp)
    · intro y
      exact ⟨⟨(T y, y), rfl⟩, rfl⟩
  · rintro ⟨W, inv, h₁, h₂⟩
    let P := LinearEquiv.ofBijective ((LinearMap.fst ℝ X X).comp W.subtype) h₁
    let Q := LinearEquiv.ofBijective ((LinearMap.snd ℝ X X).comp W.subtype) h₂
    let T := Q.symm.trans P
    have graph (w : W) : T w.val.2 = w.val.1 := by
      change P (Q.symm (Q w)) = P w
      rw [Q.symm_apply_apply]
    have diag (y : X) : T (C y + D (T.symm y)) = A y + B (T.symm y) := by
      let w := P.symm y
      have hx : w.val.1 = y := P.apply_symm_apply y
      have hy : w.val.2 = T.symm y := rfl
      have hw := w.property
      change (w.val.1, w.val.2) ∈ W at hw
      rw [hx, hy] at hw
      exact graph ⟨_, inv _ _ hw⟩
    refine ⟨T, A, B.comp T.symm.toLinearMap, T.toLinearMap.comp C, ?_⟩
    intro x y
    refine Prod.ext rfl ?_
    change T (C x + D (T.symm y)) = T (C x) + (A y + B (T.symm y) - T (C y))
    rw [← diag y, map_add, map_add T (C y)]
    abel
