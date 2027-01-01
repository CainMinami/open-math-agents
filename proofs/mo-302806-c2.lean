import OMAStatements.S_mo_302806_c2

open Module OMA.S_mo_302806_c2

variable {V : Type} [AddCommGroup V] [Module ℝ V]
  {B : LinearMap.BilinForm ℝ V} {U W U' W' : Submodule ℝ V}

private theorem transportAngle (g : V ≃ₗ[ℝ] V)
    (hg : ∀ x y, B (g x) (g y) = B x y)
    (hu : U.map g.toLinearMap = U') (hw : W.map g.toLinearMap = W')
    (n m k : ℕ) : angle B U W n m k ⊆ angle B U' W' n m k := by
  subst U' W'
  rintro p ⟨b, u, w, rfl⟩
  refine ⟨b.map g, u.map (g.submoduleMap U), w.map (g.submoduleMap W), ?_⟩
  simp [hg, Basis.map_repr]

private theorem recover {n m : ℕ} (b c : Basis (Fin n) ℝ V)
    (u : Basis (Fin m) ℝ U) (v : Basis (Fin m) ℝ U')
    (h : ∀ i j, b.repr (u j : V) i = c.repr (v j : V) i) :
    U.map (b.repr.trans c.repr.symm).toLinearMap = U' := by
  let g := b.repr.trans c.repr.symm
  let e := u.equiv v (Equiv.refl _)
  have H : g.toLinearMap.comp U.subtype = U'.subtype.comp e.toLinearMap := by
    apply u.ext
    intro j
    change c.repr.symm (b.repr (u j : V)) = (e (u j) : V)
    rw [show e (u j) = v j from u.equiv_apply j v (Equiv.refl _)]
    apply c.repr.injective
    rw [LinearEquiv.apply_symm_apply]
    exact Finsupp.ext fun i => h i j
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have E : g y = (e ⟨y,hy⟩ : V) := DFunLike.congr_fun H ⟨y,hy⟩
    exact E.symm ▸ (e ⟨y,hy⟩).property
  · intro hx
    obtain ⟨y, hy⟩ := e.surjective ⟨x,hx⟩
    exact ⟨y, y.property, (DFunLike.congr_fun H y).trans (congrArg Subtype.val hy)⟩

private theorem back (g : V ≃ₗ[ℝ] V) (h : U.map g.toLinearMap = U') :
    U'.map g.symm.toLinearMap = U := by
  subst U'
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa using hy
  · exact fun hx => ⟨g x, ⟨x,hx,rfl⟩, g.symm_apply_apply x⟩

theorem OMA.solution : type_of% @OMA.S_mo_302806_c2.main := by
  intro V _ _ _ B _ _ _ _ U W U' W'
  constructor
  · intro h
    let b := finBasis ℝ V
    let u := finBasis ℝ U
    let w := finBasis ℝ W
    have hp : (Matrix.of fun i j => B (b i) (b j),
         Matrix.of fun i j => b.repr (u j : V) i,
         Matrix.of fun i j => b.repr (w j : V) i) ∈
         angle B U W (finrank ℝ V) (finrank ℝ U) (finrank ℝ W) := ⟨b,u,w,rfl⟩
    rw [h] at hp
    obtain ⟨c,v,z,H⟩ := hp
    obtain ⟨H₁,H₂,H₃⟩ := (Prod.mk.inj H).imp_right Prod.mk.inj
    let g := b.repr.trans c.repr.symm
    refine ⟨g, ?_, recover b c u v (fun i j => congrArg (fun A => A i j) H₂),
      recover b c w z (fun i j => congrArg (fun A => A i j) H₃)⟩
    have gb (i) : g (b i) = c i := by
      apply c.repr.injective
      simp [g]
    have eq : B.comp g.toLinearMap g.toLinearMap = B := by
      apply b.ext
      intro i
      apply b.ext
      intro j
      change B (g (b i)) (g (b j)) = B (b i) (b j)
      rw [gb,gb]
      exact congrArg (fun A => A i j) H₁.symm
    exact fun x y => DFunLike.congr_fun (DFunLike.congr_fun eq x) y
  · rintro ⟨g,hg,hu,hw⟩ n m k
    refine Set.Subset.antisymm (transportAngle g hg hu hw n m k)
      (transportAngle g.symm ?_ (back g hu) (back g hw) n m k)
    intro x y
    simpa using (hg (g.symm x) (g.symm y)).symm
