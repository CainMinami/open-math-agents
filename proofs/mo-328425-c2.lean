import OMAStatements.S_mo_328425_c2

open AlgebraicGeometry CategoryTheory MonObj OMA.S_mo_328425_c2

theorem OMA.solution : type_of% @OMA.S_mo_328425_c2.main := by
  intro R _ _ U G _ _ _ i _ _ hU Phi _ π hπ
  have hk : integralSubgroup i = (π.comp (reducePoint G)).ker := by
    ext s
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hπ, ← hU]
    let x : (integral R).left := IsLocalRing.closedPoint R
    have hx : (closed R).left (IsLocalRing.closedPoint (IsLocalRing.ResidueField R)) = x :=
      IsLocalRing.PrimeSpectrum.comap_residue R _
    change (∃ t : integral R ⟶ U, t ≫ i = s) ↔
      s.left ((closed R).left (IsLocalRing.closedPoint (IsLocalRing.ResidueField R))) ∈ Set.range i.left ∩ _
    erw [hx]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨⟨t.left x, rfl⟩, ?_⟩
      change G.hom ((t ≫ i).left x) = x
      exact congrArg (fun f : (integral R).left ⟶ base R => f x) (Over.w (t ≫ i))
    · intro h
      have hr : Set.range s.left ⊆ Set.range i.left := by
        rintro _ ⟨y, rfl⟩
        have hy : y ⤳ x := IsLocalRing.specializes_closedPoint y
        exact (hy.map s.left.continuous).mem_open (IsOpenImmersion.isOpen_range i.left) h.1
      let t := IsOpenImmersion.lift i.left s.left hr
      have ht : t ≫ i.left = s.left := IsOpenImmersion.lift_fac _ _ _
      have hw : t ≫ U.hom = (integral R).hom := by
        rw [← Over.w i, ← Category.assoc, ht, Over.w]
      exact ⟨Over.homMk t hw, Over.OverMorphism.ext ht⟩
  refine ⟨hk, ?_, fun hsurj => ⟨QuotientGroup.liftEquiv _ hsurj hk, fun _ => rfl⟩⟩
  exact ⟨QuotientGroup.lift _ _ hk.le, (QuotientGroup.injective_lift_iff _ _ hk.le).2 hk,
    fun _ => rfl⟩
