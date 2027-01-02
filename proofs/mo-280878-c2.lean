import OMAStatements.S_mo_280878_c2

open OMA.S_mo_280878_c2

private theorem classify (A : Type) [Group A] [Finite A] : Classified A := by
  classical
  constructor
  · let e : Involutions A ≃ Cocycle A := {
      toFun := fun a => ⟨fun t => if t then a.val else 1, rfl, by
        intro s t
        cases s <;> cases t <;> simp [a.property]⟩
      invFun := fun z => ⟨z.val true, (z.property.2 true true).symm.trans z.property.1⟩
      left_inv := fun _ => rfl
      right_inv := by
        intro z
        apply Subtype.ext
        funext t
        cases t
        · exact z.property.1.symm
        · rfl }
    refine ⟨e, fun _ => rfl, fun a b => ?_⟩
    rw [isConj_iff]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u, ?_⟩
      intro t
      cases t
      · change (1 : A) = u * 1 * u⁻¹
        simp
      · exact hu.symm
    · rintro ⟨u, hu⟩
      exact ⟨u, (hu true).symm⟩
  · let := Fintype.ofFinite (Involutions A)
    let : Nonempty (Involutions A) := ⟨⟨1, one_mul _⟩⟩
    let n := Fintype.card (Involutions A)
    have hn : 0 < n := Fintype.card_pos
    let : NeZero n := ⟨hn.ne'⟩
    let e : Involutions A ≃ ZMod n := Fintype.equivOfCardEq (ZMod.card n).symm
    refine ⟨n, hn, fun i x => e.symm (i + e x), ?_, ?_, ?_⟩
    · intro x
      simp
    · intro i j x
      simp [add_assoc]
    · intro x y
      refine ⟨e y - e x, by simp, ?_⟩
      intro i hi
      exact eq_sub_iff_add_eq.mpr (by simpa using congrArg e hi)

theorem OMA.solution : type_of% @OMA.S_mo_280878_c2.main := by
  constructor
  · intro G _ _
    exact classify _
  · intro R ι _ _ F strict
    have h (f : aut F strict) : ∃ p : Equiv.Perm ι,
        ∀ i, f.val (F.basis i) = F.basis (p i) := by
      obtain ⟨p,hp,_⟩ := f.property
      exact ⟨p,hp⟩
    choose p hp using h
    have hinj : Function.Injective p := by
      intro f g he
      let L (a : aut F strict) : R →ₗ[ℤ] R :=
        { toFun := a.val
          map_add' := map_add a.val
          map_smul' := fun m x => map_zsmul a.val m x }
      have hl : L f = L g := F.basis.ext fun i => by
        change f.val _ = g.val _
        rw [hp, hp, he]
      exact Subtype.ext (RingEquiv.ext fun x => LinearMap.congr_fun hl x)
    let := Finite.of_injective p hinj
    exact classify _
