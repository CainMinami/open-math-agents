import OMAStatements.S_mo_489883_c2

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_489883_c2.main := by
  intro C cat pre ι inf M
  classical
  obtain ⟨e⟩ : Nonempty (Option ι ≃ ι) :=
    Cardinal.eq.mp (Cardinal.mk_option.trans Cardinal.mk_add_one_eq)
  let j := e none
  let s := fun i => e (some i)
  let r := fun i => (e.symm i).getD j
  have rs (i : ι) : r (s i) = i := by simp [r, s]
  have miss (i : ι) : s i ≠ j := by simp [s, j]
  let D := fun _ : ι => M
  let δ : ι → (M ⟶ M) := fun i => if i = j then 𝟙 M else 0
  constructor
  · intro cop
    let S := ∐ D
    let u : ι → (M ⟶ S) := Sigma.ι D
    let L : (ι → (M ⟶ S)) → End S := fun x => Sigma.desc (f := D) x
    have gen (x : ι → (M ⟶ S)) (i : ι) : u i ≫ L x = x i :=
      Sigma.ι_desc (f := D) x i
    have unit : L u = 𝟙 S := by
      apply Sigma.hom_ext
      intro i
      exact (gen u i).trans (Category.comp_id _).symm
    constructor
    · let ρ : End S →+* AddMonoid.End (M ⟶ S) :=
        { toFun := fun a =>
            { toFun := fun t => t ≫ a
              map_zero' := zero_comp
              map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _ }
          map_zero' := by
            apply AddMonoidHom.ext
            intro t
            exact comp_zero
          map_one' := by
            apply AddMonoidHom.ext
            intro t
            exact Category.comp_id t
          map_add' := by
            intro a b
            apply AddMonoidHom.ext
            intro t
            exact Preadditive.comp_add _ _ _ t a b
          map_mul' := by
            intro a b
            apply AddMonoidHom.ext
            intro t
            exact (Category.assoc t b a).symm }
      refine ⟨ρ, ?_, fun _ _ => rfl, ?_⟩
      · intro a b h
        apply Sigma.hom_ext
        intro i
        exact DFunLike.congr_fun h (u i)
      · intro F
        constructor
        · rintro ⟨a, rfl⟩ t x
          change (t ≫ L x) ≫ a = t ≫ L (fun i => x i ≫ a)
          rw [Category.assoc]
          congr 1
          apply Sigma.hom_ext
          intro i
          change u i ≫ L x ≫ a = u i ≫ L _
          rw [← Category.assoc, gen, gen]
        · intro h
          refine ⟨L (fun i => F (u i)), ?_⟩
          apply AddMonoidHom.ext
          intro t
          have ht : F (t ≫ L u) = t ≫ L (fun i => F (u i)) := h t u
          rw [unit, Category.comp_id] at ht
          exact ht.symm
    · intro hn
      refine ⟨L (u ∘ r), L (u ∘ s), ?_, ?_⟩
      · rw [End.mul_def, End.one_def]
        apply Sigma.hom_ext
        intro i
        change u i ≫ L (u ∘ s) ≫ L (u ∘ r) = u i ≫ 𝟙 S
        rw [← Category.assoc, gen, Function.comp_apply, gen, Function.comp_apply, rs,
          Category.comp_id]
      · rw [End.mul_def, End.one_def]
        intro h
        have bad := congrArg (fun a : S ⟶ S => u j ≫ a) h
        rw [← Category.assoc, gen, Function.comp_apply, gen, Function.comp_apply,
          Category.comp_id] at bad
        have distinguish (i : ι) : u i ≫ Sigma.desc (f := D) δ = δ i :=
          Sigma.ι_desc (f := D) δ i
        apply hn
        calc
          𝟙 M = δ j := by simp [δ]
          _ = u j ≫ Sigma.desc (f := D) δ := (distinguish j).symm
          _ = u (s (r j)) ≫ Sigma.desc (f := D) δ := by rw [bad]
          _ = δ (s (r j)) := distinguish _
          _ = 0 := if_neg (miss _)
  · intro prod
    let P := ∏ᶜ D
    let p : ι → (P ⟶ M) := Pi.π D
    let L : (ι → (P ⟶ M)) → End P := fun x => Pi.lift (f := D) x
    have gen (x : ι → (P ⟶ M)) (i : ι) : L x ≫ p i = x i :=
      Pi.lift_π (f := D) x i
    have unit : L p = 𝟙 P := by
      apply Pi.hom_ext
      intro i
      exact (gen p i).trans (Category.id_comp _).symm
    constructor
    · let ρ : (End P)ᵐᵒᵖ →+* AddMonoid.End (P ⟶ M) :=
        { toFun := fun a =>
            { toFun := fun t => a.unop ≫ t
              map_zero' := comp_zero
              map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _ }
          map_zero' := by
            apply AddMonoidHom.ext
            intro t
            exact zero_comp
          map_one' := by
            apply AddMonoidHom.ext
            intro t
            exact Category.id_comp t
          map_add' := by
            intro a b
            apply AddMonoidHom.ext
            intro t
            exact Preadditive.add_comp _ _ _ a.unop b.unop t
          map_mul' := by
            intro a b
            apply AddMonoidHom.ext
            intro t
            exact Category.assoc a.unop b.unop t }
      refine ⟨ρ, ?_, fun _ _ => rfl, ?_⟩
      · intro a b h
        apply MulOpposite.unop_injective
        apply Pi.hom_ext
        intro i
        exact DFunLike.congr_fun h (p i)
      · intro F
        constructor
        · rintro ⟨a, rfl⟩ t x
          change a.unop ≫ L x ≫ t = L (fun i => a.unop ≫ x i) ≫ t
          rw [← Category.assoc]
          congr 1
          apply Pi.hom_ext
          intro i
          change (a.unop ≫ L x) ≫ p i = L _ ≫ p i
          rw [Category.assoc, gen, gen]
        · intro h
          refine ⟨MulOpposite.op (L (fun i => F (p i))), ?_⟩
          apply AddMonoidHom.ext
          intro t
          have ht : F (L p ≫ t) = L (fun i => F (p i)) ≫ t := h t p
          rw [unit, Category.id_comp] at ht
          exact ht.symm
    · intro hn
      refine ⟨L (p ∘ s), L (p ∘ r), ?_, ?_⟩
      · rw [End.mul_def, End.one_def]
        apply Pi.hom_ext
        intro i
        change (L (p ∘ r) ≫ L (p ∘ s)) ≫ p i = 𝟙 P ≫ p i
        rw [Category.assoc, gen, Function.comp_apply, gen, Function.comp_apply, rs,
          Category.id_comp]
      · rw [End.mul_def, End.one_def]
        intro h
        have bad := congrArg (fun a : P ⟶ P => a ≫ p j) h
        rw [Category.assoc, gen, Function.comp_apply, gen, Function.comp_apply,
          Category.id_comp] at bad
        have distinguish (i : ι) : Pi.lift (f := D) δ ≫ p i = δ i :=
          Pi.lift_π (f := D) δ i
        apply hn
        calc
          𝟙 M = δ j := by simp [δ]
          _ = Pi.lift (f := D) δ ≫ p j := (distinguish j).symm
          _ = Pi.lift (f := D) δ ≫ p (s (r j)) := by rw [bad]
          _ = δ (s (r j)) := distinguish _
          _ = 0 := if_neg (miss _)
