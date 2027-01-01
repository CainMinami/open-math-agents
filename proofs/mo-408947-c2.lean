import OMAStatements.S_mo_408947_c2

open CategoryTheory OMA.S_mo_408947_c2

private theorem factor : BoffFactorization := by
  intro A C f
  let e : A ⥤ InducedCategory C f.obj :=
    { obj := fun a => a
      map := fun g => InducedCategory.homMk (f.map g)
      map_id := by intro a; apply InducedCategory.hom_ext; exact f.map_id a
      map_comp := by intro a b c g h; apply InducedCategory.hom_ext; exact f.map_comp g h }
  exact ⟨Cat.of (InducedCategory C f.obj), e, inducedFunctor f.obj,
    Function.bijective_id, (fullyFaithfulInducedFunctor f.obj).full,
    (fullyFaithfulInducedFunctor f.obj).faithful, rfl⟩

private theorem cancelMap {A Y D : Cat.{0,0}} (n : Y ⥤ D) [n.Faithful]
    (p q : A ⥤ Y) (ho : ∀ a, p.obj a = q.obj a) (hc : p ⋙ n = q ⋙ n) :
    p = q := by
  refine CategoryTheory.Functor.ext ho ?_
  intro a b g
  apply n.map_injective
  simp only [Functor.map_comp, eqToHom_map]
  exact Functor.congr_hom hc g

private theorem orth : BoffOrthogonal := by
  intro A X Y D e n he hn hf u v sq
  let s := Equiv.ofBijective e.obj he
  let t : X → Y := fun x => u.obj (s.symm x)
  have ht (a : A) : t (e.obj a) = u.obj a :=
    congrArg u.obj (s.symm_apply_apply a)
  have w (x : X) : n.obj (t x) = v.obj x :=
    (Functor.congr_obj sq (s.symm x)).trans (congrArg v.obj (s.apply_symm_apply x))
  let h : X ⥤ Y :=
    { obj := t
      map := fun {x y} g => n.preimage (eqToHom (w x) ≫ v.map g ≫ eqToHom (w y).symm)
      map_id := by intro x; apply n.map_injective; simp
      map_comp := by intro x y z g k; apply n.map_injective; simp }
  have right : h ⋙ n = v := by
    refine CategoryTheory.Functor.ext w ?_
    intro x y g
    exact n.map_preimage _
  have left : e ⋙ h = u := by
    apply cancelMap n _ _ ht
    exact (congrArg (fun k => e ⋙ k) right).trans sq.symm
  refine ⟨h, ⟨left, right⟩, ?_⟩
  intro k hk
  refine cancelMap n k h ?_ (hk.2.trans right.symm)
  intro x
  obtain ⟨a, rfl⟩ := he.2 x
  exact Functor.congr_obj (hk.1.trans left.symm) a

private theorem nontriv : BoffNontrivial := by
  let f : Discrete Bool ⥤ Discrete Unit := (Functor.const _).obj (Discrete.mk ())
  refine ⟨Cat.of (Discrete Bool), Cat.of (Discrete Unit), f, ?_, ?_⟩
  · intro h
    have he : Discrete.mk true = Discrete.mk false := h.1 rfl
    cases he
  · rintro ⟨h, _⟩
    let _ : f.Full := h
    have g := f.preimage (X := Discrete.mk true) (Y := Discrete.mk false)
      (𝟙 (Discrete.mk ()))
    have : true = false := Discrete.eq_of_hom g
    contradiction

private theorem prof : AllProfCellsFactor := by
  intro A B X Y C D e m i n P Q α
  exact ⟨m.op.prod n ⋙ Q, α, 𝟙 _, by ext x; simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_408947_c2.main := by
  refine ⟨factor, orth, ?_, nontriv, prof⟩
  intro A B X Y C D e m i n he _ _ _ hn hf u v sq
  exact orth A X Y D e n he hn hf (u ⋙ i) (m ⋙ v) sq
