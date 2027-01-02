import OMAStatements.S_mo_510734_c2

namespace MO510734P

open CategoryTheory

theorem mono_of_factor {C D : Type} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)
    (X : C ⥤ Type) (G : D ⥤ Type) (α : X ⟶ F ⋙ G) (c : C)
    (hα : Function.Injective (α.app c)) : Mono ((F.lanUnit.app X).app c) := by
  have h := Functor.descOfIsLeftKanExtension_fac_app (F.lan.obj X) (F.lanUnit.app X) G α c
  rw [mono_iff_injective]
  intro x y hxy
  apply hα
  rw [← h]
  simp only [types_comp_apply, hxy]

open OMA.S_mo_510734_c2

section
variable {C D : Type} [SmallCategory C] [SmallCategory D]
  (F : C ⥤ D) {I : Type} (A : I → C) (E : ∀ i j, (A i ⟶ A j) → Prop)

def components : D ⥤ Type where
  obj d := Quot (Step F A E d)
  map {d e} h := TypeCat.ofHom (Quot.lift
    (fun p => Quot.mk (Step F A E e) ⟨p.1, p.2 ≫ h⟩) (by
      rintro _ _ ⟨i,j,f,g,hf,rfl,rfl⟩
      apply Quot.sound
      exact ⟨i,j,f,g ≫ h,hf,by simp,rfl⟩))
  map_id := by
    intro d
    ext x
    induction x using Quot.inductionOn with
    | _ p =>
      change Quot.mk (Step F A E d) ⟨p.1, p.2 ≫ 𝟙 d⟩ = Quot.mk _ p
      simp
  map_comp := by
    intro d e b f g
    ext x
    induction x using Quot.inductionOn with
    | _ p =>
      change Quot.mk (Step F A E b) ⟨p.1, p.2 ≫ f ≫ g⟩ =
        Quot.mk _ ⟨p.1, (p.2 ≫ f) ≫ g⟩
      simp

lemma eval_path (Y : D ⥤ Type) (z : ∀ i, Y.obj (F.obj (A i)))
    (hz : ∀ i j f, E i j f → Y.map (F.map f) (z i) = z j)
    (d : D) (p q : Σ i, F.obj (A i) ⟶ d)
    (h : Relation.EqvGen (Step F A E d) p q) :
    Y.map p.2 (z p.1) = Y.map q.2 (z q.1) := by
  induction h with
  | rel a b r =>
    obtain ⟨i,j,f,g,hf,rfl,rfl⟩ := r
    simp only [Functor.map_comp, types_comp_apply, hz i j f hf]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

lemma necessary (hm : HasMonicUnit F) : ReflectsZigzags F := by
  intro J B R c i j u v h
  let X := components (𝟭 C) B R
  let Y := F.lan.obj X
  let η : X ⟶ F ⋙ Y := F.lanUnit.app X
  let x : ∀ k, X.obj (B k) := fun k => Quot.mk (Step (𝟭 C) B R (B k)) ⟨k, 𝟙 _⟩
  have hx (k : J) {b : C} (f : B k ⟶ b) :
      X.map f (x k) = Quot.mk (Step (𝟭 C) B R b) ⟨k,f⟩ := by
    change Quot.mk (Step (𝟭 C) B R b) ⟨k, 𝟙 (B k) ≫ f⟩ = _
    exact congrArg (fun g : B k ⟶ b => Quot.mk (Step (𝟭 C) B R b) ⟨k,g⟩) (Category.id_comp f)
  have hz (k l : J) (f : B k ⟶ B l) (hf : R k l f) :
      Y.map (F.map f) (η.app (B k) (x k)) = η.app (B l) (x l) := by
    change (F ⋙ Y).map f _ = _
    rw [← NatTrans.naturality_apply, hx]
    apply congrArg (η.app (B l))
    apply Quot.sound
    exact ⟨k,l,f,𝟙 (B l),hf,by simp,rfl⟩
  have he := eval_path F B R Y (fun k => η.app (B k) (x k)) hz _ _ _ h
  change (F ⋙ Y).map u (η.app (B i) (x i)) = (F ⋙ Y).map v (η.app (B j) (x j)) at he
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hx, hx] at he
  apply Quot.eqvGen_exact
  exact (mono_iff_injective _).mp (hm X c) he

lemma sufficient (hr : ReflectsZigzags F) : HasMonicUnit F := by
  intro X c
  let J := Σ a, X.obj a
  let B : J → C := fun i => i.1
  let R : ∀ i j, (B i ⟶ B j) → Prop := fun i j f => X.map f i.2 = j.2
  let Y := components F B R
  let α : X ⟶ F ⋙ Y := {
    app := fun a => TypeCat.ofHom (fun x =>
      Quot.mk (Step F B R (F.obj a)) ⟨⟨a,x⟩,𝟙 _⟩)
    naturality := by
      intro a b f
      ext x
      symm
      apply Quot.sound
      exact ⟨⟨a,x⟩,⟨b,X.map f x⟩,f,𝟙 (F.obj b),rfl,by simp [B],rfl⟩ }
  apply mono_of_factor F X Y α c
  intro x y h
  have path := hr J B R c ⟨c,x⟩ ⟨c,y⟩ (𝟙 c) (𝟙 c) (by
    rw [F.map_id]
    exact Quot.eqvGen_exact h)
  have e := eval_path (𝟭 C) B R X (fun i => i.2) (fun _ _ _ he => he) _ _ _ path
  change X.map (𝟙 c) x = X.map (𝟙 c) y at e
  simpa using e
end

/- 以下严格性证明及 mono_of_factor 改编自 @harryxo 的 mo-510734 证明。 -/
theorem faithful_of_monic {C D : Type} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)
    (h : OMA.S_mo_510734_c2.HasMonicUnit F) : F.Faithful := by
  refine ⟨fun {c c'} f g hfg => ?_⟩
  let X : C ⥤ Type := coyoneda.obj (Opposite.op c)
  have hm := h X c'
  rw [mono_iff_injective] at hm
  let η : X ⟶ F ⋙ F.lan.obj X := F.lanUnit.app X
  have e1 := NatTrans.naturality_apply η f (𝟙 c)
  have e2 := NatTrans.naturality_apply η g (𝟙 c)
  have hG : (F ⋙ F.lan.obj X).map f = (F ⋙ F.lan.obj X).map g := by
    simp only [Functor.comp_map, hfg]
  have key : η.app c' (X.map f (𝟙 c)) = η.app c' (X.map g (𝟙 c)) := by
    rw [e1, e2, hG]
  have := hm key
  simpa [X] using this

end MO510734P

open CategoryTheory MO510734P in
theorem OMA.solution : type_of% @OMA.S_mo_510734_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C D _ _ F
    refine ⟨⟨necessary F, sufficient F⟩, ?_, faithful_of_monic F⟩
    rintro ⟨hF, hF'⟩ X c
    infer_instance
  · let M := Multiplicative (ZMod 2)
    let F : Discrete Unit ⥤ SingleObj M := (Functor.const (Discrete Unit)).obj (SingleObj.star M)
    refine ⟨Discrete Unit, SingleObj M, inferInstance, inferInstance, F, ?_, ?_⟩
    · intro X c
      let G : SingleObj M ⥤ Type := {
        obj := fun d => Σ c : Discrete Unit, (F.obj c ⟶ d) × X.obj c
        map := fun {d d'} h => TypeCat.ofHom (fun p => ⟨p.1, p.2.1 ≫ h, p.2.2⟩)
        map_id := by intro d; ext p; simp
        map_comp := by intro d d' d'' h h'; ext p; simp }
      let α : X ⟶ F ⋙ G := {
        app := fun c => TypeCat.ofHom (fun x => ⟨c, 𝟙 _, x⟩)
        naturality := by
          intro c c' f
          obtain rfl : c = c' := Discrete.ext (Discrete.eq_of_hom f)
          have : f = 𝟙 c := Subsingleton.elim _ _
          subst this
          ext x
          simp [G] }
      apply mono_of_factor F X G α c
      intro x y hxy
      simp [α] at hxy
      obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.mp hxy
      have h3 := eq_of_heq h2
      exact (Prod.mk.inj h3).2
    · intro hfull
      obtain ⟨f, hf⟩ := F.map_surjective (X := ⟨()⟩) (Y := ⟨()⟩)
        (Multiplicative.ofAdd (1 : ZMod 2) : SingleObj.star M ⟶ SingleObj.star M)
      have hf1 : f = 𝟙 _ := Subsingleton.elim _ _
      rw [hf1, CategoryTheory.Functor.map_id] at hf
      have : (Multiplicative.ofAdd (1 : ZMod 2) : M) = 1 := by rw [← hf]; rfl
      exact absurd this (by decide)
  · let F : Fin 2 ⥤ Discrete Unit := (Functor.const (Fin 2)).obj ⟨()⟩
    let X : Fin 2 ⥤ Type :=
      ComposableArrows.mk₁ (TypeCat.ofHom (fun (_ : Bool) => PUnit.unit) : Bool ⟶ PUnit)
    refine ⟨Fin 2, Discrete Unit, inferInstance, inferInstance, F,
      ⟨fun {a b} f g _ => Subsingleton.elim f g⟩, ?_⟩
    intro h
    have hm := h X 0
    rw [mono_iff_injective] at hm
    let η : X ⟶ F ⋙ F.lan.obj X := F.lanUnit.app X
    let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
    have e := fun x => NatTrans.naturality_apply η f x
    have hF : (F ⋙ F.lan.obj X).map f = 𝟙 _ := by
      simp only [Functor.comp_map, F, Functor.const_obj_map, CategoryTheory.Functor.map_id]
    have key : η.app 0 true = η.app 0 false := by
      have h1 := e true
      have h2 := e false
      rw [hF] at h1 h2
      simp only [types_id_apply] at h1 h2
      rw [← h1, ← h2]
      rfl
    have h' : (true : Bool) = false := hm key
    exact Bool.noConfusion h'
