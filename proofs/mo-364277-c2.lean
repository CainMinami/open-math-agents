import OMAStatements.S_mo_364277_c2

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_364277_c2
noncomputable section
namespace TwoTowers

local instance : Fact (Cardinal.aleph0.{0}).IsRegular :=
  ⟨Cardinal.isRegular_aleph0⟩

/- 两条不相交的链。两边都有元素时，每个严格限制映射的值
必须是目标层的同一个基点，且每层都有这样的点。 -/
structure I where
  side : Bool
  ht : ℕ
  deriving DecidableEq

lemma I.ext {i j : I} (h : i.side = j.side) (g : i.ht = j.ht) : i = j := by
  cases i; cases j; congr

instance : PartialOrder I where
  le i j := i.side = j.side ∧ i.ht ≤ j.ht
  le_refl i := ⟨rfl, le_rfl⟩
  le_trans i j k h g := ⟨h.1.trans g.1, h.2.trans g.2⟩
  le_antisymm i j h g := I.ext h.1 (le_antisymm h.2 g.2)

def bot (b : Bool) : I := ⟨b, 0⟩
def up (i : I) : I := ⟨i.side, i.ht + 1⟩
def inc (i : I) : i ⟶ up i := homOfLE (show i ≤ up i from ⟨rfl, Nat.le_succ _⟩)
lemma ne_up (i : I) : i ≠ up i := fun h => Nat.ne_of_lt (Nat.lt_succ_self _) (congrArg I.ht h)

abbrev Pre := Iᵒᵖ ⥤ Type
abbrev el (X : Pre) (i : I) := X.obj (op i)
def Active (X : Pre) := ∀ b, Nonempty (el X (bot b))
def Good : ObjectProperty Pre := fun X => Active X →
  ∀ i, ∃ p : el X i, ∀ (j : I) (f : i ⟶ j), i ≠ j → ∀ x : el X j, X.map f.op x = p
abbrev C := Good.FullSubcategory

lemma push {X Y : Pre} (f : X ⟶ Y) (a : Active X) : Active Y :=
  fun b => (a b).map (f.app _)

def pt (X : C) (a : Active X.obj) (i : I) := (X.property a i).choose

lemma const_map (X : C) (a : Active X.obj) {i j : I} (f : i ⟶ j) (h : i ≠ j)
    (x : el X.obj j) : X.obj.map f.op x = pt X a i :=
  (X.property a i).choose_spec j f h x

lemma pt_nat {X Y : C} (f : X ⟶ Y) (a : Active X.obj) (b : Active Y.obj) (i : I) :
    f.hom.app (op i) (pt X a i) = pt Y b i := by
  rw [← const_map X a (inc i) (ne_up i) (pt X a (up i)),
    f.hom.naturality_apply, const_map Y b _ (ne_up i)]

/- 带基点的两列集合给出一个对象。 -/
def pointed (A : I → Type) (p : ∀ i, A i) : Pre where
  obj i := A i.unop
  map {i j} _ := if h : i.unop = j.unop then
    ↾(fun x => h ▸ x) else ↾(fun _ => p j.unop)
  map_id i := by simp; rfl
  map_comp := by
    rintro ⟨i⟩ ⟨j⟩ ⟨k⟩ f g
    by_cases hij : i = j
    · subst j; simp; rfl
    by_cases hjk : j = k
    · subst k; simp; rfl
    have hik : i ≠ k := by
      rintro rfl
      exact hij (le_antisymm (leOfHom g.unop) (leOfHom f.unop))
    simp [hij,hjk,hik]
    rfl

lemma pointed_map (A : I → Type) (p : ∀ i, A i) {i j : I} (f : i ⟶ j)
    (h : i ≠ j) (x : A j) : (pointed A p).map f.op x = p i := by
  simp [pointed, Ne.symm h]
  rfl

def model (A : I → Type) (p : ∀ i, A i) : C :=
  ⟨pointed A p, fun _ i => ⟨p i, fun _ f h x => pointed_map A p f h x⟩⟩

/- 反射把来自更高层的元素全部合并为一个新基点。 -/
def Old (X : Pre) (i : I) (x : el X i) : Prop :=
  ∃ (j : I) (f : i ⟶ j), i ≠ j ∧ ∃ y : el X j, X.map f.op y = x

abbrev Fresh (X : Pre) (i : I) := {x : el X i // ¬ Old X i x}
def reflectObj (X : Pre) := model (fun i => Option (Fresh X i)) (fun _ => none)
open scoped Classical
def send (X : Pre) (i : I) (x : el X i) : Option (Fresh X i) :=
  if h : Old X i x then none else some ⟨x,h⟩

lemma reflect_map (X : Pre) {i j : I} (f : i ⟶ j) (h : i ≠ j)
    (x : Option (Fresh X j)) : (reflectObj X).obj.map f.op x = (none : Option (Fresh X i)) :=
  pointed_map (fun i => Option (Fresh X i)) (fun _ => none) f h x

def unitMap (X : Pre) : X ⟶ (reflectObj X).obj where
  app i := ↾(send X i.unop)
  naturality := by
    rintro ⟨j⟩ ⟨i⟩ f
    by_cases h : i = j
    · subst j; rw [Subsingleton.elim f (𝟙 _), CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    ext x
    change send X i (X.map f x) = (reflectObj X).obj.map f.unop.op (send X j x)
    rw [reflect_map X f.unop h, send, dif_pos (show Old X i (X.map f x) from ⟨j,f.unop,h,x,rfl⟩)]

def liftMap {X : Pre} (a : Active X) (Y : C) (f : X ⟶ Y.obj) :
    (reflectObj X).obj ⟶ Y.obj where
  app i := ↾(fun x : Option (Fresh X i.unop) =>
    x.elim (pt Y (push f a) i.unop) (fun y => f.app i y.val))
  naturality := by
    rintro ⟨j⟩ ⟨i⟩ g
    by_cases h : i = j
    · subst j; rw [Subsingleton.elim g (𝟙 _), CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    ext x
    change ((reflectObj X).obj.map g x : Option (Fresh X i)).elim (pt Y (push f a) i)
      (fun y => f.app (op i) y.val) = Y.obj.map g ((x : Option (Fresh X j)).elim
      (pt Y (push f a) j) (fun y => f.app (op j) y.val))
    have e : (reflectObj X).obj.map g x = (none : Option (Fresh X i)) :=
      reflect_map X g.unop h x
    rw [e]
    exact (const_map Y (push f a) g.unop h _).symm

lemma unit_bij {X : Pre} (a : Active X) (Y : C) :
    Function.Bijective (fun g : (reflectObj X).obj ⟶ Y.obj => unitMap X ≫ g) := by
  constructor
  · intro g h eq
    ext ⟨i⟩ x
    change Option (Fresh X i) at x
    cases x with
    | none =>
      have e : (reflectObj X).obj.map (inc i).op (none : Option (Fresh X (up i))) =
          (none : Option (Fresh X i)) := reflect_map X (inc i) (ne_up i) none
      change g.app (op i) (none : Option (Fresh X i)) = h.app (op i) (none : Option (Fresh X i))
      have b := push (unitMap X ≫ g) a
      have fixed (k : (reflectObj X).obj ⟶ Y.obj) :
          k.app (op i) (none : Option (Fresh X i)) = pt Y b i := by
        rw [← e]
        exact (k.naturality_apply (inc i).op (none : Option (Fresh X (up i)))).trans
          (const_map Y b (inc i) (ne_up i) _)
      exact (fixed g).trans (fixed h).symm
    | some x =>
      have t := ConcreteCategory.congr_hom (NatTrans.congr_app eq (op i)) x.val
      change g.app _ (send X i x.val) = h.app _ (send X i x.val) at t
      rwa [send, dif_neg x.property] at t
  · intro f
    refine ⟨liftMap a Y f, ?_⟩
    ext ⟨i⟩ x
    change (send X i x).elim (pt Y (push f a) i) (fun y => f.app (op i) y.val) = f.app (op i) x
    unfold send
    split
    · rename_i hx
      obtain ⟨j,g,h,y,rfl⟩ := hx
      rw [f.naturality_apply, const_map Y (push f a) g h]
      rfl
    · rfl

theorem right : Good.ι.IsRightAdjoint := by
  rw [Functor.isRightAdjoint_iff_leftAdjointObjIsDefined_eq_top]
  apply top_unique
  intro X _
  by_cases a : Active X
  · let R : (Good.ι ⋙ coyoneda.obj (op X)).CorepresentableBy (reflectObj X) :=
      { homEquiv := fun {Y} => Good.fullyFaithfulι.homEquiv.trans
          (Equiv.ofBijective _ (unit_bij a Y)) }
    exact R.isCorepresentable
  · let R : (Good.ι ⋙ coyoneda.obj (op X)).CorepresentableBy ⟨X,fun h => (a h).elim⟩ :=
      { homEquiv := Good.fullyFaithfulι.homEquiv }
    exact R.isCorepresentable


/- 滤过余极限中，两端的元素同时出现于某个阶段。 -/
lemma closed (J : Type) [SmallCategory J] [IsFiltered J] :
    Good.IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨d⟩ a
    let D : J → C := fun j => ⟨d.diag.obj j,d.prop_diag_obj j⟩
    have lift (i : I) (x : el X i) :
        ∃ (k : J) (y : el (d.diag.obj k) i), (d.ι.app k).app (op i) y = x :=
      Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves ((evaluation _ _).obj (op i)) d.isColimit) x
    obtain ⟨l,x,_⟩ := lift (bot false) (a false).some
    obtain ⟨r,y,_⟩ := lift (bot true) (a true).some
    let m := IsFiltered.max l r
    have am : Active (D m).obj := by
      rintro (_|_)
      · exact ⟨(d.diag.map (IsFiltered.leftToMax l r)).app _ x⟩
      · exact ⟨(d.diag.map (IsFiltered.rightToMax l r)).app _ y⟩
    have compat {k n : J} (g : k ⟶ n) (i : I) (z : el (d.diag.obj k) i) :
        (d.ι.app n).app (op i) ((d.diag.map g).app (op i) z) = (d.ι.app k).app (op i) z :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (d.w g) (op i)) z
    intro i
    refine ⟨(d.ι.app m).app (op i) (pt (D m) am i), ?_⟩
    intro j f h z
    obtain ⟨k,u,rfl⟩ := lift j z
    let n := IsFiltered.max m k
    let g : m ⟶ n := IsFiltered.leftToMax m k
    let t : k ⟶ n := IsFiltered.rightToMax m k
    have an : Active (D n).obj := push (d.diag.map g) am
    rw [← compat t, ← compat g]
    refine ((d.ι.app n).naturality_apply f.op ((d.diag.map t).app (op j) u)).symm.trans ?_
    exact congrArg ((d.ι.app n).app (op i))
      ((const_map (D n) an f h _).trans (pt_nat (ObjectProperty.homMk (X := D m)
        (Y := D n) (d.diag.map g)) am an i).symm)

instance accessible : Good.ι.IsCardinalAccessible Cardinal.aleph0.{0} where
  preservesColimitOfShape J _ _ := by
    have := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{0}
    have := closed J
    infer_instance

instance lfp : IsLocallyFinitelyPresentable.{0} C := by
  have := right
  exact (Adjunction.ofIsRightAdjoint Good.ι).isCardinalLocallyPresentable Cardinal.aleph0.{0}

lemma repGood (i : I) : Good (yoneda.obj i) := by
  intro a
  have l : false = i.side := (leOfHom (show bot false ⟶ i from (a false).some)).1
  have r : true = i.side := (leOfHom (show bot true ⟶ i from (a true).some)).1
  exact (Bool.false_ne_true (l.trans r.symm)).elim

def F : I ⥤ C where
  obj i := ⟨_, repGood i⟩
  map f := ObjectProperty.homMk (yoneda.map f)
  map_id i := ObjectProperty.hom_ext Good (yoneda.map_id i)
  map_comp f g := ObjectProperty.hom_ext Good (yoneda.map_comp f g)

def ff : F.FullyFaithful :=
  CategoryTheory.Functor.FullyFaithful.ofCompFaithful (G := Good.ι)
    (show (F ⋙ Good.ι).FullyFaithful from CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
      (yoneda (C := I)))

instance : F.Full := ff.full
instance : F.Faithful := ff.faithful

def ev (i : I) (X : C) : (F.obj i ⟶ X) ≃ el X.obj i :=
  Good.fullyFaithfulι.homEquiv.trans (yonedaEquiv (X := i) (F := X.obj))

lemma ev_post {i : I} {X Y : C} (f : F.obj i ⟶ X) (g : X ⟶ Y) :
    ev i Y (f ≫ g) = g.hom.app (op i) (ev i X f) :=
  yonedaEquiv_comp (X := i) (F := X.obj) f.hom g.hom

lemma ev_pre {i j : I} {X : C} (g : i ⟶ j) (f : F.obj j ⟶ X) :
    ev i X (F.map g ≫ f) = X.obj.map g.op (ev j X f) :=
  (yonedaEquiv_naturality (F := X.obj) f.hom g).symm

def nerveIso : Presheaf.restrictedULiftYoneda.{0} F ≅ Good.ι :=
  NatIso.ofComponents (fun X =>
    NatIso.ofComponents (fun i => Equiv.toIso (Equiv.ulift.trans (ev i.unop X))) (by
      intro i j g
      ext x
      exact ev_pre g.unop x.down)) (by
    intro X Y f
    ext i x
    exact ev_post x.down f)

instance dense : F.IsDense :=
  CategoryTheory.Functor.IsDense.of_fullyFaithful_restrictedULiftYoneda
    (Good.fullyFaithfulι.ofIso nerveIso.symm)

lemma fp (i : I) : IsFinitelyPresentable.{0} (F.obj i) := by
  let e : coyoneda.obj (op (F.obj i)) ≅ Good.ι ⋙ (evaluation _ _).obj (op i) :=
    NatIso.ofComponents (fun X => Equiv.toIso (ev i X)) (by
      intro X Y f
      ext g
      exact ev_post g f)
  exact CategoryTheory.Functor.isCardinalAccessible_of_natIso e.symm Cardinal.aleph0.{0}

/- 第一步取两个底层可表对象的余积。第二步把两个生成元
分别与各自的基点等同，所得对象到任何对象至多有一个态射。 -/
abbrev P := ObjectProperty.ofObj F.obj
abbrev U := F.obj (bot false) ⨿ F.obj (bot true)
lemma au : Active U.obj := by
  rintro (_|_)
  · exact ⟨ev _ U coprod.inl⟩
  · exact ⟨ev _ U coprod.inr⟩

def pointArrow (i : I) : F.obj i ⟶ U := (ev i U).symm (pt U au i)
def e : U ⟶ U := coprod.desc (pointArrow (bot false)) (pointArrow (bot true))
abbrev Q := coequalizer (𝟙 U) e
abbrev q : U ⟶ Q := coequalizer.π (𝟙 U) e

lemma point_unique (i : I) {Y : C} (f g : U ⟶ Y) :
    pointArrow i ≫ f = pointArrow i ≫ g := by
  have a := push f.hom au
  apply (ev i Y).injective
  rw [ev_post, ev_post, pointArrow, Equiv.apply_symm_apply, pt_nat f au a, pt_nat g au a]

lemma unique {Y : C} (f g : Q ⟶ Y) : f = g := by
  have h : e ≫ q = q := by simpa [q] using (coequalizer.condition (𝟙 U) e).symm
  apply (cancel_epi q).mp
  rw [← h, Category.assoc, Category.assoc]
  apply coprod.hom_ext
  · simp only [e, coprod.inl_desc_assoc]
    exact point_unique _ _ _
  · simp only [e, coprod.inr_desc_assoc]
    exact point_unique _ _ _

lemma two : step (step P) Q := by
  have hU : step P U := by
    refine ⟨Discrete WalkingPair, inferInstance, inferInstance, ⟨.colimit
      (pair (F.obj (bot false)) (F.obj (bot true))) ?_⟩⟩
    rintro ⟨_|_⟩
    · exact ObjectProperty.ofObj_apply F.obj (bot false)
    · exact ObjectProperty.ofObj_apply F.obj (bot true)
  refine ⟨WalkingParallelPair, inferInstance, inferInstance, ⟨.colimit
    (parallelPair (𝟙 U) e) ?_⟩⟩
  rintro (_|_) <;> exact hU

/- 对任意非空有限图，在最高层可以任选一个布尔值。
所有真下降映射都抹去这个选择，所以两种取值都给出余锥。 -/
def T := model (fun _ => Bool) (fun _ => false)
def mark (n : ℕ) (b : Bool) (i : I) : F.obj i ⟶ T :=
  (ev i T).symm (if i.ht = n then b else false)

lemma compatible {i j : I} (f : F.obj i ⟶ F.obj j) {n : ℕ} (h : j.ht ≤ n) (b : Bool) :
    f ≫ mark n b j = mark n b i := by
  obtain ⟨g,rfl⟩ := F.map_surjective f
  by_cases hij : i = j
  · subst j; rw [Subsingleton.elim g (𝟙 _), F.map_id, Category.id_comp]
  have lt : i.ht < j.ht := lt_of_le_of_ne (leOfHom g).2
    (fun eq => hij (I.ext (leOfHom g).1 eq))
  apply (ev i T).injective
  rw [ev_pre, mark, mark, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (pointed_map (fun _ => Bool) (fun _ => false) g hij
    (if j.ht = n then b else false)).trans
      (if_neg (ne_of_lt (lt_of_lt_of_le lt h))).symm

def coc {J : Type} [SmallCategory J] (A : J ⥤ C) (v : J → I)
    (iso : ∀ j, A.obj j ≅ F.obj (v j)) (n : ℕ) (hn : ∀ j, (v j).ht ≤ n)
    (b : Bool) : Cocone A where
  pt := T
  ι :=
    { app := fun j => (iso j).hom ≫ mark n b (v j)
      naturality := by
        intro i j f
        change A.map f ≫ (iso j).hom ≫ mark n b (v j) =
          ((iso i).hom ≫ mark n b (v i)) ≫ 𝟙 T
        rw [Category.comp_id]
        apply (cancel_epi (iso i).inv).mp
        simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
          compatible ((iso i).inv ≫ A.map f ≫ (iso j).hom) (hn j) b }

lemma not_one : ¬ step P Q := by
  rintro ⟨J, hJ, hj, ⟨d⟩⟩
  cases isEmpty_or_nonempty J with
  | inl h =>
    let c : Cocone d.diag :=
      { pt := F.obj (bot false)
        ι := { app := fun j => (h.false j).elim
               naturality := fun i => (h.false i).elim } }
    let f := coprod.inr ≫ q ≫ d.isColimit.desc c
    have bad := (leOfHom (F.preimage (show F.obj (bot true) ⟶ F.obj (bot false) from f))).1
    exact Bool.false_ne_true bad.symm
  | inr h =>
    have hv (j : J) : ∃ i, F.obj i = d.diag.obj j :=
      (ObjectProperty.ofObj_iff F.obj _).mp (d.prop_diag_obj j)
    choose v hv using hv
    let iso := fun j => eqToIso (hv j).symm
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun j => (v j).ht)
      (Finset.univ_nonempty)
    let c := coc d.diag v iso (v k).ht (fun j => hk j (Finset.mem_univ j))
    have same : (c false).ι.app k = (c true).ι.app k := by
      rw [← d.isColimit.fac (c false) k, ← d.isColimit.fac (c true) k]
      exact congrArg (fun f : Q ⟶ T => d.ι.app k ≫ f)
        (unique (d.isColimit.desc (c false)) (d.isColimit.desc (c true)))
    have eq := (cancel_epi (iso k).hom).mp (show
      (iso k).hom ≫ mark (v k).ht false (v k) = (iso k).hom ≫ mark (v k).ht true (v k)
      from same)
    have bad := congrArg (ev (v k) T) eq
    rw [mark, mark, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at bad
    change (if (v k).ht = (v k).ht then false else false) =
      (if (v k).ht = (v k).ht then true else false) at bad
    simp at bad

end TwoTowers

open TwoTowers in
theorem OMA.solution : type_of% @OMA.S_mo_364277_c2.main := by
  refine ⟨C, inferInstance, I, inferInstance, F, lfp, inferInstance, inferInstance,
    dense, fp, ?_⟩
  change (⨆ n : ℕ, Nat.iterate step n P) ≠ step P
  intro eq
  apply not_one
  rw [← eq, ObjectProperty.prop_iSup_iff]
  exact ⟨2, two⟩

