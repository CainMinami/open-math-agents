import OMAStatements.S_mo_330816_c2

namespace OMA.S_mo_330816_c2
open Filter
noncomputable section

def points (D : Type) [Countable D] : Lex where
  obj X := D → X
  map f x := f ∘ x
  ident _ := rfl
  comp _ _ _ := rfl
  term := ⟨fun _ => (), trivial, fun _ _ => Subsingleton.elim _ _⟩
  prod := by
    intro X Y _ _
    constructor
    · intro x y h
      funext d
      exact Prod.ext (congrFun (congrArg Prod.fst h) d) (congrFun (congrArg Prod.snd h) d)
    · exact fun p => ⟨fun d => (p.1 d, p.2 d), rfl⟩
  equal f g := by
    constructor
    · intro x y h
      exact funext fun d => Subtype.ext (congrFun h d)
    · exact fun x h => ⟨fun d => ⟨x d, congrFun h d⟩, rfl⟩

def ev (b : Bool) : NatMap (points Bool) (points Unit) where
  app x _ := x b
  natural _ _ := rfl

def U : Ultrafilter ℕ := Ultrafilter.of atTop

abbrev L : Filter ℕ := U

/-- Pointwise ultrapower. For equalizers, extend a lift on a large set
using any one of its values on the remaining indices. -/
def power (F : Lex) : Lex where
  obj X := Germ L (F.obj X)
  map f := Germ.map (F.map f)
  ident x := by
    refine Germ.inductionOn x (fun a => ?_)
    rw [Germ.map_coe]
    exact congrArg (Germ.ofFun (l := L)) (funext fun i => F.ident (a i))
  comp f g x := by
    refine Germ.inductionOn x (fun a => ?_)
    simp only [Germ.map_coe]
    exact congrArg (Germ.ofFun (l := L)) (funext fun i => F.comp f g (a i))
  term := by
    obtain ⟨t, _, ht⟩ := F.term
    refine ⟨Germ.const t, trivial, fun x _ => ?_⟩
    refine Germ.inductionOn x (fun a => ?_)
    exact Germ.coe_eq.mpr (Eventually.of_forall fun i => ht (a i) trivial)
  prod := by
    intro X Y _ _
    constructor
    · intro x y
      refine Germ.inductionOn₂ x y (fun a b h => ?_)
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      simp only [Germ.map_coe, Germ.coe_eq] at h₁ h₂
      apply Germ.coe_eq.mpr
      filter_upwards [h₁, h₂] with i hi hj
      exact F.prod.1 (Prod.ext hi hj)
    · rintro ⟨x,y⟩
      refine Germ.inductionOn₂ x y (fun a b => ?_)
      choose z hz using fun i => F.prod.2 (a i, b i)
      exact ⟨Germ.ofFun z, Prod.ext
        (Germ.coe_eq.mpr (Eventually.of_forall fun i => congrArg Prod.fst (hz i)))
        (Germ.coe_eq.mpr (Eventually.of_forall fun i => congrArg Prod.snd (hz i)))⟩
  equal f g := by
    constructor
    · intro x y
      refine Germ.inductionOn₂ x y (fun a b h => ?_)
      rw [Germ.map_coe, Germ.map_coe, Germ.coe_eq] at h
      exact Germ.coe_eq.mpr (h.mono fun _ hi => (F.equal f g).1 hi)
    · intro x
      refine Germ.inductionOn x (fun a h => ?_)
      rw [Germ.map_coe, Germ.map_coe, Germ.coe_eq] at h
      have ex := h.mono fun i hi => (F.equal f g).2 (a i) hi
      obtain ⟨i, hi⟩ := ex.exists
      classical
      let z := fun n => if hn : ∃ z : F.obj {x // f x = g x}, F.map Subtype.val z = a n
        then hn.choose else hi.choose
      refine ⟨Germ.ofFun z, Germ.coe_eq.mpr ?_⟩
      filter_upwards [ex] with n hn
      exact show F.map Subtype.val (z n) = a n by rw [show z n = hn.choose from dif_pos hn]; exact hn.choose_spec

abbrev P := points Bool
abbrev I := points Unit
abbrev A₁ := power I
abbrev A₂ := power A₁

/- The two embeddings into the iterated ultrapower agree on Bool,
but the class of the identity sequence separates them on ℕ. -/
def outer : NatMap A₁ A₂ where
  app x := Germ.const x
  natural _ _ := rfl

def inner : NatMap A₁ A₂ where
  app x := Germ.map (Germ.const (l := L)) x
  natural f x := by
    refine Germ.inductionOn x (fun _ => rfl)

lemma distinct : outer ≠ inner := by
  intro h
  let a : ℕ → Unit → ℕ := fun i _ => i
  have e := congrArg (fun t : NatMap A₁ A₂ => t.app (X := ℕ) (Germ.ofFun a)) h
  change Germ.ofFun (l := L) (fun _ => Germ.ofFun (l := L) a) =
    Germ.ofFun (fun i => Germ.ofFun (fun _ => a i)) at e
  obtain ⟨i, hi⟩ := (Germ.coe_eq.mp e).exists
  have hi' : ∀ᶠ j in L, a j = a i := Germ.coe_eq.mp hi
  have gt : ∀ᶠ j in L, i < j := (eventually_gt_atTop i).filter_mono (Ultrafilter.of_le _)
  obtain ⟨j, hj, hj'⟩ := (hi'.and gt).exists
  exact hj'.ne (congrFun hj ()).symm

lemma small (x : A₁.obj Bool) : outer.app x = inner.app x := by
  suffices ∃ b : Unit → Bool, x = Germ.const (l := L) b by
    obtain ⟨b, rfl⟩ := this
    rfl
  refine Germ.inductionOn x (fun a => ?_)
  have h : ∀ᶠ i in L, a i () = true ∨ a i () = false :=
    Eventually.of_forall fun i => by cases a i () <;> simp
  rcases (Ultrafilter.eventually_or (f := U)).mp h with ht | hf
  · exact ⟨fun _ => true, Germ.coe_eq.mpr (ht.mono fun _ hi => funext fun _ => hi)⟩
  · exact ⟨fun _ => false, Germ.coe_eq.mpr (hf.mono fun _ hi => funext fun _ => hi)⟩

lemma nat_ext {F G : Lex} {f g : NatMap F G}
    (h : ∀ {X : Type} [Countable X] (x : F.obj X), f.app x = g.app x) : f = g := by
  cases f
  cases g
  congr
  funext X _ x
  exact h x

lemma agree (f : NatMap P A₁) : f.comp outer = f.comp inner := by
  apply nat_ext
  intro X _ x
  change outer.app (f.app x) = inner.app (f.app x)
  have e : f.app x = A₁.map (show Bool → X from x) (f.app (X := Bool) id) :=
    f.natural (show Bool → X from x) (id : Bool → Bool)
  rw [e, outer.natural, inner.natural, small]

abbrev two : Alg where
  carrier := Prop
  complete _ := ⟨_, isLUB_iSup⟩

lemma lubProp {J : Type} (x : J → Prop) (a : Prop) (h : IsLUB (Set.range x) a) :
    a ↔ ∃ i, x i :=
  ⟨h.2 (by rintro _ ⟨i,rfl⟩ hi; exact ⟨i,hi⟩),
    by rintro ⟨i,hi⟩; exact h.1 (Set.mem_range_self i) hi⟩


lemma branch {α : Type} [BooleanAlgebra α] (p : Prop) [Decidable p] (a c : α) :
    (if p then a else ⊥) ≤ c ↔ (p → a ≤ c) := by
  by_cases h : p <;> simp [h]

/- Two distinct maps to the two-element algebra let us send a separating
element to an arbitrary b by combining the maps on b and its complement. -/
open Classical in
def mix {A B : Alg} (f g : Hom A two) (b : B.carrier) : Hom A B where
  val x := (if (f.val x : Prop) then b else ⊥) ⊔ (if (g.val x : Prop) then bᶜ else ⊥)
  neg x := by
    rw [f.neg, g.neg]
    have flip (p : two.carrier) (v : B.carrier) :
        (if pᶜ then v else ⊥) = (if p then ⊥ else v) := by
      by_cases hp : (p : Prop)
      · exact (if_neg (show ¬ (pᶜ : Prop) from fun h => h hp)).trans (if_pos hp).symm
      · exact (if_pos (show (pᶜ : Prop) from hp)).trans (if_neg hp).symm
    rw [flip, flip]
    by_cases hf : (f.val x : Prop) <;> by_cases hg : (g.val x : Prop) <;> simp [hf,hg]
  lub x a h := by
    have hf := lubProp _ _ (f.lub x a h)
    have hg := lubProp _ _ (g.lub x a h)
    rw [isLUB_iff_le_iff]
    intro c
    simp only [mem_upperBounds, Set.forall_mem_range, Function.comp_apply, sup_le_iff,
      branch]
    change ((f.val a → b ≤ c) ∧ (g.val a → bᶜ ≤ c)) ↔ _
    rw [hf, hg]
    simp only [Function.comp_apply]
    grind

lemma hom_ext {A B : Alg} {f g : Hom A B} (h : ∀ x, f.val x = g.val x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

lemma sep {A : Alg} (f g : Hom A two) (h : f ≠ g) :
    ∃ a, (f.val a : Prop) ∧ ¬ (g.val a : Prop) := by
  by_contra hn
  apply h
  apply hom_ext
  intro x
  apply propext
  constructor
  · exact fun hx => Classical.byContradiction fun hy => hn ⟨x,hx,hy⟩
  · intro hy
    by_contra hx
    apply hn
    exact ⟨xᶜ, by rw [f.neg]; exact hx, by rw [g.neg]; exact fun h' => h' hy⟩

lemma initialMap (F : Lex) : Nonempty (NatMap I F) := by
  obtain ⟨t, _⟩ := F.term.exists
  exact ⟨⟨fun x => F.map (show Unit → _ from x) t,
    fun f x => F.comp (show Unit → _ from x) f t⟩⟩

lemma uniqueEnd (f : NatMap I I) : f = NatMap.id I := by
  apply nat_ext
  intro X _ x
  have e : f.app (X := Unit) id = id := Subsingleton.elim (α := Unit → Unit) _ _
  have h := f.natural (show Unit → X from x) (id : Unit → Unit)
  rw [e] at h
  exact h

lemma noAlg : ¬ AlgebraEquivalence := by
  rintro ⟨S, T, tid, tc, bij, ess⟩
  obtain ⟨F, _, j, _, _⟩ := ess two
  obtain ⟨u⟩ := initialMap F
  let p := (T u).comp j
  let q : Hom two (S I) := mix (Hom.id two) (Hom.id two) ⊤
  have pq : p.comp q = Hom.id (S I) := by
    obtain ⟨v, hv⟩ := (bij I I).2 (p.comp q)
    rw [← hv, uniqueEnd v, tid]
  let f := (T (ev true)).comp p
  let g := (T (ev false)).comp p
  have fg : f ≠ g := by
    intro e
    have h : T (ev true) = T (ev false) := by
      apply hom_ext
      intro x
      have r (z) : q.val (p.val z) = z := congrArg (fun m => Hom.val m z) pq
      exact (r _).symm.trans ((congrArg q.val (congrArg (fun m => Hom.val m x) e)).trans (r _))
    have bad := (bij P I).1 h
    exact (by decide : true ≠ false) (congrArg (fun m : NatMap P I => m.app (X := Bool) id ()) bad)
  obtain ⟨a, ha, hb⟩ := sep f g fg
  apply distinct
  apply (bij A₁ A₂).1
  apply hom_ext
  intro b
  let k : Hom (S P) (S A₁) := mix f g b
  have hk : k.val a = b := by simp only [k, mix, if_pos ha, if_neg hb, sup_bot_eq]
  obtain ⟨v, hv⟩ := (bij P A₁).2 k
  have he : T (v.comp outer) = T (v.comp inner) := congrArg T (agree v)
  rw [tc, tc, hv] at he
  rw [← hk]
  exact congrArg (fun m => Hom.val m a) he


/- Changing one entry leaves the germ unchanged. Naturality would require
its value at the purported point to be unchanged as well. -/
lemma noPoint (t : NatMap A₁ I) : False := by
  let x : A₁.obj ℕ := Germ.ofFun (l := L) (fun n (_ : Unit) => n)
  let k := t.app x ()
  let f : ℕ → ℕ := fun i => if i = k then i + 1 else i
  have e : A₁.map f x = x := by
    have gt : ∀ᶠ i in L, k < i := (eventually_gt_atTop k).filter_mono (Ultrafilter.of_le _)
    apply Germ.coe_eq.mpr
    filter_upwards [gt] with i hi
    funext u
    exact if_neg hi.ne'
  have h := t.natural f x
  rw [e] at h
  have hk : k = f k := congrFun h ()
  simp [f] at hk

lemma noSpace : ¬ SpaceEquivalence := by
  rintro ⟨S, T, _, _, bij, _⟩
  apply distinct
  apply (bij A₁ A₂).1
  apply ContinuousMap.ext
  intro x
  obtain ⟨v, _⟩ := (bij A₂ I).2 (ContinuousMap.const (S I).carrier x)
  exact (noPoint (outer.comp v)).elim

end
end OMA.S_mo_330816_c2

open OMA.S_mo_330816_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330816_c2.main) :=
  fun h => h.elim noAlg noSpace
