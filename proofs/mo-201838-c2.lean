import OMAStatements.S_mo_201838_c2

open OMA.S_mo_201838_c2

namespace SyntaxLimits
noncomputable section

variable {S : Sketch} {x y z : S.V}

/- 语法树只用于控制大小。一个可解释的树在所有模型中同时取值，
   只在各分量都满足锥条件时引入中介箭头。 -/
inductive Tree (S : Sketch) : S.V → S.V → Type
  | one (x : S.V) : Tree S x x
  | edge {x y : S.V} (e : S.E x y) : Tree S x y
  | seq {x y z : S.V} (a : Tree S x y) (b : Tree S y z) : Tree S x z
  | lift (i : S.I) {x y : S.V} (p : S.apex i = y) (t : ∀ j, Tree S x (S.D i j)) : Tree S x y

abbrev Value (S : Sketch) (x y : S.V) := ∀ M : Model S, M.Hom x y

inductive Reads (S : Sketch) : ∀ {x y : S.V}, Tree S x y → Value S x y → Prop
  | one (x : S.V) : Reads S (.one x) (fun M => M.unit x)
  | edge {x y : S.V} (e : S.E x y) : Reads S (.edge e) (fun M => M.gen e)
  | seq {x y z : S.V} {a : Tree S x y} {b : Tree S y z} {f : Value S x y} {g : Value S y z}
      (ha : Reads S a f) (hb : Reads S b g) :
      Reads S (.seq a b) (fun M => M.mul (f M) (g M))
  | lift (i : S.I) {x y : S.V} (p : S.apex i = y) {t : ∀ j, Tree S x (S.D i j)}
      {f : ∀ j, Value S x (S.D i j)} {u : Value S x (S.apex i)}
      (ht : ∀ j, Reads S (t j) (f j))
      (hc : ∀ M : Model S, Compatible M.toData i x (fun j => f j M))
      (hu : ∀ (M : Model S) j, M.mul (u M) (M.gen (S.leg i j)) = f j M) :
      Reads S (.lift i p t) (p ▸ u)

theorem single {t : Tree S x y} {f g : Value S x y} (h : Reads S t f)
    (k : Reads S t g) : f = g := by
  induction h with
  | one => cases k; rfl
  | edge => cases k; rfl
  | seq _ _ ih ik =>
    cases k with
    | seq h₁ h₂ => rw [ih h₁, ik h₂]
  | lift i p _ hc hu ih =>
    cases k with
    | lift _ _ ht _ hv =>
      cases p
      funext M
      apply (M.limit i _ _ (hc M)).unique (hu M)
      intro j
      exact (hv M j).trans (congrFun (ih j (ht j)) M).symm

abbrev Gen (S : Sketch) (x y : S.V) := { f : Value S x y // ∃ t, Reads S t f }

instance smallGen : Small.{0} (Gen S x y) := by
  let code : Gen S x y → Tree S x y := fun a => a.property.choose
  apply small_of_injective (f := code)
  intro a b hab
  apply Subtype.ext
  have h : Reads S (code a) a.val := a.property.choose_spec
  rw [hab] at h
  exact single h b.property.choose_spec

abbrev H (S : Sketch) (x y : S.V) := Shrink.{0} (Gen S x y)

def pack (f : Value S x y) (h : ∃ t, Reads S t f) : H S x y :=
  equivShrink.{0} (Gen S x y) ⟨f, h⟩

def ev (a : H S x y) : Value S x y := ((equivShrink.{0} (Gen S x y)).symm a).val

@[simp] theorem ev_pack (f : Value S x y) (h : ∃ t, Reads S t f) (M : Model S) :
    ev (pack f h) M = f M := by simp [ev, pack]

theorem generated (a : H S x y) : ∃ t, Reads S t (ev a) :=
  ((equivShrink.{0} (Gen S x y)).symm a).property

theorem ext {a b : H S x y} (h : ∀ M, ev a M = ev b M) : a = b :=
  (equivShrink.{0} (Gen S x y)).symm.injective (Subtype.ext (funext h))

abbrev ops (S : Sketch) : Data S where
  Hom := H S
  unit x := pack _ ⟨_, .one x⟩
  gen e := pack _ ⟨_, .edge e⟩
  mul a b := pack (fun M => M.mul (ev a M) (ev b M)) (by
    obtain ⟨t, ht⟩ := generated a
    obtain ⟨s, hs⟩ := generated b
    exact ⟨_, .seq ht hs⟩)

@[simp] theorem ev_unit (M : Model S) (x : S.V) :
    ev ((ops S).unit x) M = M.unit x := ev_pack _ _ M

@[simp] theorem ev_gen (M : Model S) (e : S.E x y) :
    ev ((ops S).gen e) M = M.gen e := ev_pack _ _ M

@[simp] theorem ev_mul (M : Model S) (a : H S x y) (b : H S y z) :
    ev ((ops S).mul a b) M = M.mul (ev a M) (ev b M) := ev_pack _ _ M

abbrev free (S : Sketch) : Model S where
  toData := ops S
  left f := ext fun M => by simp only [ev_pack, M.left]
  right f := ext fun M => by simp only [ev_pack, M.right]
  assoc f g h := ext fun M => by simp only [ev_pack, M.assoc]
  idEq x e he := ext fun M => by simpa only [ev_pack] using M.idEq x e he
  compEq e d c he := ext fun M => by simpa only [ev_pack] using M.compEq e d c he
  cone i j k e he := ext fun M => by simpa only [ev_pack] using M.cone i j k e he
  limit i x f hf := by
    have hc (M : Model S) : Compatible M.toData i x (fun j => ev (f j) M) := by
      intro j k e he
      simpa only [ev_pack] using congrArg (fun a => ev a M) (hf j k e he)
    have hl (M : Model S) := M.limit i x _ (hc M)
    choose u hu using fun M => (hl M).exists
    choose t ht using fun j => generated (f j)
    let a := pack u ⟨.lift i rfl t, .lift i rfl ht hc hu⟩
    refine ⟨a, fun j => ext fun M => ?_, fun b hb => ext fun M => ?_⟩
    · simpa only [a, ev_pack] using hu M j
    · simp only [a, ev_pack]
      apply (hl M).unique _ (hu M)
      intro j
      simpa only [ev_pack] using congrArg (fun c => ev c M) (hb j)


theorem forced (M : Model S) (F : ∀ x y, H S x y → M.Hom x y)
    (hF : Preserves (free S) M F) {t : Tree S x y} {f : Value S x y}
    (h : Reads S t f) : F x y (pack f ⟨t, h⟩) = f M := by
  obtain ⟨hi, hm, hg⟩ := hF
  induction h with
  | one x => exact hi x
  | edge e => exact hg _ _ e
  | @seq x y z a b f g ha hb ih ik =>
    let r := pack f ⟨a, ha⟩
    let s := pack g ⟨b, hb⟩
    have eq : pack (fun N => N.mul (f N) (g N)) ⟨_, .seq ha hb⟩ = (ops S).mul r s :=
      ext fun N => by simp only [r, s, ev_pack]
    rw [eq]
    exact (hm x y z r s).trans (congrArg₂ (fun v w => M.mul v w) ih ik)
  | @lift i x y p t f u ht hc hu ih =>
    cases p
    let a := pack u ⟨_, .lift i rfl ht hc hu⟩
    apply (M.limit i x _ (hc M)).unique _ (hu M)
    intro j
    have eq : (ops S).mul a ((ops S).gen (S.leg i j)) = pack (f j) ⟨_, ht j⟩ :=
      ext fun N => by simpa only [a, ev_pack] using hu N j
    have step := hm _ _ _ a ((free S).gen (S.leg i j))
    rw [hg] at step
    exact step.symm.trans ((congrArg (F _ _) eq).trans (ih j))

end
end SyntaxLimits

open SyntaxLimits in
theorem OMA.solution : type_of% @OMA.S_mo_201838_c2.main := by
  intro S
  refine ⟨free S, fun M => ⟨fun _ _ a => ev a M, ?_, ?_⟩⟩
  · exact ⟨ev_unit M, fun _ _ _ => ev_mul M, fun _ _ => ev_gen M⟩
  · intro F hF
    funext x y a
    obtain ⟨t, ht⟩ := generated a
    have eq : pack (ev a) ⟨t, ht⟩ = a := SyntaxLimits.ext fun N => ev_pack _ _ N
    exact (congrArg (F x y) eq.symm).trans (forced M F hF ht)

