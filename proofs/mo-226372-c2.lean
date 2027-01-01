import OMAStatements.S_mo_226372_c2

namespace OMA.S_mo_226372_c2
open Term
variable {A B : Type} {a : Ops A}

private theorem eqCls {x y : Term A} (h : Deriv a x y) : cls a x = cls a y :=
  Quotient.sound h

private theorem derive {x y : Term A} (h : cls a x = cls a y) : Deriv a x y :=
  Quotient.exact h

private theorem rep (x : Free a) : cls a x.out = x := Quotient.out_eq x

private theorem back (a : Ops A) (t : Term A) : Deriv a t (cls a t).out :=
  derive (rep (cls a t)).symm

private theorem cm (a : Ops A) (x y : Term A) :
    cls a (m x y) = (freeAlg a).m (cls a x) (cls a y) :=
  eqCls (.meet (back a x) (back a y))

private theorem cj (a : Ops A) (x y : Term A) :
    cls a (j x y) = (freeAlg a).j (cls a x) (cls a y) :=
  eqCls (.join (back a x) (back a y))

private theorem cn (a : Ops A) (x : Term A) :
    cls a (neg x) = (freeAlg a).neg (cls a x) :=
  eqCls (.comp (back a x))

private theorem cs (a : Ops A) (f : ℕ → Term A) :
    cls a (s f) = (freeAlg a).s (fun n => cls a (f n)) :=
  eqCls (.seq (fun n => back a (f n)))

private theorem laws (a : Ops A) : Boolean (freeAlg a) where
  idem x := by simpa only [cm, rep] using! eqCls (Deriv.idem (a := a) x.out)
  comm x y := by simpa only [cm, rep] using! eqCls (Deriv.comm (a := a) x.out y.out)
  assoc x y z := by
    simpa only [cm, rep] using! eqCls (Deriv.assoc (a := a) x.out y.out z.out)
  low x := by simpa only [cm, rep] using! eqCls (Deriv.low (a := a) x.out)
  high x := by simpa only [cm, rep] using! eqCls (Deriv.high (a := a) x.out)
  left x y := by simpa only [cm, cj, rep] using! eqCls (Deriv.left (a := a) x.out y.out)
  right x y := by simpa only [cm, cj, rep] using! eqCls (Deriv.right (a := a) x.out y.out)
  least x y z hx hy := by
    have h := Deriv.least (a := a) x.out y.out z.out (derive (hx.trans (rep x).symm)) (derive (hy.trans (rep y).symm))
    simpa only [cm, cj, rep] using! eqCls h
  upper f n := by
    simpa only [cm, cs, rep] using! eqCls (Deriv.upper (a := a) (fun i => (f i).out) n)
  lub f z hz := by
    have h := Deriv.lub (a := a) (fun i => (f i).out) z.out (fun i => derive ((hz i).trans (rep (f i)).symm))
    simpa only [cm, cs, rep] using! eqCls h
  dist x f := by
    simpa only [cm, cs, rep] using! eqCls (Deriv.dist (a := a) x.out (fun i => (f i).out))
  disj x := by simpa only [cm, cn, rep] using! eqCls (Deriv.disj (a := a) x.out)
  cover x := by simpa only [cj, cn, rep] using! eqCls (Deriv.cover (a := a) x.out)

private def two (x y : A) (n : ℕ) := if n = 0 then x else y

private theorem binary (ha : Frame a) (x y : A) : a.j x y = a.s (two x y) := by
  have l := ha.least x y (a.s (two x y)) (ha.upper (two x y) 0) (ha.upper (two x y) 1)
  have r := ha.lub (two x y) (a.j x y) (by
    intro n
    cases n with
    | zero => exact ha.left x y
    | succ n => exact ha.right x y)
  exact l.symm.trans ((ha.comm _ _).trans r)

private theorem unitHom (ha : Frame a) : Hom a (freeAlg a).toOps (unitMap a) := by
  have hs (f : ℕ → A) :
      unitMap a (a.s f) = (freeAlg a).s (fun n => unitMap a (f n)) := by
    have h := eqCls (Deriv.localCover (a := a) (a.s f) f (ha.idem _))
    have e : (fun n => gen (a.m (a.s f) (f n))) = (fun n => gen (f n)) := by
      funext n
      rw [ha.comm, ha.upper]
    rw [e, cs] at h
    exact h
  refine ⟨eqCls .zero, eqCls .one, fun x y => (eqCls (.inter x y)).trans (cm a _ _), ?_, hs⟩
  intro x y
  rw [binary ha, hs, binary (laws a).toFrame]
  apply congrArg (freeAlg a).s
  funext n
  cases n <;> rfl

private theorem sound {b : Alg B} (ha : Frame a) (hb : Boolean b)
    {f : A → B} (hf : Hom a b.toOps f) {x y : Term A} (d : Deriv a x y) :
    eval b f x = eval b f y := by
  induction d with
  | refl => rfl
  | sym _ ih => exact ih.symm
  | trans _ _ h k => exact h.trans k
  | meet _ _ h k => exact congrArg₂ b.m h k
  | join _ _ h k => exact congrArg₂ b.j h k
  | comp _ h => exact congrArg b.neg h
  | seq _ h => exact congrArg b.s (funext h)
  | idem => exact hb.idem _
  | comm => exact hb.comm _ _
  | assoc => exact hb.assoc _ _ _
  | low => exact hb.low _
  | high => exact hb.high _
  | left => exact hb.left _ _
  | right => exact hb.right _ _
  | least _ _ _ _ _ h k => exact hb.least _ _ _ h k
  | upper t n => exact hb.upper (fun i => eval b f (t i)) n
  | lub t z _ h => exact hb.lub (fun i => eval b f (t i)) (eval b f z) h
  | dist x t => exact hb.dist (eval b f x) (fun i => eval b f (t i))
  | disj => exact hb.disj _
  | cover => exact hb.cover _
  | zero => exact hf.bot
  | one => exact hf.top
  | inter => exact hf.m _ _
  | localCover x t h =>
    have e := (ha.dist x t).symm.trans h
    exact (congrArg f e.symm).trans (hf.s _)

end OMA.S_mo_226372_c2

open OMA.S_mo_226372_c2

theorem OMA.solution : type_of% @OMA.S_mo_226372_c2.main := by
  intro A a ha
  refine ⟨laws a, unitHom ha, ?_⟩
  intro B b hb f hf
  let g : Free a → B := Quotient.lift (eval b f) (fun _ _ d => sound ha hb hf d)
  have eg (x : Free a) : eval b f x.out = g x := congrArg g (rep x)
  refine ⟨g, ⟨⟨⟨rfl, rfl, ?_, ?_, ?_⟩, ?_⟩, fun _ => rfl⟩, ?_⟩
  · intro x y
    exact congrArg₂ b.m (eg x) (eg y)
  · intro x y
    exact congrArg₂ b.j (eg x) (eg y)
  · intro t
    exact congrArg b.s (funext (fun i => eg (t i)))
  · intro x
    exact congrArg b.neg (eg x)
  · rintro k ⟨⟨hk, hn⟩, hu⟩
    funext x
    refine Quotient.inductionOn x ?_
    intro t
    change k (cls a t) = eval b f t
    induction t with
    | gen x => exact hu x
    | bot => exact hk.bot
    | top => exact hk.top
    | m x y h i => rw [cm, hk.m, h, i]; rfl
    | j x y h i => rw [cj, hk.j, h, i]; rfl
    | neg x h => rw [cn, hn, h]; rfl
    | s t h => rw [cs, hk.s]; exact congrArg b.s (funext h)
