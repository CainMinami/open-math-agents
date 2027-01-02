import OMAStatements.S_mo_319968_c2
import Mathlib

namespace W319968
open OMA.S_mo_319968_c2 Nat.Partrec Encodable

/-- Application of the program with number `e` to `a`. -/
def ap (e a : ℕ) : Part ℕ := (Denumerable.ofNat Code e).eval a

lemma ap_partrec : Partrec₂ ap :=
  Code.eval_part.comp ((Computable.ofNat Code).comp Computable.fst) Computable.snd

lemma fun1 {f : ℕ →. ℕ} (hf : Partrec f) : ∃ e, ∀ x, ap e x = f x := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hf)
  exact ⟨encode c, fun x => by simp [ap, hc]⟩

lemma cur {f : ℕ → ℕ →. ℕ} (hf : Partrec₂ f) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ x y, ap (g x) y = f x y := by
  have h : Partrec (fun n : ℕ => f n.unpair.1 n.unpair.2) :=
    hf.comp (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair)
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 h)
  refine ⟨fun x => encode (Code.curry c x), ?_, fun x y => ?_⟩
  · exact Computable.encode.comp
      (Code.primrec₂_curry.to_comp.comp (Computable.const c) Computable.id)
  · simp [ap, Code.eval_curry, hc]

lemma fun2 {f : ℕ → ℕ →. ℕ} (hf : Partrec₂ f) :
    ∃ e, ∀ x, ∃ e1, ap e x = Part.some e1 ∧ ∀ y, ap e1 y = f x y := by
  obtain ⟨g, hg, h⟩ := cur hf
  obtain ⟨e, he⟩ := fun1 hg
  exact ⟨e, fun x => ⟨g x, he x, h x⟩⟩

lemma fun3 {f : ℕ → ℕ →. ℕ} (hf : Partrec₂ f) :
    ∃ e, ∀ x, ∃ e1, ap e x = Part.some e1 ∧ ∀ y, ∃ e2, ap e1 y = Part.some e2 ∧
      ∀ z, ap e2 z = f (Nat.pair x y) z := by
  obtain ⟨g, hg, h⟩ := cur hf
  have h2 : Computable₂ (fun x y : ℕ => g (Nat.pair x y)) := hg.comp Primrec₂.natPair.to_comp
  obtain ⟨e, he⟩ := fun2 (f := fun x y => Part.some (g (Nat.pair x y))) h2
  exact ⟨e, fun x => (he x).imp fun e1 h1 => ⟨h1.1, fun y => ⟨_, h1.2 y, fun z => h _ z⟩⟩⟩

/-- The program `e` computes the object `x`. -/
def Rz : (a : Ty) → ℕ → a.sem → Prop
  | .nat, e, x => e = x
  | .bool, e, x => e = Bool.toNat x
  | .arr a b, e, f => ∀ u x, Rz a u x → ∃ v, ap e u = Part.some v ∧ Rz b v (f x)
  | .prod a b, e, p => Rz a e.unpair.1 p.1 ∧ Rz b e.unpair.2 p.2

/-- The program `t`, run on `0`, returns a program that computes the value of `m`. -/
def RT (t : ℕ) {a : Ty} (m : Tm a) : Prop := ∃ e, ap t 0 = Part.some e ∧ Rz a e m.den

lemma thunk (e : ℕ) : ∃ t, ap t 0 = Part.some e :=
  (fun1 (f := fun _ => Part.some e) (Computable.const e)).imp fun _ h => h 0

lemma ex_K : ∃ t, ∀ a b, RT t (.K a b) := by
  obtain ⟨e, he⟩ := fun2 (f := fun x _ => Part.some x) Computable.fst
  obtain ⟨t, ht⟩ := thunk e
  refine ⟨t, fun a b => ⟨e, ht, fun u x hu => ?_⟩⟩
  obtain ⟨e1, h1, h2⟩ := he u
  exact ⟨e1, h1, fun v y _ => ⟨u, h2 v, hu⟩⟩

lemma ex_S : ∃ t, ∀ a b c, RT t (.S a b c) := by
  have hp : Partrec₂ (fun p z : ℕ => (ap p.unpair.1 z).bind fun u =>
      (ap p.unpair.2 z).bind fun v => ap u v) := by
    refine Partrec.bind (ap_partrec.comp
      (Computable.fst.comp (Computable.unpair.comp Computable.fst)) Computable.snd) ?_
    refine Partrec.bind (ap_partrec.comp
      (Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.fst)))
      (Computable.snd.comp Computable.fst)) ?_
    exact ap_partrec.comp (Computable.snd.comp Computable.fst) Computable.snd
  obtain ⟨e, he⟩ := fun3 hp
  obtain ⟨t, ht⟩ := thunk e
  refine ⟨t, fun a b c => ⟨e, ht, fun u x hu => ?_⟩⟩
  obtain ⟨e1, h1, h2⟩ := he u
  refine ⟨e1, h1, fun v y hv => ?_⟩
  obtain ⟨e2, h3, h4⟩ := h2 v
  refine ⟨e2, h3, fun w z hw => ?_⟩
  obtain ⟨p, hp1, hp2⟩ := hu w z hw
  obtain ⟨q, hq1, hq2⟩ := hv w z hw
  obtain ⟨r, hr1, hr2⟩ := hp2 q _ hq2
  exact ⟨r, by rw [h4]; simp [hp1, hq1, hr1], hr2⟩

lemma ex_succ : ∃ t, RT t .succ := by
  obtain ⟨e, he⟩ := fun1 (f := fun n => Part.some (n + 1)) Computable.succ
  obtain ⟨t, ht⟩ := thunk e
  refine ⟨t, e, ht, fun u x hu => ⟨u + 1, he u, ?_⟩⟩
  have hu : u = x := hu
  subst hu; rfl

lemma ex_R : ∃ t, ∀ a, RT t (.R a) := by
  have hp : Partrec₂ (fun p n : ℕ => (Nat.rec (Part.some p.unpair.1)
      (fun k ih => ih.bind fun r => (ap p.unpair.2 r).bind fun w => ap w k) n : Part ℕ)) := by
    refine Partrec.nat_rec (f := fun q : ℕ × ℕ => q.2) (g := fun q => Part.some q.1.unpair.1)
      (h := fun q s => (ap q.1.unpair.2 s.2).bind fun w => ap w s.1) Computable.snd
      (Computable.fst.comp (Computable.unpair.comp Computable.fst)) ?_
    refine Partrec.bind (ap_partrec.comp
      (Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.fst)))
      (Computable.snd.comp Computable.snd)) ?_
    exact ap_partrec.comp Computable.snd
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
  obtain ⟨e, he⟩ := fun3 hp
  obtain ⟨t, ht⟩ := thunk e
  refine ⟨t, fun a => ⟨e, ht, fun u x hu => ?_⟩⟩
  obtain ⟨e1, h1, h2⟩ := he u
  refine ⟨e1, h1, fun v y hv => ?_⟩
  obtain ⟨e2, h3, h4⟩ := h2 v
  refine ⟨e2, h3, fun w n hw => ?_⟩
  have hw' : w = n := hw
  subst hw'
  clear hw
  rw [h4]
  simp only [Nat.unpair_pair]
  induction w with
  | zero => exact ⟨u, rfl, hu⟩
  | succ k ih =>
    obtain ⟨r, hr1, hr2⟩ := ih
    obtain ⟨p, hp1, hp2⟩ := hv r _ hr2
    obtain ⟨q, hq1, hq2⟩ := hp2 k k rfl
    refine ⟨q, ?_, hq2⟩
    simp only [hr1, Part.bind_some, hp1, hq1]

lemma ex_D : ∃ t, ∀ a, RT t (.D a) := by
  have hp : Partrec₂ (fun p n : ℕ => Part.some (bif n == 1 then p.unpair.1 else p.unpair.2)) :=
    Computable.cond (Primrec.beq.to_comp.comp Computable.snd (Computable.const 1))
      (Computable.fst.comp (Computable.unpair.comp Computable.fst))
      (Computable.snd.comp (Computable.unpair.comp Computable.fst))
  obtain ⟨e, he⟩ := fun3 hp
  obtain ⟨t, ht⟩ := thunk e
  refine ⟨t, fun a => ⟨e, ht, fun u x hu => ?_⟩⟩
  obtain ⟨e1, h1, h2⟩ := he u
  refine ⟨e1, h1, fun v y hv => ?_⟩
  obtain ⟨e2, h3, h4⟩ := h2 v
  refine ⟨e2, h3, fun w n hw => ?_⟩
  have hw : w = Bool.toNat n := hw
  subst hw
  rw [h4]
  cases n
  · exact ⟨v, by simp, hv⟩
  · exact ⟨u, by simp, hu⟩

lemma ex_pair : ∃ t, ∀ a b, RT t (.pair a b) := by
  obtain ⟨e, he⟩ := fun2 (f := fun x y => Part.some (Nat.pair x y)) Primrec₂.natPair.to_comp
  obtain ⟨t, ht⟩ := thunk e
  refine ⟨t, fun a b => ⟨e, ht, fun u x hu => ?_⟩⟩
  obtain ⟨e1, h1, h2⟩ := he u
  exact ⟨e1, h1, fun v y hv => ⟨_, h2 v, by simpa [Rz, Tm.den] using ⟨hu, hv⟩⟩⟩

lemma ex_fst : ∃ t, ∀ a b, RT t (.fst a b) := by
  obtain ⟨e, he⟩ := fun1 (f := fun n => Part.some n.unpair.1)
    (Computable.fst.comp Computable.unpair)
  obtain ⟨t, ht⟩ := thunk e
  exact ⟨t, fun a b => ⟨e, ht, fun u x hu => ⟨_, he u, hu.1⟩⟩⟩

lemma ex_snd : ∃ t, ∀ a b, RT t (.snd a b) := by
  obtain ⟨e, he⟩ := fun1 (f := fun n => Part.some n.unpair.2)
    (Computable.snd.comp Computable.unpair)
  obtain ⟨t, ht⟩ := thunk e
  exact ⟨t, fun a b => ⟨e, ht, fun u x hu => ⟨_, he u, hu.2⟩⟩⟩

lemma ex_app : ∃ T : ℕ → ℕ → ℕ, Computable₂ T ∧ ∀ (a b : Ty) (f : Tm (.arr a b)) (x : Tm a) s t,
    RT s f → RT t x → RT (T s t) (.app f x) := by
  have hp : Partrec₂ (fun p _ : ℕ => (ap p.unpair.1 0).bind fun u =>
      (ap p.unpair.2 0).bind fun v => ap u v) := by
    refine Partrec.bind (ap_partrec.comp
      (Computable.fst.comp (Computable.unpair.comp Computable.fst)) (Computable.const 0)) ?_
    refine Partrec.bind (ap_partrec.comp
      (Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.fst)))
      (Computable.const 0)) ?_
    exact ap_partrec.comp (Computable.snd.comp Computable.fst) Computable.snd
  obtain ⟨g, hg, h⟩ := cur hp
  refine ⟨fun s t => g (Nat.pair s t), hg.comp Primrec₂.natPair.to_comp, ?_⟩
  rintro a b f x s t ⟨e, he, hf⟩ ⟨d, hd, hx⟩
  obtain ⟨v, hv, hv'⟩ := hf d _ hx
  exact ⟨v, by rw [h]; simp [he, hd, hv], hv'⟩

lemma RT_zero : RT 0 .zero := by
  refine ⟨0, ?_, rfl⟩
  have : Denumerable.ofNat Code 0 = Code.zero := by
    rw [← Denumerable.ofNat_encode Code.zero]; rfl
  simp [ap, this, Code.eval]; rfl

/-- Programs for all the constants and for application. -/
structure Ks where
  K : ℕ
  hK : ∀ a b, RT K (.K a b)
  S : ℕ
  hS : ∀ a b c, RT S (.S a b c)
  sc : ℕ
  hsc : RT sc .succ
  R : ℕ
  hR : ∀ a, RT R (.R a)
  t : ℕ
  ht : RT t .tt
  f : ℕ
  hf : RT f .ff
  D : ℕ
  hD : ∀ a, RT D (.D a)
  pr : ℕ
  hpr : ∀ a b, RT pr (.pair a b)
  p1 : ℕ
  hp1 : ∀ a b, RT p1 (.fst a b)
  p2 : ℕ
  hp2 : ∀ a b, RT p2 (.snd a b)
  T : ℕ → ℕ → ℕ
  cT : Computable₂ T
  hT : ∀ (a b : Ty) (f : Tm (.arr a b)) (x : Tm a) s t, RT s f → RT t x → RT (T s t) (.app f x)

lemma ex_Ks : Nonempty Ks := by
  obtain ⟨K, hK⟩ := ex_K
  obtain ⟨S, hS⟩ := ex_S
  obtain ⟨sc, hsc⟩ := ex_succ
  obtain ⟨R, hR⟩ := ex_R
  obtain ⟨t, ht⟩ := thunk 1
  obtain ⟨f, hf⟩ := thunk 0
  obtain ⟨D, hD⟩ := ex_D
  obtain ⟨pr, hpr⟩ := ex_pair
  obtain ⟨p1, hp1⟩ := ex_fst
  obtain ⟨p2, hp2⟩ := ex_snd
  obtain ⟨T, cT, hT⟩ := ex_app
  exact ⟨⟨K, hK, S, hS, sc, hsc, R, hR, t, ⟨1, ht, rfl⟩, f, ⟨0, hf, rfl⟩, D, hD, pr, hpr,
    p1, hp1, p2, hp2, T, cT, hT⟩⟩

def arrc (a b : ℕ) : ℕ := 2 * Nat.pair a b + 2
def prodc (a b : ℕ) : ℕ := 2 * Nat.pair a b + 3

lemma arrc_p : Primrec₂ arrc :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec₂.natPair) (Primrec.const 2)
lemma prodc_p : Primrec₂ prodc :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec₂.natPair) (Primrec.const 3)

def enc : Ty → ℕ
  | .nat => 0
  | .bool => 1
  | .arr a b => arrc (enc a) (enc b)
  | .prod a b => prodc (enc a) (enc b)

def dec : ℕ → Ty
  | 0 => .nat
  | 1 => .bool
  | n + 2 => if n % 2 = 0 then .arr (dec (n / 2).unpair.1) (dec (n / 2).unpair.2)
      else .prod (dec (n / 2).unpair.1) (dec (n / 2).unpair.2)
decreasing_by
  all_goals
    have := Nat.unpair_left_le (n / 2)
    have := Nat.unpair_right_le (n / 2)
    omega

lemma dec_zero : dec 0 = .nat := by rw [dec]
lemma dec_one : dec 1 = .bool := by rw [dec]
lemma dec_arr (a b : ℕ) : dec (arrc a b) = .arr (dec a) (dec b) := by
  rw [arrc, dec]
  have h : 2 * Nat.pair a b / 2 = Nat.pair a b := by omega
  simp [h]
lemma dec_prod (a b : ℕ) : dec (prodc a b) = .prod (dec a) (dec b) := by
  rw [prodc, show 2 * Nat.pair a b + 3 = (2 * Nat.pair a b + 1) + 2 by ring, dec]
  have h : (2 * Nat.pair a b + 1) / 2 = Nat.pair a b := by omega
  have h' : (2 * Nat.pair a b + 1) % 2 = 1 := by omega
  simp [h, h']
lemma dec_enc (a : Ty) : dec (enc a) = a := by
  induction a with
  | nat => exact dec_zero
  | bool => exact dec_one
  | arr a b ha hb => rw [enc, dec_arr, ha, hb]
  | prod a b ha hb => rw [enc, dec_prod, ha, hb]

variable (k : Ks)

/-- The constant with tag `i` and type parameters `j`. -/
def cst (i j : ℕ) : ℕ :=
  let a := j.unpair.1
  let b := j.unpair.2.unpair.1
  let c := j.unpair.2.unpair.2
  bif i == 2 then Nat.pair (arrc a (arrc b a)) k.K else
  bif i == 3 then Nat.pair (arrc (arrc a (arrc b c)) (arrc (arrc a b) (arrc a c))) k.S else
  bif i == 4 then Nat.pair (arrc 0 0) k.sc else
  bif i == 5 then Nat.pair (arrc a (arrc (arrc a (arrc 0 a)) (arrc 0 a))) k.R else
  bif i == 6 then Nat.pair 1 k.t else
  bif i == 7 then Nat.pair 1 k.f else
  bif i == 8 then Nat.pair (arrc a (arrc a (arrc 1 a))) k.D else
  bif i == 9 then Nat.pair (arrc a (arrc b (prodc a b))) k.pr else
  bif i == 10 then Nat.pair (arrc (prodc a b) a) k.p1 else
  bif i == 11 then Nat.pair (arrc (prodc a b) b) k.p2 else 0

lemma cst_p : Primrec₂ (cst k) := by
  have ha : Primrec (fun q : ℕ × ℕ => q.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hbc : Primrec (fun q : ℕ × ℕ => q.2.unpair.2.unpair) :=
    Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
  have hb := Primrec.fst.comp hbc
  have hc := Primrec.snd.comp hbc
  have ar : ∀ {f g : ℕ × ℕ → ℕ}, Primrec f → Primrec g → Primrec fun q => arrc (f q) (g q) :=
    fun hf hg => arrc_p.comp hf hg
  have pd : ∀ {f g : ℕ × ℕ → ℕ}, Primrec f → Primrec g → Primrec fun q => prodc (f q) (g q) :=
    fun hf hg => prodc_p.comp hf hg
  have st : ∀ (m x : ℕ) {f g : ℕ × ℕ → ℕ}, Primrec f → Primrec g →
      Primrec fun q => bif q.1 == m then Nat.pair (f q) x else g q := fun m x _ _ hf hg =>
    Primrec.cond (Primrec.beq.comp Primrec.fst (Primrec.const m))
      (Primrec₂.natPair.comp hf (Primrec.const x)) hg
  have c0 : ∀ m : ℕ, Primrec fun _ : ℕ × ℕ => m := Primrec.const
  exact st 2 _ (ar ha (ar hb ha)) <| st 3 _ (ar (ar ha (ar hb hc)) (ar (ar ha hb) (ar ha hc))) <|
    st 4 _ (ar (c0 0) (c0 0)) <| st 5 _ (ar ha (ar (ar ha (ar (c0 0) ha)) (ar (c0 0) ha))) <|
    st 6 _ (c0 1) <| st 7 _ (c0 1) <| st 8 _ (ar ha (ar ha (ar (c0 1) ha))) <|
    st 9 _ (ar ha (ar hb (pd ha hb))) <| st 10 _ (ar (pd ha hb) ha) <|
    st 11 _ (ar (pd ha hb) hb) (c0 0)

/-- Application of two coded terms, if the types fit. -/
def apc (p q : ℕ) : ℕ :=
  bif p.unpair.1 == arrc q.unpair.1 ((p.unpair.1 - 2) / 2).unpair.2 then
    Nat.pair ((p.unpair.1 - 2) / 2).unpair.2 (k.T p.unpair.2 q.unpair.2) else 0

lemma apc_c : Computable₂ (apc k) := by
  have hp1 : Primrec (fun r : ℕ × ℕ => r.1.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have hp2 : Primrec (fun r : ℕ × ℕ => r.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have hq1 : Primrec (fun r : ℕ × ℕ => r.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hq2 : Primrec (fun r : ℕ × ℕ => r.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have ht : Primrec (fun r : ℕ × ℕ => ((r.1.unpair.1 - 2) / 2).unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.nat_div.comp
      (Primrec.nat_sub.comp hp1 (Primrec.const 2)) (Primrec.const 2)))
  exact Computable.cond (Primrec.beq.comp hp1 (arrc_p.comp hq1 ht)).to_comp
    (Primrec₂.natPair.to_comp.comp ht.to_comp (k.cT.comp hp2.to_comp hq2.to_comp))
    (Computable.const 0)

/-- The next entry of the enumeration of coded terms, from the list of the earlier ones. -/
def G (L : List ℕ) : ℕ :=
  bif L.length.unpair.1 == 1 then
    apc k (L.getD L.length.unpair.2.unpair.1 0) (L.getD L.length.unpair.2.unpair.2 0)
  else cst k L.length.unpair.1 L.length.unpair.2

lemma G_c : Computable (G k) := by
  have hl : Primrec (fun L : List ℕ => L.length.unpair) := Primrec.unpair.comp Primrec.list_length
  have hj : Primrec (fun L : List ℕ => L.length.unpair.2.unpair) :=
    Primrec.unpair.comp (Primrec.snd.comp hl)
  exact Computable.cond (Primrec.beq.comp (Primrec.fst.comp hl) (Primrec.const 1)).to_comp
    ((apc_c k).comp
      ((Primrec.list_getD 0).comp Primrec.id (Primrec.fst.comp hj)).to_comp
      ((Primrec.list_getD 0).comp Primrec.id (Primrec.snd.comp hj)).to_comp)
    ((cst_p k).comp (Primrec.fst.comp hl) (Primrec.snd.comp hl)).to_comp

def Ls (n : ℕ) : List ℕ := Nat.rec [] (fun _ L => L ++ [G k L]) n
def g (n : ℕ) : ℕ := G k (Ls k n)

lemma Ls_len (n : ℕ) : (Ls k n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : Ls k (n + 1) = Ls k n ++ [G k (Ls k n)] := rfl
    simp [this, ih]

lemma Ls_get (n p : ℕ) : (Ls k n).getD p 0 = if p < n then g k p else 0 := by
  induction n with
  | zero => simp [Ls]
  | succ n ih =>
    have h : Ls k (n + 1) = Ls k n ++ [G k (Ls k n)] := rfl
    rcases lt_trichotomy p n with hp | rfl | hp
    · rw [h, List.getD_append _ _ _ _ (by rw [Ls_len]; exact hp), ih, if_pos hp,
        if_pos (by omega)]
    · rw [h, List.getD_append_right _ _ _ _ (by rw [Ls_len]), Ls_len, if_pos (by omega)]
      simp [g]
    · rw [if_neg (by omega)]
      exact List.getD_eq_default _ _ (by rw [Ls_len]; omega)

lemma g_c : Computable (g k) := by
  refine (G_c k).comp ?_
  exact Computable.nat_rec (f := fun n : ℕ => n) (g := fun _ => ([] : List ℕ))
    (h := fun _ q => q.2 ++ [G k q.2]) Computable.id (Computable.const [])
    (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      ((G_c k).comp (Computable.snd.comp Computable.snd)))

/-- `c` is the code of a term. -/
def Ok (c : ℕ) : Prop := ∃ a, dec c.unpair.1 = a ∧ ∃ m : Tm a, RT c.unpair.2 m

lemma ok_zero : Ok 0 := ⟨.nat, by simp [dec_zero], .zero, by simpa using RT_zero⟩

lemma ok_mk {c t : ℕ} {a : Ty} (m : Tm a) (h : dec c = a) (hm : RT t m) : Ok (Nat.pair c t) :=
  ⟨a, by simpa using h, m, by simpa using hm⟩

lemma ok_cst (i j : ℕ) : Ok (cst k i j) := by
  unfold cst
  simp only [Bool.cond_eq_ite]
  split_ifs
  · exact ok_mk (.K _ _) (by simp only [dec_arr]; rfl) (k.hK _ _)
  · exact ok_mk (.S _ _ _) (by simp only [dec_arr]; rfl) (k.hS _ _ _)
  · exact ok_mk .succ (by simp only [dec_arr, dec_zero]) k.hsc
  · exact ok_mk (.R _) (by simp only [dec_arr, dec_zero]; rfl) (k.hR _)
  · exact ok_mk .tt dec_one k.ht
  · exact ok_mk .ff dec_one k.hf
  · exact ok_mk (.D _) (by simp only [dec_arr, dec_one]; rfl) (k.hD _)
  · exact ok_mk (.pair _ _) (by simp only [dec_arr, dec_prod]; rfl) (k.hpr _ _)
  · exact ok_mk (.fst _ _) (by simp only [dec_arr, dec_prod]; rfl) (k.hp1 _ _)
  · exact ok_mk (.snd _ _) (by simp only [dec_arr, dec_prod]; rfl) (k.hp2 _ _)
  · exact ok_zero

lemma ok_apc {p q : ℕ} (hp : Ok p) (hq : Ok q) : Ok (apc k p q) := by
  unfold apc
  simp only [Bool.cond_eq_ite]
  split_ifs with h
  · have h := eq_of_beq h
    obtain ⟨a, ha, f, hf⟩ := hp
    obtain ⟨b, hb, x, hx⟩ := hq
    rw [h, dec_arr, hb] at ha
    subst ha
    exact ok_mk (.app f x) rfl (k.hT _ _ _ _ _ _ hf hx)
  · exact ok_zero

lemma ok_g (n : ℕ) : Ok (g k n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hg : ∀ p, Ok ((Ls k n).getD p 0) := fun p => by
      rw [Ls_get]; split_ifs with h
      · exact ih p h
      · exact ok_zero
    unfold g G
    simp only [Bool.cond_eq_ite]
    split_ifs
    · exact ok_apc k (hg _) (hg _)
    · exact ok_cst k _ _

lemma g_cst {i : ℕ} (hi : (i == 1) = false) (j : ℕ) : g k (Nat.pair i j) = cst k i j := by
  simp only [g, G, Ls_len, Nat.unpair_pair, hi, cond_false]

lemma g_app (p q : ℕ) : g k (Nat.pair 1 (Nat.pair p q)) = apc k (g k p) (g k q) := by
  have h1 := Nat.left_le_pair p q
  have h2 := Nat.right_le_pair p q
  have h3 : Nat.pair p q < Nat.pair 1 (Nat.pair p q) := by
    generalize Nat.pair p q = m
    unfold Nat.pair
    split_ifs <;> nlinarith
  rw [show g k (Nat.pair 1 (Nat.pair p q)) = G k (Ls k (Nat.pair 1 (Nat.pair p q))) from rfl]
  unfold G
  simp only [Ls_len, Nat.unpair_pair, beq_self_eq_true, cond_true, Ls_get]
  rw [if_pos (by omega), if_pos (by omega)]

lemma surj {a : Ty} (m : Tm a) : ∃ i t, g k i = Nat.pair (enc a) t ∧ RT t m := by
  induction m with
  | @app a b f x hf hx =>
    obtain ⟨p, s, hp, hs⟩ := hf
    obtain ⟨q, t, hq, ht⟩ := hx
    refine ⟨Nat.pair 1 (Nat.pair p q), k.T s t, ?_, k.hT _ _ _ _ _ _ hs ht⟩
    have h : ((enc (.arr a b) - 2) / 2).unpair.2 = enc b := by
      have : (enc (.arr a b) - 2) / 2 = Nat.pair (enc a) (enc b) := by
        simp only [enc, arrc]; omega
      rw [this, Nat.unpair_pair]
    rw [g_app, hp, hq, apc]
    simp only [Nat.unpair_pair, h]
    rw [show enc (.arr a b) = arrc (enc a) (enc b) from rfl]
    simp
  | K a b => exact ⟨Nat.pair 2 (Nat.pair (enc a) (Nat.pair (enc b) 0)), k.K,
      by rw [g_cst k rfl]; simp [cst, enc], k.hK a b⟩
  | S a b c => exact ⟨Nat.pair 3 (Nat.pair (enc a) (Nat.pair (enc b) (enc c))), k.S,
      by rw [g_cst k rfl]; simp [cst, enc], k.hS a b c⟩
  | zero => exact ⟨Nat.pair 0 0, 0, by rw [g_cst k rfl]; simp [cst, enc]; rfl, RT_zero⟩
  | succ => exact ⟨Nat.pair 4 0, k.sc, by rw [g_cst k rfl]; simp [cst, enc], k.hsc⟩
  | R a => exact ⟨Nat.pair 5 (Nat.pair (enc a) 0), k.R,
      by rw [g_cst k rfl]; simp [cst, enc], k.hR a⟩
  | tt => exact ⟨Nat.pair 6 0, k.t, by rw [g_cst k rfl]; simp [cst, enc], k.ht⟩
  | ff => exact ⟨Nat.pair 7 0, k.f, by rw [g_cst k rfl]; simp [cst, enc], k.hf⟩
  | D a => exact ⟨Nat.pair 8 (Nat.pair (enc a) 0), k.D,
      by rw [g_cst k rfl]; simp [cst, enc], k.hD a⟩
  | pair a b => exact ⟨Nat.pair 9 (Nat.pair (enc a) (Nat.pair (enc b) 0)), k.pr,
      by rw [g_cst k rfl]; simp [cst, enc], k.hpr a b⟩
  | fst a b => exact ⟨Nat.pair 10 (Nat.pair (enc a) (Nat.pair (enc b) 0)), k.p1,
      by rw [g_cst k rfl]; simp [cst, enc], k.hp1 a b⟩
  | snd a b => exact ⟨Nat.pair 11 (Nat.pair (enc a) (Nat.pair (enc b) 0)), k.p2,
      by rw [g_cst k rfl]; simp [cst, enc], k.hp2 a b⟩

/-- The universal program for the sets. -/
def P (i n : ℕ) : Part ℕ :=
  bif (g k i).unpair.1 == arrc 0 1 then (ap (g k i).unpair.2 0).bind fun f => ap f n
  else Part.some 0

lemma P_c : Partrec₂ (P k) := by
  have hg : Computable (fun q : ℕ × ℕ => (g k q.1).unpair) :=
    Computable.unpair.comp ((g_c k).comp Computable.fst)
  refine Partrec.cond (Primrec.beq.to_comp.comp (Computable.fst.comp hg) (Computable.const _))
    (Partrec.bind (ap_partrec.comp (Computable.snd.comp hg) (Computable.const 0)) ?_)
    (Computable.const 0)
  exact ap_partrec.comp Computable.snd (Computable.snd.comp Computable.fst)

abbrev NB : Ty := .arr .nat .bool

lemma P_RT {t : ℕ} {m : Tm NB} (h : RT t m) (n : ℕ) :
    ((ap t 0).bind fun f => ap f n) = Part.some (Bool.toNat (m.den n)) := by
  obtain ⟨e, he, hm⟩ := h
  obtain ⟨v, hv, hv'⟩ := hm n n rfl
  have hv' : v = Bool.toNat (m.den n) := hv'
  rw [he, Part.bind_some, hv, hv']

lemma P_row (i : ℕ) : ∃ m : Tm NB, ∀ n, P k i n = Part.some (Bool.toNat (m.den n)) := by
  unfold P
  cases h : (g k i).unpair.1 == arrc 0 1
  · exact ⟨.app (.K _ _) .ff, fun n => rfl⟩
  · obtain ⟨a, ha, m, hm⟩ := ok_g k i
    rw [eq_of_beq h, dec_arr, dec_zero, dec_one] at ha
    subst ha
    exact ⟨m, fun n => P_RT hm n⟩

lemma P_surj (m : Tm NB) : ∃ i, ∀ n, P k i n = Part.some (Bool.toNat (m.den n)) := by
  obtain ⟨i, t, h, hm⟩ := surj k m
  refine ⟨i, fun n => ?_⟩
  have h1 : (Nat.pair (enc NB) t).unpair.1 = arrc 0 1 := by simp [enc]
  rw [P, h, h1]
  simp only [beq_self_eq_true, cond_true, Nat.unpair_pair]
  exact P_RT hm n

lemma universal : ∃ U : ℕ → ℕ → Bool, Computable₂ U ∧
    ∀ X : Set ℕ, DefinableT X ↔ ∃ i, X = {n | U i n = true} := by
  obtain ⟨k⟩ := ex_Ks
  choose m hm using P_row k
  refine ⟨fun i n => (m i).den n, ?_, fun X => ⟨?_, ?_⟩⟩
  · have h : Computable₂ (fun i n => Bool.toNat ((m i).den n)) :=
      (P_c k).of_eq fun q => hm q.1 q.2
    refine (Primrec.beq.to_comp.comp h (Computable.const 1)).of_eq fun q => ?_
    change (Bool.toNat ((m q.1).den q.2) == 1) = (m q.1).den q.2
    generalize (m q.1).den q.2 = b
    cases b <;> rfl
  · rintro ⟨t, rfl⟩
    obtain ⟨i, hi⟩ := P_surj k t
    refine ⟨i, ?_⟩
    have : ∀ n, t.den n = (m i).den n := fun n => by
      have h := Part.some_injective ((hi n).symm.trans (hm i n))
      revert h
      cases t.den n <;> cases (m i).den n <;> simp
    ext n
    simp only [Set.mem_ofPred_eq, this]
  · rintro ⟨i, rfl⟩
    exact ⟨m i, rfl⟩

end W319968

theorem OMA.solution : type_of% @OMA.S_mo_319968_c2.main := by
  obtain ⟨U, hU, h⟩ := W319968.universal
  refine ⟨fun X hX => ?_, ⟨U, hU, h⟩, {n | U n n = false}, ?_, fun hX => ?_⟩
  · obtain ⟨i, rfl⟩ := (h X).1 hX
    exact ComputablePred.computable_iff.2
      ⟨U i, hU.comp (Computable.const i) Computable.id, rfl⟩
  · refine ComputablePred.computable_iff.2
      ⟨fun n => !(U n n), Primrec.not.to_comp.comp (hU.comp Computable.id Computable.id), ?_⟩
    funext n
    simp
  · obtain ⟨i, hi⟩ := (h _).1 hX
    have := Set.ext_iff.1 hi i
    simp only [Set.mem_ofPred_eq] at this
    cases hb : U i i <;> simp [hb] at this
