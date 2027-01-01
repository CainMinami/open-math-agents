import OMAStatements.S_mo_407051_c2
open OMA.S_mo_407051_c2
namespace Classification
variable {D K V : Type} [Group D] [Group K] {A : SimpleGraph V}

lemma extA {a b : autos A} (h : ∀ v, a.val v = b.val v) : a = b :=
  Subtype.ext (Equiv.Perm.ext h)

lemma shift (a : autos A) (x y : V) : a.val x = y ↔ x = (a⁻¹).val y :=
  (a.val.eq_symm_apply).symm

def stab (A : SimpleGraph V) (v : V) : Subgroup (autos A) where
  carrier := {a | a.val v = v}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    change a.val (b.val v) = v
    rw [show b.val v = v from hb]
    exact ha
  inv_mem' := by
    intro a ha
    exact ((shift a v v).mp ha).symm

lemma stabEq (v : V) (a b : autos A) :
    a⁻¹ * b ∈ stab A v ↔ a.val v = b.val v := by
  change a.val.symm (b.val v) = v ↔ _
  exact a.val.symm_apply_eq.trans eq_comm

lemma core (v : V) (hv : ∀ w, ∃ a : autos A, a.val v = w) :
    coreFree (stab A v) := by
  intro g hg
  apply extA
  intro w
  obtain ⟨a,rfl⟩ := hv w
  have h := hg a
  rw [mul_assoc, stabEq] at h
  exact h.symm

lemma orbit (v : V) (t : autos A) (ht : A.Adj v (t.val v))
    (ha : arcTransitive A) (g : autos A) :
    dc (stab A v) t g ↔ A.Adj v (g.val v) := by
  constructor
  · rintro ⟨a,ha',b,hb,rfl⟩
    change A.Adj v (a.val (t.val (b.val v)))
    rw [show b.val v = v from hb]
    simpa only [show a.val v = v from ha'] using (a.property _ _).mpr ht
  · intro h
    obtain ⟨a,hv,hw⟩ := ha _ _ _ _ ht h
    exact ⟨a,hv,(a*t)⁻¹*g,(stabEq v _ _).mpr hw, by group⟩

lemma dcShift {H : Subgroup D} {a b t g : D} (ha : a ∈ H) (hb : b ∈ H)
    (h : dc H t g) : dc H t (a*g*b) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := h
  exact ⟨a*x,H.mul_mem ha hx,y*b,H.mul_mem hy hb,by group⟩

lemma changeRep {H : Subgroup D} {x y u v : D} (hx : x⁻¹*u ∈ H)
    (hy : y⁻¹*v ∈ H) (t : D) : dc H t (x⁻¹*y) ↔ dc H t (u⁻¹*v) := by
  constructor
  · intro h
    convert dcShift (H.inv_mem hx) hy h using 1
    group
  · intro h
    convert dcShift hx (H.inv_mem hy) h using 1
    group

structure Model (A : SimpleGraph V) (H : Subgroup D) (t : D) where
  p : D → V
  onto : Function.Surjective p
  eqv : ∀ x y, p x = p y ↔ x⁻¹*y ∈ H
  adj : ∀ x y, A.Adj (p x) (p y) ↔ dc H t (x⁻¹*y)

variable {H : Subgroup D} {t : D}

lemma action (m : Model A H t) (hc : coreFree H) :
    ∃ f : D →* autos A, Function.Injective f ∧
      ∀ g x, (f g).val (m.p x) = m.p (g*x) := by
  choose r hr using m.onto
  let F := fun g : D => fun v : V => m.p (g*r v)
  have act (g x : D) : F g (m.p x) = m.p (g*x) := by
    apply (m.eqv _ _).mpr
    simpa [mul_assoc] using (m.eqv _ _).mp (hr (m.p x))
  have inv (g : D) (v : V) : F g⁻¹ (F g v) = v := by
    obtain ⟨x,rfl⟩ := m.onto v
    rw [act g x,act,inv_mul_cancel_left]
  let P (g : D) : Equiv.Perm V :=
    ⟨F g,F g⁻¹,inv g,by intro v; simpa using inv g⁻¹ v⟩
  let B (g : D) : autos A := ⟨P g,by
    intro v w
    obtain ⟨x,rfl⟩ := m.onto v
    obtain ⟨y,rfl⟩ := m.onto w
    change A.Adj (F g _) (F g _) ↔ _
    rw [act,act,m.adj,m.adj]
    simp [mul_assoc]⟩
  let f : D →* autos A := {
    toFun := B
    map_one' := by
      apply extA
      intro v
      obtain ⟨x,rfl⟩ := m.onto v
      exact (act 1 x).trans (by rw [one_mul]; rfl)
    map_mul' := by
      intro a b
      apply extA
      intro v
      obtain ⟨x,rfl⟩ := m.onto v
      change F (a*b) (m.p x) = F a (F b (m.p x))
      rw [act b x,act,act,mul_assoc] }
  refine ⟨f,?_,act⟩
  intro a b h
  apply inv_mul_eq_one.mp
  apply hc
  intro x
  rw [mul_assoc, ← m.eqv, ← act]
  change m.p x = (f (a⁻¹*b)).val (m.p x)
  rw [map_mul,map_inv,h,inv_mul_cancel]
  rfl

lemma maximal (v : V) (hv : ∀ w, ∃ a : autos A, a.val v = w)
    (t : autos A) (ht : A.Adj v (t.val v)) (ha : arcTransitive A) :
    maximalPair (stab A v) t := by
  intro K inst f L _ hc cover traceH traceT
  choose r hr using cover
  let p (k : K) := (r k).val v
  have eqp (x y : K) : p x = p y ↔ x⁻¹*y ∈ L := by
    change (r x).val v = (r y).val v ↔ _
    rw [← stabEq, ← traceH,map_mul,map_inv]
    have step {a b c d : K} (h : a⁻¹*c ∈ L) (i : b⁻¹*d ∈ L)
        (j : a⁻¹*b ∈ L) : c⁻¹*d ∈ L := by
      convert L.mul_mem (L.mul_mem (L.inv_mem h) j) i using 1
      group
    exact ⟨step (hr x) (hr y),step (by simpa using L.inv_mem (hr x))
      (by simpa using L.inv_mem (hr y))⟩
  have pf (a : autos A) : p (f a) = a.val v := by
    apply (stabEq v _ _).mp
    rw [← traceH,map_mul,map_inv]
    exact hr _
  let m : Model A L (f t) := {
    p := p
    onto := by
      intro w
      obtain ⟨a,rfl⟩ := hv w
      exact ⟨f a,pf a⟩
    eqv := eqp
    adj := by
      intro x y
      have h := (r x).property v (((r x)⁻¹ * r y).val v)
      change A.Adj (p x) ((r x).val ((r x).val.symm (p y))) ↔ _ at h
      rw [Equiv.apply_symm_apply,← orbit v t ht ha,← traceT,map_mul,map_inv] at h
      exact h.trans (changeRep (hr x) (hr y) _) }
  obtain ⟨b,inj,act⟩ := action m hc
  intro k
  refine ⟨b k,inj ?_⟩
  apply extA
  intro w
  obtain ⟨a,rfl⟩ := hv w
  have h := act (f (b k)) (f a)
  change _ = p _ at h
  rw [← map_mul,pf] at h
  change (b _).val (p (f a)) = _ at h
  rw [pf] at h
  exact h

lemma build (ht : t ∉ H) (hs : dc H t t⁻¹) :
    ∃ A : SimpleGraph (D ⧸ H), Nonempty (Model A H t) := by
  let p : D → D ⧸ H := QuotientGroup.mk
  have sur : Function.Surjective p := QuotientGroup.mk_surjective
  have eqp (x y : D) : p x = p y ↔ x⁻¹*y ∈ H := QuotientGroup.eq
  choose r hr using sur
  let A : SimpleGraph (D ⧸ H) := {
    Adj := fun v w => dc H t ((r v)⁻¹*r w)
    symm := ⟨by
      rintro v w ⟨a,ha,b,hb,e⟩
      convert dcShift (H.inv_mem hb) (H.inv_mem ha) hs using 1
      simpa [mul_assoc] using congrArg Inv.inv e⟩
    loopless := ⟨by
      rintro v ⟨a,ha,b,hb,e⟩
      apply ht
      have h := H.mul_mem (H.mul_mem (H.inv_mem ha)
        (show (r v)⁻¹*r v ∈ H by simp)) (H.inv_mem hb)
      rw [e] at h
      simpa [mul_assoc] using h⟩ }
  have h (x : D) := (eqp _ _).mp (hr (p x))
  exact ⟨A,⟨⟨p,QuotientGroup.mk_surjective,eqp,fun x y => changeRep (h x) (h y) t⟩⟩⟩

def active (A : SimpleGraph V) (v : V) := ∃ w, A.Adj v w

lemma realize (m : Model A H t) (hc : coreFree H) (hm : maximalPair H t) :
    arcTransitive A ∧ (∀ v, active A v) ∧ Nonempty (D ≃* autos A) := by
  obtain ⟨f,inj,act⟩ := action m hc
  let v := m.p 1
  have fv (x : D) : (f x).val v = m.p x := by
    unfold v
    rw [act,mul_one]
  have hv (w : V) : ∃ a : autos A, a.val v = w := by
    obtain ⟨x,rfl⟩ := m.onto w
    exact ⟨f x,fv x⟩
  have ht : A.Adj v ((f t).val v) := by
    rw [fv]
    unfold v
    rw [m.adj,inv_one,one_mul]
    exact ⟨1,H.one_mem,1,H.one_mem,by simp⟩
  have reach (u w : V) (h : A.Adj u w) :
      ∃ a : autos A, a.val v = u ∧ a.val ((f t).val v) = w := by
    obtain ⟨x,rfl⟩ := m.onto u
    obtain ⟨y,rfl⟩ := m.onto w
    obtain ⟨a,ha,b,hb,e⟩ := (m.adj x y).mp h
    refine ⟨f (x*a),?_,?_⟩
    · rw [fv,m.eqv]
      simpa [mul_assoc] using H.inv_mem ha
    · rw [fv,act,m.eqv]
      rw [show y = x*(a*t*b) by rw [← e]; group]
      simpa [mul_assoc] using hb
  have ha : arcTransitive A := by
    intro x y u w h i
    obtain ⟨a,rfl,rfl⟩ := reach x y h
    obtain ⟨b,rfl,rfl⟩ := reach u w i
    exact ⟨b*a⁻¹,congrArg b.val (a.val.symm_apply_apply _),
      congrArg b.val (a.val.symm_apply_apply _)⟩
  refine ⟨ha,?_,⟨MulEquiv.ofBijective f ⟨inj,?_⟩⟩⟩
  · intro w
    obtain ⟨a,rfl⟩ := hv w
    exact ⟨_,(a.property _ _).mpr ht⟩
  · apply hm (autos A) f (stab A v) inj (core v hv)
    · intro a
      obtain ⟨x,hx⟩ := m.onto (a.val v)
      exact ⟨x,(stabEq _ _ _).mpr ((fv x).trans hx)⟩
    · intro d
      change (f d).val v = v ↔ _
      rw [fv,eq_comm]
      simpa using m.eqv 1 d
    · intro d
      rw [orbit v (f t) ht ha,fv]
      simpa using m.adj 1 d

variable {W I : Type}

def pad (B : SimpleGraph W) (I : Type) : SimpleGraph (W ⊕ I) where
  Adj
    | .inl x, .inl y => B.Adj x y
    | _, _ => False
  symm := ⟨by rintro (x|x) (y|y) h; exact B.symm.symm _ _ h; all_goals contradiction⟩
  loopless := ⟨by rintro (x|x); exact B.loopless.irrefl x; exact id⟩

lemma restrictPerm {X : Type} (j : X → V) (hj : Function.Injective j)
    (cl : ∀ (a : autos A) x, ∃ y, a.val (j x) = j y) (a : autos A) :
    ∃ b : Equiv.Perm X, ∀ x, a.val (j x) = j (b x) := by
  choose f hf using cl a
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,hf⟩
  · intro x y h
    apply hj
    apply a.val.injective
    rw [hf,hf,h]
  · intro y
    obtain ⟨x,hx⟩ := cl a⁻¹ y
    refine ⟨x,hj ?_⟩
    rw [← hf,← hx]
    exact a.val.apply_symm_apply _

lemma splitGraph (B : SimpleGraph W) (hb : ∀ x, active B x) (e : W ⊕ I ≃ V)
    (he : ∀ x y, A.Adj (e x) (e y) ↔ (pad B I).Adj x y) :
    Nonempty ((autos B × Equiv.Perm I) ≃* autos A) ∧
    (arcTransitive A ↔ arcTransitive B) := by
  let l (x : W) := e (.inl x)
  let r (x : I) := e (.inr x)
  have ll (x y) : A.Adj (l x) (l y) ↔ B.Adj x y := he _ _
  have edge (v w) (h : A.Adj v w) :
      ∃ x y, v = l x ∧ w = l y ∧ B.Adj x y := by
    obtain ⟨x,rfl⟩ := e.surjective v
    obtain ⟨y,rfl⟩ := e.surjective w
    replace h := (he x y).mp h
    cases x <;> cases y
    · exact ⟨_,_,rfl,rfl,h⟩
    all_goals contradiction
  have cl (a : autos A) (x : W) : ∃ y, a.val (l x) = l y := by
    obtain ⟨y,h⟩ := hb x
    obtain ⟨u,_,hu,_⟩ := edge _ _ ((a.property _ _).mpr ((ll _ _).mpr h))
    exact ⟨u,hu⟩
  have cr (a : autos A) (x : I) : ∃ y, a.val (r x) = r y := by
    obtain ⟨y|y,hy⟩ := e.surjective (a.val (r x))
    · obtain ⟨z,hz⟩ := cl a⁻¹ y
      have h : r x = l z := ((shift a _ _).mp hy.symm).trans hz
      cases e.injective h
    · exact ⟨y,hy.symm⟩
  have il : Function.Injective l := e.injective.comp Sum.inl_injective
  have ir : Function.Injective r := e.injective.comp Sum.inr_injective
  let P (b : autos B × Equiv.Perm I) : Equiv.Perm V :=
    (e.symm.trans (Equiv.sumCongr b.1.val b.2)).trans e
  have pl (b : autos B × Equiv.Perm I) (x) : P b (l x) = l (b.1.val x) := by
    simp [P,l]
  have pr (b : autos B × Equiv.Perm I) (x) : P b (r x) = r (b.2 x) := by
    simp [P,r]
  let F (b : autos B × Equiv.Perm I) : autos A := ⟨P b,by
    intro v w
    obtain ⟨x,rfl⟩ := e.surjective v
    obtain ⟨y,rfl⟩ := e.surjective w
    simp only [P,Equiv.trans_apply,Equiv.symm_apply_apply,he]
    cases x <;> cases y
    · exact b.1.property _ _
    all_goals exact Iff.rfl⟩
  have extLR (a b : autos A) (hl : ∀ x, a.val (l x) = b.val (l x))
      (hr : ∀ x, a.val (r x) = b.val (r x)) : a = b := by
    apply extA
    intro v
    obtain ⟨x|x,rfl⟩ := e.surjective v
    · exact hl x
    · exact hr x
  have sur : Function.Surjective F := by
    intro a
    obtain ⟨b,hb'⟩ := restrictPerm l il cl a
    obtain ⟨c,hc⟩ := restrictPerm r ir cr a
    have h : b ∈ autos B := by
      intro x y
      rw [← ll,← ll,← hb',← hb']
      exact a.property _ _
    exact ⟨(⟨b,h⟩,c),extLR _ _ (fun x => (pl _ x).trans (hb' x).symm)
      (fun x => (pr _ x).trans (hc x).symm)⟩
  constructor
  · have inj : Function.Injective F := by
      intro a b h
      have hp : P a = P b := congrArg Subtype.val h
      exact Prod.ext (extA (fun x => il (by rw [← pl a,← pl b,hp])))
        (Equiv.Perm.ext (fun x => ir (by rw [← pr a,← pr b,hp])))
    exact ⟨{ Equiv.ofBijective F ⟨inj,sur⟩ with
             map_mul' := by
               intro a b
               apply extLR
               · intro x
                 change P (a*b) (l x) = P a (P b (l x))
                 rw [pl,pl,pl]; rfl
               · intro x
                 change P (a*b) (r x) = P a (P b (r x))
                 rw [pr,pr,pr]; rfl }⟩
  · constructor
    · intro ha x y u w h i
      obtain ⟨a,hx,hy⟩ := ha _ _ _ _ ((ll _ _).mpr h) ((ll _ _).mpr i)
      obtain ⟨b,rfl⟩ := sur a
      exact ⟨b.1,il ((pl b x).symm.trans hx),il ((pl b y).symm.trans hy)⟩
    · intro ha x y u w h i
      obtain ⟨s,t,rfl,rfl,hst⟩ := edge x y h
      obtain ⟨p,q,rfl,rfl,hpq⟩ := edge u w i
      obtain ⟨a,rfl,rfl⟩ := ha _ _ _ _ hst hpq
      exact ⟨F (a,1),pl (a,1) s,pl (a,1) t⟩

lemma emptyEquiv (h : ∀ x y, ¬ A.Adj x y) : Nonempty (autos A ≃* Equiv.Perm V) := by
  refine ⟨MulEquiv.ofBijective (autos A).subtype ⟨Subtype.val_injective,?_⟩⟩
  intro b
  exact ⟨⟨b,fun x y => iff_of_false (h _ _) (h _ _)⟩,rfl⟩

lemma extract (ha : arcTransitive A) (hb : ∀ x, active A x) (v : V) :
    ∃ (H : Subgroup (autos A)) (t : autos A), coreFree H ∧ t ∉ H ∧
      dc H t t⁻¹ ∧ maximalPair H t := by
  obtain ⟨w,h⟩ := hb v
  have hv (u : V) : ∃ a : autos A, a.val v = u := by
    obtain ⟨z,hz⟩ := hb u
    obtain ⟨a,e,_⟩ := ha _ _ _ _ h hz
    exact ⟨a,e⟩
  obtain ⟨t,et⟩ := hv w
  have ht : A.Adj v (t.val v) := et.symm ▸ h
  refine ⟨stab A v,t,core v hv,?_,(orbit v t ht ha _).mpr ?_,maximal v hv t ht ha⟩
  · intro he
    rw [show t.val v = v from he] at ht
    exact A.loopless.irrefl _ ht
  · apply (t.property _ _).mp
    change A.Adj (t.val v) (t.val (t.val.symm v))
    rw [Equiv.apply_symm_apply]
    exact ht.symm

end Classification

open Classification

theorem OMA.solution : type_of% @OMA.S_mo_407051_c2.main := by
  classical
  intro G inst
  constructor
  · rintro ⟨V,A,ha,⟨iso⟩⟩
    by_cases h : ∃ v, active A v
    · obtain ⟨v,hv⟩ := h
      let W := {x // active A x}
      let I := {x // ¬ active A x}
      let B : SimpleGraph W := A.induce {x | active A x}
      have hb (x : W) : active B x := by
        obtain ⟨y,hy⟩ := x.property
        exact ⟨⟨y,x.val,hy.symm⟩,hy⟩
      let e : W ⊕ I ≃ V := Equiv.sumCompl (active A)
      have he (x y : W ⊕ I) : A.Adj (e x) (e y) ↔ (pad B I).Adj x y := by
        rcases x with x|x <;> rcases y with y|y
        · exact Iff.rfl
        · exact iff_of_false (fun h => y.property ⟨_,h.symm⟩) id
        · exact iff_of_false (fun h => x.property ⟨_,h⟩) id
        · exact iff_of_false (fun h => x.property ⟨_,h⟩) id
      obtain ⟨⟨i⟩,tr⟩ := splitGraph B hb e he
      exact Or.inr ⟨I,autos B,inferInstance,⟨iso.trans i.symm⟩,
        extract (tr.mp ha) hb ⟨v,hv⟩⟩
    · obtain ⟨i⟩ := emptyEquiv (A := A) (fun x y a => h ⟨x,y,a⟩)
      exact Or.inl ⟨V,⟨iso.trans i⟩⟩
  · rintro (⟨I,⟨iso⟩⟩ | ⟨I,D,groupD,⟨iso⟩,H,t,hc,ht,hs,hm⟩)
    · obtain ⟨i⟩ := emptyEquiv (A := (⊥ : SimpleGraph I)) (fun _ _ => id)
      exact ⟨I,⊥,fun _ _ _ _ h => False.elim h,⟨iso.trans i.symm⟩⟩
    · obtain ⟨B,⟨m⟩⟩ := build ht hs
      obtain ⟨ha,hb,⟨i⟩⟩ := realize m hc hm
      obtain ⟨⟨j⟩,tr⟩ := splitGraph (A := pad B I) B hb (Equiv.refl _) (fun _ _ => Iff.rfl)
      exact ⟨_,pad B I,tr.mpr ha,
        ⟨(iso.trans (i.prodCongr (MulEquiv.refl _))).trans j⟩⟩
