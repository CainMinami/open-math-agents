import OMAReductions.R_mo_143656_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

namespace H3InheritedThreeSide
open Finset
variable {V A:Type} [Fintype V] [DecidableEq V] [DecidableEq A]
abbrev Hue:=Fin 6
def Off (E:V→ V→ Prop) (v:V) (c:V→ Hue):Prop:=∀ x y,x≠v→ y≠v→ E x y→ c x≠c y
def Single (E:V→ V→ Prop) (v:V) (g:V→ Hue) (x:V):Prop:=E v x∧∀ z,E v z→ g z=g x→ z=x
def Row (L:Fin 3→ V→ A) (C:Finset V):Prop:=∃ i:Fin 3,∃ a:A,∀ x∈C,L i x=a
def S (E:V→ V→ Prop) [DecidableRel E] (v:V) (f:V→ Hue):Finset Hue:=
  univ.filter (fun t=>(univ.filter (fun y=>E v y∧f y=t)).card=1)
def X (E:V→ V→ Prop) [DecidableRel E] (v:V) (f:V→ Hue) (C:Finset V):Prop:=
  v∈C∧C.card=4∧(∀ x∈C,∀ y∈C,x≠y→ E x y)∧
  (∀ x∈C,∀ y,y∉C→ E x y→ f y∉S E v f)∧
  (∀ x∈C,x=v∨f x∈S E v f)∧
  (∀ x∈C,∀ t∉S E v f,(Cᶜ.filter (fun y=>E x y∧f y=t)).card=2)

theorem singleIff (E:V→ V→ Prop) [DecidableRel E] (v x:V) (f:V→ Hue) (ed:E v x):
    Single E v f x↔f x∈S E v f := by
  classical
  constructor
  · intro h
    apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    apply card_eq_one.mpr;refine ⟨x,?_⟩
    ext y;simp only [mem_filter,mem_univ,true_and,mem_singleton];constructor
    · exact fun hz=>h.2 _ hz.1 hz.2
    · intro eq;subst y;exact ⟨ed,rfl⟩
  · intro h;refine ⟨ed,?_⟩
    obtain ⟨z,hz⟩:=card_eq_one.mp ((mem_filter.mp h).2)
    intro y yeq ceq
    have a:x∈(univ.filter (fun w=>E v w∧f w=f x)):=mem_filter.mpr ⟨mem_univ _,ed,rfl⟩
    have b:y∈(univ.filter (fun w=>E v w∧f w=f x)):=mem_filter.mpr ⟨mem_univ _,yeq,ceq⟩
    exact (mem_singleton.mp (hz ▸ b)).trans (mem_singleton.mp (hz ▸ a)).symm

theorem memberSingle (E:V→ V→ Prop) [DecidableRel E] (irr:∀ x,¬E x x)
    (v:V) (f:V→ Hue) (C:Finset V) (cx:X E v f C) (x:V):
    Single E v f x↔x∈C∧x≠v := by
  rcases cx with ⟨vc,cc,cl,bound,inside,bal⟩
  constructor
  · intro sx;refine ⟨?_,fun e=>irr _ (e ▸ sx.1)⟩
    by_contra no
    exact bound v vc x no sx.1 ((singleIff E v x f sx.1).1 sx)
  · rintro ⟨xc,xv⟩
    have ed:=cl _ vc _ xc xv.symm
    exact (singleIff E v x f ed).2 ((inside _ xc).resolve_left xv)


/-- A three-colour side containing two old singletons and one old
 double colour inherits the *same* exposed row. Hence all contacts
 of that side on all four core vertices are forced equal in every
 proper three-colouring of the punctured side. The other three
 colours and their vertices can be left completely unchanged. -/
theorem forcedEquality (l:Fin 3→ V→ A) (E:V→ V→ Prop) [DecidableRel E]
    (irr:∀ v,¬E v v)
    (ex:∀ v g,Off E v g→∃ C,X E v g C)
    (sep:∀ v g C Q,Off E v g→ X E v g C→ Q.card=4→
        (∀ x∈Q,∀ y∈Q,x≠y→ E x y)→ C≠Q→
        (Row l C→(C∩Q).card≤1)∧
        (¬Row l C→¬Row l Q→ C∩Q≠{v}))
    (f:V→ Hue) (v w x y:V) (old:Off E v f)
    (C:Finset V) (cx:X E v f C) (cr:Row l C)
    (wc:w∈C) (xc:x∈C) (yc:y∈C) (wv:w≠v) (xv:x≠v) (yv:y≠v) (wx:w≠x)
    (a b c d:Hue) (fa:f w=a) (fb:f x=b) (fc:f y=c)
    (ab:a≠b) (ad:a≠d) (bd:b≠d) (ac:a≠c) (bc:b≠c) (cd:c≠d)
    (g:V→ Hue) (gp:Off E v g)
    (low:∀ z,f z∈({a,b,d}:Finset Hue)→ g z∈({a,b,d}:Finset Hue))
    (high:∀ z,f z∉({a,b,d}:Finset Hue)→ g z=f z):
    ∃ t∈({a,b,d}:Finset Hue),t≠g w∧t≠g x∧
      ∀ p∈C,∀ q,q∉C→ E p q→ f q∈({a,b,d}:Finset Hue)→ g q=t:=by
  classical
  let P:Finset Hue:={a,b,d}
  have cp:c∉P:=by simp [P,ac.symm,bc.symm,cd]
  have gy:g y=c:=by rw [high y (by simpa [fc,P] using cp),fc]
  have sy:Single E v f y:=by
    apply (memberSingle E irr v f C cx y).2
    exact ⟨yc,yv⟩
  have sy':Single E v g y:=by
    refine ⟨sy.1,?_⟩
    intro z ed eq
    have gz:g z=c:=eq.trans gy
    by_cases hz:f z∈P
    · exact False.elim (cp (gz ▸ low z hz))
    · exact sy.2 z ed ((high z hz).symm.trans (gz.trans fc.symm))
  obtain ⟨Q,qx⟩:=ex v g gp
  have yQ:y∈Q:=((memberSingle E irr v g Q qx y).1 sy').1
  have ceq:C=Q:=by
    by_contra n
    have cap: (C∩Q).card≤1:=(sep v f C Q old cx qx.2.1 qx.2.2.1 n).1 cr
    have sub:({v,y}:Finset V)⊆C∩Q:=insert_subset_iff.mpr ⟨mem_inter.mpr ⟨cx.1,qx.1⟩,singleton_subset_iff.mpr (mem_inter.mpr ⟨yc,yQ⟩)⟩
    have he:=card_le_card sub
    rw [show ({v,y}:Finset V).card=2 from by simp [yv.symm]] at he;omega
  subst Q
  have gw:g w∈P:=low w (by simp [P,fa])
  have gx:g x∈P:=low x (by simp [P,fb])
  have diff:g w≠g x:=gp w x wv xv (cx.2.2.1 _ wc _ xc wx)
  have sw:g w∈S E v g:=(qx.2.2.2.2.1 w wc).resolve_left wv
  have sx:g x∈S E v g:=(qx.2.2.2.2.1 x xc).resolve_left xv
  have pc:P.card=3:=by simp [P,ab,ad,bd]
  have psub:({g w,g x}:Finset Hue)⊆P:=insert_subset_iff.mpr ⟨gw,singleton_subset_iff.mpr gx⟩
  have pc2:({g w,g x}:Finset Hue).card=2:=by simp [diff]
  have one:(P\{g w,g x}).card=1:=by rw [card_sdiff_of_subset psub,pc,pc2]
  obtain ⟨t,te⟩:=card_eq_one.mp one
  have tm:t∈P\{g w,g x}:=te.symm ▸ mem_singleton_self _
  have tn: t≠g w∧t≠g x:=by simpa using (mem_sdiff.mp tm).2
  refine ⟨t,(mem_sdiff.mp tm).1,tn.1,tn.2,?_⟩
  intro p pp q qc ed ql
  have ng:=qx.2.2.2.1 _ pp _ qc ed
  have qmem:g q∈P\{g w,g x}:=by
    apply mem_sdiff.mpr;refine ⟨low q ql,?_⟩
    intro qm
    simp only [mem_insert,mem_singleton] at qm
    exact ng (qm.elim (fun e=>e.symm ▸ sw) (fun e=>e.symm ▸ sx))
  exact mem_singleton.mp (te ▸ qmem)
end H3InheritedThreeSide

namespace H3ExteriorFourSideDichotomy
open Finset H3InheritedThreeSide
variable {V A:Type} [Fintype V] [DecidableEq V] [DecidableEq A]
noncomputable def Av (E:V→ V→ Prop) (C:Finset V) (g:V→ Hue) (p:V):Finset Hue:=by
  classical
  exact univ.filter (fun t=>∀ z,z∉C→ E p z→ g z≠t)
theorem avIff (E:V→ V→ Prop) (C:Finset V) (g:V→ Hue) (p:V) (t:Hue):
    t∈Av E C g p↔∀ z,z∉C→ E p z→ g z≠t:=by classical simp [Av]
/-- A proper puncture inside an old exposed row, with its hole still
 having an available external hue, forces the exact same row exposure. -/
theorem sameTriple (l:Fin 3→ V→ A) (E:V→ V→ Prop) [DecidableRel E]
    (irr:∀ v,¬E v v)
    (ex:∀ v g,Off E v g→∃ Q,X E v g Q)
    (sep:∀ v g C Q,Off E v g→ X E v g C→ Q.card=4→
        (∀ x∈Q,∀ y∈Q,x≠y→ E x y)→ C≠Q→
        (Row l C→(C∩Q).card≤1)∧(¬Row l C→¬Row l Q→ C∩Q≠{v}))
    (C:Finset V) (f g h:V→ Hue) (v s:V) (old:Off E v f) (cx:X E v f C) (cr:Row l C)
    (sc:s∈C) (ho:Off E s h) (he:∀ z,z∉C→ h z=g z)
    (non:(Av E C g s).Nonempty):∃ S:Finset Hue,S.card=3∧∀ z∈C,Av E C g z=S:=by
  classical
  obtain ⟨Q,qx⟩:=ex s h ho
  obtain ⟨t,ta⟩:=non
  have seen (t:Hue):∃ z,E s z∧h z=t:=by
    by_cases ts:t∈S E s h
    · have tc:((univ.filter (fun z=>E s z∧h z=t):Finset V)).card=1:=(mem_filter.mp ts).2
      obtain ⟨z,zm⟩:=card_pos.mp (by omega:0<((univ.filter (fun z=>E s z∧h z=t):Finset V)).card)
      exact ⟨z,(mem_filter.mp zm).2⟩
    · have tc:((Qᶜ.filter (fun z=>E s z∧h z=t))).card=2:=qx.2.2.2.2.2 s qx.1 t ts
      obtain ⟨z,zm⟩:=card_pos.mp (by omega:0<((Qᶜ.filter (fun z=>E s z∧h z=t))).card)
      exact ⟨z,(mem_filter.mp zm).2⟩
  obtain ⟨z,sz,zt⟩:=seen t
  have zc:z∈C:=by
    by_contra zo;exact (avIff E C g s t).1 ta _ zo sz ((he _ zo).symm.trans zt)
  have zs:z≠s:=fun e=>irr _ (e ▸ sz)
  have single:Single E s h z:=by
    refine ⟨sz,?_⟩
    intro u su eq
    have uc:u∈C:=by
      by_contra uo;exact (avIff E C g s t).1 ta _ uo su ((he _ uo).symm.trans (eq.trans zt))
    by_contra uz
    exact ho _ _ (fun e=>irr _ (e ▸ su)) zs (cx.2.2.1 _ uc _ zc uz) eq
  have zQ:z∈Q:=((memberSingle E irr s h Q qx z).1 single).1
  have CQ:C=Q:=by
    by_contra ne
    have cap:=(sep v f C Q old cx qx.2.1 qx.2.2.1 ne).1 cr
    have ss:({s,z}:Finset V)⊆C∩Q:=insert_subset_iff.mpr ⟨mem_inter.mpr ⟨sc,qx.1⟩,singleton_subset_iff.mpr (mem_inter.mpr ⟨zc,zQ⟩)⟩
    have le:=card_le_card ss
    rw [show ({s,z}:Finset V).card=2 from by simp [zs.symm]] at le;omega
  subst Q
  have same:S E s h=(C.erase s).image h:=by
    ext t;constructor
    · intro tt
      obtain ⟨z,sz,zt⟩:=seen t
      have zc:z∈C:=by by_contra zo;exact qx.2.2.2.1 _ sc _ zo sz (zt.symm ▸ tt)
      exact mem_image.mpr ⟨z,mem_erase.mpr ⟨fun e=>irr _ (e ▸ sz),zc⟩,zt⟩
    · intro tt
      obtain ⟨z,zz,rfl⟩:=mem_image.mp tt
      exact (qx.2.2.2.2.1 _ (mem_erase.mp zz).2).resolve_left (mem_erase.mp zz).1
  have inj:Set.InjOn h ((C.erase s):Set V):=by
    intro x xx y yy eq
    obtain ⟨xs,xc⟩:=mem_erase.mp xx
    obtain ⟨ys,yc⟩:=mem_erase.mp yy
    by_contra xy
    exact ho _ _ xs ys (cx.2.2.1 _ xc _ yc xy) eq
  have cardS:(S E s h).card=3:=by rw [same,card_image_of_injOn inj,card_erase_of_mem sc,cx.2.1]
  refine ⟨S E s h,cardS,?_⟩
  intro x xc;ext t
  constructor
  · intro ta
    by_contra ts
    have tc:((Cᶜ.filter (fun z=>E x z∧h z=t))).card=2:=qx.2.2.2.2.2 _ xc _ ts
    obtain ⟨z,zm⟩:=card_pos.mp (by omega:0<((Cᶜ.filter (fun z=>E x z∧h z=t))).card)
    obtain ⟨zo,xz,zt⟩:=mem_filter.mp zm
    exact (avIff E C g x t).1 ta _ (mem_compl.mp zo) xz ((he _ (mem_compl.mp zo)).symm.trans zt)
  · intro ts
    apply (avIff E C g x t).2
    intro z zo xz eq
    apply qx.2.2.2.1 _ xc _ zo xz
    exact ((he _ zo).trans eq).symm ▸ ts
/-- Three distinct representatives on the other three core vertices
 force a live uniform triple when the hole has a nonempty list. -/
theorem hall (l:Fin 3→ V→ A) (E:V→ V→ Prop) [DecidableRel E]
    (irr:∀ v,¬E v v) (sym:∀ p q,E p q→ E q p)
    (ex:∀ v g,Off E v g→∃ Q,X E v g Q)
    (sep:∀ v g C Q,Off E v g→ X E v g C→ Q.card=4→
        (∀ x∈Q,∀ y∈Q,x≠y→ E x y)→ C≠Q→
        (Row l C→(C∩Q).card≤1)∧(¬Row l C→¬Row l Q→ C∩Q≠{v}))
    (C:Finset V) (f g α:V→ Hue) (v s:V) (old:Off E v f) (cx:X E v f C) (cr:Row l C)
    (proper:∀ p q,p∉C→ q∉C→ E p q→ g p≠g q)
    (sc:s∈C) (non:(Av E C g s).Nonempty)
    (ai:Set.InjOn α ((C.erase s):Set V))
    (aa:∀ p∈C.erase s,α p∈Av E C g p):∃ S:Finset Hue,S.card=3∧∀ z∈C,Av E C g z=S:=by
  classical
  let h:=fun z:V=>if z∈C then α z else g z
  have he (z:V) (zo:z∉C):h z=g z:=by simp [h,zo]
  have hc (z:V) (zc:z∈C):h z=α z:=by simp [h,zc]
  have cross (x y:V) (xc:x∈C) (xs:x≠s) (yo:y∉C) (ed:E x y):h x≠h y:=by
    rw [he _ yo,hc _ xc];exact ((avIff E C g x (α x)).1 (aa _ (mem_erase.mpr ⟨xs,xc⟩)) _ yo ed).symm
  have ho:Off E s h:=by
    intro x y xs ys ed
    by_cases xc:x∈C <;> by_cases yc:y∈C
    · rw [hc _ xc,hc _ yc]
      intro eq;exact irr _ ((ai (mem_erase.mpr ⟨xs,xc⟩) (mem_erase.mpr ⟨ys,yc⟩) eq) ▸ ed)
    · exact cross _ _ xc xs yc ed
    · exact (cross _ _ yc ys xc (sym _ _ ed)).symm
    · rw [he _ xc,he _ yc];exact proper _ _ xc yc ed
  exact sameTriple l E irr ex sep C f g h v s old cx cr sc ho he non
/-- If all available lists around an exposed row have at least two
 hues, then they are exactly the same 2-set or exactly the same 3-set.
 Uses Hall on three distinct vertices, then universal row separation. -/
theorem uniform (l:Fin 3→ V→ A) (E:V→ V→ Prop) [DecidableRel E]
    (irr:∀ v,¬E v v) (sym:∀ p q,E p q→ E q p)
    (ex:∀ v g,Off E v g→∃ Q,X E v g Q)
    (sep:∀ v g C Q,Off E v g→ X E v g C→ Q.card=4→
        (∀ x∈Q,∀ y∈Q,x≠y→ E x y)→ C≠Q→
        (Row l C→(C∩Q).card≤1)∧(¬Row l C→¬Row l Q→ C∩Q≠{v}))
    (C:Finset V) (f g:V→ Hue) (v:V) (old:Off E v f) (cx:X E v f C) (cr:Row l C)
    (proper:∀ p q,p∉C→ q∉C→ E p q→ g p≠g q)
    (two:∀ p∈C,2≤(Av E C g p).card):
    ∃ S:Finset Hue,(S.card=2∨S.card=3)∧∀ z∈C,Av E C g z=S:=by
  classical
  let W:=C.biUnion (Av E C g)
  by_cases cap:W.card≤2
  · refine ⟨W,Or.inl ?_,?_⟩
    · have ss:Av E C g v⊆W:=fun t tm=>mem_biUnion.mpr ⟨v,cx.1,tm⟩
      have lo:=card_le_card ss;have t:=two _ cx.1;omega
    · intro z zc;apply eq_of_subset_of_card_le
      · exact fun t tm=>mem_biUnion.mpr ⟨z,zc,tm⟩
      · have t:=two _ zc;omega
  · -- Three distinct lists representatives exist: choose three distinct
    -- hues in the union, with at least two options on every vertex.
    have w3:3≤W.card:=by omega
    obtain ⟨p,pp,q,qq,pq,hetero⟩:∃ p∈C,∃ q∈C,p≠q∧3≤(Av E C g p∪Av E C g q).card:=by
      by_contra! no
      have each (z:V) (zc:z∈C):Av E C g z=Av E C g v:=by
        by_cases zv:z=v;· simp [zv]
        have bound:=no _ zc _ cx.1 zv
        have s₁:Av E C g z⊆Av E C g z∪Av E C g v:=subset_union_left
        have s₂:Av E C g v⊆Av E C g z∪Av E C g v:=subset_union_right
        have e₁:=eq_of_subset_of_card_le s₁ (by have t:=two _ zc;omega)
        have e₂:=eq_of_subset_of_card_le s₂ (by have t:=two _ cx.1;omega)
        exact e₁.trans e₂.symm
      have wa:W=Av E C g v:=by
        ext t;constructor
        · intro m;obtain ⟨z,zc,zt⟩:=mem_biUnion.mp m;exact each _ zc ▸ zt
        · exact fun m=>mem_biUnion.mpr ⟨v,cx.1,m⟩
      have pos:0<(C.erase v).card:=by rw [card_erase_of_mem cx.1,cx.2.1];decide
      obtain ⟨q,qm⟩:=card_pos.mp pos
      obtain ⟨qv,qq⟩:=mem_erase.mp qm
      have b:=no _ cx.1 _ qq qv.symm
      rw [each _ qq] at b
      have b' : (Av E C g v).card<3:=by simpa using b
      rw [←wa] at b';omega
    have sub:({p,q}:Finset V)⊆C:=insert_subset_iff.mpr ⟨pp,singleton_subset_iff.mpr qq⟩
    have ct:(C\{p,q}).card=2:=by rw [card_sdiff_of_subset sub,cx.2.1,show ({p,q}:Finset V).card=2 from by simp [pq]]
    obtain ⟨r,s,rs,ce⟩:=card_eq_two.mp ct
    have rm:r∈C\{p,q}:=ce.symm ▸ mem_insert_self _ _
    have sm:s∈C\{p,q}:=ce.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have rc:r∈C:=(mem_sdiff.mp rm).1
    have sc:s∈C:=(mem_sdiff.mp sm).1
    have rp:r≠p:=fun e=>(mem_sdiff.mp rm).2 (e.symm ▸ mem_insert_self _ _)
    have rq:r≠q:=fun e=>(mem_sdiff.mp rm).2 (e.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    have sp:s≠p:=fun e=>(mem_sdiff.mp sm).2 (e.symm ▸ mem_insert_self _ _)
    have sq:s≠q:=fun e=>(mem_sdiff.mp sm).2 (e.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨a,aa⟩:=card_pos.mp (by have t:=two _ rc;omega:0<(Av E C g r).card)
    let P:Finset Hue:=(Av E C g p).erase a
    let Q:Finset Hue:=(Av E C g q).erase a
    have pn:P.Nonempty:=by
      apply card_pos.mp;have k:=two _ pp
      change 0<((Av E C g p).erase a).card
      by_cases m:a∈Av E C g p
      · rw [card_erase_of_mem m];omega
      · rw [erase_eq_of_notMem m];omega
    have qn:Q.Nonempty:=by
      apply card_pos.mp;have k:=two _ qq
      change 0<((Av E C g q).erase a).card
      by_cases m:a∈Av E C g q
      · rw [card_erase_of_mem m];omega
      · rw [erase_eq_of_notMem m];omega
    have un:2≤(P∪Q).card:=by
      have e:P∪Q=(Av E C g p∪Av E C g q).erase a:=by ext t;simp [P,Q,and_or_left,and_comm]
      rw [e]
      by_cases m:a∈Av E C g p∪Av E C g q
      · rw [card_erase_of_mem m] <;> omega
      · rw [erase_eq_of_notMem m] <;> omega
    obtain ⟨b,bp,c,cq,bc⟩:∃ b∈P,∃ c∈Q,b≠c:=by
      by_contra! no
      obtain ⟨b,bp⟩:=pn;obtain ⟨c,cq⟩:=qn
      have e:P∪Q⊆{b}:=by
        intro t tm;rcases mem_union.mp tm with tp|tq
        · exact mem_singleton.mpr ((no _ tp _ cq).trans (no _ bp _ cq).symm)
        · exact mem_singleton.mpr (no _ bp _ tq).symm
      have le:=card_le_card e;rw [card_singleton] at le;omega
    obtain ⟨ba,bpm⟩:=mem_erase.mp bp
    obtain ⟨ca,cqm⟩:=mem_erase.mp cq
    let α:V→ Hue:=fun z=>if z=p then b else if z=q then c else a
    have ap:α p=b:=by simp [α]
    have aq:α q=c:=by simp [α,pq.symm]
    have ar:α r=a:=by simp [α,rp,rq]
    have all (z:V) (zc:z∈C.erase s):z=p∨z=q∨z=r:=by
      obtain ⟨zs,zc⟩:=mem_erase.mp zc
      by_cases zp:z=p;· exact Or.inl zp
      by_cases zq:z=q;· exact Or.inr (Or.inl zq)
      have zz:z∈C\{p,q}:=mem_sdiff.mpr ⟨zc,by simp [zp,zq]⟩
      rw [ce,mem_insert,mem_singleton] at zz;exact Or.inr (Or.inr (zz.resolve_right zs))
    have ai:Set.InjOn α ((C.erase s):Set V):=by
      intro x xx y yy eq
      rcases all _ xx with rfl|rfl|rfl <;> rcases all _ yy with rfl|rfl|rfl
      all_goals first|rfl|exact False.elim (by simp [ap,aq,ar,ba,ca,bc,ba.symm,ca.symm,bc.symm] at eq)
    have avail:∀ z∈C.erase s,α z∈Av E C g z:=by
      intro z zz;rcases all _ zz with rfl|rfl|rfl
      · rw [ap];exact bpm
      · rw [aq];exact cqm
      · rw [ar];exact aa
    have sn:(Av E C g s).Nonempty:=card_pos.mp (by have t:=two _ sc;omega)
    obtain ⟨S,s3,eq⟩:=hall l E irr sym ex sep C f g α v s old cx cr proper sc sn ai avail
    exact ⟨S,Or.inr s3,eq⟩
/-- The four-hue moving exterior palette has two old contacts per
 core vertex. Because two other colours are blocked unchanged, this
 forces all contact pairs to be monochrome in one common hue, or all
 to have exactly the same rainbow 2-set. -/
theorem fourSide (l:Fin 3→ V→ A) (E:V→ V→ Prop) [DecidableRel E]
    (irr:∀ v,¬E v v) (sym:∀ p q,E p q→ E q p)
    (ex:∀ v g,Off E v g→∃ Q,X E v g Q)
    (sep:∀ v g C Q,Off E v g→ X E v g C→ Q.card=4→
        (∀ x∈Q,∀ y∈Q,x≠y→ E x y)→ C≠Q→
        (Row l C→(C∩Q).card≤1)∧(¬Row l C→¬Row l Q→ C∩Q≠{v}))
    (C:Finset V) (f g:V→ Hue) (v:V) (old:Off E v f) (cx:X E v f C) (cr:Row l C)
    (proper:∀ p q,p∉C→ q∉C→ E p q→ g p≠g q)
    (P:Finset Hue) (pc:P.card=4) (B:V→ Finset V)
    (lists:∀ z∈C,Av E C g z=P\(B z).image g)
    (sub:∀ z∈C,(B z).image g⊆P) (cap:∀ z∈C,(B z).card=2):
    ∃ D:Finset Hue,(D.card=1∨D.card=2)∧D⊆P∧∀ z∈C,(B z).image g=D:=by
  classical
  have two (z:V) (zc:z∈C):2≤(Av E C g z).card:=by
    rw [lists _ zc,card_sdiff_of_subset (sub _ zc),pc]
    have bound:=card_image_le (s:=B z) (f:=g);rw [cap _ zc] at bound;omega
  obtain ⟨S,ss,all⟩:=uniform l E irr sym ex sep C f g v old cx cr proper two
  have sp:S⊆P:=by rw [←all _ cx.1,lists _ cx.1];exact sdiff_subset
  refine ⟨P\S,?_,sdiff_subset,?_⟩
  · rw [card_sdiff_of_subset sp,pc];rcases ss with h|h <;> simp [h]
  · intro z zc;rw [←all _ zc,lists _ zc,Finset.sdiff_sdiff_eq_self (sub _ zc)]
/-- Physical adapter: start with an exposed row and move the exterior
 colours in ALL THREE singleton hues plus ANY one double hue. No
 restrictions on how the proper four-colouring was obtained. -/
theorem physical (l:Fin 3→ V→ A) (E:V→ V→ Prop) [DecidableRel E]
    (irr:∀ v,¬E v v) (sym:∀ p q,E p q→ E q p)
    (ex:∀ v g,Off E v g→∃ Q,X E v g Q)
    (sep:∀ v g C Q,Off E v g→ X E v g C→ Q.card=4→
        (∀ x∈Q,∀ y∈Q,x≠y→ E x y)→ C≠Q→
        (Row l C→(C∩Q).card≤1)∧(¬Row l C→¬Row l Q→ C∩Q≠{v}))
    (C:Finset V) (f h:V→ Hue) (v:V) (old:Off E v f) (cx:X E v f C) (cr:Row l C)
    (d:Hue) (ds:d∉S E v f)
    (move:∀ z,z∉C→ f z∈insert d (S E v f)→ h z∈insert d (S E v f))
    (proper:∀ p q,p∉C→ q∉C→ f p∈insert d (S E v f)→ f q∈insert d (S E v f)→ E p q→ h p≠h q):
    let P:=insert d (S E v f)
    let B:=fun p=>Cᶜ.filter (fun q=>E p q∧f q=d)
    ∃ D:Finset Hue,(D.card=1∨D.card=2)∧D⊆P∧∀ z∈C,(B z).image h=D:=by
  classical
  dsimp only
  let P:=insert d (S E v f)
  let B:=fun p=>Cᶜ.filter (fun q=>E p q∧f q=d)
  have sold:S E v f=(C.erase v).image f:=by
    ext t;constructor
    · intro tt
      have tc:((univ.filter (fun z=>E v z∧f z=t):Finset V)).card=1:=(mem_filter.mp tt).2
      obtain ⟨z,zm⟩:=card_pos.mp (by omega:0<((univ.filter (fun z=>E v z∧f z=t):Finset V)).card)
      obtain ⟨_,vz,zt⟩:=mem_filter.mp zm
      have zc:z∈C:=by by_contra zo;exact cx.2.2.2.1 _ cx.1 _ zo vz (zt.symm ▸ tt)
      exact mem_image.mpr ⟨z,mem_erase.mpr ⟨fun e=>irr _ (e ▸ vz),zc⟩,zt⟩
    · rintro tt;obtain ⟨z,zz,rfl⟩:=mem_image.mp tt
      exact (cx.2.2.2.2.1 _ (mem_erase.mp zz).2).resolve_left (mem_erase.mp zz).1
  have inj:Set.InjOn f ((C.erase v):Set V):=by
    intro x xx y yy eq
    obtain ⟨xv,xc⟩:=mem_erase.mp xx
    obtain ⟨yv,yc⟩:=mem_erase.mp yy
    by_contra xy
    exact old _ _ xv yv (cx.2.2.1 _ xc _ yc xy) eq
  have s3:(S E v f).card=3:=by rw [sold,card_image_of_injOn inj,card_erase_of_mem cx.1,cx.2.1]
  have p4:P.card=4:=by
    change (insert d (S E v f)).card=4
    rw [card_insert_of_notMem ds,s3]
  let g:V→ Hue:=fun z=>if f z∈P then h z else f z
  have gProper:∀ x y,x∉C→ y∉C→ E x y→ g x≠g y:=by
    intro x y xo yo ed
    by_cases xp:f x∈P <;> by_cases yp:f y∈P
    · simp [g,xp,yp];exact proper _ _ xo yo xp yp ed
    · simp [g,xp,yp];intro eq;exact yp (eq ▸ move _ xo xp)
    · simp [g,xp,yp];intro eq;exact xp (eq.symm ▸ move _ yo yp)
    · simp [g,xp,yp];exact old _ _ (fun e=>xo (e.symm ▸ cx.1)) (fun e=>yo (e.symm ▸ cx.1)) ed
  have cap (z:V) (zc:z∈C):(B z).card=2:=cx.2.2.2.2.2 z zc d ds
  have dmem:d∈P:=mem_insert_self _ _
  have sub (z:V) (zc:z∈C):(B z).image g⊆P:=by
    intro t tt;obtain ⟨q,qb,rfl⟩:=mem_image.mp tt
    obtain ⟨qo,_,qd⟩:=mem_filter.mp qb
    have qp:f q∈P:=qd.symm ▸ dmem
    rw [show g q=h q from by simp [g,qp]];exact move _ (mem_compl.mp qo) qp
  have lists (z:V) (zc:z∈C):Av E C g z=P\(B z).image g:=by
    ext t;constructor
    · intro ta
      have pt:t∈P:=by
        by_contra no
        have ts:t∉S E v f:=fun m=>no (mem_insert_of_mem m)
        have tc:((Cᶜ.filter (fun y=>E z y∧f y=t))).card=2:=cx.2.2.2.2.2 z zc t ts
        obtain ⟨q,qb⟩:=card_pos.mp (by omega:0<((Cᶜ.filter (fun y=>E z y∧f y=t))).card)
        obtain ⟨qo,ed,qt⟩:=mem_filter.mp qb
        have nq:f q∉P:=qt.symm ▸ no
        exact (avIff E C g z t).1 ta _ (mem_compl.mp qo) ed (by change (if f q∈P then h q else f q)=t;rw [if_neg nq,qt])
      refine mem_sdiff.mpr ⟨pt,?_⟩
      intro tm;obtain ⟨q,qb,qt⟩:=mem_image.mp tm
      obtain ⟨qo,ed,_⟩:=mem_filter.mp qb
      exact (avIff E C g z t).1 ta _ (mem_compl.mp qo) ed qt
    · intro tm;obtain ⟨pt,nt⟩:=mem_sdiff.mp tm
      apply (avIff E C g z t).2
      intro q qo ed qt
      by_cases qp:f q∈P
      · have ns:f q∉S E v f:=cx.2.2.2.1 z zc q qo ed
        have qd:f q=d:=(mem_insert.mp qp).resolve_right ns
        exact nt (mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_compl.mpr qo,ed,qd⟩,qt⟩)
      · have eq:f q=t:=by simpa [g,qp] using qt
        exact qp (eq.symm ▸ pt)
  obtain ⟨D,dc,dp,all⟩:=fourSide l E irr sym ex sep C f g v old cx cr gProper P p4 B lists sub cap
  refine ⟨D,dc,dp,?_⟩
  intro z zc;rw [←all _ zc];apply Finset.image_congr
  intro q qb
  have qd:f q=d:=(mem_filter.mp qb).2.2
  simp [g,qd,dmem]
end H3ExteriorFourSideDichotomy

namespace ExteriorFourRigidityAmbient
open Finset H3InheritedThreeSide
variable {W:Type} [Fintype W] [DecidableEq W]
theorem cardRestrict (T:Finset W) (p:W→ Prop) [DecidablePred p]
    [DecidablePred (fun x:T=>p x.val)]:
    ((univ:Finset T).filter (fun x=>p x.val)).card=(T.filter p).card := by
  classical
  let e:T ↪ W:=⟨Subtype.val,Subtype.val_injective⟩
  have eq:((univ:Finset T).filter (fun x=>p x.val)).map e=T.filter p:=by
    ext x;constructor
    · intro h;obtain ⟨y,hy,eq⟩:=mem_map.mp h
      change y.val=x at eq
      exact mem_filter.mpr ⟨eq ▸ y.property,eq ▸ (mem_filter.mp hy).2⟩
    · intro h;obtain ⟨hx,hp⟩:=mem_filter.mp h
      exact mem_map.mpr ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
  rw [←eq,card_map]



theorem ambient : OMA.R_mo_143656_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k L T
  dsimp only
  intro ex sep
  classical
  let V:=↥T
  let l:Fin 3→ V→ Fin k:=fun i x=>L i x.val
  let E:V→ V→ Prop:=fun x y=>x≠y∧∃ i,l i x=l i y
  letI : DecidableRel E:=fun x y=>inferInstanceAs (Decidable (x≠y∧∃ i,l i x=l i y))
  let E₀:Fin (4*k)→ Fin (4*k)→ Prop:=fun x y=>∃ i,L i x=L i y
  let N:=fun x=>T.filter (fun y=>y≠x∧E₀ x y)
  let P:=fun x (c:Fin (4*k)→ Fin 6)=>((T.erase x:Finset _):Set _).Pairwise (fun a b=>E₀ a b→ c a≠c b)
  let r:=fun x (c:Fin (4*k)→ Fin 6) t=>((N x).filter (fun y=>c y=t)).card
  let s:=fun x c=>(univ:Finset Hue).filter (fun t=>r x c t=1)
  let K:=fun B:Finset (Fin (4*k))=>B⊆T∧B.card=4∧(∀ x∈B,∀ y∈B,x≠y→ E₀ x y)
  let X₀:=fun x c B=>x∈B∧K B∧
    (∀ a∈B,∀ b∈T,b∉B→ E₀ a b→ c b∉s x c)∧
    (∀ a∈B,a=x∨c a∈s x c)∧
    (∀ a∈B,∀ t∉s x c,((N a).filter (fun z=>z∉B∧c z=t)).card=2)
  change ∀ x∈T,∀ c,P x c→∃ B,X₀ x c B at ex
  have irr:∀ x:V,¬E x x:=fun _ h=>h.1 rfl
  have sym:∀ x y:V,E x y→ E y x:=by
    intro x y he;obtain ⟨xy,i,hi⟩:=he;exact ⟨xy.symm,i,hi.symm⟩
  let lift (h:V→ Hue) (x:Fin (4*k)):Hue:=if hx:x∈T then h ⟨x,hx⟩ else 0
  have liftEq (h:V→ Hue) (x:V):lift h x.val=h x:=by simp [lift,x.property]
  have restrictProper (x:V) (c:Fin (4*k)→ Hue) (p:P x.val c):
      Off E x (fun y=>c y.val) := by
    intro a b ax bx ed
    exact p (mem_erase.mpr ⟨fun eq=>ax (Subtype.ext eq),a.property⟩)
      (mem_erase.mpr ⟨fun eq=>bx (Subtype.ext eq),b.property⟩)
      (fun eq=>ed.1 (Subtype.ext eq)) ed.2
  have liftProper (x:V) (h:V→ Hue) (hp:Off E x h):P x.val (lift h):=by
    intro a aa b bb ab edge
    obtain ⟨ax,aT⟩:=mem_erase.mp aa
    obtain ⟨bx,bt⟩:=mem_erase.mp bb
    have e:E (⟨a,aT⟩:V) ⟨b,bt⟩:=⟨fun he=>ab (congrArg Subtype.val he),edge⟩
    exact fun eq=>hp ⟨a,aT⟩ ⟨b,bt⟩ (fun z=>ax (congrArg Subtype.val z)) (fun z=>bx (congrArg Subtype.val z)) e
      ((liftEq h ⟨a,aT⟩).symm.trans (eq.trans (liftEq h ⟨b,bt⟩)))
  have count (x:V) (c:Fin (4*k)→ Hue) (t:Hue):
      (univ.filter (fun y:V=>E x y∧c y.val=t)).card=r x.val c t:=by
    let p:=fun z:Fin (4*k)=>z≠x.val∧E₀ x.val z∧c z=t
    have e:univ.filter (fun y:V=>E x y∧c y.val=t)=univ.filter (fun y:V=>p y.val):=by
      ext y;simp only [mem_filter,mem_univ,true_and,E,E₀,l,p]
      constructor
      · rintro ⟨⟨ne,ed⟩,col⟩;exact ⟨fun h=>ne (Subtype.ext h.symm),ed,col⟩
      · rintro ⟨ne,ed,col⟩;exact ⟨⟨fun h=>ne (congrArg Subtype.val h.symm),ed⟩,col⟩
    rw [e,cardRestrict T p]
    congr 1;ext y;simp [r,N,p,filter_filter,and_assoc]
  have scol (x:V) (c:Fin (4*k)→ Hue):
      S E x (fun y=>c y.val)=s x.val c:=by
    ext t;simp only [S,s,mem_filter,mem_univ,true_and,count]
  let cut (B:Finset (Fin (4*k))):Finset V:=univ.filter (fun y:V=>y.val∈B)
  have cutmem (B:Finset (Fin (4*k))) (x:V):x∈cut B↔x.val∈B:=by simp [cut]
  have cutCard (B:Finset (Fin (4*k))) (sub:B⊆T):(cut B).card=B.card:=by
    have e:T.filter (fun y=>y∈B)=B:=by
      ext y;simp only [mem_filter];exact ⟨fun h=>h.2,fun h=>⟨sub h,h⟩⟩
    have c:=cardRestrict T (fun y=>y∈B)
    exact c.trans (congrArg Finset.card e)
  have cutK (B:Finset (Fin (4*k))) (hb:K B):
      (cut B).card=4∧∀ x∈cut B,∀ y∈cut B,x≠y→ E x y:=by
    refine ⟨(cutCard B hb.1).trans hb.2.1,?_⟩
    intro x xx y yy ne
    exact ⟨ne,hb.2.2 _ ((cutmem _ _).1 xx) _ ((cutmem _ _).1 yy) (fun eq=>ne (Subtype.ext eq))⟩
  have balCount (B:Finset (Fin (4*k))) (x:V) (c:Fin (4*k)→ Hue) (t:Hue):
      ((cut B)ᶜ.filter (fun y=>E x y∧c y.val=t)).card=
      ((N x.val).filter (fun z=>z∉B∧c z=t)).card:=by
    let p:=fun z:Fin (4*k)=>z≠x.val∧E₀ x.val z∧z∉B∧c z=t
    have eq:((cut B)ᶜ.filter (fun y:V=>E x y∧c y.val=t))=univ.filter (fun y:V=>p y.val):=by
      ext y;simp only [mem_filter,mem_compl,mem_univ,true_and,cutmem,E,E₀,l,p]
      constructor
      · rintro ⟨no,⟨ne,ed⟩,col⟩;exact ⟨fun h=>ne (Subtype.ext h.symm),ed,no,col⟩
      · rintro ⟨ne,ed,no,col⟩;exact ⟨no,⟨fun h=>ne (congrArg Subtype.val h.symm),ed⟩,col⟩
    rw [eq,cardRestrict T p]
    congr 1;ext y;simp [N,p,filter_filter,and_assoc]
  have cutX (x:V) (c:Fin (4*k)→ Hue) (B:Finset (Fin (4*k))) (hb:X₀ x.val c B):
      X E x (fun y=>c y.val) (cut B):=by
    rcases hb with ⟨xb,kb,bound,inside,bal⟩
    obtain ⟨c4,cl⟩:=cutK B kb
    refine ⟨(cutmem _ _).2 xb,c4,cl,?_,?_,?_⟩
    · intro a aa b bo ed
      rw [scol]
      exact bound _ ((cutmem _ _).1 aa) _ b.property (fun e=>bo ((cutmem _ _).2 e)) ed.2
    · intro a aa
      rw [scol]
      rcases inside _ ((cutmem _ _).1 aa) with h|h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr h
    · intro a aa t ts
      rw [balCount]
      exact bal _ ((cutmem _ _).1 aa) _ (by simpa [scol] using ts)
  have expose:∀ x h,Off E x h→∃ B,X E x h B:=by
    intro x h hp
    obtain ⟨B,hB⟩:=ex _ x.property _ (liftProper _ _ hp)
    have a:=cutX x (lift h) B hB
    have eq:(fun y:V=>lift h y.val)=h:=funext (liftEq h)
    exact ⟨cut B,eq ▸ a⟩
  let emb:V ↪ Fin (4*k):=⟨Subtype.val,Subtype.val_injective⟩
  let unc (B:Finset V):Finset (Fin (4*k)):=B.map emb
  have mm (B:Finset V) (x:V):x.val∈unc B↔x∈B:=by
    change x.val∈B.map emb↔x∈B
    constructor
    · intro a;obtain ⟨z,zc,eq⟩:=mem_map.mp a
      exact (Subtype.ext eq : z=x) ▸ zc
    · intro a;exact mem_map.mpr ⟨x,a,rfl⟩
  have sub (B:Finset V):unc B⊆T:=by
    intro x xx;obtain ⟨z,zc,eq⟩:=mem_map.mp xx;exact eq ▸ z.property
  have cutUnc (B:Finset V):cut (unc B)=B:=by ext x;exact (cutmem _ _).trans (mm _ _)
  have uncK (B:Finset V) (bc:B.card=4) (cl:∀ x∈B,∀ y∈B,x≠y→ E x y):K (unc B):=by
    refine ⟨sub B,by rw [show unc B=B.map emb from rfl,card_map,bc],?_⟩
    intro a am b bm ab
    let x:V:=⟨a,sub B am⟩
    let y:V:=⟨b,sub B bm⟩
    exact (cl _ ((mm B x).1 am) _ ((mm B y).1 bm) (fun e=>ab (congrArg Subtype.val e))).2
  have rowIff (B:Finset (Fin (4*k))) (bs:B⊆T):Row l (cut B)↔∃ i:Fin 3,∃ a:Fin k,∀ x∈B,L i x=a:=by
    constructor
    · rintro ⟨i,a,h⟩;refine ⟨i,a,?_⟩
      intro x hx;exact h ⟨x,bs hx⟩ ((cutmem _ _).2 hx)
    · rintro ⟨i,a,h⟩;exact ⟨i,a,fun x xx=>h _ ((cutmem _ _).1 xx)⟩
  have uncRow (B:Finset V):Row l B↔∃ i:Fin 3,∃ a:Fin k,∀ x∈unc B,L i x=a:=by
    have e:=rowIff (unc B) (sub B)
    rw [cutUnc] at e;exact e
  have uncX (x:V) (h:V→ Hue) (C:Finset V) (cx:X E x h C):X₀ x.val (lift h) (unc C):=by
    rcases cx with ⟨vc,cc,cl,bound,inside,bal⟩
    have heq:(fun z:V=>lift h z.val)=h:=funext (liftEq h)
    have sh:S E x h=s x.val (lift h):=(congrArg (S E x) heq.symm).trans (scol x (lift h))
    refine ⟨(mm C x).2 vc,uncK C cc cl,?_,?_,?_⟩
    · intro a am b bt bo ed
      let y:V:=⟨a,sub C am⟩;let z:V:=⟨b,bt⟩
      have edge:E y z:=⟨fun eq=>bo (show b∈unc C from (show a=b from congrArg Subtype.val eq) ▸ am),ed⟩
      rw [←sh,liftEq h z]
      exact bound _ ((mm C y).1 am) _ (fun e=>bo ((mm C z).2 e)) edge
    · intro a am
      let y:V:=⟨a,sub C am⟩
      rcases inside _ ((mm C y).1 am) with eq|hc
      · exact Or.inl (congrArg Subtype.val eq)
      · exact Or.inr (by rw [←sh,liftEq h y];exact hc)
    · intro a am t ts
      let y:V:=⟨a,sub C am⟩
      have nb:((N a).filter (fun z=>z∉unc C∧lift h z=t)).card=(Cᶜ.filter (fun z=>E y z∧h z=t)).card:=by
        rw [←balCount (unc C) y (lift h) t,cutUnc]
        congr 1;ext z;simp only [mem_filter,liftEq]
      rw [nb];exact bal _ ((mm C y).1 am) _ (sh.symm ▸ ts)
  have sep' : ∀ x h C Q,Off E x h→ X E x h C→ Q.card=4→
      (∀ a∈Q,∀ b∈Q,a≠b→ E a b)→ C≠Q→
      (Row l C→(C∩Q).card≤1)∧
      (¬Row l C→¬Row l Q→ C∩Q≠{x}) := by
    intro x h C Q off cx qc ql ne
    have une:unc C≠unc Q:=fun eq=>ne ((cutUnc C).symm.trans ((congrArg cut eq).trans (cutUnc Q)))
    have a:=sep x.val x.property (lift h) (liftProper _ _ off) (unc C) (unc Q) (uncX _ _ _ cx) (uncK _ qc ql) une
    have mi:unc (C∩Q)=unc C∩unc Q:=map_inter _ _
    refine ⟨?_,?_⟩
    · intro rc;have b:=a.1 ((uncRow C).1 rc)
      rw [←mi,show unc (C∩Q)=(C∩Q).map emb from rfl,card_map] at b;exact b
    · intro cr qr meet
      have b:=a.2 (fun rc=>cr ((uncRow C).2 rc)) (fun rq=>qr ((uncRow Q).2 rq))
      apply b
      rw [←mi,meet,show unc ({x}:Finset V)=({x}:Finset V).map emb from rfl,map_singleton]
      rfl
  intro v vv f fp C hc row d ds h hl hp
  let v':V:=⟨v,vv⟩
  have subC:C⊆T:=hc.2.1.1
  let f':V→ Hue:=fun z=>f z.val
  let h':V→ Hue:=fun z=>h z.val
  let C':Finset V:=cut C
  let D:Finset Hue:=insert d (s v f)
  let U:Finset (Fin (4*k)):=(T\C).filter (fun z=>f z∈D)
  have sEq:S E v' f'=s v f:=scol v' f
  have sD:d∉S E v' f':=sEq.symm ▸ ds
  have lu (z:V) (zo:z∉C') (zp:f' z∈insert d (S E v' f')):z.val∈U:=by
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨z.property,fun e=>zo ((cutmem _ _).2 e)⟩,by simpa only [sEq] using zp⟩
  have lo (z:V) (zo:z∉C') (zp:f' z∈insert d (S E v' f')):h' z∈insert d (S E v' f'):=by
    have a:=hl _ (lu _ zo zp)
    simpa only [sEq] using a
  have hprop (p q:V) (po:p∉C') (qo:q∉C') (pl:f' p∈insert d (S E v' f')) (ql:f' q∈insert d (S E v' f')) (ed:E p q):h' p≠h' q:=
    hp (lu _ po pl) (lu _ qo ql) (fun e=>ed.1 (Subtype.ext e)) ed.2
  have Cx:X E v' f' C':=cutX v' f C hc
  have Cr:Row l C':=(rowIff C subC).2 row
  obtain ⟨W,wc,wd,uniform⟩:=H3ExteriorFourSideDichotomy.physical l E irr sym expose sep' C' f' h' v'
    (restrictProper v' f fp) Cx Cr d sD lo hprop
  let B0:=fun p=>(N p).filter (fun q=>q∉C∧f q=d)
  have imageEq (p:V):
      (C'ᶜ.filter (fun q=>E p q∧f' q=d)).image h'=(B0 p.val).image h:=by
    ext t;constructor
    · intro tt;obtain ⟨q,qb,qt⟩:=mem_image.mp tt
      obtain ⟨qo,ed,fd⟩:=mem_filter.mp qb
      have no:q.val∉C:=fun e=>(mem_compl.mp qo) ((cutmem _ _).2 e)
      have qN:q.val∈N p.val:=mem_filter.mpr ⟨q.property,fun e=>ed.1 (Subtype.ext e.symm),ed.2⟩
      exact mem_image.mpr ⟨q.val,mem_filter.mpr ⟨qN,no,fd⟩,qt⟩
    · intro tt;obtain ⟨q,qb,qt⟩:=mem_image.mp tt
      obtain ⟨qN,qo,fd⟩:=mem_filter.mp qb
      obtain ⟨qT,ne,ed⟩:=mem_filter.mp qN
      let z:V:=⟨q,qT⟩
      have ze:E p z:=⟨fun e=>ne (congrArg Subtype.val e.symm),ed⟩
      have zo:z∉C':=fun zz=>qo ((cutmem _ _).1 zz)
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_compl.mpr zo,ze,fd⟩,qt⟩
  refine ⟨W,wc,?_,?_⟩
  · simpa only [sEq] using wd
  · intro p pp
    let p':V:=⟨p,subC pp⟩
    have pp':p'∈C':=(cutmem _ _).2 pp
    exact (imageEq p').symm.trans (uniform _ pp')
end ExteriorFourRigidityAmbient

theorem OMA.solution : OMA.R_mo_143656_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := ExteriorFourRigidityAmbient.ambient
