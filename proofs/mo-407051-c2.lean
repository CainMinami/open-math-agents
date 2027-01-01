import OMAStatements.S_mo_407051_c2
section
open OMA.S_mo_407051_c2
variable {D V W I : Type} [Group D] {A : SimpleGraph V} {H : Subgroup D} {t : D}

def arc (H : Subgroup D) (t : D) (x y : D⧸H) := ∃ a : D, a • (((1:D):D⧸H),(t:D⧸H)) = (x,y)

lemma arcSmul (g : D) {x y} : arc H t (g • x) (g • y) ↔ arc H t x y :=
  ⟨fun ⟨a,h⟩ => ⟨g⁻¹*a,by rw [mul_smul,h]; exact inv_smul_smul g (x,y)⟩,
    fun ⟨a,h⟩ => ⟨g*a,by rw [mul_smul,h]; rfl⟩⟩

lemma arc1 {g : D} : arc H t (1:D) (g • ((1:D):D⧸H)) ↔ dc H t g := by
  refine exists_congr fun a => Prod.ext_iff.trans ?_
  change ((a*1:D):D⧸H) = (1:D) ∧ ((a*t:D):D⧸H) = (g*1:D) ↔ _
  rw [eq_comm,QuotientGroup.eq,QuotientGroup.eq,inv_one,one_mul,mul_one,mul_one]
  exact and_congr_right fun _ => ⟨fun h => ⟨_,h,(mul_inv_cancel_left _ _).symm⟩,
    fun ⟨_,h,e⟩ => by rwa [e,inv_mul_cancel_left]⟩

lemma cinj (hc : coreFree H) : Function.Injective (MulAction.toPermHom D (D⧸H)) := by
  rw [← MonoidHom.ker_eq_bot_iff,← H.normalCore_eq_ker,eq_bot_iff]
  exact fun g h => hc g fun x => by simpa using h x⁻¹

def stab (A : SimpleGraph V) (v : V) : Subgroup (autos A) := MulAction.stabilizer _ v

lemma stabEq {v : V} {a b : autos A} : a⁻¹*b ∈ stab A v ↔ a • v = b • v := by
  change (a⁻¹*b) • v = v ↔ _
  rw [mul_smul,inv_smul_eq_iff,eq_comm]

lemma core (v : V) (hv : ∀ w, ∃ a : autos A, a • v = w) : coreFree (stab A v) := by
  intro g hg
  ext w
  obtain ⟨a,rfl⟩ := hv w
  have h := hg a
  rw [mul_assoc,stabEq] at h
  exact h.symm

lemma orbit (v : V) (t : autos A) (ht : A.Adj v (t • v)) (ha : arcTransitive A)
    (g : autos A) : dc (stab A v) t g ↔ A.Adj v (g • v) := by
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    convert (a.2 _ _).2 ht using 2
    exacts [Eq.symm ha,congrArg (a*t).1 hb]
  · intro h
    obtain ⟨a,hv,hw⟩ := ha _ _ _ _ ht h
    exact ⟨a,hv,(a*t)⁻¹*g,stabEq.2 hw,by group⟩

lemma maximal (v : V) (hv : ∀ w, ∃ a : autos A, a • v = w)
    (t : autos A) (ht : A.Adj v (t • v)) (ha : arcTransitive A) :
    maximalPair (stab A v) t := by
  intro K _ f L _ hc cover traceH traceT
  choose s hs using hv
  let p : K⧸L := (1:K)
  have key (a b : autos A) : f a • p = f b • p ↔ a • v = b • v := by
    simp [p,QuotientGroup.eq,← map_inv,← map_mul,traceH,stabEq]
  let e : V ≃ K⧸L := .ofBijective (fun w => f (s w) • p) ⟨fun x y h => by simpa [hs] using (key _ _).1 h,
    fun q => QuotientGroup.induction_on q fun k =>
      let ⟨d,h⟩ := cover k
      ⟨d • v,((key _ d).2 (hs _)).trans ((congrArg _ (mul_one _)).trans (QuotientGroup.eq.2 h))⟩⟩
  have e1 (a : autos A) : e (a • v) = f a • p := (key _ _).2 (hs _)
  have eqv (a : autos A) (w) : e (a • w) = f a • e w := by
    change f (s (a • w)) • p = f a • f (s w) • p
    rw [← mul_smul,← map_mul,key,mul_smul,hs,hs]
  have adj (x y) : arc L (f t) (e x) (e y) ↔ A.Adj x y := by
    obtain ⟨d,rfl⟩ : ∃ d : autos A, d • v = x := ⟨_,hs x⟩
    obtain ⟨z,rfl⟩ : ∃ z : autos A, d • z • v = y := ⟨s (d⁻¹ • y),by rw [hs,smul_inv_smul]⟩
    rw [e1,eqv,e1,arcSmul,arc1,traceT,orbit v t ht ha]
    exact (d.2 _ _).symm
  let b : K →* autos A := (e.symm.permCongrHom.toMonoidHom.comp (MulAction.toPermHom K (K⧸L))).codRestrict _
    fun k x y => by simp [← adj,Equiv.permCongrHom,arcSmul]
  exact fun k => ⟨b k,(MonoidHom.injective_codRestrict ..).2 (e.symm.permCongrHom.injective.comp (cinj hc))
    (Subtype.ext <| Equiv.ext fun w => e.symm_apply_eq.2 (eqv _ w).symm : b (f (b k)) = b k)⟩

lemma extract (ha : arcTransitive A) (hb : ∀ x, x ∈ A.support) (v : V) :
    ∃ (H : Subgroup (autos A)) (t : autos A), coreFree H ∧ t ∉ H ∧
      dc H t t⁻¹ ∧ maximalPair H t := by
  obtain ⟨w,h : A.Adj v w⟩ := hb v
  have hv (u : V) : ∃ a : autos A, a • v = u :=
    let ⟨_,h'⟩ := hb u
    let ⟨a,e,_⟩ := ha _ _ _ _ h h'
    ⟨a,e⟩
  obtain ⟨t,rfl⟩ := hv w
  exact ⟨_,t,core v hv,h.ne',(orbit v t h ha _).2 ((t.2 _ _).1
    (by simpa using h.symm : A.Adj (t • v) (t • t⁻¹ • v))),maximal v hv t h ha⟩

lemma realize (ht : t ∉ H) (hs : dc H t t⁻¹) (hc : coreFree H) (hm : maximalPair H t) :
    ∃ A : SimpleGraph (D⧸H), arcTransitive A ∧ (∀ v, v ∈ A.support) ∧ Nonempty (D ≃* autos A) := by
  obtain ⟨c,h⟩ := arc1.2 hs
  let A : SimpleGraph (D⧸H) :=
    { Adj := arc H t
      symm := ⟨by
        rintro x y ⟨a,⟨⟩⟩
        exact ⟨a*t*c,by rw [mul_smul,h]; simp [mul_smul]⟩⟩
      loopless := ⟨fun x ⟨a,i⟩ => ht (by simpa using QuotientGroup.eq.1 (MulAction.injective a
        ((congrArg Prod.fst i).trans (congrArg Prod.snd i).symm)))⟩ }
  let f : D →* autos A := (MulAction.toPermHom D (D⧸H)).codRestrict _ fun g _ _ => arcSmul g
  let v : D⧸H := (1:D)
  have h0 : A.Adj v (f t • v) := arc1.2 ⟨1,H.one_mem,1,H.one_mem,by group⟩
  have ha : arcTransitive A := by
    rintro x y u w ⟨a,⟨⟩⟩ ⟨b,⟨⟩⟩
    exact ⟨f (b*a⁻¹),Prod.ext_iff.1 (by simp [mul_smul] : (b*a⁻¹) • a • (v,(t:D⧸H)) = b • (v,(t:D⧸H)))⟩
  have hv (w) : ∃ a : autos A, a • v = w :=
    let ⟨x,h⟩ := MulAction.exists_smul_eq D v w
    ⟨f x,h⟩
  have inj : Function.Injective f := (MonoidHom.injective_codRestrict ..).2 (cinj hc)
  refine ⟨A,ha,fun w => ?_,⟨.ofBijective f ⟨inj,hm _ f _ inj (core v hv)
    (fun k => (MulAction.exists_smul_eq D v _).imp fun _ => stabEq.2)
    (SetLike.ext_iff.1 (MulAction.stabilizer_quotient H))
    fun _ => (orbit v (f t) h0 ha _).trans arc1⟩⟩⟩
  obtain ⟨a,rfl⟩ := hv w
  exact ⟨_,(a.2 _ _).2 h0⟩

lemma restrictPerm (j : W → V) (hj : Function.Injective j)
    (cl : ∀ (a : autos A) x, ∃ y, a.val (j x) = j y) (a : autos A) :
    ∃ b : Equiv.Perm W, ∀ x, a.val (j x) = j (b x) := by
  choose f hf using cl a
  refine ⟨.ofBijective f ⟨fun x y h => hj (a.1.injective (by rw [hf,hf,h])),fun y => ?_⟩,hf⟩
  obtain ⟨x,hx⟩ := cl a⁻¹ y
  exact ⟨x,hj (by rw [← hf,← hx]; exact a.1.apply_symm_apply _)⟩

lemma splitGraph (B : SimpleGraph W) (hb : ∀ x, x ∈ B.support) (e : W ⊕ I ≃ V)
    (he : ∀ x y, A.Adj (e x) (e y) ↔ (B ⊕g ⊥).Adj x y) :
    Nonempty ((autos B × Equiv.Perm I) ≃* autos A) ∧
    (arcTransitive A ↔ arcTransitive B) := by
  let l (x : W) := e (.inl x)
  let r (x : I) := e (.inr x)
  have ll (x y) : A.Adj (l x) (l y) ↔ B.Adj x y := he _ _
  have edge (v w) (h : A.Adj v w) : ∃ x y, v = l x ∧ w = l y ∧ B.Adj x y := by
    obtain ⟨x|x,rfl⟩ := e.surjective v <;> obtain ⟨y|y,rfl⟩ := e.surjective w <;> replace h := (he _ _).1 h
    · exact ⟨_,_,rfl,rfl,h⟩
    all_goals cases h
  have cl (a : autos A) (x : W) : ∃ y, a.val (l x) = l y :=
    let ⟨_,h⟩ := hb x
    let ⟨u,_,hu,_⟩ := edge _ _ ((a.2 _ _).2 ((ll _ _).2 h))
    ⟨u,hu⟩
  have cr (a : autos A) (x : I) : ∃ y, a.val (r x) = r y := by
    obtain ⟨y|y,hy⟩ := e.surjective (a.val (r x))
    · obtain ⟨z,hz⟩ := cl a⁻¹ y
      cases e.injective ((a.1.eq_symm_apply.2 hy.symm).trans hz)
    · exact ⟨y,hy.symm⟩
  let F : autos B × Equiv.Perm I →* autos A := (e.permCongrHom.toMonoidHom.comp
      ((Equiv.Perm.sumCongrHom W I).comp ((autos B).subtype.prodMap (.id _)))).codRestrict _ fun b v w => by
    obtain ⟨x,rfl⟩ := e.surjective v
    obtain ⟨y,rfl⟩ := e.surjective w
    simp [Equiv.permCongrHom,he]
    cases x <;> cases y
    exacts [b.1.2 _ _,.rfl,.rfl,.rfl]
  have pe (b z) : (F b).1 (e z) = e (Equiv.sumCongr b.1.1 b.2 z) :=
    congrArg (e ∘ Equiv.sumCongr b.1.1 b.2) (e.symm_apply_apply z)
  have il : Function.Injective l := e.injective.comp Sum.inl_injective
  have sur : Function.Surjective F := by
    intro a
    obtain ⟨b,hb'⟩ := restrictPerm l il cl a
    obtain ⟨c,hc⟩ := restrictPerm r (e.injective.comp Sum.inr_injective) cr a
    have h : b ∈ autos B := fun x y => by
      rw [← ll,← ll,← hb',← hb']
      exact a.2 _ _
    refine ⟨(⟨b,h⟩,c),Subtype.ext <| Equiv.ext fun v => ?_⟩
    obtain ⟨x|x,rfl⟩ := e.surjective v
    exacts [(pe _ _).trans (hb' x).symm,(pe _ _).trans (hc x).symm]
  refine ⟨⟨.ofBijective F ⟨(MonoidHom.injective_codRestrict ..).2 (e.permCongrHom.injective.comp
      (Equiv.Perm.sumCongrHom_injective.comp (Subtype.val_injective.prodMap Function.injective_id))),sur⟩⟩,
    fun ha x y u w h i => ?_,fun ha x y u w h i => ?_⟩
  · obtain ⟨a,hx,hy⟩ := ha _ _ _ _ ((ll _ _).2 h) ((ll _ _).2 i)
    obtain ⟨b,rfl⟩ := sur a
    exact ⟨b.1,il ((pe b _).symm.trans hx),il ((pe b _).symm.trans hy)⟩
  · obtain ⟨s,t,rfl,rfl,hst⟩ := edge x y h
    obtain ⟨p,q,rfl,rfl,hpq⟩ := edge u w i
    obtain ⟨a,rfl,rfl⟩ := ha _ _ _ _ hst hpq
    exact ⟨F (a,1),pe (a,1) _,pe (a,1) _⟩

lemma emptyEquiv (h : ∀ x y, ¬ A.Adj x y) : Nonempty (autos A ≃* Equiv.Perm V) :=
  ⟨.ofBijective (autos A).subtype ⟨Subtype.val_injective,
    fun b => ⟨⟨b,fun _ _ => iff_of_false (h _ _) (h _ _)⟩,rfl⟩⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_407051_c2.main := by
  classical
  intro G _
  constructor
  · rintro ⟨V,A,ha,⟨iso⟩⟩
    obtain h | ⟨v,hv⟩ := A.support.eq_empty_or_nonempty
    · obtain ⟨i⟩ := emptyEquiv fun x y a => h.subset ⟨y,a⟩
      exact Or.inl ⟨V,⟨iso.trans i⟩⟩
    · let B := A.induce A.support
      have hb (x : A.support) : x ∈ B.support :=
        let ⟨y,hy⟩ := x.2
        ⟨⟨y,x,A.adj_symm hy⟩,hy⟩
      obtain ⟨⟨i⟩,tr⟩ := splitGraph B hb (Equiv.Set.sumCompl A.support) fun x y => by
        rcases x with x|x <;> rcases y with y|y
        · exact .rfl
        · exact iff_of_false (fun h => y.2 ⟨_,A.adj_symm h⟩) nofun
        all_goals exact iff_of_false (fun h => x.2 ⟨_,h⟩) nofun
      exact Or.inr ⟨_,autos B,inferInstance,⟨iso.trans i.symm⟩,extract (tr.mp ha) hb ⟨v,hv⟩⟩
  · rintro (⟨I,⟨iso⟩⟩ | ⟨I,D,_,⟨iso⟩,H,t,hc,ht,hs,hm⟩)
    · obtain ⟨i⟩ := emptyEquiv (A := (⊥ : SimpleGraph I)) nofun
      exact ⟨I,⊥,nofun,⟨iso.trans i.symm⟩⟩
    · obtain ⟨A,ha,hb,⟨i⟩⟩ := realize ht hs hc hm
      obtain ⟨⟨j⟩,tr⟩ := splitGraph (A := A ⊕g (⊥ : SimpleGraph I)) A hb (Equiv.refl _) fun _ _ => .rfl
      exact ⟨_,_,tr.mpr ha,⟨(iso.trans (i.prodCongr (.refl _))).trans j⟩⟩
end
