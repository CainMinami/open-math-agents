import OMAStatements.S_mo_396891_c2

-- Reduction mo-396891-c2.R1 of Uncountable homogeneous rectangles for subsets of $\omega_2\times\omega_2$
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_396891_c2_R1

open FirstOrder FirstOrder.Language OMA.S_mo_396891_c2

/- Work throughout with sets and maps in the coded model. First build
the maps used for size comparisons and the dense sets used for MA.
For a family of compatible pieces, find a cone whose extensions reach
arbitrarily high indices. A filter meeting the dense sets then gives
an uncountable set of indices with every pair on a common piece.
A separate boundedness argument handles matrices that fail to mix. -/

variable {E : OMA.S_mo_396891_c2.Membership} {α : Type}

-- Ordered pairs in the model use the Kuratowski coding.
lemma op_inj {p a b x y : ℕ}
    (h : IsOrderedPair E p a b) (k : IsOrderedPair E p x y) : a = x ∧ b = y := by
  obtain ⟨l, r, hl, hr, he⟩ := h
  obtain ⟨s, t, hs, ht, hf⟩ := k
  have left : a = x := by
    have : E x l := by
      rcases (hf l).mp ((he l).mpr (.inl rfl)) with e|e
      · rw [e]; exact (hs x).mpr (.inl rfl)
      · rw [e]; exact (ht x).mpr (.inl rfl)
    exact ((hl x).mp this).elim Eq.symm Eq.symm
  subst x
  have aux : ∀ z, (z = a ∨ z = b) ↔ (z = a ∨ z = y) := by
    intro z
    constructor
    · intro hz
      have ez := (hr z).mpr hz
      rcases (hf r).mp ((he r).mpr (.inr rfl)) with e|e
      · rw [e] at ez; exact .inl (((hs z).mp ez).elim id id)
      · rw [e] at ez; exact (ht z).mp ez
    · intro hz
      have ez := (ht z).mpr hz
      rcases (he t).mp ((hf t).mpr (.inr rfl)) with e|e
      · rw [e] at ez; exact .inl (((hl z).mp ez).elim id id)
      · rw [e] at ez; exact (hr z).mp ez
  exact ⟨rfl, by have hb := aux b; have hy := aux y; grind⟩

-- First-order definability with a variable context. Binding one variable
-- extends the context from α to α ⊕ Unit.
lemma dMem (i j : α) :
    ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔ E (v i) (v j) := by
  let _ := setStructure E
  refine ⟨Relations.formula (L := setLanguage) MembershipSymbol.mem ![var i, var j], fun v => ?_⟩
  exact (Formula.realize_rel (L := setLanguage) (v := v) (R := MembershipSymbol.mem)
    (ts := ![var i, var j])).trans (by rfl)

lemma dEq (i j : α) :
    ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔ v i = v j := by
  let _ := setStructure E
  exact ⟨Term.equal (var i) (var j), fun _ => Formula.realize_equal⟩

lemma dAnd {P Q : (α → ℕ) → Prop}
    (hp : ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔ P v)
    (hq : ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔ Q v) :
    ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔ (P v ∧ Q v) := by
  let _ := setStructure E
  obtain ⟨φ, hf⟩ := hp
  obtain ⟨ψ, hg⟩ := hq
  exact ⟨φ ⊓ ψ, fun v => by rw [Formula.realize_inf, hf, hg]⟩

lemma dOr {P Q : (α → ℕ) → Prop}
    (hp : ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔ P v)
    (hq : ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔ Q v) :
    ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔ (P v ∨ Q v) := by
  let _ := setStructure E
  obtain ⟨φ, hf⟩ := hp
  obtain ⟨ψ, hg⟩ := hq
  exact ⟨φ ⊔ ψ, fun v => by rw [Formula.realize_sup, hf, hg]⟩

lemma dIff {P Q : (α → ℕ) → Prop}
    (hp : ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔ P v)
    (hq : ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔ Q v) :
    ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔ (P v ↔ Q v) := by
  let _ := setStructure E
  obtain ⟨φ, hf⟩ := hp
  obtain ⟨ψ, hg⟩ := hq
  exact ⟨φ.iff ψ, fun v => by rw [Formula.realize_iff, hf, hg]⟩

lemma dImp {P Q : (α → ℕ) → Prop}
    (hp : ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔ P v)
    (hq : ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔ Q v) :
    ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔ (P v → Q v) := by
  let _ := setStructure E
  obtain ⟨φ, hf⟩ := hp
  obtain ⟨ψ, hg⟩ := hq
  exact ⟨φ.imp ψ, fun v => by rw [Formula.realize_imp, hf, hg]⟩

lemma dEx {P : (α → ℕ) → ℕ → Prop}
    (hp : ∃ φ : setLanguage.Formula (α ⊕ Unit), ∀ v,
       @Formula.Realize setLanguage ℕ (setStructure E) _ φ v ↔ P (v ∘ Sum.inl) (v (.inr ()))) :
    ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔ ∃ x, P v x := by
  let _ := setStructure E
  obtain ⟨φ,hf⟩ := hp
  refine ⟨Formula.iExs Unit φ, fun v => ?_⟩
  rw [Formula.realize_iExs]
  exact ⟨fun ⟨f,h⟩ => ⟨f (), (hf _).mp h⟩, fun ⟨x,h⟩ => ⟨fun _ => x, (hf _).mpr h⟩⟩

lemma dAll {P : (α → ℕ) → ℕ → Prop}
    (hp : ∃ φ : setLanguage.Formula (α ⊕ Unit), ∀ v,
       @Formula.Realize setLanguage ℕ (setStructure E) _ φ v ↔ P (v ∘ Sum.inl) (v (.inr ()))) :
    ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔ ∀ x, P v x := by
  let _ := setStructure E
  obtain ⟨φ,hf⟩ := hp
  refine ⟨Formula.iAlls Unit φ, fun v => ?_⟩
  rw [Formula.realize_iAlls]
  exact ⟨fun h x => (hf _).mp (h fun _ => x), fun h f => (hf _).mpr (h (f ()))⟩

lemma dPair (i j k : α) :
    ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔
    IsPair E (v i) (v j) (v k) := by
  unfold IsPair
  apply dAll
  apply dIff
  · apply dMem
  · apply dOr <;> apply dEq

lemma dOp (i j k : α) :
    ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔
    IsOrderedPair E (v i) (v j) (v k) := by
  unfold IsOrderedPair
  apply dEx
  apply dEx
  repeat' first | apply dAnd | apply dPair

lemma dGraph (i j k : α) :
    ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔
    GraphValue E (v i) (v j) (v k) := by
  unfold GraphValue
  apply dEx
  apply dAnd
  · apply dMem
  · apply dOp

-- Instantiate the two first-order schemes with internal parameters.
lemma separate (h : ModelsZFC E) {n : ℕ} (a : ℕ)
    (P : (Fin (n+1) → ℕ) → Prop) (w : Fin n → ℕ)
    (hd : ∃ φ : setLanguage.Formula (Fin (n+1)), ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) _ φ v ↔ P v) :
    ∃ b, ∀ x, E x b ↔ E x a ∧ P (Fin.cons x w) := by
  obtain ⟨φ, hf⟩ := hd
  obtain ⟨b, hb⟩ := h.2.2.2.2.2.2.2.1 n φ w a
  exact ⟨b, fun x => (hb x).trans (and_congr_right fun _ => hf _)⟩

lemma replaceSet (h : ModelsZFC E) {n : ℕ} (a : ℕ)
    (P : (Fin (n+2) → ℕ) → Prop) (w : Fin n → ℕ)
    (hd : ∃ φ : setLanguage.Formula (Fin (n+2)), ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) _ φ v ↔ P v)
    (hu : ∀ x, E x a → ∃! y, P (Fin.cons x (Fin.cons y w))) :
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ P (Fin.cons x (Fin.cons y w)) := by
  obtain ⟨φ, hf⟩ := hd
  have ht : ∀ v, Satisfies E φ v ↔ P v := hf
  obtain ⟨b, hb⟩ := h.2.2.2.2.2.2.2.2.1 n φ w a (by simp only [ht]; exact hu)
  exact ⟨b, fun y => by simpa only [ht] using hb y⟩

lemma imageSet (h : ModelsZFC E) {f a b : ℕ} (hf : IsFunction E f a b)
    {u : ℕ} (hu : IsSubset E u a) :
    ∃ t, ∀ y, E y t ↔ ∃ x, E x u ∧ E y b ∧ GraphValue E f x y := by
  exact replaceSet (n := 2) h u (fun v => E (v 1) (v 2) ∧ GraphValue E (v 3) (v 0) (v 1)) ![b, f]
    (by apply dAnd; apply dMem; apply dGraph) (fun x hx => hf.2 x (hu x hx))

lemma op_exists (h : ModelsZFC E) (a b : ℕ) : ∃ p, IsOrderedPair E p a b := by
  obtain ⟨l,hl⟩ := h.2.2.1 a a
  obtain ⟨r,hr⟩ := h.2.2.1 a b
  obtain ⟨p,hp⟩ := h.2.2.1 l r
  exact ⟨p,l,r,hl,hr,hp⟩

lemma dNot {P : (α → ℕ) → Prop}
    (hp : ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔ P v) :
    ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔ ¬ P v := by
  let _ := setStructure E
  obtain ⟨φ, hf⟩ := hp
  exact ⟨φ.not, fun v => by rw [Formula.realize_not, hf]⟩

lemma dSub (i j : α) :
    ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔
    IsSubset E (v i) (v j) := by
  unfold IsSubset
  apply dAll
  apply dImp <;> apply dMem

lemma sub_refl (a : ℕ) : IsSubset E a a := fun _ hx => hx

lemma sub_trans {a b c : ℕ} (hab : IsSubset E a b) (hbc : IsSubset E b c) :
    IsSubset E a c := fun x hx => hbc x (hab x hx)

lemma pair_bound (h : ModelsZFC E) (a b : ℕ) :
    ∃ d, ∀ x y p, E x a → E y b → IsOrderedPair E p x y → E p d := by
  obtain ⟨t,ht⟩ := h.2.2.1 a b
  obtain ⟨u,hu⟩ := h.2.2.2.1 t
  obtain ⟨v,hv⟩ := h.2.2.2.2.1 u
  obtain ⟨d,hd⟩ := h.2.2.2.2.1 v
  refine ⟨d, ?_⟩
  rintro x y p hx hy ⟨l,r,hl,hr,hp⟩
  have ex := (hu x).mpr ⟨a,(ht a).mpr (.inl rfl),hx⟩
  have ey := (hu y).mpr ⟨b,(ht b).mpr (.inr rfl),hy⟩
  apply (hd p).mpr
  intro q hq
  apply (hv q).mpr
  intro z hz
  rcases (hp q).mp hq with rfl|rfl
  · rcases (hl z).mp hz with rfl|rfl <;> assumption
  · rcases (hr z).mp hz with rfl|rfl <;> assumption

/-- Separate an internal binary relation from a double power set
bounding the codes of its ordered pairs. -/
lemma makeRel (h : ModelsZFC E) {n : ℕ} (a b : ℕ)
    (R : (Fin n → ℕ) → ℕ → ℕ → Prop) (w : Fin n → ℕ)
    (hd : ∀ {β : Type} (g : Fin n → β) (i j : β), ∃ φ : setLanguage.Formula β, ∀ v,
      @Formula.Realize setLanguage ℕ (setStructure E) _ φ v ↔ R (v ∘ g) (v i) (v j)) :
    ∃ f, (∀ p, E p f → ∃ x y, E x a ∧ E y b ∧ IsOrderedPair E p x y) ∧
      ∀ x y, GraphValue E f x y ↔ E x a ∧ E y b ∧ R w x y := by
  obtain ⟨d,hb⟩ := pair_bound h a b
  obtain ⟨f,hf⟩ := separate (n := n+2) h d
    (fun v => ∃ x y, E x (v (0 : Fin (n+2)).succ) ∧ E y (v (0 : Fin (n+1)).succ.succ) ∧ IsOrderedPair E (v 0) x y ∧
      R (fun k : Fin n => v k.succ.succ.succ) x y)
    (Fin.cons a (Fin.cons b w)) (by
      apply dEx
      apply dEx
      apply dAnd
      · apply dMem
      apply dAnd
      · apply dMem
      apply dAnd
      · apply dOp
      exact hd (fun k => Sum.inl (Sum.inl k.succ.succ.succ))
        (Sum.inl (Sum.inr ())) (Sum.inr ()))
  have hr : ∀ p, E p f ↔ E p d ∧ ∃ x y, E x a ∧ E y b ∧ IsOrderedPair E p x y ∧ R w x y := by
    simpa only [Fin.cons_succ, Fin.cons_zero] using hf
  refine ⟨f, ?_, ?_⟩
  · intro p hp
    obtain ⟨_,x,y,hx,hy,ho,_⟩ := (hr p).mp hp
    exact ⟨x,y,hx,hy,ho⟩
  · intro x y
    constructor
    · rintro ⟨p,hp,ho⟩
      obtain ⟨_,t,u,ht,hu,hq,he⟩ := (hr p).mp hp
      obtain ⟨rfl,rfl⟩ := op_inj ho hq
      exact ⟨ht,hu,he⟩
    · rintro ⟨hx,hy,he⟩
      obtain ⟨p,hp⟩ := op_exists h x y
      exact ⟨p,(hr p).mpr ⟨hb x y p hx hy hp,x,y,hx,hy,hp,he⟩,hp⟩

lemma inj_comp (h : ModelsZFC E) {a b c f : ℕ}
    (hf : ∀ x, E x a → ∃! y, E y b ∧ GraphValue E f x y)
    (fi : ∀ x y z, GraphValue E f x z → GraphValue E f y z → x = y)
    (hg : HasInjection E b c) : HasInjection E a c := by
  obtain ⟨g, hg, gi⟩ := hg
  obtain ⟨t,ht,he⟩ := makeRel (n := 3) h a c
    (fun v x z => ∃ y, E y (v 0) ∧ GraphValue E (v 1) x y ∧ GraphValue E (v 2) y z)
    ![b,f,g] (by
      intro β j i k
      apply dEx
      apply dAnd
      · apply dMem
      apply dAnd <;> apply dGraph)
  have eqn : ∀ x z, GraphValue E t x z ↔ E x a ∧ E z c ∧
      ∃ y, E y b ∧ GraphValue E f x y ∧ GraphValue E g y z := he
  refine ⟨t, ⟨ht,?_⟩, ?_⟩
  · intro x hx
    obtain ⟨y,⟨hy,xy⟩,uy⟩ := hf x hx
    obtain ⟨z,⟨hz,yz⟩,uz⟩ := hg.2 y hy
    refine ⟨z,⟨hz,(eqn x z).mpr ⟨hx,hz,y,hy,xy,yz⟩⟩,?_⟩
    rintro z' ⟨hz',xz'⟩
    obtain ⟨_,_,y',hy',xy',yz'⟩ := (eqn _ _).mp xz'
    obtain rfl := uy y' ⟨hy',xy'⟩
    exact uz z' ⟨hz',yz'⟩
  · intro x y z hx hy
    obtain ⟨_,_,i,_,xi,iz⟩ := (eqn _ _).mp hx
    obtain ⟨_,_,j,_,yj,jz⟩ := (eqn _ _).mp hy
    obtain rfl := gi i j z iz jz
    exact fi x y i xi yj

/-- Compose a putative smallness witness with the injection on the original set. -/
lemma big_image (h : ModelsZFC E) {a b f s o : ℕ} (hf : IsFunction E f a b)
    (fi : ∀ x y z, GraphValue E f x z → GraphValue E f y z → x = y)
    (hs : IsSubset E s a) (hl : ¬ HasInjection E s o) :
    ∃ t, IsSubset E t b ∧ ¬ HasInjection E t o ∧
      ∀ y, E y t → ∃ x, E x s ∧ GraphValue E f x y := by
  obtain ⟨t,ht⟩ := imageSet h hf hs
  have sub : IsSubset E t b := by
    intro y hy
    obtain ⟨x,_,ey,_⟩ := (ht y).mp hy
    exact ey
  refine ⟨t,sub,?_,?_⟩
  · intro sm
    apply hl
    apply inj_comp h _ fi sm
    intro x hx
    obtain ⟨y,⟨hy,xy⟩,uy⟩ := hf.2 x (hs x hx)
    exact ⟨y,⟨(ht y).mpr ⟨x,hx,hy,xy⟩,xy⟩,fun z hz => uy z ⟨sub z hz.1, hz.2⟩⟩
  · intro y hy
    obtain ⟨x,hx,_,xy⟩ := (ht y).mp hy
    exact ⟨x,hx,xy⟩

lemma choose_index (h : ModelsZFC E) {a u z : ℕ} (ord : IsOrdinal E u)
    (hz : ∀ x, E x a → ∃ i, E i u ∧ GraphValue E z x i) :
    ∃ f, IsFunction E f a u ∧ ∀ x i, GraphValue E f x i → GraphValue E z x i := by
  obtain ⟨f, hf, he⟩ := makeRel (n := 2) h a u
    (fun v x i => GraphValue E (v 0) x i ∧
      ∀ j, E j (v 1) → GraphValue E (v 0) x j → ¬ E j i)
    ![z,u] (by
      intro β g i j
      apply dAnd
      · apply dGraph
      apply dAll
      apply dImp
      · apply dMem
      apply dImp
      · apply dGraph
      apply dNot
      apply dMem)
  have spec : ∀ x i, GraphValue E f x i ↔ E x a ∧ E i u ∧ GraphValue E z x i ∧
      ∀ j, E j u → GraphValue E z x j → ¬ E j i := he
  refine ⟨f,⟨hf,?_⟩,fun x i xi => ((spec x i).mp xi).2.2.1⟩
  intro x hx
  obtain ⟨s,hs⟩ := separate (n := 2) h u
    (fun v => GraphValue E (v 1) (v 2) (v 0)) ![z,x] (by apply dGraph)
  have sub : ∀ j, E j s ↔ E j u ∧ GraphValue E z x j := hs
  obtain ⟨j,hj⟩ := hz x hx
  obtain ⟨i, hi, mi⟩ := h.2.2.2.2.2.2.1 s ⟨j,(sub j).mpr hj⟩
  obtain ⟨iu, iz⟩ := (sub i).mp hi
  refine ⟨i,⟨iu,(spec _ _).mpr ⟨hx,iu,iz,fun k hk ek => mi k ((sub k).mpr ⟨hk,ek⟩)⟩⟩,?_⟩
  rintro k ⟨ku,kf⟩
  obtain ⟨_,_,kz,mk⟩ := (spec _ _).mp kf
  rcases ord.2.2 k i ku iu with e|e|e
  · exact e
  · exact (mi k ((sub k).mpr ⟨ku,kz⟩) e).elim
  · exact (mk i iu iz e).elim

lemma image_small (h : ModelsZFC E) {a u z r : ℕ} (ord : IsOrdinal E u)
    (hz : ∀ x, E x a → ∃ i, E i u ∧ GraphValue E z x i)
    (zi : ∀ x y i, GraphValue E z x i → GraphValue E z y i → x = y)
    (hr : ¬ HasInjection E r u) : ¬ HasInjection E r a := by
  obtain ⟨f,hf,hfz⟩ := choose_index h ord hz
  intro ha
  apply hr
  obtain ⟨g,hg,gi⟩ := ha
  exact inj_comp h hg.2 gi ⟨f, hf, fun x y i p q => zi x y i (hfz _ _ p) (hfz _ _ q)⟩

/-- If the pieces have unbounded union, one piece has no bound on any cone below it. -/
lemma find_cone (h : ModelsZFC E) {o u P : ℕ} (ord : IsOrdinal E u)
    (reg : ∀ a f, HasInjection E a o → IsFunction E f a u →
      ∃ i, E i u ∧ ∀ x y, E x a → GraphValue E f x y → E y i)
    (cov : ∀ i, E i u → ∃ p, E p P ∧ ¬ IsSubset E p i)
    (cc : ∀ D, IsSubset E D P → ∃ A, IsSubset E A D ∧ HasInjection E A o ∧
      ∀ p, E p D → ∃ q t, E q A ∧ E t P ∧ IsSubset E p t ∧ IsSubset E q t) :
    ∃ p, E p P ∧ ∀ q, E q P → IsSubset E p q →
      ∀ i, E i u → ∃ t, E t P ∧ IsSubset E q t ∧ ¬ IsSubset E t i := by
  obtain ⟨z,_,hz⟩ := makeRel (n := 1) h P u
    (fun v p i => ∀ t, E t (v 0) → IsSubset E p t → IsSubset E t i)
    ![P] (by
      intro β g i j
      apply dAll
      apply dImp
      · apply dMem
      apply dImp <;> apply dSub)
  have spec : ∀ p i, GraphValue E z p i ↔ E p P ∧ E i u ∧
      ∀ t, E t P → IsSubset E p t → IsSubset E t i := hz
  obtain ⟨D,hD⟩ := separate (n := 2) h P
    (fun v => ∃ i, E i (v 1) ∧ GraphValue E (v 2) (v 0) i) ![u,z]
    (by apply dEx; apply dAnd; apply dMem; apply dGraph)
  have bad : ∀ p, E p D ↔ E p P ∧ ∃ i, E i u ∧ GraphValue E z p i := hD
  obtain ⟨A,ha,small,hit⟩ := cc D (fun p hp => ((bad p).mp hp).1)
  obtain ⟨f,hf,hfz⟩ := choose_index h ord (fun p hp => ((bad p).mp (ha p hp)).2)
  obtain ⟨j,hj,bound⟩ := reg A f small hf
  obtain ⟨p,hp,jp⟩ := cov j hj
  refine ⟨p,hp,?_⟩
  intro q hq pq i hi
  by_contra no
  have zq : GraphValue E z q i := (spec q i).mpr
    ⟨hq,hi,fun t ht qt => Classical.byContradiction fun nt => no ⟨t,ht,qt,nt⟩⟩
  obtain ⟨a,t,aa,tp,qt,at'⟩ := hit q ((bad q).mpr ⟨hq,i,hi,zq⟩)
  obtain ⟨k,⟨_,ak⟩,_⟩ := hf.2 a aa
  have kj := bound a k aa ak
  have ti := ((spec a k).mp (hfz a k ak)).2.2 t tp at'
  exact jp (fun x hx => ord.2.1 j hj k x kj (ti x (qt x (pq x hx))))

lemma order_cone (h : ModelsZFC E) {o P p : ℕ} (hp : E p P)
    (cc : ∀ D, IsSubset E D P → ∃ A, IsSubset E A D ∧ HasInjection E A o ∧
      ∀ t, E t D → ∃ q r, E q A ∧ E r P ∧ IsSubset E t r ∧ IsSubset E q r) :
    ∃ Q R, (∀ q, E q Q ↔ E q P ∧ IsSubset E p q) ∧
      (∀ x y, GraphValue E R x y ↔ E x Q ∧ E y Q ∧ IsSubset E y x) ∧
      IsPreorderOn E Q R ∧ IsCCC E o Q R := by
  obtain ⟨Q,hQ⟩ := separate (n := 1) h P
    (fun v => IsSubset E (v 1) (v 0)) ![p] (by apply dSub)
  have cone : ∀ q, E q Q ↔ E q P ∧ IsSubset E p q := hQ
  obtain ⟨R,_,hR⟩ := makeRel (n := 0) h Q Q
    (fun _ x y => IsSubset E y x) Fin.elim0 (by intro β g i j; apply dSub)
  have rel : ∀ x y, GraphValue E R x y ↔ E x Q ∧ E y Q ∧ IsSubset E y x := hR
  refine ⟨Q,R,cone,rel,⟨⟨p,(cone p).mpr ⟨hp,sub_refl p⟩⟩,?_,?_⟩,?_⟩
  · exact fun q hq => (rel q q).mpr ⟨hq,hq,sub_refl q⟩
  · intro x y z hx _ hz xy yz
    exact (rel x z).mpr ⟨hx,hz,sub_trans ((rel _ _).mp yz).2.2 ((rel _ _).mp xy).2.2⟩
  · intro D hd ant
    obtain ⟨A,ha,sm,hit⟩ := cc D (fun t ht => ((cone t).mp (hd t ht)).1)
    have eq : D = A := by
      apply h.1
      intro t
      refine ⟨fun ht => ?_,ha t⟩
      obtain ⟨q,r,hq,hr,tr,qr⟩ := hit t ht
      have tq := hd t ht
      have qq := hd q (ha q hq)
      have rq := (cone r).mpr ⟨hr,sub_trans ((cone t).mp tq).2 tr⟩
      have e : t = q := Classical.byContradiction fun ne =>
        ant t q ht (ha q hq) ne ⟨r,rq,(rel r t).mpr ⟨rq,tq,tr⟩,(rel r q).mpr ⟨rq,qq,qr⟩⟩
      exact e.symm ▸ hq
    rw [eq]
    exact sm

/-- One dense set for each requested lower bound. Equal dense sets need only
one index, and the least such index is available inside the model. -/
lemma dense_family (h : ModelsZFC E) {u r : ℕ} (ord : IsOrdinal E u)
    (hr : ¬ HasInjection E r u) (Q : ℕ) :
    ∃ F, (¬ HasInjection E r F) ∧
      ∀ D, E D F ↔ ∃ i, E i u ∧ ∀ t, E t D ↔ E t Q ∧ ¬ IsSubset E t i := by
  have get : ∀ i : ℕ, ∃! D, ∀ t, E t D ↔ E t Q ∧ ¬ IsSubset E t i := by
    intro i
    obtain ⟨D,hD⟩ := separate (n := 1) h Q (fun v => ¬ IsSubset E (v 0) (v 1))
      ![i] (by apply dNot; apply dSub)
    have eq : ∀ t, E t D ↔ E t Q ∧ ¬ IsSubset E t i := hD
    exact ⟨D,eq,fun S hS => h.1 S D (fun t => (hS t).trans (eq t).symm)⟩
  obtain ⟨F,hF⟩ := replaceSet (n := 1) h u
    (fun v => ∀ t, E t (v 1) ↔ E t (v 2) ∧ ¬ IsSubset E t (v 0)) ![Q]
    (by
      apply dAll
      apply dIff
      · apply dMem
      apply dAnd
      · apply dMem
      apply dNot
      apply dSub)
    (fun i _ => get i)
  have mem : ∀ D, E D F ↔ ∃ i, E i u ∧ ∀ t, E t D ↔ E t Q ∧ ¬ IsSubset E t i := hF
  obtain ⟨z,_,hz⟩ := makeRel (n := 1) h F u
    (fun v D i => ∀ t, E t D ↔ E t (v 0) ∧ ¬ IsSubset E t i) ![Q]
    (by
      intro β g i j
      apply dAll
      apply dIff
      · apply dMem
      apply dAnd
      · apply dMem
      apply dNot
      apply dSub)
  have spec : ∀ D i, GraphValue E z D i ↔ E D F ∧ E i u ∧
      ∀ t, E t D ↔ E t Q ∧ ¬ IsSubset E t i := hz
  refine ⟨F,image_small (z := z) h ord ?_ ?_ hr,mem⟩
  · intro D hD
    obtain ⟨i,hi,eq⟩ := (mem D).mp hD
    exact ⟨i,hi,(spec D i).mpr ⟨hD,hi,eq⟩⟩
  · intro D S i d s
    exact (get i).unique ((spec D i).mp d).2.2 ((spec S i).mp s).2.2

lemma countable_bounded (h : ModelsZFC E) {o u : ℕ}
    (reg : ∀ a f, HasInjection E a o → IsFunction E f a u →
      ∃ i, E i u ∧ ∀ x y, E x a → GraphValue E f x y → E y i)
    {s : ℕ} (su : IsSubset E s u) (sm : HasInjection E s o) :
    ∃ i, E i u ∧ IsSubset E s i := by
  obtain ⟨f,hf,he⟩ := makeRel (n := 0) h s u (fun _ x y => x = y) Fin.elim0
    (by intro β g i j; apply dEq)
  have idval (x : ℕ) (hx : E x s) : GraphValue E f x x := (he x x).mpr ⟨hx,su x hx,rfl⟩
  have fn : IsFunction E f s u :=
    ⟨hf, fun x hx => ⟨x,⟨su x hx,idval x hx⟩, fun y hy => (((he x y).mp hy.2).2.2).symm⟩⟩
  obtain ⟨i,hi,hi'⟩ := reg s f sm fn
  exact ⟨i,hi,fun x hx => hi' x x hx (idval x hx)⟩

/-- Internal form of the precalibre argument, for a family ordered by
reverse inclusion. Only a countable compatibility cover for each subfamily
and the union of the pieces are needed. -/
lemma centered (h : ModelsZFC E) {o u r P : ℕ} (ord : IsOrdinal E u)
    (reg : ∀ a f, HasInjection E a o → IsFunction E f a u →
      ∃ i, E i u ∧ ∀ x y, E x a → GraphValue E f x y → E y i)
    (hr : ¬ HasInjection E r u) (ma : ModelsMA E o r)
    (inside : ∀ p, E p P → IsSubset E p u)
    (cov : ∀ i, E i u → ∃ p, E p P ∧ ¬ IsSubset E p i)
    (cc : ∀ D, IsSubset E D P → ∃ A, IsSubset E A D ∧ HasInjection E A o ∧
      ∀ p, E p D → ∃ q t, E q A ∧ E t P ∧ IsSubset E p t ∧ IsSubset E q t) :
    ∃ s, IsSubset E s u ∧ ¬ HasInjection E s o ∧
      ∀ i j, E i s → E j s → ∃ t, E t P ∧ E i t ∧ E j t := by
  obtain ⟨p,hp,unb⟩ := find_cone h ord reg cov cc
  obtain ⟨Q,R,cone,rel,pre,ccc⟩ := order_cone h hp cc
  obtain ⟨F,small,mem⟩ := dense_family h ord hr Q
  have dense : ∀ D, E D F → IsDenseBelow E Q R D := by
    intro D hd
    obtain ⟨i,hi,eq⟩ := (mem D).mp hd
    refine ⟨fun t ht => ((eq t).mp ht).1, ?_⟩
    intro q hq
    obtain ⟨qp,pq⟩ := (cone q).mp hq
    obtain ⟨t,ht,qt,large⟩ := unb q qp pq i hi
    have tq := (cone t).mpr ⟨ht,sub_trans pq qt⟩
    exact ⟨t,(eq t).mpr ⟨tq,large⟩,(rel t q).mpr ⟨tq,hq,qt⟩⟩
  obtain ⟨G,hg,hit⟩ := ma Q R pre ccc F dense small
  obtain ⟨s,hs⟩ := h.2.2.2.1 G
  have gp : IsSubset E G P := fun t ht => ((cone t).mp (hg.1 t ht)).1
  have su : IsSubset E s u := by
    intro i hi
    obtain ⟨t,ht,it⟩ := (hs i).mp hi
    exact inside t (gp t ht) i it
  refine ⟨s,su,?_,?_⟩
  · intro sm
    obtain ⟨i,hi,si⟩ := countable_bounded h reg su sm
    obtain ⟨D,hD⟩ := separate (n := 1) h Q (fun v => ¬ IsSubset E (v 0) (v 1))
      ![i] (by apply dNot; apply dSub)
    have eq : ∀ t, E t D ↔ E t Q ∧ ¬ IsSubset E t i := hD
    obtain ⟨t,td,tg⟩ := hit D ((mem D).mpr ⟨i,hi,eq⟩)
    exact ((eq t).mp td).2 (fun x hx => si x ((hs x).mpr ⟨t,tg,hx⟩))
  · intro i j hi hj
    obtain ⟨a,ag,ia⟩ := (hs i).mp hi
    obtain ⟨b,bg,jb⟩ := (hs j).mp hj
    obtain ⟨t,tg,ta,tb⟩ := hg.2.2.2 a b ag bg
    exact ⟨t,gp t tg,((rel t a).mp ta).2.2 i ia,((rel t b).mp tb).2.2 j jb⟩

-- The alternative argument for a thin row or column family.
lemma subset_injection (h : ModelsZFC E) {x y : ℕ} (xy : IsSubset E x y) :
    HasInjection E x y := by
  obtain ⟨f,hf,he⟩ := makeRel (n := 0) h x y (fun _ a b => a = b) Fin.elim0
    (by intro β g i j; apply dEq)
  refine ⟨f, ⟨hf,?_⟩, ?_⟩
  · intro a ha
    exact ⟨a, ⟨xy a ha,(he a a).mpr ⟨ha,xy a ha,rfl⟩⟩,
      fun b hb => (((he a b).mp hb.2).2.2).symm⟩
  · intro i j k ik jk
    exact (((he i k).mp ik).2.2 : i = k).trans (((he j k).mp jk).2.2 : j = k).symm

lemma dColor (b : Prop) (i j k : α) :
    ∃ φ : setLanguage.Formula α, ∀ v, @Formula.Realize setLanguage ℕ (setStructure E) α φ v ↔
      (GraphValue E (v i) (v j) (v k) ↔ b) := by
  by_cases hb : b
  · simp only [hb, iff_true]
    apply dGraph
  · simp only [hb, iff_false]
    apply dNot
    apply dGraph

/-- Unless a large constant strip already exists, arbitrarily high hits
of each color in any unbounded column set occur along some row in A. -/
lemma frequent (h : ModelsZFC E) {o u k A B C : ℕ}
    (ou : IsSubset E o u) (ord : IsOrdinal E k)
    (reg : ∀ a f, HasInjection E a u → IsFunction E f a k →
      ∃ i, E i k ∧ ∀ x y, E x a → GraphValue E f x y → E y i)
    (small : HasInjection E A u) (bk : IsSubset E B k)
    (high : ∀ i, E i k → ¬ IsSubset E B i)
    (mixed : ∀ T, IsSubset E T B → ¬ HasInjection E T o → ∀ b : Prop,
      ¬ (∀ x y, E x A → E y T → (GraphValue E C x y ↔ b)))
    (b : Prop) :
    ∃ x, E x A ∧ ∀ i, E i k → ∃ y, E y B ∧ ¬ E y i ∧ (GraphValue E C x y ↔ b) := by
  by_contra bad
  obtain ⟨z,_,hz⟩ := makeRel (n := 2) h A k
    (fun v x i => ∀ y, E y (v 0) → (GraphValue E (v 1) x y ↔ b) → E y i)
    ![B,C] (by
      intro β g i j
      apply dAll
      apply dImp
      · apply dMem
      apply dImp
      · apply dColor
      apply dMem)
  have spec : ∀ x i, GraphValue E z x i ↔ E x A ∧ E i k ∧
      ∀ y, E y B → (GraphValue E C x y ↔ b) → E y i := hz
  have tot : ∀ x, E x A → ∃ i, E i k ∧ GraphValue E z x i := by
    intro x hx
    by_contra miss
    apply bad
    refine ⟨x,hx,?_⟩
    intro i hi
    by_contra no
    exact miss ⟨i,hi,(spec x i).mpr ⟨hx,hi,fun y hy val =>
      Classical.byContradiction fun out => no ⟨y,hy,out,val⟩⟩⟩
  obtain ⟨f,hf,sub⟩ := choose_index h ord tot
  obtain ⟨j,hj,uniform⟩ := reg A f small hf
  obtain ⟨T,hT⟩ := separate (n := 1) h B (fun v => ¬ E (v 0) (v 1)) ![j]
    (by apply dNot; apply dMem)
  have tailB : ∀ y, E y T ↔ E y B ∧ ¬ E y j := hT
  have tb : IsSubset E T B := fun y hy => ((tailB y).mp hy).1
  have big : ¬ HasInjection E T o := by
    rintro ⟨g,hg,gi⟩
    obtain ⟨l,hl,tl⟩ := countable_bounded h reg (sub_trans tb bk)
      (inj_comp h hg.2 gi (subset_injection h ou))
    rcases ord.2.2 j l hj hl with e|e|e
    · subst l
      apply high j hj
      exact fun y hy => Classical.byContradiction fun ny => ny (tl y ((tailB y).mpr ⟨hy,ny⟩))
    · apply high l hl
      intro y hy
      by_cases yj : E y j
      · exact ord.2.1 l hl j y e yj
      exact tl y ((tailB y).mpr ⟨hy,yj⟩)
    · apply high j hj
      intro y hy
      by_contra ny
      exact ny (ord.2.1 j hj l y e (tl y ((tailB y).mpr ⟨hy,ny⟩)))
  apply mixed T tb big (¬ b)
  intro x y hx hy
  obtain ⟨i,⟨_,xi⟩,_⟩ := hf.2 x hx
  have diff : ¬ (GraphValue E C x y ↔ b) := by
    intro val
    have yi := ((spec x i).mp (sub _ _ xi)).2.2 y (tb y hy) val
    exact ((tailB y).mp hy).2 (ord.2.1 j hj i y (uniform x i hx xi) yi)
  tauto

/-- The usual consistency problem for MA and failure of CH, with the
regularity of both successor cardinals made explicit for internal functions. -/
def H1 : Prop :=
  ∃ (E : OMA.S_mo_396891_c2.Membership) (o u k r : ℕ),
    ModelsZFC E ∧ IsOmega E o ∧ IsNextCardinal E o u ∧ IsNextCardinal E u k ∧
    (∀ x, E x r ↔ IsSubset E x o) ∧ ¬ HasInjection E r u ∧ ModelsMA E o r ∧
    (∀ a f, HasInjection E a o → IsFunction E f a u →
      ∃ i, E i u ∧ ∀ x y, E x a → GraphValue E f x y → E y i) ∧
    (∀ a f, HasInjection E a u → IsFunction E f a k →
      ∃ i, E i k ∧ ∀ x y, E x a → GraphValue E f x y → E y i)

/-- A local matching problem in ZFC, without a forcing axiom. For a matrix
mixing both ways, find two injections and a family of index sets. The pieces
may be finite. Their union must be unbounded, and for each subfamily a
countable selection must meet every member up to joint extension. -/
def H2 : Prop :=
  ∀ (E : OMA.S_mo_396891_c2.Membership) (o u k C : ℕ),
    ModelsZFC E → IsOmega E o → IsNextCardinal E o u → IsNextCardinal E u k →
    (∀ A B, IsSubset E A k → ¬ HasInjection E A o → HasInjection E A u →
      IsSubset E B k → (∀ i, E i k → ¬ IsSubset E B i) → ∀ b : Prop,
      (∃ x, E x A ∧ ∀ i, E i k → ∃ y, E y B ∧ ¬ E y i ∧ (GraphValue E C x y ↔ b)) ∧
      (∃ y, E y A ∧ ∀ i, E i k → ∃ x, E x B ∧ ¬ E x i ∧ (GraphValue E C x y ↔ b))) →
    ∃ (f g P : ℕ) (b : Prop),
      IsFunction E f u k ∧ (∀ i j x, GraphValue E f i x → GraphValue E f j x → i = j) ∧
      IsFunction E g u k ∧ (∀ i j y, GraphValue E g i y → GraphValue E g j y → i = j) ∧
      (∀ p, E p P → IsSubset E p u) ∧
      (∀ i, E i u → ∃ p, E p P ∧ ¬ IsSubset E p i) ∧
      (∀ D, IsSubset E D P → ∃ A, IsSubset E A D ∧ HasInjection E A o ∧
        ∀ p, E p D → ∃ q t, E q A ∧ E t P ∧ IsSubset E p t ∧ IsSubset E q t) ∧
      ∀ p i j x y, E p P → E i p → E j p → GraphValue E f i x → GraphValue E g j y →
        (GraphValue E C x y ↔ b)

theorem main : H1 → H2 → type_of% @OMA.S_mo_396891_c2.main := by
  rintro ⟨E,o,u,k,r,h,ho,hu,hk,hr,nch,ma,regU,regK⟩ localMatch
  refine ⟨E,h,o,u,k,r,ho,hu,hk,hr,nch,ma,?_⟩
  intro C
  by_contra bad
  have ou : IsSubset E o u := fun x hx => hu.1.1.1 o x hu.2.1 hx
  have mono : ∀ X Y, IsSubset E X k → IsSubset E Y k →
      ¬ HasInjection E X o → ¬ HasInjection E Y o → ∀ b : Prop,
      ¬ (∀ x y, E x X → E y Y → (GraphValue E C x y ↔ b)) := by
    intro X Y xk yk xl yl b val
    apply bad
    refine ⟨X,Y,xk,yk,xl,yl,?_⟩
    by_cases hb : b
    · exact .inl (fun x y hx hy => (val x y hx hy).mpr hb)
    · exact .inr (fun x y hx hy xy => hb ((val x y hx hy).mp xy))
  specialize localMatch E o u k C h ho hu hk
  have mix : ∀ A B, IsSubset E A k → ¬ HasInjection E A o → HasInjection E A u →
      IsSubset E B k → (∀ i, E i k → ¬ IsSubset E B i) → ∀ b : Prop,
      (∃ x, E x A ∧ ∀ i, E i k → ∃ y, E y B ∧ ¬ E y i ∧ (GraphValue E C x y ↔ b)) ∧
      (∃ y, E y A ∧ ∀ i, E i k → ∃ x, E x B ∧ ¬ E x i ∧ (GraphValue E C x y ↔ b)) := by
    intro A B ak big small bk high b
    constructor
    · exact frequent h ou hk.1.1 regK small bk high
        (fun T tb tl => mono A T ak (sub_trans tb bk) big tl) b
    · obtain ⟨R,_,he⟩ := makeRel (n := 1) h k k
        (fun v y x => GraphValue E (v 0) x y) ![C] (by intro β g i j; apply dGraph)
      have flip : ∀ y x, E y A → E x B → (GraphValue E R y x ↔ GraphValue E C x y) :=
        fun y x hy hx => ⟨fun e => ((he y x).mp e).2.2,
          fun e => (he y x).mpr ⟨ak y hy,bk x hx,e⟩⟩
      have no : ∀ T, IsSubset E T B → ¬ HasInjection E T o → ∀ d : Prop,
          ¬ (∀ y x, E y A → E x T → (GraphValue E R y x ↔ d)) := by
        intro T tb tl d v
        apply mono T A (sub_trans tb bk) ak tl big d
        exact fun x y hx hy => (flip y x hy (tb x hx)).symm.trans (v y x hy hx)
      obtain ⟨y,hy,good⟩ := frequent h ou hk.1.1 regK small bk high no b
      refine ⟨y,hy,?_⟩
      intro i hi
      obtain ⟨x,hx,out,v⟩ := good i hi
      exact ⟨x,hx,out,(flip y x hy hx).symm.trans v⟩
  obtain ⟨f,g,P,b,hf,fi,hg,gi,inside,cov,cc,pattern⟩ := localMatch mix
  obtain ⟨s,su,sl,pair⟩ := centered h hu.1.1 regU nch ma inside cov cc
  obtain ⟨X,xk,xl,left⟩ := big_image h hf fi su sl
  obtain ⟨Y,yk,yl,right⟩ := big_image h hg gi su sl
  apply mono X Y xk yk xl yl b
  intro x y hx hy
  obtain ⟨i,hi,ix⟩ := left x hx
  obtain ⟨j,hj,jy⟩ := right y hy
  obtain ⟨t,ht,it,jt⟩ := pair i j hi hj
  exact pattern t i j x y ht it jt ix jy

end OMA.R_mo_396891_c2_R1
