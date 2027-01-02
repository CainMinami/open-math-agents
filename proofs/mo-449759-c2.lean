import OMAStatements.S_mo_449759_c2

namespace OMA.S_mo_449759_c2

noncomputable section

private theorem diam : ∀ i j : Idx, dist2 i j = 36 →
    (i = 1 ∧ j = 6) ∨ (i = 6 ∧ j = 1) := by decide +kernel

private theorem third : ∀ k : Idx, dist2 1 k = 7 → dist2 6 k = 13 → k = 3 := by
  decide +kernel

private theorem rev : ∀ k : Idx, dist2 6 k = 7 → dist2 1 k = 13 → False := by
  decide +kernel

private theorem len (a : Hat) (i j : Idx) :
    sq (corner a i - corner a j) = (dist2 i j : ℝ) := by
  simp only [corner, add_sub_add_left_eq_sub, a.rigid]

private theorem matched {a b : Hat} {d : V} {i j k l : Idx}
    (h : corner b i = d + corner a k) (h' : corner b j = d + corner a l) :
    dist2 i j = dist2 k l := by
  have e := len b i j
  rw [h, h', add_sub_add_left_eq_sub, len] at e
  exact_mod_cast e.symm

private theorem recover {a b : Hat}
    (h₁ : corner b 1 = corner a 1) (h₆ : corner b 6 = corner a 6)
    (h₃ : corner b 3 = corner a 3) : a = b := by
  have h : a.o = b.o ∧ a.u = b.u ∧ a.v = b.v := by
    simp only [corner, offset, show vertex 1 = (-1,-1) by rfl, show vertex 6 = (5,-1) by rfl, show vertex 3 = (2,-2) by rfl, Prod.ext_iff,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at h₁ h₆ h₃ ⊢
    norm_num [zsmul_eq_mul] at h₁ h₆ h₃
    rcases h₁ with ⟨h₁, h₁'⟩
    rcases h₆ with ⟨h₆, h₆'⟩
    rcases h₃ with ⟨h₃, h₃'⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩
  cases a
  cases b
  simp_all only

private theorem corner_move (d : V) (a : Hat) (i : Idx) :
    corner (move d a) i = d + corner a i := by simp [corner, move, add_assoc]

private theorem detect (d : V) (a b : Hat) : probes d a b ↔ move d a = b := by
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩
    have ij : dist2 i j = 36 := (matched hi hj).trans (by decide)
    have ik : dist2 i k = 7 := (matched hi hk).trans (by decide)
    have jk : dist2 j k = 13 := (matched hj hk).trans (by decide)
    rcases diam i j ij with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · obtain rfl := third k ik jk
      apply recover <;> rw [corner_move] <;> assumption
    · exact (rev k ik jk).elim
  · rintro rfl
    exact ⟨⟨1, corner_move d a _⟩, ⟨6, corner_move d a _⟩, ⟨3, corner_move d a _⟩⟩

private theorem moved (d e : V) (a : Hat) :
    move d (move e a) = move (d + e) a := by simp [move, add_assoc]

private theorem stationary (a : Hat) : move 0 a = a := by simp [move]

private theorem uniqueShift {d e : V} {a : Hat} (h : move d a = move e a) :
    d = e := add_right_cancel (show d + a.o = e + a.o from congrArg Hat.o h)

private def act (T : Set Hat) (p : Patch) : Rel := fun s t =>
  s.2 = t.2 ∧ ∃ d, move d p.src = s.1 ∧ move d p.dst = t.1 ∧
    ∀ x ∈ p.tiles, available T s.2 (move d x)

private theorem invariant (T : Set Hat) (p : Patch) (e : V) :
    act T (translate e p) = act T p := by
  funext s t
  apply propext
  simp only [act, translate, Set.forall_mem_image, moved]
  constructor
  · rintro ⟨h,d,h'⟩
    exact ⟨h,d+e,h'⟩
  · rintro ⟨h,d,h'⟩
    exact ⟨h,d-e, by rwa [sub_add_cancel]⟩

private theorem two (T : Set Hat) (x y : Hat) :
    act T ⟨x,y,{x,y}⟩ = step T x y := by
  funext s t
  apply propext
  simp only [act, step, detect, Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq]
  constructor
  · rintro ⟨h,d,hx,hy,h₁,h₂⟩
    rw [hx] at h₁
    rw [hy] at h₂
    exact ⟨h,h₁,h₂,d,hx,hy⟩
  · rintro ⟨h,h₁,h₂,d,hx,hy⟩
    exact ⟨h,d,hx,hy,by rwa [hx],by rwa [hy]⟩

private theorem partialMap (T : Set Hat) (p : Patch) (s t u : Board)
    (ht : act T p s t) (hu : act T p s u) : t = u := by
  obtain ⟨h,d,hd,ht,_⟩ := ht
  obtain ⟨h',e,he,hu,_⟩ := hu
  obtain rfl := uniqueShift (hd.trans he.symm)
  exact Prod.ext (ht.symm.trans hu) (h.symm.trans h')

private theorem reverseAct (T : Set Hat) (p : Patch) :
    act T ⟨p.dst,p.src,p.tiles⟩ = fun s t => act T p t s := by
  funext s t
  apply propext
  constructor <;> rintro ⟨h,d,hx,hy,h'⟩ <;> exact ⟨h.symm,d,hy,hx,by rwa [← h]⟩


private theorem here {T : Set Hat} {p : Patch} (hp : legal T p) (h : Option Hat)
    (ok : ∀ a ∈ p.tiles, h ≠ some a) : act T p (p.src,h) (p.dst,h) :=
  ⟨rfl,0,stationary _,stationary _,fun a ha => by
    rw [stationary]; exact ⟨hp.2.1 ha,ok a ha⟩⟩

private theorem nonzero {T : Set Hat} {p : Patch} (hp : legal T p) : act T p ≠ zero := by
  intro e
  have h := here hp none (by simp)
  rw [e] at h
  exact h

/-- Deleting one tile at a time recovers the entire support, even for a
disconnected patch. The input fixes the translation uniquely. -/
private theorem kernelAct {T : Set Hat} {p q : Patch} (hq : legal T q) :
    act T p = act T q ↔ ∃ d, translate d p = q := by
  constructor
  · intro h
    have hq' := here hq none (by simp)
    rw [← h] at hq'
    obtain ⟨_,d,hs,ht,ok₀⟩ := hq'
    change move d p.src = q.src at hs
    change move d p.dst = q.dst at ht
    have support : move d '' p.tiles = q.tiles := by
      ext x
      constructor
      · rintro ⟨a,ha,rfl⟩
        by_contra hn
        have h' := here hq (some (move d a)) (by
          intro b hb eq
          exact hn ((Option.some.inj eq).symm ▸ hb))
        rw [← h] at h'
        obtain ⟨_,e,he,_,ok⟩ := h'
        obtain rfl := uniqueShift (hs.trans he.symm)
        exact (ok a ha).2 rfl
      · intro hx
        by_contra hn
        have h' : act T p (q.src,some x) (q.dst,some x) := by
          refine ⟨rfl,d,hs,ht,fun a ha => ⟨?_,?_⟩⟩
          · exact (ok₀ a ha).1
          · intro eq
            exact hn ⟨a,ha,(Option.some.inj eq).symm⟩
        rw [h] at h'
        obtain ⟨_,e,he,_,ok⟩ := h'
        have he' : e = 0 := uniqueShift (he.trans (stationary q.src).symm)
        subst e
        exact (ok x hx).2 (congrArg some (stationary x).symm)
    refine ⟨d, ?_⟩
    cases q
    unfold translate
    rw [hs, ht, support]
  · rintro ⟨d,rfl⟩
    exact (invariant T p d).symm

private theorem combine (T : Set Hat) (p q : Patch) (h : p.src = q.dst) :
    mul (act T p) (act T q) = act T ⟨q.src,p.dst,p.tiles ∪ q.tiles⟩ := by
  funext s t
  apply propext
  constructor
  · rintro ⟨m,⟨h₁,e,hs,hm,hq⟩,h₂,d,hm',ht,hp⟩
    rw [h] at hm'
    obtain rfl := uniqueShift (hm.trans hm'.symm)
    refine ⟨h₁.trans h₂,e,hs,ht,?_⟩
    intro a ha
    rcases ha with ha|ha
    · rw [h₁]; exact hp a ha
    · exact hq a ha
  · rintro ⟨h₀,d,hs,ht,ok⟩
    refine ⟨(move d q.dst,s.2), ⟨rfl,d,hs,rfl,fun a ha => ok a (.inr ha)⟩,
      h₀,d,?_,ht,fun a ha => ok a (.inl ha)⟩
    exact congrArg (move d) h


private theorem success {T : Set Hat} {p q : Patch} (hp : legal T p) (hq : legal T q)
    (d e : V) (h : align T p q d e) :
    legal T (glue p q d e) ∧ mul (act T p) (act T q) = act T (glue p q d e) := by
  refine ⟨⟨(hp.1.image _).union (hq.1.image _),Set.union_subset h.1 h.2.1,
    .inr ⟨q.src,hq.2.2.1,rfl⟩,.inl ⟨p.dst,hp.2.2.2,rfl⟩⟩,?_⟩
  rw [← invariant T p d, ← invariant T q e]
  exact combine T (translate d p) (translate e q) h.2.2

private theorem failure {T : Set Hat} {p q : Patch} (hp : legal T p) (hq : legal T q) :
    mul (act T p) (act T q) = zero ↔ ¬ ∃ d e, align T p q d e := by
  constructor
  · rintro h ⟨d,e,he⟩
    obtain ⟨hl,hm⟩ := success hp hq d e he
    exact nonzero hl (hm.symm.trans h)
  · intro h
    funext s t
    apply propext
    refine iff_false_intro ?_
    rintro ⟨m,⟨_,e,_,hm,oq⟩,_,d,hm',_,op⟩
    apply h
    refine ⟨d,e,?_,?_,hm'.trans hm.symm⟩
    · rintro _ ⟨a,ha,rfl⟩
      exact (op a ha).1
    · rintro _ ⟨a,ha,rfl⟩
      exact (oq a ha).1

private theorem generate {T : Set Hat} {p : Patch} (hp : legal T p) :
    Generated T (act T p) := by
  obtain ⟨hfin,hsub,hs,ht⟩ := hp
  have edge (x y : Hat) (hx : x ∈ T) (hy : y ∈ T) :
      Generated T (act T ⟨x,y,{x,y}⟩) := by
    rw [two]
    exact .edge _ _ hx hy
  have aux (S : Set Hat) (hf : S.Finite) (hS : S ⊆ T) :
      Generated T (act T ⟨p.src,p.dst,insert p.src (insert p.dst S)⟩) := by
    induction S, hf using Set.Finite.induction_on with
    | empty => simpa using edge _ _ (hsub hs) (hsub ht)
    | @insert a S _ _ ih =>
      have ha := hS (Set.mem_insert a S)
      have loop := Generated.prod (edge a p.dst ha (hsub ht)) (edge p.dst a (hsub ht) ha)
      rw [combine _ _ _ rfl] at loop
      have g := Generated.prod loop (ih (Set.Subset.trans (Set.subset_insert _ _) hS))
      rw [combine _ _ _ rfl] at g
      dsimp only at g
      have eq : ({a,p.dst} : Set Hat) ∪ {p.dst,a} ∪ insert p.src (insert p.dst S) =
          insert p.src (insert p.dst (insert a S)) := by
        ext x
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rwa [eq] at g
  have g := aux _ hfin hsub
  rw [Set.insert_eq_of_mem ht, Set.insert_eq_of_mem hs] at g
  exact g

private theorem rangeAct (T : Set Hat) (r : Rel) :
    Generated T r ↔ r = zero ∨ ∃ p, legal T p ∧ act T p = r := by
  constructor
  · intro h
    induction h with
    | null => exact .inl rfl
    | edge x y hx hy =>
      exact .inr ⟨⟨x,y,{x,y}⟩,⟨(Set.finite_singleton y).insert x,
        by simp [Set.insert_subset_iff,hx,hy], by simp, by simp⟩, two T x y⟩
    | @prod r l _ _ ir il =>
      rcases ir with rfl | ⟨p,hp,rfl⟩
      · left; funext s t; simp [mul, zero]
      rcases il with rfl | ⟨q,hq,rfl⟩
      · left; funext s t; simp [mul, zero]
      by_cases h : ∃ d e, align T p q d e
      · obtain ⟨d,e,h⟩ := h
        obtain ⟨hl,he⟩ := success hp hq d e h
        exact .inr ⟨_, hl, he.symm⟩
      · exact .inl ((failure hp hq).mpr h)
  · rintro (rfl | ⟨p,hp,rfl⟩)
    · exact .null
    · exact generate hp


private theorem infiniteBoard {T : Set Hat} (h : Tiling T) : T.Infinite := by
  intro hf
  let f : Hat × Idx → ℝ := fun ai => (corner ai.1 ai.2).1
  obtain ⟨M,hM⟩ := ((hf.prod (Set.finite_univ (α := Idx))).image f).bddAbove
  obtain ⟨a,ha,i,j,k,_,hz⟩ := h.1 (M+1,0)
  have hb (l : Idx) : (corner a l).1 ≤ M :=
    hM (Set.mem_image_of_mem f (show (a,l) ∈ T ×ˢ (Set.univ : Set Idx) from ⟨ha,trivial⟩))
  have hc : Convex ℝ {z : V | z.1 ≤ M} := by
    intro x hx y hy r s hr hs hrs
    change x.1 ≤ M at hx
    change y.1 ≤ M at hy
    change r*x.1 + s*y.1 ≤ M
    calc
      _ ≤ r*M + s*M := add_le_add (mul_le_mul_of_nonneg_left hx hr) (mul_le_mul_of_nonneg_left hy hs)
      _ = M := by rw [← add_mul, hrs, one_mul]
  have bound : ({corner a i,corner a j,corner a k} : Set V) ⊆ {z | z.1 ≤ M} := by
    rintro z (rfl | rfl | h')
    · exact hb _
    · exact hb _
    · rw [Set.mem_singleton_iff.mp h']; exact hb _
  have bad : M+1 ≤ M := convexHull_min bound hc hz
  linarith

private theorem stepLegal {T : Set Hat} {x y : Hat} (hx : x ∈ T) (hy : y ∈ T) :
    legal T ⟨x,y,{x,y}⟩ :=
  ⟨(Set.finite_singleton y).insert x, by simp [Set.insert_subset_iff,hx,hy], by simp, by simp⟩

private theorem stepExists {T : Set Hat} {x y : Hat} (hx : x ∈ T) (hy : y ∈ T) :
    step T x y (x,none) (y,none) := by
  rw [← two]
  exact here (stepLegal hx hy) none (by simp)

private theorem stepNe {T : Set Hat} {x y : Hat} (hx : x ∈ T) (hy : y ∈ T) :
    step T x y ≠ zero := by
  rw [← two]
  exact nonzero (stepLegal hx hy)

private theorem stepFactor {T : Set Hat} {x y : Hat} (hx : x ∈ T) (hy : y ∈ T)
    {r l : Rel} (hr : Generated T r) (hl : Generated T l) (eq : mul r l = step T x y) :
    r = step T x y ∨ l = step T x y := by
  rcases (rangeAct T r).mp hr with rfl | ⟨p,hp,rfl⟩
  · exact False.elim (stepNe hx hy (eq.symm.trans (by funext s t; simp [mul,zero])))
  rcases (rangeAct T l).mp hl with rfl | ⟨q,hq,rfl⟩
  · exact False.elim (stepNe hx hy (eq.symm.trans (by funext s t; simp [mul,zero])))
  have hex : ∃ d e, align T p q d e := by
    by_contra hn
    exact stepNe hx hy (eq.symm.trans ((failure hp hq).mpr hn))
  obtain ⟨d,e,h⟩ := hex
  have hact := (success hp hq d e h).2.symm.trans (eq.trans (two T x y).symm)
  obtain ⟨w,hw⟩ := (kernelAct (stepLegal hx hy)).mp hact
  let A := translate w (translate d p)
  let B := translate w (translate e q)
  have hs : B.src = x := congrArg Patch.src hw
  have ht : A.dst = y := congrArg Patch.dst hw
  have hm : A.src = B.dst := congrArg (move w) h.2.2
  have hu : A.tiles ∪ B.tiles = {x,y} := by
    have he := congrArg Patch.tiles hw
    simp only [translate,glue,Set.image_union] at he
    exact he
  have has : A.src ∈ A.tiles := ⟨_,⟨_,hp.2.2.1,rfl⟩,rfl⟩
  have hat : A.dst ∈ A.tiles := ⟨_,⟨_,hp.2.2.2,rfl⟩,rfl⟩
  have hbs : B.src ∈ B.tiles := ⟨_,⟨_,hq.2.2.1,rfl⟩,rfl⟩
  have hbt : B.dst ∈ B.tiles := ⟨_,⟨_,hq.2.2.2,rfl⟩,rfl⟩
  have full (C : Patch) (cs : C.src = x) (ct : C.dst = y)
      (a : C.src ∈ C.tiles) (b : C.dst ∈ C.tiles) (sub : C.tiles ⊆ {x,y}) :
      act T C = step T x y := by
    rw [cs] at a
    rw [ct] at b
    have htiles := Set.Subset.antisymm sub (by simp [Set.insert_subset_iff,a,b])
    have hc : C = ⟨x,y,{x,y}⟩ := by
      cases C
      exact Patch.mk.injEq _ _ _ _ _ _ |>.mpr ⟨cs,ct,htiles⟩
    rw [hc,two]
  have middle : A.src ∈ ({x,y} : Set Hat) := hu ▸ (show A.src ∈ A.tiles ∪ B.tiles from .inl has)
  rcases middle with hmx|hmy
  · left
    rw [← invariant T p d, ← invariant T (translate d p) w]
    exact full A hmx ht has hat (hu ▸ Set.subset_union_left)
  · right
    rw [← invariant T q e, ← invariant T (translate e q) w]
    exact full B hs (hm.symm.trans (Set.mem_singleton_iff.mp hmy)) hbs hbt
      (hu ▸ Set.subset_union_right)


private theorem essential {T : Set Hat} (h : Tiling T) (G : Set Rel)
    (gen : ∀ r, Word G r ↔ Generated T r) :
    G.Infinite ∧ ∀ x ∈ T, ∀ y ∈ T, step T x y ∈ G := by
  have must (x : Hat) (hx : x ∈ T) (y : Hat) (hy : y ∈ T) : step T x y ∈ G := by
    have aux (r) (hr : Word G r) : r = step T x y → step T x y ∈ G := by
      induction hr with
      | null => exact fun e => (stepNe hx hy e.symm).elim
      | letter hmem => exact fun e => e ▸ hmem
      | prod hr hl ir il =>
        intro e
        exact (stepFactor hx hy ((gen _).mp hr) ((gen _).mp hl) e).elim ir il
    exact aux _ ((gen _).mpr (.edge x y hx hy)) rfl
  refine ⟨?_,must⟩
  obtain ⟨x,hx⟩ := (infiniteBoard h).nonempty
  have inj : Set.InjOn (step T x) T := by
    intro y hy z hz eq
    have h₁ := stepExists hx hy
    have h₂ := stepExists hx hz
    rw [← eq, ← two] at h₂
    rw [← two] at h₁
    exact congrArg Prod.fst (partialMap T _ _ _ _ h₁ h₂)
  exact ((infiniteBoard h).image inj).mono (Set.image_subset_iff.mpr (must x hx))

private theorem printedFailure (r l : Rel) :
    printed r l = zero ↔ mul r l = zero := by
  constructor
  · intro h
    funext s t
    apply propext
    refine iff_false_intro ?_
    rintro ⟨m,hl,hr⟩
    have bad : printed r l s m := ⟨hl,t,hr⟩
    rw [h] at bad
    exact bad
  · intro h
    funext s t
    apply propext
    refine iff_false_intro ?_
    rintro ⟨hl,u,hr⟩
    have bad : mul r l s u := ⟨t,hl,hr⟩
    rw [h] at bad
    exact bad

private theorem printedSuccess {T : Set Hat} {p q : Patch} {d e : V}
    (h : align T p q d e) :
    printed (act T p) (act T q) = act T {glue p q d e with dst := move d p.src} := by
  let pp : Patch := ⟨p.src,p.src,p.tiles⟩
  have eq : printed (act T p) (act T q) = mul (act T pp) (act T q) := by
    funext s t
    apply propext
    constructor
    · rintro ⟨hl,u,_,f,hf,_,ok⟩
      exact ⟨t,hl,rfl,f,hf,hf,ok⟩
    · rintro ⟨m,hl,h₂,f,hm,ht,ok⟩
      have he : m = t := Prod.ext (hm.symm.trans ht) h₂
      subst m
      exact ⟨hl,(move f p.dst,t.2),rfl,f,hm,rfl,ok⟩
  rw [eq, ← invariant T pp d, ← invariant T q e]
  exact combine T (translate d pp) (translate e q) h.2.2

/-- The rightmost step x → y can be followed by its reverse, then by
itself. To detect the different bracketing, block a further step out of y. -/
private theorem nonassoc {T : Set Hat} (h : Tiling T) :
    ∃ r l, Generated T r ∧ Generated T l ∧
      printed (printed r l) r ≠ printed r (printed l r) := by
  obtain ⟨x,hx⟩ := (infiniteBoard h).nonempty
  have other : ∃ y ∈ T, y ≠ x := by
    by_contra! hall
    exact infiniteBoard h ((Set.finite_singleton x).subset (fun y hy => Set.mem_singleton_iff.mpr (hall y hy)))
  obtain ⟨y,hy,hne⟩ := other
  refine ⟨step T x y,step T y x,.edge _ _ hx hy,.edge _ _ hy hx,?_⟩
  have block : ∃ hole : Option Hat, hole ≠ some x ∧ hole ≠ some y ∧
      ∀ d, move d x = y → hole = some (move d y) := by
    by_cases hh : ∃ d, move d x = y
    · obtain ⟨d,hd⟩ := hh
      have hd0 : d ≠ 0 := by
        intro e
        rw [e, stationary] at hd
        exact hne hd.symm
      refine ⟨some (move d y), ?_, ?_, ?_⟩
      · intro he
        have hx' := Option.some.inj he
        rw [← hd, moved] at hx'
        have h2 := uniqueShift (hx'.trans (stationary x).symm)
        apply hd0
        simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h2 ⊢
        constructor <;> linarith [h2.1, h2.2]
      · intro he
        exact hd0 (uniqueShift ((Option.some.inj he).trans (stationary y).symm))
      · intro e he
        rw [uniqueShift (he.trans hd.symm)]
    · exact ⟨none, by simp, by simp, fun d hd => (hh ⟨d,hd⟩).elim⟩
  obtain ⟨hole,h₁,h₂,ban⟩ := block
  have f : step T x y (x,hole) (y,hole) := by
    exact ⟨rfl,⟨hx,h₁⟩,⟨hy,h₂⟩,0,(detect ..).mpr (stationary x),(detect ..).mpr (stationary y)⟩
  have g : step T y x (y,hole) (x,hole) := by
    exact ⟨rfl,⟨hy,h₂⟩,⟨hx,h₁⟩,0,(detect ..).mpr (stationary y),(detect ..).mpr (stationary x)⟩
  intro eq
  have hh : printed (printed (step T x y) (step T y x)) (step T x y) (x,hole) (y,hole) :=
    ⟨f,_,g,_,f⟩
  rw [eq] at hh
  obtain ⟨_,u,_,_,hu,d,ax,ay⟩ := hh
  exact hu.2 ((ban d ((detect ..).mp ax)).trans (congrArg some ((detect ..).mp ay)))

end
end OMA.S_mo_449759_c2

open OMA.S_mo_449759_c2

theorem OMA.solution : type_of% @OMA.S_mo_449759_c2.main := by
  refine ⟨detect, fun T h => ⟨essential h, nonassoc h, act T, rangeAct T, ?_,
    fun p hp => ⟨nonzero hp, reverseAct T p⟩, fun x _ y _ => two T x y,
    fun p q hp hq => ⟨kernelAct hq, failure hp hq, (printedFailure _ _).trans (failure hp hq),
      fun d e he => ⟨(success hp hq d e he).1, (success hp hq d e he).2,
        printedSuccess he⟩⟩⟩⟩
  intro r hr
  rcases (rangeAct T r).mp hr with rfl | ⟨p,_,rfl⟩
  · exact fun _ _ _ h => False.elim h
  · exact partialMap T p
