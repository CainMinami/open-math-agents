import OMAStatements.S_mo_466584_c2

namespace OMA.S_mo_466584_c2
variable {X : Type} {V W : Set X} {A B : Family X}

private def Supported (V : Set X) (A : Family X) : Prop :=
  ∀ ⦃s⦄, s ∈ A → ∀ ⦃l : X × Bool⦄, l ∈ s → l.1 ∈ V

private def Oriented (A : Family X) : Prop :=
  ∃ w : X → Bool, ∀ s ∈ A, ∀ l ∈ s, w l.1 = l.2

private def Anti (A : Family X) : Prop :=
  ∀ ⦃s t⦄, s ∈ A → t ∈ A → s ⊆ t → s = t

private def Flag (A : Family X) : Prop :=
  ∀ s, (∀ x ∈ s, ∀ y ∈ s, edge A x y) → ∃ t ∈ A, s ⊆ t

private structure Valid (V : Set X) (A : Family X) : Prop where
  supp : Supported V A
  orient : Oriented A
  anti : Anti A
  inhabited : A.Nonempty
  live : ∀ s ∈ A, s.Nonempty
  flag : Flag A

private theorem splitMem (_a : Supported V A) (b : Supported W B) (d : Disjoint V W)
    {s t : Set (X × Bool)} (_hs : s ∈ A) (ht : t ∈ B)
    {x : X × Bool} (h : x ∈ s ∪ t) (hx : x.1 ∈ V) : x ∈ s :=
  h.elim id fun k => False.elim (Set.disjoint_left.mp d hx (b ht k))

private theorem restrictEdge (a : Supported V A) (b : Supported W B) (d : Disjoint V W)
    {x y : X × Bool} (hx : x.1 ∈ V) (hy : y.1 ∈ V)
    (h : edge (joinTerms A B) x y) : edge A x y := by
  obtain ⟨_, ⟨s, hs, t, ht, rfl⟩, h₁, h₂⟩ := h
  exact ⟨s, hs, splitMem a b d hs ht h₁ hx, splitMem a b d hs ht h₂ hy⟩

private theorem swapJoin (A B : Family X) : joinTerms A B ⊆ joinTerms B A := by
  rintro _ ⟨s, hs, t, ht, rfl⟩
  exact ⟨t, ht, s, hs, Set.union_comm s t⟩

private theorem flagPart (a : Valid V A) (b : Valid W B) (d : Disjoint V W)
    (s : Set (X × Bool)) (h : ∀ x ∈ s, ∀ y ∈ s, edge (joinTerms A B) x y) :
    ∃ t ∈ A, ∀ x ∈ s, x.1 ∈ V → x ∈ t := by
  obtain ⟨t, ht, sub⟩ := a.flag {x | x ∈ s ∧ x.1 ∈ V} (by
    intro x hx y hy
    exact restrictEdge a.supp b.supp d hx.2 hy.2 (h x hx.1 y hy.1))
  exact ⟨t, ht, fun _ hx hv => sub ⟨hx, hv⟩⟩

private theorem unionPart (a : Valid V A) (b : Valid W B) (d : Disjoint V W)
    (s : Set (X × Bool)) (h : ∀ x ∈ s, ∀ y ∈ s, edge (A ∪ B) x y)
    {x : X × Bool} (hx : x ∈ s) (hv : x.1 ∈ V) : ∃ t ∈ A, s ⊆ t := by
  apply a.flag
  intro y hy z hz
  obtain ⟨u, hu, xu, yu⟩ := h x hx y hy
  have hyV := a.supp (Or.resolve_right hu fun k => Set.disjoint_left.mp d hv (b.supp k xu)) yu
  obtain ⟨t, ht, yt, zt⟩ := h y hy z hz
  exact ⟨t, Or.resolve_right ht (fun k => Set.disjoint_left.mp d hyV (b.supp k yt)), yt, zt⟩

private theorem orientBoth (a : Valid V A) (b : Valid W B) (d : Disjoint V W) :
    Oriented (A ∪ B) := by
  classical
  obtain ⟨u, hu⟩ := a.orient
  obtain ⟨v, hv⟩ := b.orient
  refine ⟨fun x => if x ∈ V then u x else v x, ?_⟩
  rintro s (hs | hs) l hl
  · exact (if_pos (a.supp hs hl)).trans (hu s hs l hl)
  · exact (if_neg (fun h => Set.disjoint_left.mp d h (b.supp hs hl))).trans (hv s hs l hl)

private theorem impossibleSub (a : Valid V A) (b : Valid W B) (d : Disjoint V W)
    {s t} (hs : s ∈ A) (ht : t ∈ B) (sub : s ⊆ t) : False := by
  obtain ⟨x, hx⟩ := a.live s hs
  exact Set.disjoint_left.mp d (a.supp hs hx) (b.supp ht (sub hx))

private theorem valid (r : Reduced V A) : Valid V A := by
  induction r with
  | lit x b =>
    refine ⟨?_, ⟨fun _ => b, ?_⟩, ?_, ?_, ?_, ?_⟩
    · simp [Supported]; grind
    · simp
    · simp [Anti]
    · exact Set.singleton_nonempty _
    · simp
    · intro s h
      refine ⟨{(x,b)}, rfl, ?_⟩
      intro l hl
      simpa [edge] using h l hl l hl
  | @disj V W A B _ _ d a b =>
    refine ⟨?_, orientBoth a b d, ?_, a.inhabited.mono Set.subset_union_left, ?_, ?_⟩
    · rintro s (hs | hs) x hx
      · exact Or.inl (a.supp hs hx)
      · exact Or.inr (b.supp hs hx)
    · rintro s t (hs | hs) (ht | ht) sub
      · exact a.anti hs ht sub
      · exact (impossibleSub a b d hs ht sub).elim
      · exact (impossibleSub b a d.symm hs ht sub).elim
      · exact b.anti hs ht sub
    · rintro s (hs | hs)
      · exact a.live s hs
      · exact b.live s hs
    · intro s h
      rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
      · obtain ⟨t,ht⟩ := a.inhabited
        exact ⟨t, Or.inl ht, Set.empty_subset _⟩
      obtain ⟨u, hu | hu, xu, _⟩ := h x hx x hx
      · obtain ⟨t, ht, sub⟩ := unionPart a b d s h hx (a.supp hu xu)
        exact ⟨t, Or.inl ht, sub⟩
      · rw [Set.union_comm] at h
        obtain ⟨t, ht, sub⟩ := unionPart b a d.symm s h hx (b.supp hu xu)
        exact ⟨t, Or.inr ht, sub⟩
  | @conj V W A B _ _ d a b =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨s, hs, t, ht, rfl⟩ x (hx | hx)
      · exact Or.inl (a.supp hs hx)
      · exact Or.inr (b.supp ht hx)
    · obtain ⟨w, hw⟩ := orientBoth a b d
      refine ⟨w, ?_⟩
      rintro _ ⟨s, hs, t, ht, rfl⟩ l (hl | hl)
      · exact hw s (Or.inl hs) l hl
      · exact hw t (Or.inr ht) l hl
    · rintro _ _ ⟨s, hs, t, ht, rfl⟩ ⟨u, hu, v, hv, rfl⟩ sub
      have e := a.anti hs hu (fun _ hx =>
        splitMem a.supp b.supp d hu hv (sub (Or.inl hx)) (a.supp hs hx))
      have f := b.anti ht hv (fun _ hx =>
        splitMem b.supp a.supp d.symm hv hu (Or.symm (sub (Or.inr hx))) (b.supp ht hx))
      rw [e, f]
    · obtain ⟨s,hs⟩ := a.inhabited
      obtain ⟨t,ht⟩ := b.inhabited
      exact ⟨_, s, hs, t, ht, rfl⟩
    · rintro _ ⟨s, hs, t, ht, rfl⟩
      exact (a.live s hs).mono Set.subset_union_left
    · intro s h
      obtain ⟨u, hu, su⟩ := flagPart a b d s h
      obtain ⟨v, hv, sv⟩ := flagPart b a d.symm s (by
        intro x hx y hy
        obtain ⟨t, ht, k⟩ := h x hx y hy
        exact ⟨t, swapJoin A B ht, k⟩)
      refine ⟨_, ⟨u, hu, v, hv, rfl⟩, ?_⟩
      intro x hx
      obtain ⟨_, ⟨p, hp, q, hq, rfl⟩, xp | xq, _⟩ := h x hx x hx
      · exact Or.inl (su x hx (a.supp hp xp))
      · exact Or.inr (sv x hx (b.supp hq xq))


private theorem regular (h : Normal A) : Anti A ∧ Oriented A := by
  rcases h with rfl | rfl | ⟨V, r⟩
  · exact ⟨by simp [Anti], fun _ => true, by simp⟩
  · exact ⟨by simp [Anti], fun _ => true, by simp⟩
  · exact ⟨(valid r).anti, (valid r).orient⟩

private theorem smaller (a : Normal A) (b : Normal B) (e : eval A = eval B)
    {s} (hs : s ∈ A) : ∃ t ∈ B, t ⊆ s := by
  classical
  obtain ⟨u, hu⟩ := (regular a).2
  obtain ⟨w, hw⟩ := (regular b).2
  let v := fun x => if (x, w x) ∈ s then w x else !(w x)
  have h : eval A v := by
    refine ⟨s, hs, ?_⟩
    rintro ⟨x,c⟩ hx
    change (if (x, w x) ∈ s then w x else !(w x)) = c
    split
    next h => exact (hu s hs _ h).symm.trans (hu s hs _ hx)
    next h =>
      have ne : w x ≠ c := fun he => h (by rw [he]; exact hx)
      revert ne; cases w x <;> cases c <;> simp
  rw [e] at h
  obtain ⟨t, ht, sat⟩ := h
  refine ⟨t, ht, ?_⟩
  rintro ⟨x,c⟩ hx
  have eq : w x = c := hw t ht _ hx
  have val : v x = w x := (sat _ hx).trans eq.symm
  rw [← eq]
  by_contra hn
  simp [v, hn] at val

private theorem semanticSub (a : Normal A) (b : Normal B) (e : eval A = eval B) :
    A ⊆ B := by
  intro s hs
  obtain ⟨t, ht, ts⟩ := smaller a b e hs
  obtain ⟨u, hu, ut⟩ := smaller b a e.symm ht
  have eq := (regular a).1 hu hs (ut.trans ts)
  rwa [Set.Subset.antisymm ts (eq ▸ ut)] at ht

private theorem larger (b : Normal B) (z : ∅ ∈ A ↔ ∅ ∈ B) (e : edge A = edge B)
    {s} (hs : s ∈ A) : ∃ t ∈ B, s ⊆ t := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · exact ⟨∅, z.mp hs, Set.Subset.rfl⟩
  have h : ∀ i ∈ s, ∀ j ∈ s, edge B i j := by
    rw [← e]
    exact fun _ hi _ hj => ⟨s, hs, hi, hj⟩
  rcases b with rfl | rfl | ⟨V, r⟩
  · have k := h x hx x hx; simp [edge] at k
  · have k := h x hx x hx
    simp [edge] at k
  · exact (valid r).flag s h

private theorem graphSub (a : Normal A) (b : Normal B) (z : ∅ ∈ A ↔ ∅ ∈ B)
    (e : edge A = edge B) : A ⊆ B := by
  intro s hs
  obtain ⟨t, ht, st⟩ := larger b z e hs
  obtain ⟨u, hu, tu⟩ := larger a z.symm e.symm ht
  have eq := (regular a).1 hs hu (st.trans tu)
  rwa [Set.Subset.antisymm st (eq.symm ▸ tu)]

private theorem evalUnion (A B : Family X) :
    eval (A ∪ B) = fun v => eval A v ∨ eval B v := by
  funext v
  apply propext
  constructor
  · rintro ⟨s, h | h, k⟩
    · exact Or.inl ⟨s,h,k⟩
    · exact Or.inr ⟨s,h,k⟩
  · rintro (⟨s,h,k⟩ | ⟨s,h,k⟩)
    · exact ⟨s,Or.inl h,k⟩
    · exact ⟨s,Or.inr h,k⟩

private theorem evalJoin (A B : Family X) :
    eval (joinTerms A B) = fun v => eval A v ∧ eval B v := by
  funext v
  apply propext
  constructor
  · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, h⟩
    exact ⟨⟨s,hs,fun _ k => h _ (Or.inl k)⟩, ⟨t,ht,fun _ k => h _ (Or.inr k)⟩⟩
  · rintro ⟨⟨s,hs,h⟩, ⟨t,ht,k⟩⟩
    exact ⟨_, ⟨s, hs, t, ht, rfl⟩, fun x hx => hx.elim (h x) (k x)⟩


private def Rep (V : Set X) (f : (X → Bool) → Prop) : Prop :=
  f = (fun _ => False) ∨ f = (fun _ => True) ∨
    ∃ W ⊆ V, ∃ A, Reduced W A ∧ eval A = f

variable {f g : (X → Bool) → Prop}

private theorem enlarge (h : Rep V f) (sub : V ⊆ W) : Rep W f := by
  rcases h with h | h | ⟨U, u, k⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨U, u.trans sub, k⟩)

private theorem combineAnd (a : Rep V f) (b : Rep W g) (d : Disjoint V W) :
    Rep (V ∪ W) (fun v => f v ∧ g v) := by
  rcases a with rfl | rfl | ⟨U, u, A, ha, rfl⟩
  · left; simp
  · simpa using enlarge (W := V ∪ W) b Set.subset_union_right
  rcases b with rfl | rfl | ⟨T, t, B, hb, rfl⟩
  · left; simp
  · simpa using enlarge (V := V) (W := V ∪ W) (f := eval A)
      (Or.inr (Or.inr ⟨U,u,A,ha,rfl⟩)) Set.subset_union_left
  exact Or.inr (Or.inr ⟨_, Set.union_subset_union u t, _, .conj ha hb (d.mono u t),
    evalJoin A B⟩)

private theorem combineOr (a : Rep V f) (b : Rep W g) (d : Disjoint V W) :
    Rep (V ∪ W) (fun v => f v ∨ g v) := by
  rcases a with rfl | rfl | ⟨U, u, A, ha, rfl⟩
  · simpa using enlarge (W := V ∪ W) b Set.subset_union_right
  · right; left; simp
  rcases b with rfl | rfl | ⟨T, t, B, hb, rfl⟩
  · simpa using enlarge (V := V) (W := V ∪ W) (f := eval A)
      (Or.inr (Or.inr ⟨U,u,A,ha,rfl⟩)) Set.subset_union_left
  · right; left; simp
  exact Or.inr (Or.inr ⟨_, Set.union_subset_union u t, _, .disj ha hb (d.mono u t),
    evalUnion A B⟩)


private theorem represent (h : ReadOnce V f) : Rep V f ∧ Rep V (fun v => ¬ f v) := by
  induction h with
  | con b =>
    cases b
    · exact ⟨Or.inl (by simp), Or.inr (Or.inl (by simp))⟩
    · exact ⟨Or.inr (Or.inl (by simp)), Or.inl (by simp)⟩
  | var x =>
    constructor
    · exact Or.inr (Or.inr ⟨_, Set.Subset.rfl, _, .lit x true, by funext; simp [eval]⟩)
    · exact Or.inr (Or.inr ⟨_, Set.Subset.rfl, _, .lit x false, by funext; simp [eval]⟩)
  | neg _ ih => exact ⟨ih.2, by simpa using ih.1⟩
  | conj _ _ d a b =>
    refine ⟨combineAnd a.1 b.1 d, ?_⟩
    simpa only [not_and_or] using combineOr a.2 b.2 d
  | disj _ _ d a b =>
    refine ⟨combineOr a.1 b.1 d, ?_⟩
    simpa only [not_or] using combineAnd a.2 b.2 d

private theorem back (r : Reduced V A) : ReadOnce V (eval A) := by
  induction r with
  | lit x b =>
    cases b
    · convert ReadOnce.neg (ReadOnce.var x) using 1
      funext; simp [eval]
    · convert ReadOnce.var x using 1
      funext; simp [eval]
  | conj _ _ d a b => rw [evalJoin]; exact .conj a b d
  | disj _ _ d a b => rw [evalUnion]; exact .disj a b d

private theorem existence (h : Rep V f) : ∃ A, Normal A ∧ eval A = f := by
  rcases h with rfl | rfl | ⟨W, _, A, r, e⟩
  · exact ⟨∅, Or.inl rfl, by funext; simp [eval]⟩
  · exact ⟨{∅}, Or.inr (Or.inl rfl), by funext; simp [eval]⟩
  · exact ⟨A, Or.inr (Or.inr ⟨W,r⟩), e⟩

end OMA.S_mo_466584_c2

open OMA.S_mo_466584_c2

theorem OMA.solution : type_of% @OMA.S_mo_466584_c2.main := by
  constructor
  · intro X f
    constructor
    · rintro ⟨V,h⟩
      obtain ⟨A,a,e⟩ := existence (represent h).1
      refine ⟨A, ⟨a,e⟩, ?_⟩
      rintro B ⟨b,k⟩
      exact Set.Subset.antisymm (semanticSub b a (k.trans e.symm))
        (semanticSub a b (e.trans k.symm))
    · rintro ⟨A, ⟨a,rfl⟩, _⟩
      rcases a with rfl | rfl | ⟨V,r⟩
      · refine ⟨∅, ?_⟩
        convert (ReadOnce.con (X := X) false) using 1
        funext; simp [eval]
      · refine ⟨∅, ?_⟩
        convert (ReadOnce.con (X := X) true) using 1
        funext; simp [eval]
      · exact ⟨V,back r⟩
  · intro X A B a b
    constructor
    · intro e
      have eq := Set.Subset.antisymm (semanticSub a b e) (semanticSub b a e.symm)
      rw [eq]
      exact ⟨Iff.rfl, rfl⟩
    · rintro ⟨z,e⟩
      exact congrArg eval (Set.Subset.antisymm (graphSub a b z e) (graphSub b a z.symm e.symm))

