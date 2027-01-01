import OMAReductions.R_opg_the_circular_embedding_conjecture_R2

-- Credit: @Qwert-ly

/-!
# Removing triangles from cubic snarks

The structural step concerns a three-edge cut. Its three edges start at
different vertices of the shore being contracted. On the other side we
need both distinct ends and connectivity after contraction. In particular,
deleting the new vertex and one more vertex tests connectivity entirely
within the other shore.

For a triangle the only exceptional exterior is a singleton. We color that
graph explicitly. Otherwise we induct on the active order, pulling back a
hypothetical edge coloring and routing each old cover color directly between
its two terminals. One extra color goes around the triangle.
-/

namespace OMA.R_opg_the_circular_embedding_conjecture_R2_H1_R1

open SimpleGraph Set

variable {V : Type}

private def Supported (S : Set V) (G : SimpleGraph V) : Prop :=
  ∀ x y, G.Adj x y → x ∈ S

private def Strong (S : Set V) (G : SimpleGraph V) : Prop :=
  ∀ a b (P : V → Prop),
    (∀ x y, G.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
    ∀ x ∈ S, ∀ y ∈ S, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)

private def Cubic (S : Set V) (G : SimpleGraph V) : Prop :=
  ∀ v ∈ S, (G.neighborSet v).ncard = 3

private def Colorable (S : Set V) (G : SimpleGraph V) : Prop :=
  ∃ c : V → V → Fin 3, (∀ x y, c x y = c y x) ∧
    ∀ v ∈ S, BijOn (c v) (G.neighborSet v) univ

private def Cover (G : SimpleGraph V) : Prop :=
  ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → G.Adj x y) ∧
    (∀ x y, G.Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2)

private def Triangle (G : SimpleGraph V) (T : Set V) : Prop :=
  T.ncard = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v

-- Keep a as the representative and isolate all other vertices of A.
private def shrink (G : SimpleGraph V) (A : Set V) (a : V) (B : Set V) : SimpleGraph V where
  Adj u v := (u ∉ A ∧ v ∉ A ∧ G.Adj u v) ∨
    (u = a ∧ v ∉ A ∧ v ∈ B ∧ v ≠ a) ∨ (v = a ∧ u ∉ A ∧ u ∈ B ∧ u ≠ a)
  symm := ⟨by
    intro u v h
    rcases h with ⟨hu,hv,e⟩ | h | h
    · exact Or.inl ⟨hv,hu,e.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_,_,e⟩ | ⟨e,_,_,n⟩ | ⟨e,_,_,n⟩
    · exact e.ne rfl
    · exact n e
    · exact n e⟩

-- Three-edge cut lemma. D lists the attachment vertices in A, and f
-- specifies the other endpoint of each crossing edge.
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (S : Set V) (G : SimpleGraph V),
    (∀ x y, G.Adj x y → x ∈ S) →
    (∀ a b (P : V → Prop),
      (∀ x y, G.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
    (∀ v ∈ S, (G.neighborSet v).ncard = 3) →
    ∀ (A D : Set V) (a : V) (f : V → V), A ⊆ S → a ∈ A → D ⊆ A →
    D.ncard = 3 → 2 ≤ (S \ A).ncard → (∀ u ∈ D, f u ∉ A) →
    (∀ u ∈ A, ∀ v ∉ A, G.Adj u v ↔ u ∈ D ∧ v = f u) →
    InjOn f D ∧
      (∀ p q (P : V → Prop),
        (∀ x y,
          ((x ∉ A ∧ y ∉ A ∧ G.Adj x y) ∨
            (x = a ∧ y ∉ A ∧ y ∈ f '' D ∧ y ≠ a) ∨
            (y = a ∧ x ∉ A ∧ x ∈ f '' D ∧ x ≠ a)) →
          x ≠ p → x ≠ q → y ≠ p → y ≠ q → (P x ↔ P y)) →
        ∀ x ∈ insert a (S \ A), ∀ y ∈ insert a (S \ A),
          x ≠ p → x ≠ q → y ≠ p → y ≠ q → (P x ↔ P y))

-- The remaining cover problem has girth at least four.
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (S : Set V) (G : SimpleGraph V),
    4 ≤ S.ncard → (∀ x y, G.Adj x y → x ∈ S) →
    (∀ a b (P : V → Prop),
      (∀ x y, G.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
    (∀ v ∈ S, (G.neighborSet v).ncard = 3) →
    (¬ ∃ c : V → V → Fin 3, (∀ x y, c x y = c y x) ∧
      ∀ v ∈ S, BijOn (c v) (G.neighborSet v) univ) →
    (∀ T : Set V, ¬ (T.ncard = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v)) →
    ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
      (∀ x y, F x y = F y x) ∧
      (∀ x y i, i ∈ F x y → G.Adj x y) ∧
      (∀ x y, G.Adj x y → (F x y).ncard = 2) ∧
      (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2)

variable {S T : Set V} {G : SimpleGraph V} {a : V} {f p : V → V}

private def Legs (G : SimpleGraph V) (T : Set V) (f : V → V) : Prop :=
  ∀ u ∈ T, f u ∉ T ∧ ∀ v, G.Adj u v ↔ (v ∈ T ∧ v ≠ u) ∨ v = f u

lemma legEdge (L : Legs G T f) {u : V} (hu : u ∈ T) : G.Adj u (f u) :=
  ((L u hu).2 _).mpr (.inr rfl)

lemma star (ha : a ∈ T) (L : Legs G T f) :
    (shrink G T a (f '' T)).neighborSet a = f '' T := by
  ext v
  constructor
  · rintro (⟨h,_⟩ | ⟨_,_,h,_⟩ | ⟨_,h,_⟩)
    · exact (h ha).elim
    · exact h
    · exact (h ha).elim
  · rintro ⟨u,hu,rfl⟩
    exact Or.inr (Or.inl ⟨rfl,(L u hu).1,⟨u,hu,rfl⟩,fun e => (L u hu).1 (e.symm ▸ ha)⟩)

private def Projection (T : Set V) (a : V) (p : V → V) : Prop :=
  (∀ u ∈ T, p u = a) ∧ (∀ u ∉ T, p u = u)

-- At every exterior vertex the projection is a bijection of stars.
lemma exterior (ha : a ∈ T) (L : Legs G T f) (inj : InjOn f T)
    (q : Projection T a p) {v : V} (hv : v ∉ T) :
    BijOn p (G.neighborSet v) ((shrink G T a (f '' T)).neighborSet v) := by
  have va : v ≠ a := fun e => hv (e.symm ▸ ha)
  have hit (u : V) (hu : u ∈ T) (e : G.Adj v u) : v = f u :=
    (((L u hu).2 v).mp e.symm).resolve_left (fun h => hv h.1)
  refine ⟨?_,?_,?_⟩
  · intro u hu
    by_cases h : u ∈ T
    · exact Or.inr (Or.inr ⟨q.1 u h,hv,⟨u,h,(hit u h hu).symm⟩,va⟩)
    · rw [q.2 u h]
      exact Or.inl ⟨hv,h,hu⟩
  · intro u hu w hw e
    by_cases h : u ∈ T
    · by_cases k : w ∈ T
      · exact inj h k ((hit u h hu).symm.trans (hit w k hw))
      · rw [q.1 u h,q.2 w k] at e
        exact (k (e ▸ ha)).elim
    · by_cases k : w ∈ T
      · rw [q.2 u h,q.1 w k] at e
        exact (h (e.symm ▸ ha)).elim
      · rwa [q.2 u h,q.2 w k] at e
  · intro u hu
    rcases hu with ⟨_,h,e⟩ | ⟨h,_⟩ | ⟨rfl,_,⟨w,hw,rfl⟩,_⟩
    · exact ⟨u,e,q.2 u h⟩
    · exact (va h).elim
    · exact ⟨w,(legEdge L hw).symm,q.1 w hw⟩

variable [Fintype V]

lemma tripleAt (ht : T.ncard = 3) (ha : a ∈ T) :
    ∃ b c, b ∈ T ∧ c ∈ T ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a,b,c} := by
  have recov : insert a (T \ {a}) = T := by
    ext x
    by_cases hx : x = a
    · subst x; simp [ha]
    · simp [hx]
  have card := ncard_insert_of_notMem (show a ∉ T \ {a} by simp)
  rw [recov,ht] at card
  obtain ⟨b,c,bc,e⟩ := ncard_eq_two.mp (show (T \ {a}).ncard = 2 by omega)
  have hb : b ∈ T \ {a} := by simp [e]
  have hc : c ∈ T \ {a} := by simp [e]
  refine ⟨b,c,hb.1,hc.1,Ne.symm hb.2,Ne.symm hc.2,bc,?_⟩
  rw [e] at recov
  exact recov.symm

lemma findLegs (tri : Triangle G T) (sup : Supported S G) (reg : Cubic S G) :
    T ⊆ S ∧ ∃ f, Legs G T f := by
  classical
  have sub : T ⊆ S := by
    intro u hu
    obtain ⟨_,_,hb,_,ub,_⟩ := tripleAt tri.1 hu
    exact sup _ _ (tri.2 _ hu _ hb ub)
  refine ⟨sub,?_⟩
  have ex (u : V) : ∃ w, u ∈ T → w ∉ T ∧
      ∀ v, G.Adj u v ↔ (v ∈ T ∧ v ≠ u) ∨ v = w := by
    by_cases hu : u ∈ T
    swap
    · exact ⟨u,fun h => (hu h).elim⟩
    have inc : T \ {u} ⊆ G.neighborSet u :=
      fun v h => tri.2 u hu v h.1 (Ne.symm h.2)
    have two : (T \ {u}).ncard = 2 := by rw [ncard_sdiff_singleton_of_mem hu,tri.1]
    have deg := reg u (sub hu)
    have out : ∃ w, G.Adj u w ∧ w ∉ T := by
      by_contra! no
      have rev : G.neighborSet u ⊆ T \ {u} :=
        fun v e => ⟨no v e,(show G.Adj u v from e).ne.symm⟩
      have := ncard_le_ncard rev
      omega
    obtain ⟨w,uw,hw⟩ := out
    have eq : insert w (T \ {u}) = G.neighborSet u := by
      have hcard : (G.neighborSet u).ncard ≤ (insert w (T \ {u})).ncard := by
        rw [ncard_insert_of_notMem (show w ∉ T \ {u} from fun h => hw h.1), two, deg]
      exact eq_of_subset_of_ncard_le (insert_subset uw inc) hcard
    refine ⟨w,fun _ => ⟨hw,fun v => ?_⟩⟩
    change v ∈ G.neighborSet u ↔ _
    rw [← eq]
    simp [or_comm]
  choose f hf using ex
  exact ⟨f,hf⟩

omit [Fintype V] in
lemma countBij {A B : Set V} {g : V → V} (h : BijOn g A B) :
    A.ncard = B.ncard := by
  refine ncard_congr (fun u _ => g u) (fun _ hu => h.mapsTo hu)
    (fun _ _ hu hv e => h.injOn hu hv e) ?_
  intro v hv
  obtain ⟨u,hu,e⟩ := h.surjOn hv
  exact ⟨u,hu,e⟩

omit [Fintype V] in
lemma countImage (inj : InjOn f T) : (f '' T).ncard = T.ncard :=
  (countBij (g := f) (A := T) (B := f '' T)
    ⟨fun u h => ⟨u,h,rfl⟩,inj,fun _ h => h⟩).symm

lemma spare (ht : T.ncard = 3) (u v : V) : ∃ w ∈ T, w ≠ u ∧ w ≠ v := by
  by_contra! h
  have sub : T ⊆ {u,v} := by
    intro w hw
    by_cases e : w = u
    · exact Or.inl e
    · exact Or.inr (h w hw e)
  have le := (ncard_le_ncard sub).trans (ncard_insert_le _ _)
  rw [ht,ncard_singleton] at le
  omega

-- The color on an internal edge is the leg color at the opposite vertex.
-- The same rule works even when all three legs end at one vertex.
lemma extendColor (ht : T.ncard = 3) (L : Legs G T f)
    (d : V → Fin 3) (bij : BijOn d T univ)
    (base : V → V → Fin 3) (sym : ∀ u v, base u v = base v u)
    (out : ∀ u ∈ S, u ∉ T → BijOn (base u) (G.neighborSet u) univ)
    (matchLeg : ∀ u ∈ T, base u (f u) = d u) : Colorable S G := by
  classical
  choose r hr using spare ht
  have opposite (u v w : V) (e : T = {u,v,w}) : r u v = w := by
    obtain ⟨h,n,m⟩ := hr u v
    rw [e,mem_insert_iff,mem_insert_iff,mem_singleton_iff] at h
    exact (h.resolve_left n).resolve_left m
  have flip (u v : V) (hu : u ∈ T) (hv : v ∈ T) (ne : u ≠ v) :
      r u v = r v u := by
    have eq : ({u,v,r u v} : Set V) = T := by
      refine eq_of_subset_of_ncard_le
        (insert_subset hu (insert_subset hv (singleton_subset_iff.mpr (hr u v).1))) ?_
      exact le_of_eq (ht.trans (ncard_eq_three.mpr
        ⟨u,v,r u v,ne,(hr u v).2.1.symm,(hr u v).2.2.symm,rfl⟩).symm)
    have swapPair : ({u,v,r u v} : Set V) = {v,u,r u v} := by
      ext x
      simp only [mem_insert_iff]
      exact or_left_comm
    exact (opposite v u (r u v) (eq.symm.trans swapPair)).symm
  let c := fun u v => if u ∈ T ∧ v ∈ T then d (r u v) else base u v
  refine ⟨c,?_,?_⟩
  · intro u v
    by_cases ne : u = v
    · rw [ne]
    by_cases h : u ∈ T ∧ v ∈ T
    · simp only [c,if_pos h,if_pos (And.intro h.2 h.1),flip u v h.1 h.2 ne]
    · have k : ¬ (v ∈ T ∧ u ∈ T) := fun e => h ⟨e.2,e.1⟩
      simp only [c,if_neg h,if_neg k,sym u v]
  · intro u hu
    by_cases h : u ∈ T
    swap
    · have eq : c u = base u := by funext v; simp [c,h]
      rw [eq]
      exact out u hu h
    obtain ⟨v,w,hv,hw,uv,uw,vw,e⟩ := tripleAt ht h
    have nv : c u v = d w := by simp [c,h,hv,opposite u v w e]
    have nw : c u w = d v := by
      have eq : T = {u,w,v} := e.trans (by ext; simp [or_comm])
      simp [c,h,hw,opposite u w v eq]
    have nf : c u (f u) = d u := by simp [c,(L u h).1,matchLeg u h]
    have N : G.neighborSet u = {f u,v,w} := by
      ext t
      change G.Adj u t ↔ _
      rw [(L u h).2,e]
      simp only [mem_insert_iff,mem_singleton_iff]
      grind
    have duv : d u ≠ d v := fun k => uv (bij.injOn h hv k)
    have duw : d u ≠ d w := fun k => uw (bij.injOn h hw k)
    have dvw : d v ≠ d w := fun k => vw (bij.injOn hv hw k)
    rw [N]
    refine ⟨fun _ _ => mem_univ _,?_,?_⟩
    · intro x hx y hy he
      simp only [mem_insert_iff,mem_singleton_iff] at hx hy
      grind
    · intro i hi
      obtain ⟨t,ht',rfl⟩ := bij.surjOn hi
      rw [e,mem_insert_iff,mem_insert_iff,mem_singleton_iff] at ht'
      rcases ht' with rfl | rfl | rfl
      · exact ⟨f t,by simp,nf⟩
      · exact ⟨w,by simp,nw⟩
      · exact ⟨v,by simp,nv⟩

lemma smallExterior (ht : T.ncard = 3) (L : Legs G T f)
    (sup : Supported S G) (few : (S \ T).ncard < 2) : Colorable S G := by
  classical
  obtain ⟨u,hu⟩ := (ncard_pos (s := T)).mp (by omega)
  have hit (t : V) (h : t ∈ T) : f t ∈ S \ T :=
    ⟨sup _ _ (legEdge L h).symm,(L t h).1⟩
  have pos := (ncard_pos (s := S \ T)).mpr ⟨_,hit u hu⟩
  obtain ⟨x,hx⟩ := ncard_eq_one.mp (show (S \ T).ncard = 1 by omega)
  have unique (v : V) (h : v ∈ S \ T) : v = x := by rwa [hx,mem_singleton_iff] at h
  have ox : x ∉ T := (show x ∈ S \ T by simp [hx]).2
  have eq : G.neighborSet x = T := by
    ext t
    change G.Adj x t ↔ _
    constructor
    · intro e
      by_contra h
      exact e.ne.symm (unique t ⟨sup _ _ e.symm,h⟩)
    · intro h
      rw [← unique (f t) (hit t h)]
      exact (legEdge L h).symm
  obtain ⟨v,w,_,_,uv,uw,vw,e⟩ := tripleAt ht hu
  let d : V → Fin 3 := fun t => if t = u then 0 else if t = v then 1 else 2
  have bij : BijOn d T univ := by
    rw [e]
    refine ⟨fun _ _ => mem_univ _,?_,?_⟩
    · intro i hi j hj
      simp only [mem_insert_iff,mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
        simp [d,uv.symm,uw.symm,vw.symm]
    · intro i _
      fin_cases i
      · exact ⟨u,by simp,by simp [d]⟩
      · exact ⟨v,by simp,by simp [d,uv.symm]⟩
      · exact ⟨w,by simp,by simp [d,uw.symm,vw.symm]⟩
  let base := fun s t => if s ∈ T then (if t ∈ T then 0 else d s) else
    (if t ∈ T then d t else 0)
  refine extendColor ht L d bij base ?_ ?_ ?_
  · intro s t
    by_cases hs : s ∈ T <;> by_cases ht' : t ∈ T <;> simp [base,hs,ht']
  · intro s hs h
    rw [unique s ⟨hs,h⟩,eq]
    have same (t : V) (k : t ∈ T) : base x t = d t := by simp [base,ox,k]
    refine ⟨fun _ _ => mem_univ _,?_,?_⟩
    · intro i hi j hj hij
      rw [same i hi,same j hj] at hij
      exact bij.injOn hi hj hij
    · intro i hi
      obtain ⟨t,k,rfl⟩ := bij.surjOn hi
      exact ⟨t,k,same t k⟩
  · intro t h
    simp [base,h,(L t h).1]

lemma pullColor (ht : T.ncard = 3) (ha : a ∈ T) (L : Legs G T f)
    (inj : InjOn f T) (q : Projection T a p)
    (col : Colorable (insert a (S \ T)) (shrink G T a (f '' T))) : Colorable S G := by
  obtain ⟨c,sym,bij⟩ := col
  have atA := bij a (Or.inl rfl)
  rw [star ha L] at atA
  have legBij : BijOn f T (f '' T) := ⟨fun t h => ⟨t,h,rfl⟩,inj,fun _ h => h⟩
  refine extendColor ht L (fun t => c a (f t)) (atA.comp legBij)
    (fun u v => c (p u) (p v)) (fun _ _ => sym _ _) ?_ ?_
  · intro u hu h
    rw [q.2 u h]
    exact (bij u (Or.inr ⟨hu,h⟩)).comp (exterior ha L inj q h)
  · intro u h
    rw [q.1 u h,q.2 _ (L u h).1]

-- At a three-valent vertex every used color picks two ports. Each pair
-- of ports must occur exactly once.
lemma shared {C : Type} [Finite C] (A : V → Set C) (ht : T.ncard = 3)
    (two : ∀ u ∈ T, (A u).ncard = 2)
    (row : ∀ i, {u | u ∈ T ∧ i ∈ A u}.Nonempty →
      {u | u ∈ T ∧ i ∈ A u}.ncard = 2)
    {u v : V} (hu : u ∈ T) (hv : v ∈ T) (ne : u ≠ v) :
    (A u ∩ A v).ncard = 1 := by
  let R := fun i => {t | t ∈ T ∧ i ∈ A t}
  have miss (i : C) (hi : (R i).Nonempty) (t : V) (h : t ∈ T) (k : i ∉ A t) :
      R i = T \ {t} := by
    refine eq_of_subset_of_ncard_le (fun x hx => ⟨hx.1,?_⟩) ?_
    · intro e
      exact k ((show x = t from e) ▸ hx.2)
    · exact le_of_eq (by rw [ncard_sdiff_singleton_of_mem h,ht,show (R i).ncard = 2 from row i hi])
  have diff (s t : V) (hs : s ∈ T) (ht' : t ∈ T) (st : s ≠ t) : ¬ A s ⊆ A t := by
    intro sub
    have eq := eq_of_subset_of_ncard_le sub ((two t ht').trans (two s hs).symm).le
    obtain ⟨w,hw,ws,wt⟩ := spare ht s t
    obtain ⟨i,hi⟩ := (ncard_pos (s := A w)).mp (by rw [two w hw]; omega)
    have non : (R i).Nonempty := ⟨w,hw,hi⟩
    have si : i ∈ A s := by
      by_contra h
      have m : t ∈ R i := by rw [miss i non s hs h]; exact ⟨ht',st.symm⟩
      exact h (eq.symm ▸ m.2)
    have inc : ({s,t,w} : Set V) ⊆ R i :=
      insert_subset ⟨hs,si⟩ (insert_subset ⟨ht',sub si⟩ (singleton_subset_iff.mpr ⟨hw,hi⟩))
    have le := ncard_le_ncard inc
    have three : ({s,t,w} : Set V).ncard = 3 :=
      ncard_eq_three.mpr ⟨s,t,w,st,ws.symm,wt.symm,rfl⟩
    rw [three,show (R i).ncard = 2 from row i non] at le
    omega
  have non : (A u ∩ A v).Nonempty := by
    by_contra h
    obtain ⟨w,hw,wu,wv⟩ := spare ht u v
    apply diff u w hu hw wu.symm
    intro i hi
    have m : w ∈ R i := by
      rw [miss i ⟨u,hu,hi⟩ v hv (fun k => h ⟨i,hi,k⟩)]
      exact ⟨hw,wv⟩
    exact m.2
  have pos := (ncard_pos (s := A u ∩ A v)).mpr non
  have lt : (A u ∩ A v).ncard < (A u).ncard := by
    by_contra! le
    have eq := eq_of_subset_of_ncard_le inter_subset_left le
    exact diff u v hu hv ne (fun i hi => (show i ∈ A u ∩ A v by rwa [eq]).2)
  rw [two u hu] at lt
  omega

lemma liftCover (tri : Triangle G T) (ha : a ∈ T) (L : Legs G T f)
    (inj : InjOn f T) (q : Projection T a p)
    (cov : Cover (shrink G T a (f '' T))) : Cover G := by
  classical
  let M := shrink G T a (f '' T)
  obtain ⟨C,_,F,sym,le,two,deg⟩ := cov
  have inject : Function.Injective (some : C → Option C) := fun _ _ e => Option.some.inj e
  let A := fun u => F a (f u)
  let R := fun i => {u | u ∈ T ∧ i ∈ A u}
  have legs (u : V) (hu : u ∈ T) : (A u).ncard = 2 := by
    apply two
    change f u ∈ M.neighborSet a
    rw [show M.neighborSet a = f '' T from star ha L]
    exact ⟨u,hu,rfl⟩
  have rows (i : C) (h : (R i).Nonempty) : (R i).ncard = 2 := by
    obtain ⟨u,_,hi⟩ := h
    rw [← deg a i ⟨f u,hi⟩]
    apply countBij (g := f)
    refine ⟨fun _ h => h.2,fun _ h _ k e => inj h.1 k.1 e,?_⟩
    intro t ht
    have m : t ∈ M.neighborSet a := le a t i ht
    rw [show M.neighborSet a = f '' T from star ha L] at m
    obtain ⟨w,hw,rfl⟩ := m
    exact ⟨w,⟨hw,ht⟩,rfl⟩
  let B := fun u v => if u ∈ T ∧ v ∈ T then insert none (some '' (A u ∩ A v))
    else some '' F (p u) (p v)
  let D := fun u v => if G.Adj u v then B u v else ∅
  have outside (u v : V) (hu : u ∉ T) (i : C) :
      some i ∈ D u v ↔ G.Adj u v ∧ i ∈ F u (p v) := by
    by_cases e : G.Adj u v <;> simp [D,B,e,hu,q.2 u hu,mem_image]
  refine ⟨Option C,inferInstance,D,?_,?_,?_,?_⟩
  · intro u v
    have eq : B u v = B v u := by
      by_cases h : u ∈ T ∧ v ∈ T
      · simp only [B,if_pos h,if_pos (And.intro h.2 h.1),inter_comm (A u) (A v)]
      · have k : ¬ (v ∈ T ∧ u ∈ T) := fun e => h ⟨e.2,e.1⟩
        simp only [B,if_neg h,if_neg k,sym (p u) (p v)]
    simp only [D,eq,G.adj_comm u v]
  · intro u v i h
    by_contra e
    simp [D,e] at h
  · intro u v e
    rw [show D u v = B u v from if_pos e]
    unfold B
    split
    next h =>
      have one := shared A tri.1 legs rows h.1 h.2 e.ne
      have fresh : none ∉ some '' (A u ∩ A v) := by simp [mem_image]
      rw [ncard_insert_of_notMem fresh,ncard_image_of_injective _ inject,one]
    next h =>
      have edge : M.Adj (p u) (p v) := by
        by_cases hu : u ∈ T
        · have hv : v ∉ T := fun k => h ⟨hu,k⟩
          rw [q.2 v hv]
          exact (show M.Adj v (p u) from (exterior ha L inj q hv).mapsTo e.symm).symm
        · rw [q.2 u hu]
          exact (exterior ha L inj q hu).mapsTo e
      rw [ncard_image_of_injective _ inject,two _ _ edge]
  · intro u i non
    cases i with
    | none =>
      have spec (v : V) : none ∈ D u v ↔ G.Adj u v ∧ u ∈ T ∧ v ∈ T := by
        by_cases e : G.Adj u v <;> by_cases h : u ∈ T ∧ v ∈ T <;> simp [D,B,e,h,mem_image]
      obtain ⟨v,hv⟩ := non
      have hu := ((spec v).mp hv).2.1
      have eq : {w | none ∈ D u w} = T \ {u} := by
        ext w
        rw [mem_ofPred_eq,spec]
        exact ⟨fun h => ⟨h.2.2,h.1.ne.symm⟩,
          fun h => ⟨tri.2 _ hu _ h.1 (Ne.symm h.2),hu,h.1⟩⟩
      rw [eq,ncard_sdiff_singleton_of_mem hu,tri.1]
    | some i =>
      by_cases hu : u ∈ T
      · have spec (v : V) : some i ∈ D u v ↔
            i ∈ A u ∧ (v = f u ∨ v ∈ R i \ {u}) := by
          by_cases h : v ∈ T
          · have ne : v ≠ f u := fun e => (L u hu).1 (e ▸ h)
            by_cases e : G.Adj u v
            · simp [D,B,e,hu,h,R,ne,e.ne.symm,mem_image]
            · have eq : v = u := by
                by_contra k
                exact e (tri.2 _ hu _ h (Ne.symm k))
              subst v
              simp [D,ne]
          · by_cases e : G.Adj u v
            · have eq := (((L u hu).2 v).mp e).resolve_left (fun k => h k.1)
              rw [eq]
              simp [D,B,legEdge L hu,(L u hu).1,q.1 u hu,q.2 _ (L u hu).1,A,mem_image]
            · have ne : v ≠ f u := fun k => e (k.symm ▸ legEdge L hu)
              simp [D,e,ne,R,h]
        obtain ⟨v,hv⟩ := non
        have hi := ((spec v).mp hv).1
        have m : u ∈ R i := ⟨hu,hi⟩
        have eq : {w | some i ∈ D u w} = insert (f u) (R i \ {u}) := by
          ext w
          rw [mem_ofPred_eq,spec,and_iff_right hi,mem_insert_iff]
        have out : f u ∉ R i \ {u} := fun h => (L u hu).1 h.1.1
        rw [eq,ncard_insert_of_notMem out,ncard_sdiff_singleton_of_mem m,rows i ⟨u,m⟩]
      · obtain ⟨v,hv⟩ := non
        have b := exterior ha L inj q hu
        rw [← deg u i ⟨p v,((outside u v hu i).mp hv).2⟩]
        apply countBij (g := p)
        refine ⟨fun w h => ((outside u w hu i).mp h).2,?_,?_⟩
        · intro w hw t ht e
          exact b.injOn ((outside u w hu i).mp hw).1 ((outside u t hu i).mp ht).1 e
        · intro t ht
          obtain ⟨w,hw,rfl⟩ := b.surjOn (le u t i ht)
          exact ⟨w,(outside u w hu i).mpr ⟨hw,ht⟩,rfl⟩

theorem main : H1 → H2 → OMA.R_opg_the_circular_embedding_conjecture_R2.H1 := by
  classical
  intro cuts free V _ S G size sup con reg snark
  change ¬ Colorable S G at snark
  change Cover G
  induction n : S.ncard using Nat.strong_induction_on generalizing S G with
  | h n ih =>
    by_cases hasTri : ∃ T, Triangle G T
    swap
    · exact free V S G size sup con reg snark (fun T h => hasTri ⟨T,h⟩)
    obtain ⟨T,tri⟩ := hasTri
    obtain ⟨sub,f,L⟩ := findLegs tri sup reg
    have big : 2 ≤ (S \ T).ncard := by
      by_contra! few
      exact snark (smallExterior tri.1 L sup few)
    obtain ⟨a,ha⟩ := (ncard_pos (s := T)).mp (by rw [tri.1]; omega)
    have boundary : ∀ u ∈ T, ∀ v ∉ T, G.Adj u v ↔ u ∈ T ∧ v = f u := by
      intro u hu v hv
      rw [(L u hu).2]
      simp [hu,hv]
    obtain ⟨inj,strong⟩ := cuts V S G sup con reg T T a f sub ha (fun _ h => h)
      tri.1 big (fun u h => (L u h).1) boundary
    let U := insert a (S \ T)
    let M := shrink G T a (f '' T)
    let p := fun v => if v ∈ T then a else v
    have q : Projection T a p :=
      ⟨fun _ h => if_pos h,fun _ h => if_neg h⟩
    have support : Supported U M := by
      intro u v e
      rcases e with ⟨h,_,adj⟩ | ⟨h,_⟩ | ⟨_,h,⟨t,ht,rfl⟩,_⟩
      · exact Or.inr ⟨sup _ _ adj,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨sup _ _ (legEdge L ht).symm,h⟩
    have cubic : Cubic U M := by
      intro v hv
      rcases hv with rfl | h
      · exact (congrArg Set.ncard (star ha L)).trans ((countImage inj).trans tri.1)
      · exact (countBij (exterior ha L inj q h.2)).symm.trans (reg _ h.1)
    have order : 4 ≤ U.ncard := by
      have inc : insert a (M.neighborSet a) ⊆ U :=
        insert_subset (show a ∈ U from Or.inl rfl)
          (fun v e => support v a (show M.Adj a v from e).symm)
      have bound := ncard_le_ncard inc
      rw [ncard_insert_of_notMem (show a ∉ M.neighborSet a from
        fun e => (show M.Adj a a from e).ne rfl),cubic a (Or.inl rfl)] at bound
      exact bound
    have smaller : U.ncard < S.ncard := by
      have inc : U ⊆ S := insert_subset (sub ha) (fun _ h => h.1)
      obtain ⟨b,_,hb,_,ab,_⟩ := tripleAt tri.1 ha
      have missing : b ∉ U := by
        rintro (e | h)
        · exact ab e.symm
        · exact h.2 hb
      exact ncard_lt_ncard ((ssubset_iff_of_subset inc).mpr ⟨b,sub hb,missing⟩)
    have bad : ¬ Colorable U M := fun col => snark (pullColor tri.1 ha L inj q col)
    exact liftCover tri ha L inj q
      (ih U.ncard (by omega) U M order support strong cubic bad rfl)

end OMA.R_opg_the_circular_embedding_conjecture_R2_H1_R1
