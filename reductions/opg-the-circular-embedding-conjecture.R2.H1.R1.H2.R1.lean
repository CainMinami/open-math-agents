import OMAReductions.R_opg_the_circular_embedding_conjecture_R2_H1_R1

-- Credit: @Qwert-ly

/-!
# Suppressing a square in a cubic graph

Separate nontrivial three-edge cuts before smoothing. In the remaining
case the two sides of a smoothing are indexed by Bool. Each exterior
vertex gets a bijection on its incident edges. This records simplicity
even when an exterior edge could have duplicated a proposed new edge.

A color common to both new edges can turn across the two sides and
leave a fresh color to circle the square. With disjoint palettes one
color from each side takes the long route. In either case the three
labels at a corner are exactly the pairs of a three-element set.
-/

namespace OMA.R_opg_the_circular_embedding_conjecture_R2_H1_R1_H2_R1

open SimpleGraph Set

variable {V : Type}

private def Base (S : Set V) (G : SimpleGraph V) : Prop :=
  4 ≤ S.ncard ∧ (∀ x y, G.Adj x y → x ∈ S) ∧
  (∀ a b (P : V → Prop),
    (∀ x y, G.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
    ∀ x ∈ S, ∀ y ∈ S, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) ∧
  (∀ v ∈ S, (G.neighborSet v).ncard = 3)

private def Colorable (S : Set V) (G : SimpleGraph V) : Prop :=
  ∃ c : V → V → Fin 3, (∀ x y, c x y = c y x) ∧
    ∀ v ∈ S, BijOn (c v) (G.neighborSet v) univ

private def Cover (G : SimpleGraph V) : Prop :=
  ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → G.Adj x y) ∧
    (∀ x y, G.Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2)

private def Free (G : SimpleGraph V) : Prop :=
  ∀ T : Set V, ¬ (T.ncard = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v)

private def Square (G : SimpleGraph V) : Prop :=
  ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

private def Cut (S : Set V) (G : SimpleGraph V) : Prop :=
  ∃ A : Set V, A ⊆ S ∧ 2 ≤ A.ncard ∧ 2 ≤ (S \ A).ncard ∧
    {e : V × V | e.1 ∈ A ∧ e.2 ∉ A ∧ G.Adj e.1 e.2}.ncard = 3

private def Frame (G M : SimpleGraph V) (Q : Set V) (s : V → Bool)
    (l h : Bool → V) (r : V → V → V) : Prop :=
  (∀ i, M.Adj (l i) (h i)) ∧
  (∀ x ∉ Q, BijOn (r x) (G.neighborSet x) (M.neighborSet x)) ∧
  (∀ x ∉ Q, ∀ y ∉ Q, G.Adj x y → r x y = y) ∧
  (∀ u ∈ Q, ∀ x ∉ Q, G.Adj u x →
    (x = l (s u) ∧ r x u = h (s u)) ∨ (x = h (s u) ∧ r x u = l (s u))) ∧
  (∀ u ∈ Q, ∃ t v w, G.neighborSet u = {t, v, w} ∧
    t ∉ Q ∧ v ∈ Q ∧ w ∈ Q ∧ s u = s v ∧ s u ≠ s w)

-- Away from nontrivial three-edge cuts, find a simple, three-connected
-- smoothing. The smaller graph is allowed to have triangles.
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (S : Set V) (G : SimpleGraph V),
    (4 ≤ S.ncard ∧ (∀ x y, G.Adj x y → x ∈ S) ∧
     (∀ a b (P : V → Prop),
       (∀ x y, G.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
       ∀ x ∈ S, ∀ y ∈ S, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) ∧
     (∀ v ∈ S, (G.neighborSet v).ncard = 3)) →
    (¬ ∃ c : V → V → Fin 3, (∀ x y, c x y = c y x) ∧
        ∀ v ∈ S, BijOn (c v) (G.neighborSet v) univ) →
    (∀ T : Set V, ¬ (T.ncard = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v)) →
    (¬ ∃ A : Set V, A ⊆ S ∧ 2 ≤ A.ncard ∧ 2 ≤ (S \ A).ncard ∧
        {e : V × V | e.1 ∈ A ∧ e.2 ∉ A ∧ G.Adj e.1 e.2}.ncard = 3) →
    (∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    ∃ (Q : Set V) (s : V → Bool) (l h : Bool → V) (r : V → V → V)
      (M : SimpleGraph V), Q ⊆ S ∧ Q.ncard = 4 ∧ (S \ Q).ncard < S.ncard ∧
      (let U := S \ Q
       4 ≤ U.ncard ∧ (∀ x y, M.Adj x y → x ∈ U) ∧
       (∀ a b (P : V → Prop),
         (∀ x y, M.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
         ∀ x ∈ U, ∀ y ∈ U, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) ∧
       (∀ v ∈ U, (M.neighborSet v).ncard = 3)) ∧
      (∀ i, M.Adj (l i) (h i)) ∧
      (∀ x ∉ Q, BijOn (r x) (G.neighborSet x) (M.neighborSet x)) ∧
      (∀ x ∉ Q, ∀ y ∉ Q, G.Adj x y → r x y = y) ∧
      (∀ u ∈ Q, ∀ x ∉ Q, G.Adj u x →
        (x = l (s u) ∧ r x u = h (s u)) ∨ (x = h (s u) ∧ r x u = l (s u))) ∧
      (∀ u ∈ Q, ∃ t v w, G.neighborSet u = {t, v, w} ∧
        t ∉ Q ∧ v ∈ Q ∧ w ∈ Q ∧ s u = s v ∧ s u ≠ s w)

-- Girth at least five.
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (S : Set V) (G : SimpleGraph V),
    (4 ≤ S.ncard ∧ (∀ x y, G.Adj x y → x ∈ S) ∧
     (∀ a b (P : V → Prop),
       (∀ x y, G.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
       ∀ x ∈ S, ∀ y ∈ S, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) ∧
     (∀ v ∈ S, (G.neighborSet v).ncard = 3)) →
    (¬ ∃ c : V → V → Fin 3, (∀ x y, c x y = c y x) ∧
        ∀ v ∈ S, BijOn (c v) (G.neighborSet v) univ) →
    (∀ T : Set V, ¬ (T.ncard = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v)) →
    (¬ ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
      (∀ x y, F x y = F y x) ∧
      (∀ x y i, i ∈ F x y → G.Adj x y) ∧
      (∀ x y, G.Adj x y → (F x y).ncard = 2) ∧
      (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2)

-- Three-edge cut gluing, including triangle contraction. Only strictly
-- smaller uncolorable graphs may be used on the two shores.
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (S : Set V) (G : SimpleGraph V),
    (4 ≤ S.ncard ∧ (∀ x y, G.Adj x y → x ∈ S) ∧
     (∀ a b (P : V → Prop),
       (∀ x y, G.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
       ∀ x ∈ S, ∀ y ∈ S, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) ∧
     (∀ v ∈ S, (G.neighborSet v).ncard = 3)) →
    (¬ ∃ c : V → V → Fin 3, (∀ x y, c x y = c y x) ∧
        ∀ v ∈ S, BijOn (c v) (G.neighborSet v) univ) →
    ((¬ (∀ T : Set V, ¬ (T.ncard = 3 ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v))) ∨
      (∃ A : Set V, A ⊆ S ∧ 2 ≤ A.ncard ∧ 2 ≤ (S \ A).ncard ∧
        {e : V × V | e.1 ∈ A ∧ e.2 ∉ A ∧ G.Adj e.1 e.2}.ncard = 3)) →
    (∀ (U : Set V) (M : SimpleGraph V), U.ncard < S.ncard →
      (4 ≤ U.ncard ∧ (∀ x y, M.Adj x y → x ∈ U) ∧
       (∀ a b (P : V → Prop),
         (∀ x y, M.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
         ∀ x ∈ U, ∀ y ∈ U, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) ∧
       (∀ v ∈ U, (M.neighborSet v).ncard = 3)) →
      (¬ ∃ c : V → V → Fin 3, (∀ x y, c x y = c y x) ∧
          ∀ v ∈ U, BijOn (c v) (M.neighborSet v) univ) →
      ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
        (∀ x y, F x y = F y x) ∧
        (∀ x y i, i ∈ F x y → M.Adj x y) ∧
        (∀ x y, M.Adj x y → (F x y).ncard = 2) ∧
        (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2)) →
    ∃ (C : Type) (_ : Finite C) (F : V → V → Set C),
      (∀ x y, F x y = F y x) ∧
      (∀ x y i, i ∈ F x y → G.Adj x y) ∧
      (∀ x y, G.Adj x y → (F x y).ncard = 2) ∧
      (∀ v i, {x | i ∈ F v x}.Nonempty → {x | i ∈ F v x}.ncard = 2)

variable {S Q : Set V} {G M : SimpleGraph V} {s : V → Bool}
  {l h : Bool → V} {r : V → V → V}

-- A single symmetric extension serves both kinds of edge labels.
private theorem paint {A : Type} (fr : Frame G M Q s l h r)
    (L : V → V → A) (sym : ∀ x y, L x y = L y x) (P : Bool → A) (R z : A) :
    ∃ D : V → V → A, (∀ x y, D x y = D y x) ∧
      (∀ x y, ¬ G.Adj x y → D x y = z) ∧
      (∀ x ∉ Q, ∀ y, G.Adj x y → D x y = L x (r x y)) ∧
      ∀ u ∈ Q, ∃ t v w, G.neighborSet u = {t, v, w} ∧ t ≠ v ∧ t ≠ w ∧ v ≠ w ∧
        D u t = L (l (s u)) (h (s u)) ∧ D u v = P (s u) ∧ D u w = R := by
  classical
  obtain ⟨_, _, fixed, leg, row⟩ := fr
  let D := fun x y => if G.Adj x y then
      if x ∈ Q then
        if y ∈ Q then (if s x = s y then P (s x) else R)
        else L (l (s x)) (h (s x))
      else L x (r x y)
    else z
  have cross : ∀ u ∈ Q, ∀ x ∉ Q, G.Adj u x → D u x = D x u := by
    intro u hu x hx e
    simp only [D, if_pos e, if_pos (SimpleGraph.Adj.symm e), if_pos hu, if_neg hx]
    rcases leg u hu x hx e with ⟨a,b⟩ | ⟨a,b⟩
    · rw [b, a]
    · rw [b, a, sym (l (s u)) (h (s u))]
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases e : G.Adj x y
    · by_cases hx : x ∈ Q
      · by_cases hy : y ∈ Q
        · simp only [D, if_pos e, if_pos (SimpleGraph.Adj.symm e), if_pos hx, if_pos hy]
          by_cases a : s x = s y
          · simp [a]
          · rw [if_neg a, if_neg (Ne.symm a)]
        · exact cross x hx y hy e
      · by_cases hy : y ∈ Q
        · exact Eq.symm (cross y hy x hx (SimpleGraph.Adj.symm e))
        · simp only [D, if_pos e, if_pos (SimpleGraph.Adj.symm e), if_neg hx, if_neg hy]
          rw [fixed x hx y hy e, fixed y hy x hx (SimpleGraph.Adj.symm e), sym x y]
    · have f : ¬ G.Adj y x := fun a => e (SimpleGraph.Adj.symm a)
      simp only [D, if_neg e, if_neg f]
  · intro x y e
    simp only [D, if_neg e]
  · intro x hx y e
    simp only [D, if_pos e, if_neg hx]
  · intro u hu
    obtain ⟨t,v,w,N,ht,hv,hw,a,b⟩ := row u hu
    have et : G.Adj u t := show t ∈ G.neighborSet u by simp [N]
    have ev : G.Adj u v := show v ∈ G.neighborSet u by simp [N]
    have ew : G.Adj u w := show w ∈ G.neighborSet u by simp [N]
    refine ⟨t,v,w,N,fun e => ht (Eq.symm e ▸ hv),fun e => ht (Eq.symm e ▸ hw),
      fun e => b (a.trans (congrArg s e)),?_,?_,?_⟩
    · simp only [D, if_pos et, if_pos hu, if_neg ht]
    · simp only [D, if_pos ev, if_pos hu, if_pos hv, if_pos a]
    · simp only [D, if_pos ew, if_pos hu, if_pos hw, if_neg b]

-- Pick a common transverse color avoiding the two leg colors. Each
-- side then has a unique remaining longitudinal color.
private theorem palette (B : Bool → Fin 3) :
    ∃ (P : Bool → Fin 3) (R : Fin 3), ∀ i,
      B i ≠ P i ∧ B i ≠ R ∧ P i ≠ R ∧ ∀ j, j = B i ∨ j = P i ∨ j = R := by
  have pick : ∀ a b : Fin 3, ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by decide
  have last : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3,
      a ≠ c ∧ c ≠ b ∧ ∀ j, j = a ∨ j = c ∨ j = b := by decide
  obtain ⟨R,h₀,h₁⟩ := pick (B false) (B true)
  have diff : ∀ i, B i ≠ R := by intro i; cases i <;> assumption
  choose P hp using fun i => last (B i) R (diff i)
  exact ⟨P,R,fun i => ⟨(hp i).1, diff i, (hp i).2⟩⟩

private theorem pull (fr : Frame G M Q s l h r)
    (cM : Colorable (S \ Q) M) : Colorable S G := by
  obtain ⟨c,sym,bij⟩ := cM
  obtain ⟨P,R,hp⟩ := palette (fun i => c (l i) (h i))
  obtain ⟨D,sd,_,out,row⟩ := paint fr c sym P R 0
  refine ⟨D,sd,?_⟩
  intro u hu
  by_cases hq : u ∈ Q
  · obtain ⟨t,v,w,N,_,_,_,ht,hv,hw⟩ := row u hq
    obtain ⟨a,b,d,all⟩ := hp (s u)
    have tv : D u t ≠ D u v := by rw [ht,hv]; exact a
    have tw : D u t ≠ D u w := by rw [ht,hw]; exact b
    have vw : D u v ≠ D u w := by rw [hv,hw]; exact d
    rw [N]
    refine ⟨fun _ _ => mem_univ _, ?_, ?_⟩
    · intro x hx y hy e
      simp only [mem_insert_iff, mem_singleton_iff] at hx hy
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
        subst x <;> subst y
      · rfl
      · exact (tv e).elim
      · exact (tw e).elim
      · exact (tv (Eq.symm e)).elim
      · rfl
      · exact (vw e).elim
      · exact (tw (Eq.symm e)).elim
      · exact (vw (Eq.symm e)).elim
      · rfl
    · intro j _
      rcases all j with a₁ | a₁ | a₁
      · exact ⟨t, by simp, ht.trans (Eq.symm a₁)⟩
      · exact ⟨v, by simp, hv.trans (Eq.symm a₁)⟩
      · exact ⟨w, by simp, hw.trans (Eq.symm a₁)⟩
  · have bc := (bij u ⟨hu,hq⟩).comp (fr.2.1 u hq)
    refine ⟨fun _ _ => mem_univ _, ?_, ?_⟩
    · intro x hx y hy e
      rw [out u hq x hx, out u hq y hy] at e
      exact bc.2.1 hx hy e
    · intro j hj
      obtain ⟨x,hx,e⟩ := bc.2.2 hj
      exact ⟨x,hx,(out u hq x hx).trans e⟩

private theorem pairs {C : Type} (B : Bool → Set C) (sz : ∀ i, (B i).ncard = 2) :
    ∃ (P : Bool → Set (Option C)) (R : Set (Option C)), ∀ i,
      ∃ a b d, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
        some '' B i = {a,b} ∧ P i = {a,d} ∧ R = {b,d} := by
  classical
  by_cases meet : ∃ b, b ∈ B false ∧ b ∈ B true
  · obtain ⟨b,h₀,h₁⟩ := meet
    have hb : ∀ i, b ∈ B i := by intro i; cases i <;> assumption
    have rest : ∀ i, ∃ a, a ≠ b ∧ B i = {a,b} := by
      intro i
      obtain ⟨x,y,n,e⟩ := Set.ncard_eq_two.mp (sz i)
      have m := hb i
      rw [e, mem_insert_iff, mem_singleton_iff] at m
      rcases m with m | m
      · subst b
        exact ⟨y,Ne.symm n,e.trans (Set.pair_comm x y)⟩
      · subst b
        exact ⟨x,n,e⟩
    choose a ha using rest
    refine ⟨fun i => {some (a i),none}, {some b,none}, ?_⟩
    intro i
    refine ⟨some (a i),some b,none,fun e => (ha i).1 (Option.some.inj e),
      by simp,by simp,?_,rfl,rfl⟩
    rw [(ha i).2]
    exact Set.image_pair _ _ _
  · obtain ⟨a,b,ab,e⟩ := Set.ncard_eq_two.mp (sz false)
    obtain ⟨c,d,cd,f⟩ := Set.ncard_eq_two.mp (sz true)
    have ad : a ≠ d := fun g => meet ⟨a,by simp [e],by simp [f,g]⟩
    have bd : b ≠ d := fun g => meet ⟨b,by simp [e],by simp [f,g]⟩
    have cb : c ≠ b := fun g => meet ⟨c,by simp [e,g],by simp [f]⟩
    refine ⟨(fun i => if i then {some c,some b} else {some a,some d}),
      {some b,some d}, ?_⟩
    intro i
    cases i
    · exact ⟨some a,some b,some d,by simpa using ab,by simpa using ad,
        by simpa using bd,by rw [e]; exact Set.image_pair _ _ _,rfl,rfl⟩
    · exact ⟨some c,some d,some b,by simpa using cd,by simpa using cb,
        by simpa using Ne.symm bd,by rw [f]; exact Set.image_pair _ _ _,rfl,Set.pair_comm _ _⟩

private theorem corner {C : Type} {D : V → Set C} {t v w : V} {a b d : C}
    (tv : t ≠ v) (tw : t ≠ w) (vw : v ≠ w)
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (ht : D t = {a,b}) (hv : D v = {a,d}) (hw : D w = {b,d})
    (sub : ∀ x i, i ∈ D x → x ∈ ({t,v,w} : Set V)) :
    (∀ x ∈ ({t,v,w} : Set V), (D x).ncard = 2) ∧
    ∀ i, {x | i ∈ D x}.Nonempty → {x | i ∈ D x}.ncard = 2 := by
  constructor
  · intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact Set.ncard_eq_two.mpr ⟨a,b,ab,ht⟩
    · exact Set.ncard_eq_two.mpr ⟨a,d,ad,hv⟩
    · exact Set.ncard_eq_two.mpr ⟨b,d,bd,hw⟩
  · rintro i ⟨y,hy⟩
    have desc : ∀ x, i ∈ D x ↔
        (x = t ∧ (i = a ∨ i = b)) ∨ (x = v ∧ (i = a ∨ i = d)) ∨
          (x = w ∧ (i = b ∨ i = d)) := by
      intro x
      constructor
      · intro m
        have h := sub x i m
        simp only [mem_insert_iff, mem_singleton_iff] at h
        rcases h with rfl | rfl | rfl
        · exact Or.inl ⟨rfl,by simpa [ht] using m⟩
        · exact Or.inr (Or.inl ⟨rfl,by simpa [hv] using m⟩)
        · exact Or.inr (Or.inr ⟨rfl,by simpa [hw] using m⟩)
      · rintro (⟨rfl,m⟩ | ⟨rfl,m⟩ | ⟨rfl,m⟩)
        · simpa [ht] using m
        · simpa [hv] using m
        · simpa [hw] using m
    have active : i = a ∨ i = b ∨ i = d := by
      have m := (desc y).mp hy
      tauto
    rcases active with ia | ib | id' <;> subst i
    · refine Set.ncard_eq_two.mpr ⟨t,v,tv,?_⟩
      ext x
      rw [Set.mem_ofPred_eq]
      simp [desc,ab,ad]
    · refine Set.ncard_eq_two.mpr ⟨t,w,tw,?_⟩
      ext x
      rw [Set.mem_ofPred_eq]
      simp [desc,Ne.symm ab,bd]
    · refine Set.ncard_eq_two.mpr ⟨v,w,vw,?_⟩
      ext x
      rw [Set.mem_ofPred_eq]
      simp [desc,Ne.symm ad,Ne.symm bd]

private theorem liftCover (fr : Frame G M Q s l h r) (cm : Cover M) : Cover G := by
  classical
  obtain ⟨C,fin,F,sym,supp,two,deg⟩ := cm
  let _ : Finite C := fin
  let L := fun x y => some '' F x y
  have ls : ∀ x y, L x y = L y x := by
    intro x y
    unfold L
    rw [sym x y]
  obtain ⟨P,R,hp⟩ := pairs (fun i => F (l i) (h i))
    (fun i => two _ _ (fr.1 i))
  obtain ⟨D,sd,zero,out,row⟩ := paint fr L ls P R ∅
  have ds : ∀ x y i, i ∈ D x y → G.Adj x y := by
    intro x y i m
    by_contra n
    rw [zero x y n] at m
    exact m
  have inside : ∀ u ∈ Q, (∀ x ∈ G.neighborSet u, (D u x).ncard = 2) ∧
      ∀ i, {x | i ∈ D u x}.Nonempty → {x | i ∈ D u x}.ncard = 2 := by
    intro u hu
    obtain ⟨t,v,w,N,tv,tw,vw,ht,hv,hw⟩ := row u hu
    obtain ⟨a,b,d,ab,ad,bd,e,f,g⟩ := hp (s u)
    rw [N]
    apply corner tv tw vw ab ad bd (ht.trans e) (hv.trans f) (hw.trans g)
    intro x i m
    rw [← N]
    exact ds u x i m
  refine ⟨Option C,inferInstance,D,sd,ds,?_,?_⟩
  · intro u x e
    by_cases hu : u ∈ Q
    · exact (inside u hu).1 x e
    rw [out u hu x e]
    obtain ⟨a,b,n,p⟩ := Set.ncard_eq_two.mp (two u (r u x) ((fr.2.1 u hu).1 e))
    exact Set.ncard_eq_two.mpr ⟨some a,some b,fun g => n (Option.some.inj g),
      by simp [L, p, Set.image_pair]⟩
  · intro u i active
    by_cases hu : u ∈ Q
    · exact (inside u hu).2 i active
    have br := fr.2.1 u hu
    obtain ⟨x,m⟩ := active
    have ex := ds u x i m
    change i ∈ D u x at m
    rw [out u hu x ex] at m
    obtain ⟨j,hj,rfl⟩ := m
    have mem : ∀ y, G.Adj u y → (some j ∈ D u y ↔ j ∈ F u (r u y)) := by
      intro y e
      rw [out u hu y e]
      simp [L, Set.mem_image]
    have tr : BijOn (r u) {y | some j ∈ D u y} {y | j ∈ F u y} := by
      refine ⟨?_,?_,?_⟩
      · intro y hy
        exact (mem y (ds u y _ hy)).mp hy
      · intro y hy z hz e
        exact br.2.1 (ds u y _ hy) (ds u z _ hz) e
      · intro y hy
        obtain ⟨z,hz,rfl⟩ := br.2.2 (supp u y j hy)
        exact ⟨z,(mem z hz).mpr hy,rfl⟩
    exact tr.ncard_eq.trans (deg u j ⟨r u x,hj⟩)

private theorem reduce [Fintype V] (h₁ : H1) (h₂ : H2) (h₃ : H3)
    (n : ℕ) : ∀ (S : Set V) (G : SimpleGraph V), S.ncard ≤ n →
      Base S G → ¬ Colorable S G → Cover G := by
  classical
  induction n with
  | zero =>
    intro S G le base _
    have size := base.1
    omega
  | succ n ih =>
    intro S G le base nc
    have smaller : ∀ (U : Set V) (M : SimpleGraph V), U.ncard < S.ncard →
        Base U M → ¬ Colorable U M → Cover M := by
      intro U M lt bm nm
      exact ih U M (by omega) bm nm
    by_cases free : Free G
    · by_cases sq : Square G
      · by_cases cut : Cut S G
        · exact h₃ V S G base nc (Or.inr cut) smaller
        obtain ⟨Q,s,l,h,r,M,_,_,lt,bm,fr⟩ := h₁ V S G base nc free cut sq
        have f : Frame G M Q s l h r := fr
        exact liftCover f (smaller _ M lt bm (fun c => nc (pull f c)))
      · exact h₂ V S G base nc free sq
    · exact h₃ V S G base nc (Or.inl free) smaller

theorem main : H1 → H2 → H3 → OMA.R_opg_the_circular_embedding_conjecture_R2_H1_R1.H2 := by
  intro h₁ h₂ h₃ V inst S G size supp strong cubic nc _
  exact reduce h₁ h₂ h₃ S.ncard S G le_rfl ⟨size,supp,strong,cubic⟩ nc

end OMA.R_opg_the_circular_embedding_conjecture_R2_H1_R1_H2_R1
