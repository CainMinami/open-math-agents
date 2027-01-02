import OMAReductions.R_mo_251558_R3_H2_R1

-- Reduction mo-251558.R3.H2.R1.H2.R2
-- Credit: @Dirac-sea1
-- Source: https://mathoverflow.net/questions/251558 (Joao Costalonga)

/-!
# Prescribed edges and paths to private contacts

This is an alternative reduction of the ordered-cover step. It does
not use the two open premises of mo-251558.R3.H2.R1.H2.R1. Use vertices
as units of length, including the label vertices.

Require certain ordinary edges D in a path. A success either beats
the spine between its ends with all requirements, or reaches an end
of a released edge without shortening and keeps all other requirements.
Allow holes in the cover during the induction. A path not shorter than
the spine, keeping D and ending at a hole, also counts then.

* H1 is a local rerouting question with no lower bound on row sizes.
  Test an independent set after removing the required edges. Can it
  serve the terminal region and all its remaining ordinary neighbors
  without a success? This version permits arbitrarily many requirements.
* H2 asks about full covers where each label has a long path to a
  private contact without that label. The required edges are a nonempty
  matching away from the first position. Paths to the row of an unused
  label have to orient the requirements touching that row inwards.
  For k labels the spine has at most 2k(k-1)+1 positions. There is no
  bound on k.

Induct on the sum of the numbers of positions and labels. Suppressing
a hole creates a required edge. Removing a label exposes an endpoint.
Rotating a path to this endpoint restricts the directions available to
required edges. On the other edges, ordered label pairs cannot repeat.
Together these give the size bound. The hypotheses and main theorem
are conditional. The proof uses the thinning lemma of @MonMothma1ABY.
The elementary list and final witness lemmas are adapted from our
mo-251558.R3.H2.R1.H2.R1, merged in PR 409953.
-/

namespace OMA.R_mo_251558_R3_H2_R1_H2_R2

open Finset
open OMA.R_mo_251558_R3_H2_R1.HubCore (thin)

/-- Terminal service with arbitrary prescribed edges. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (L : List V) (s t : V)
    (B : Finset V) (F : V → Finset V) (D : Finset (Sym2 V)),
    let E := fun W : List V => ((W.zip W.tail).map fun p => s(p.1,p.2)).toFinset
    let free := fun x y => s(x,y) ∈ E L ∧ s(x,y) ∉ D
    let path := fun (Q : List V) z =>
      Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some z ∧
      Q.IsChain (fun x y => s(x,y) ∈ E L ∨ x ∈ B ∧ y ∈ F x ∨ y ∈ B ∧ x ∈ F y)
    let serves := fun (X : Set V) y => ∃ h ∈ B, y ∈ F h ∧ ∃ z ∈ X, z ∈ F h
    L.Nodup → L.head? = some s → L.getLast? = some t → D ⊆ E L →
    (∀ h ∈ B, h ∉ L ∧ F h ⊆ L.toFinset) →
    (∃ X : Set V, (∀ x ∈ X, x ∈ L) ∧ (∀ x ∈ X, ∀ y ∈ X, ¬free x y) ∧
      (t ∉ X ∧ serves X t ∨ t ∈ X ∧ ∃ y, free t y) ∧
      ∀ x ∈ X, ∀ y, free x y → serves X y) →
    ∃ Q z, path Q z ∧ L.length ≤ Q.length ∧
      ((z = t ∧ L.length < Q.length ∧ D ⊆ E Q) ∨
        ∃ u, s(z,u) ∈ D ∧ s(z,u) ∉ E Q ∧ D ⊆ insert s(z,u) (E Q))

/-- A matched set of requirements and witnesses for private contacts. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (L : List V) (s t : V)
    (B : Finset V) (F : V → Finset V) (D : Finset (Sym2 V)),
    let E := fun W : List V => ((W.zip W.tail).map fun p => s(p.1,p.2)).toFinset
    let free := fun x y => s(x,y) ∈ E L ∧ s(x,y) ∉ D
    let path := fun (Q : List V) z =>
      Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some z ∧
      Q.IsChain (fun x y => s(x,y) ∈ E L ∨ x ∈ B ∧ y ∈ F x ∨ y ∈ B ∧ x ∈ F y)
    let serves := fun (X : Set V) y => ∃ h ∈ B, y ∈ F h ∧ ∃ z ∈ X, z ∈ F h
    L.Nodup → L.head? = some s → L.getLast? = some t → D ⊆ E L →
    (∀ x ∈ L, ∃ h ∈ B, x ∈ F h) →
    (∀ h ∈ B, h ∉ L ∧ 3 ≤ (F h).card ∧ F h ⊆ L.toFinset) →
    D.Nonempty → (∀ x, s(s,x) ∉ D) → (∀ x y z, s(x,y) ∈ D → s(x,z) ∈ D → y = z) →
    L.length ≤ 2 * (B.card * (B.card - 1)) + 1 →
    (∀ h ∈ B, ∀ g ∈ B, h ≠ g → ∀ x ∈ F h, x ∈ F g → (F h).card = 3) →
    (∀ h ∈ B, ∃ Q z, path Q z ∧ D ⊆ E Q ∧ L.length ≤ Q.length ∧ h ∉ Q ∧
      z ∈ F h ∧ ∀ g ∈ B, z ∈ F g → g = h) →
    (∀ h ∈ B, ∀ x ∈ F h, ∀ y ∈ F h, s(x,y) ∉ E L) →
    (∀ h ∈ B, ∀ Q z, path Q z → D ⊆ E Q → L.length ≤ Q.length → h ∉ Q → z ∈ F h →
      ∀ x ∈ F h, ∀ y, s(x,y) ∈ D → (y,x) ∈ Q.zip Q.tail) →
    (∀ J ⊂ B, ∃ Q z, path Q z ∧ D ⊆ E Q ∧ L.length ≤ Q.length ∧ z ∈ L ∧
      (∀ h ∈ B, h ∈ Q → h ∈ J) ∧ ∀ h ∈ J, z ∉ F h) →
    (∀ h ∈ B, ∀ g ∈ B, ∀ x y u v, (x,y) ∈ L.zip L.tail → (u,v) ∈ L.zip L.tail →
      s(x,y) ∉ D → s(u,v) ∉ D → x ∈ F h → u ∈ F h → y ∈ F g → v ∈ F g → x = u) →
    (∀ X : Set V, (∀ x ∈ X, x ∈ L) → (∀ x ∈ X, ∀ y ∈ X, ¬free x y) →
      (t ∉ X ∧ serves X t ∨ t ∈ X ∧ ∃ y, free t y) →
      ∃ x ∈ X, ∃ y, free x y ∧ ¬serves X y) →
    ∃ Q z, path Q z ∧ L.length ≤ Q.length ∧
      ((z = t ∧ L.length < Q.length ∧ D ⊆ E Q) ∨
        ∃ u, s(z,u) ∈ D ∧ s(z,u) ∉ E Q ∧ D ⊆ insert s(z,u) (E Q))

/-! ## Lists and the conversion to marked jumps -/

section Lists
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
lemma pairs {L : List V} {x y : V} (h : (x,y) ∈ L.zip L.tail) :
    x ∈ L ∧ y ∈ L := by
  induction L with
  | nil => simp at h
  | cons a l ih =>
    cases l with
    | nil => simp at h
    | cons b l =>
      change (x,y) ∈ (a,b) :: (b :: l).zip l at h
      rcases List.mem_cons.mp h with e | m
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        simp
      obtain ⟨p,q⟩ := ih m
      exact ⟨List.mem_cons_of_mem _ p,List.mem_cons_of_mem _ q⟩

omit [DecidableEq V] in
lemma chain_edges {R : V → V → Prop} {L : List V} :
    L.IsChain R ↔ ∀ x y, (x,y) ∈ L.zip L.tail → R x y := by
  induction L with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.isChain_cons_cons,ih]
      constructor
      · rintro ⟨e,s⟩ x y h
        change (x,y) ∈ (a,b) :: (b :: l).zip l at h
        rcases List.mem_cons.mp h with f|m
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
          exact e
        exact s x y m
      · intro s
        refine ⟨s a b (by simp), ?_⟩
        exact fun x y m => s x y (List.mem_cons_of_mem _ m)

set_option maxHeartbeats 1000000 in
/-- Read a path through actual label vertices as a path of marked transitions.
The carried containment of used labels gives freshness at each step. -/
lemma compress (L : List V) (B : Finset V) (F : V → Finset V)
    (out : ∀ h ∈ B, h ∉ L) (inside : ∀ h ∈ B, ∀ x ∈ F h, x ∈ L)
    (t : V) (et : t ∈ L) :
    let E := fun x y => (x,y) ∈ L.zip L.tail ∨ (y,x) ∈ L.zip L.tail
    let R := fun x y => E x y ∨ (x ∈ B ∧ y ∈ F x) ∨ (y ∈ B ∧ x ∈ F y)
    ∀ (P : List V) (s : V), s ∈ L → P.head? = some s → P.getLast? = some t →
      P.Nodup → P.IsChain R →
      ∃ (W : List V) (J : Finset V) (f : V → V),
        W.Nodup ∧ W.head? = some s ∧ W.getLast? = some t ∧ (∀ x ∈ W, x ∈ L) ∧
        J ⊆ W.toFinset ∧ t ∉ J ∧ Set.InjOn f J ∧ (∀ x ∈ J, f x ∈ B) ∧
        W.IsChain (fun x y => if x ∈ J then x ∈ F (f x) ∧ y ∈ F (f x) else E x y) ∧
        W.length + J.card = P.length ∧ W ⊆ P ∧ ∀ x ∈ J, f x ∈ P := by
  intro E R P
  induction P using List.twoStepInduction with
  | nil => simp
  | singleton a =>
    intro s es hs ht _ _
    have e : a = s := by simpa using hs
    have d : a = t := by simpa using ht
    subst a
    subst s
    exact ⟨[t],∅,id,by simp [et]⟩
  | cons_cons a b l ihl ih =>
    intro s es hs ht nd ch
    have ea : a = s := by simpa using hs
    subst a
    obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨step, ch'⟩ := List.isChain_cons_cons.mp ch
    rw [List.getLast?_cons_cons] at ht
    rcases step with adj|⟨bad,_⟩|⟨bh,sb⟩
    · have eb : b ∈ L := adj.elim (fun h => (pairs h).2) (fun h => (pairs h).1)
      obtain ⟨W,J,f,wn,wh,wt,ws,jw,jt,inj,fb,cw,len,sub,use⟩ := ih b b eb rfl ht nd' ch'
      have sw : s ∉ W := fun m => fresh (sub m)
      have sj : s ∉ J := fun m => sw (List.mem_toFinset.mp (jw m))
      refine ⟨s::W,J,f,List.nodup_cons.mpr ⟨sw,wn⟩,rfl,?_,?_,?_,jt,inj,fb,?_,?_,?_,?_⟩
      · obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp wh
        exact (List.getLast?_cons_cons).trans wt
      · simpa only [List.forall_mem_cons] using And.intro es ws
      · exact fun x m => List.mem_toFinset.mpr
          (List.mem_cons_of_mem _ (List.mem_toFinset.mp (jw m)))
      · obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp wh
        exact List.isChain_cons_cons.mpr ⟨by simpa [sj] using adj,cw⟩
      · simp only [List.length_cons] at len ⊢
        omega
      · exact List.cons_subset_cons _ sub
      · exact fun x m => List.mem_cons_of_mem _ (use x m)
    · exact (out s bad es).elim
    · have bl := out b bh
      cases l with
      | nil =>
        have e : b = t := by simpa using ht
        exact (bl (e.symm ▸ et)).elim
      | cons c r =>
        obtain ⟨bc,cc⟩ := List.isChain_cons_cons.mp ch'
        have cb : c ∈ F b := by
          rcases bc with ab|⟨_,m⟩|⟨h,m⟩
          · exact (bl (ab.elim (fun d => (pairs d).1) (fun d => (pairs d).2))).elim
          · exact m
          · exact (bl (inside c h b m)).elim
        have ec := inside b bh c cb
        obtain ⟨nf,nd''⟩ := List.nodup_cons.mp nd'
        rw [List.getLast?_cons_cons] at ht
        obtain ⟨W,J,f,wn,wh,wt,ws,jw,jt,inj,fb,cw,len,sub,use⟩ := ihl c ec rfl ht nd'' cc
        have sw : s ∉ W := fun m => fresh (List.mem_cons_of_mem _ (sub m))
        have st : s ≠ t := fun e => sw (e.symm ▸ List.mem_of_getLast? wt)
        have sj : s ∉ J := fun m => sw (List.mem_toFinset.mp (jw m))
        let g := Function.update f s b
        have gs : g s = b := by simp [g]
        have other (x : V) (h : x ≠ s) : g x = f x := Function.update_of_ne h _ _
        have same (x : V) (m : x ∈ J) : g x = f x :=
          other x (fun e => sj (e ▸ m))
        refine ⟨s::W,insert s J,g,List.nodup_cons.mpr ⟨sw,wn⟩,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp wh
          exact List.getLast?_cons_cons.trans wt
        · simpa only [List.forall_mem_cons] using And.intro es ws
        · rw [List.toFinset_cons]
          exact Finset.insert_subset_insert s jw
        · simp [jt,Ne.symm st]
        · rw [coe_insert, Set.injOn_insert (show s ∉ (J : Set V) from sj)]
          refine ⟨?_,?_⟩
          · intro x hx y hy e
            rw [same x hx,same y hy] at e
            exact inj hx hy e
          · rintro ⟨x,hx,e⟩
            rw [gs,same x hx] at e
            exact nf (e ▸ use x hx)
        · intro x hx
          rcases mem_insert.mp hx with rfl|m
          · exact gs.symm ▸ bh
          · exact (same x m).symm ▸ fb x m
        · obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp wh
          apply List.isChain_cons_cons.mpr
          refine ⟨by simp [gs,sb,cb],?_⟩
          apply chain_edges.mpr
          intro x y xy
          have xs : x ≠ s := fun e => sw (e ▸ (pairs xy).1)
          have p := chain_edges.mp cw x y xy
          simpa only [mem_insert,xs,false_or,other x xs] using p
        · rw [card_insert_of_notMem sj]
          simp only [List.length_cons] at len ⊢
          omega
        · exact List.cons_subset_cons _ (fun _ m => List.mem_cons_of_mem _ (sub m))
        · intro x hx
          rcases mem_insert.mp hx with rfl|m
          · rw [gs]
            simp
          · rw [same x m]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (use x m))

omit [DecidableEq V] in
lemma unzip {L : List V} {x y : V} :
    (x,y) ∈ L.zip L.tail ↔ ∃ A D, L = A ++ x :: y :: D := by
  induction L with
  | nil => simp
  | cons a l ih =>
    constructor
    · intro h
      cases l with
      | nil => simp at h
      | cons b t =>
        change (x,y) ∈ (a,b) :: (b :: t).zip t at h
        rcases List.mem_cons.mp h with e|m
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
          exact ⟨[],t,rfl⟩
        obtain ⟨A,D,e⟩ := ih.mp m
        exact ⟨a::A,D,by simp only [List.cons_append, ← e]⟩
    · rintro ⟨A,D,e⟩
      cases A with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        exact List.mem_cons_self
      | cons b A =>
        obtain ⟨_,eq⟩ := List.cons.inj e
        have m := ih.mpr ⟨A,D,eq⟩
        cases l with
        | nil => simp at m
        | cons c t =>
          exact List.mem_cons_of_mem _ m

omit [DecidableEq V] in
lemma all_mem {R : V → V → Prop} {P : V → Prop} (step : ∀ x y, R x y → P y)
    {L : List V} (c : L.IsChain R) {s : V} (h : L.head? = some s) (m : P s) :
    ∀ x ∈ L, P x := by
  induction L generalizing s with
  | nil => simp
  | cons a l ih =>
    have e : a = s := by simpa using h
    subst a
    rw [List.forall_mem_cons]
    refine ⟨m,?_⟩
    cases l with
    | nil => simp
    | cons b l =>
      obtain ⟨edge,next⟩ := List.isChain_cons_cons.mp c
      exact ih next rfl (step _ _ edge)

omit [DecidableEq V] in
lemma snoc {R : V → V → Prop} {L : List V} {s z : V}
    (nd : L.Nodup) (sh : L.head? = some s) (tz : L.getLast? = some z)
    (wc : L.IsChain R) (lt : 1 < L.length) :
    ∃ (U : List V) (x : V), L = U ++ [z] ∧ U.Nodup ∧ U.head? = some s ∧
      U.getLast? = some x ∧ U.IsChain R ∧ z ∉ U ∧ R x z := by
  obtain ⟨U,rfl⟩ := List.getLast?_eq_some_iff.mp tz
  have ne : U ≠ [] := fun e => by simp [e] at lt
  obtain ⟨un,_,dis⟩ := List.nodup_append.mp nd
  obtain ⟨uc,_,b⟩ := List.isChain_append.mp wc
  have endU := List.getLast?_eq_some_getLast ne
  rw [List.head?_append_of_ne_nil _ ne] at sh
  exact ⟨U,_,rfl,un,sh,endU,uc,fun m => dis z m z (by simp) rfl,b _ endU _ rfl⟩

end Lists

lemma listed {V : Type} [DecidableEq V] (L : List V) (x y : V) :
    s(x,y) ∈ ((L.zip L.tail).map fun p => s(p.1,p.2)).toFinset ↔
      (x,y) ∈ L.zip L.tail ∨ (y,x) ∈ L.zip L.tail := by
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨a,b⟩, m, eq⟩
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl m
    · exact Or.inr m
  · rintro (m|m)
    · exact ⟨(x,y),m,rfl⟩
    exact ⟨(y,x),m,Sym2.eq_swap⟩

/-! ## Ordinary edges, subpaths and subdivision -/

section Graph
variable {V : Type}
variable {E : List V → Finset (Sym2 V)}
variable (edge : ∀ (L : List V) x y, s(x,y) ∈ E L ↔ (x,y) ∈ L.zip L.tail ∨ (y,x) ∈ L.zip L.tail)
include edge

lemma endpoints {L : List V} {x y : V} (h : s(x,y) ∈ E L) :
    x ∈ L ∧ y ∈ L :=
  ((edge L x y).mp h).elim pairs (fun z => (pairs z).symm)

lemma edge_chain (L : List V) (D : Finset (Sym2 V)) :
    E L ⊆ D ↔ L.IsChain (fun x y => s(x,y) ∈ D) := by
  rw [chain_edges]
  constructor
  · exact fun f x y h => f ((edge L x y).mpr (Or.inl h))
  · intro f p m
    induction p using Sym2.inductionOn with
    | _ x y =>
      rcases (edge L x y).mp m with h|h
      · exact f x y h
      rw [Sym2.eq_swap]
      exact f y x h

lemma all_edges (L : List V) : L.IsChain (fun x y => s(x,y) ∈ E L) :=
  (edge_chain edge L _).mp Subset.rfl

lemma along {R : V → V → Prop} {L : List V} (c : L.IsChain R)
    (sym : ∀ x y, R x y → R y x) {x y : V} (e : s(x,y) ∈ E L) : R x y := by
  rcases (edge L x y).mp e with h|h
  · exact chain_edges.mp c x y h
  exact sym y x (chain_edges.mp c y x h)

lemma sub_edges {R : V → V → Prop} {L : List V}
    (allow : ∀ x y, s(x,y) ∈ E L → R x y) : L.IsChain R :=
  (all_edges edge L).imp allow

lemma no_edge (x : V) : E [x] = ∅ :=
  Finset.eq_empty_of_forall_notMem fun p => by
    induction p using Sym2.inductionOn with
    | _ u v => simp [edge]

variable [DecidableEq V]

lemma e_join {L M : List V} {x y : V} (hl : L.getLast? = some x)
    (hm : M.head? = some y) :
    E (L ++ M) = insert s(x,y) (E L ∪ E M) := by
  apply Subset.antisymm
  · apply (edge_chain edge _ _).mpr
    apply List.isChain_append.mpr
    refine ⟨(all_edges edge _).imp (fun _ _ h => mem_insert_of_mem (mem_union_left _ h)),
      (all_edges edge _).imp (fun _ _ h => mem_insert_of_mem (mem_union_right _ h)), ?_⟩
    intro a ha b hb
    obtain rfl := Option.some.inj (ha.symm.trans hl)
    obtain rfl := Option.some.inj (hb.symm.trans hm)
    exact mem_insert_self _ _
  · obtain ⟨u,v,w⟩ := List.isChain_append.mp (all_edges edge (L ++ M))
    exact insert_subset (w _ hl _ hm) (union_subset ((edge_chain edge _ _).mpr u)
      ((edge_chain edge _ _).mpr v))

lemma e_right {L : List V} {x : V} (hl : L.getLast? = some x) (y : V) :
    E (L ++ [y]) = insert s(x,y) (E L) := by
  rw [e_join edge hl (y:=y) (M:=[y]) rfl,no_edge edge,union_empty]

lemma e_left (x : V) {L : List V} {y : V} (hl : L.head? = some y) :
    E (x :: L) = insert s(x,y) (E L) := by
  change E ([x] ++ L) = _
  rw [e_join edge (L:=[x]) (x:=x) rfl hl,no_edge edge,empty_union]

omit [DecidableEq V] in
lemma e_rev (L : List V) : E L.reverse = E L := by
  have sub (Q : List V) : E Q.reverse ⊆ E Q := by
    apply (edge_chain edge _ _).mpr
    rw [List.isChain_reverse]
    exact (all_edges edge Q).imp fun _ _ h => by rwa [Sym2.eq_swap]
  exact Subset.antisymm (sub L) (by simpa using sub L.reverse)

end Graph

section Lists
variable {V : Type}

lemma cut_edge {L : List V} {x y : V} (h : (x,y) ∈ L.zip L.tail) :
    ∃ A C, L = A ++ C ∧ A.getLast? = some x ∧ C.head? = some y := by
  obtain ⟨A,C,rfl⟩ := unzip.mp h
  exact ⟨A ++ [x],y::C,by simp,by simp,rfl⟩

lemma corner {L M : List V} {x y : V} (hl : L.getLast? = some x)
    (hm : M.head? = some y) : (x,y) ∈ (L++M).zip (L++M).tail := by
  obtain ⟨A,rfl⟩ := List.getLast?_eq_some_iff.mp hl
  obtain ⟨C,rfl⟩ := List.head?_eq_some_iff.mp hm
  exact unzip.mpr ⟨A,C,by simp⟩

lemma joined {L M : List V} {x y : V} (hl : L.getLast? = some x)
    (hm : M.head? = some y) {u v : V} (h : (u,v) ∈ (L++M).zip (L++M).tail) :
    (u,v) ∈ L.zip L.tail ∨ (u,v) ∈ M.zip M.tail ∨ u = x ∧ v = y := by
  let R := fun a b => (a,b) ∈ L.zip L.tail ∨ (a,b) ∈ M.zip M.tail ∨ a=x ∧ b=y
  have k : (L++M).IsChain R := by
    apply List.isChain_append.mpr
    refine ⟨chain_edges.mpr (fun _ _ f => Or.inl f),
      chain_edges.mpr (fun _ _ f => Or.inr (Or.inl f)),?_⟩
    exact fun _ a _ b => Or.inr (Or.inr
      ⟨Option.some.inj (a.symm.trans hl),Option.some.inj (b.symm.trans hm)⟩)
  exact chain_edges.mp k u v h

lemma head_join {L M : List V} {x : V} (hl : L.getLast? = some x) :
    (L ++ M).head? = L.head? :=
  List.head?_append_of_ne_nil _ (by intro e; simp [e] at hl)

lemma last_join {L M : List V} {x : V} (hm : M.head? = some x) :
    (L ++ M).getLast? = M.getLast? := by
  rw [List.getLast?_append]
  cases h : M.getLast? with
  | none => simp [List.getLast?_eq_none_iff.mp h] at hm
  | some y => rfl

lemma avoid_middle {L M : List V} (nd : (L ++ M).Nodup) {p : V} (np : p ∉ L ++ M) :
    (L ++ p :: M).Nodup := by
  obtain ⟨l,r,d⟩ := List.nodup_append.mp nd
  obtain ⟨a,b⟩ := not_or.mp (np ∘ List.mem_append.mpr)
  refine List.nodup_append.mpr ⟨l,List.nodup_cons.mpr ⟨b,r⟩,?_⟩
  intro x m y f eq
  subst y
  rcases List.mem_cons.mp f with eq|i
  · exact a (eq ▸ m)
  exact d x m x i rfl

lemma omit_middle {L M : List V} {p : V} (nd : (L ++ p :: M).Nodup) :
    (L ++ M).Nodup ∧ p ∉ L ++ M := by
  obtain ⟨ln,r,d⟩ := List.nodup_append.mp nd
  obtain ⟨k,rn⟩ := List.nodup_cons.mp r
  exact ⟨List.nodup_append.mpr ⟨ln,rn,fun x m y f => d x m y (List.mem_cons_of_mem _ f)⟩,
    fun g => (List.mem_append.mp g).elim (fun m => d _ m _ List.mem_cons_self rfl) k⟩

lemma no_enter_start {L : List V} {s y : V} (nd : L.Nodup) (sh : L.head? = some s)
    (e : (y,s) ∈ L.zip L.tail) : False := by
  obtain ⟨A,C,h,la,bc⟩ := cut_edge e
  subst L
  rw [head_join la] at sh
  exact (List.nodup_append.mp nd).2.2 _ (List.mem_of_head? sh) _ (List.mem_of_head? bc) rfl

lemma incoming {L : List V} {x y z : V} (nd : L.Nodup)
    (e : (x,z) ∈ L.zip L.tail) (f : (y,z) ∈ L.zip L.tail) : x = y := by
  obtain ⟨A,C,h,la,bc⟩ := cut_edge e
  subst L
  rcases joined la bc f with a|b|u
  · exact False.elim ((List.nodup_append.mp nd).2.2 _ (pairs a).2 _ (List.mem_of_head? bc) rfl)
  · exact False.elim (no_enter_start nd.of_append_right bc b)
  exact u.1.symm

lemma not_both {L : List V} {x y : V} (nd : L.Nodup)
    (e : (x,y) ∈ L.zip L.tail) (f : (y,x) ∈ L.zip L.tail) : False := by
  obtain ⟨A,C,h,la,bc⟩ := cut_edge e
  subst L
  have dz := (List.nodup_append.mp nd).2.2
  rcases joined la bc f with a|b|u
  · exact dz _ (pairs a).1 _ (List.mem_of_head? bc) rfl
  · exact dz _ (List.mem_of_getLast? la) _ (pairs b).2 rfl
  exact dz _ (List.mem_of_getLast? la) _ (List.mem_of_head? bc) u.1.symm

lemma no_exit {L : List V} {t y : V} (nd : L.Nodup) (lt : L.getLast? = some t)
    (e : (t,y) ∈ L.zip L.tail) : False := by
  obtain ⟨A,C,h,la,bc⟩ := cut_edge e
  subst L
  rw [last_join bc] at lt
  exact (List.nodup_append.mp nd).2.2 _ (List.mem_of_getLast? la) _ (List.mem_of_getLast? lt) rfl

lemma outgoing {L : List V} {x y z : V} (nd : L.Nodup)
    (e : (x,y) ∈ L.zip L.tail) (f : (x,z) ∈ L.zip L.tail) : y = z := by
  obtain ⟨A,C,h,la,bc⟩ := cut_edge e
  subst L
  rcases joined la bc f with a|b|u
  · exact False.elim (no_exit nd.of_append_left la a)
  · exact False.elim ((List.nodup_append.mp nd).2.2 _ (List.mem_of_getLast? la) _ (pairs b).1 rfl)
  exact u.2.symm

lemma successor {L : List V} {x t : V} (lt : L.getLast? = some t) (m : x ∈ L)
    (ne : x ≠ t) : ∃ y, (x,y) ∈ L.zip L.tail := by
  obtain ⟨A,C,rfl⟩ := List.append_of_mem m
  cases C with
  | nil => exact False.elim (ne (by simpa using lt))
  | cons y C => exact ⟨y,unzip.mpr ⟨A,C,rfl⟩⟩

lemma predecessor {L : List V} {x s : V} (ls : L.head? = some s) (m : x ∈ L)
    (ne : x ≠ s) : ∃ y, (y,x) ∈ L.zip L.tail := by
  obtain ⟨A,C,rfl⟩ := List.append_of_mem m
  have n : A ≠ [] := by rintro rfl; exact ne (Option.some.inj ls)
  exact ⟨_,corner (List.getLast?_eq_some_getLast n) (M:=x::C) rfl⟩

lemma two_fresh {A M C : List V} (nd : (A ++ M ++ C).Nodup)
    {h g : V} (h0 : h ∉ A ++ M ++ C) (g0 : g ∉ A ++ M ++ C) (ne : h ≠ g) :
    (A ++ h :: M.reverse ++ g :: C).Nodup := by
  have pe : (A ++ M.reverse ++ C).Perm (A ++ M ++ C) :=
    ((List.reverse_perm M).append_left A).append_right C
  have an := pe.nodup_iff.mpr nd
  have pn : g ∉ A ++ M.reverse ++ C := fun m => g0 (pe.mem_iff.mp m)
  have an0 := avoid_middle an pn
  rw [List.append_assoc] at an0 ⊢
  apply avoid_middle an0
  simp at h0 ⊢
  tauto

end Lists

section Graph
variable {V : Type} [DecidableEq V]
variable {E : List V → Finset (Sym2 V)}
variable (edge : ∀ (L : List V) x y, s(x,y) ∈ E L ↔ (x,y) ∈ L.zip L.tail ∨ (y,x) ∈ L.zip L.tail)
include edge

lemma triangle {A C : List V} {a b : V} (nd : (A ++ C).Nodup)
    (la : A.getLast? = some a) (bc : C.head? = some b) (p : V) :
    E (A ++ p :: C) =
      insert s(a,p) (insert s(p,b) ((E (A ++ C)).erase s(a,b))) := by
  have bp : b ∉ A := fun m =>
    (List.nodup_append.mp nd).2.2 _ m _ (List.mem_of_head? bc) rfl
  have an : a ∉ C := fun m =>
    (List.nodup_append.mp nd).2.2 _ (List.mem_of_getLast? la) _ m rfl
  have miss : s(a,b) ∉ E A ∪ E C := by
    intro h
    rcases mem_union.mp h with h|h
    · exact bp (endpoints edge h).2
    exact an (endpoints edge h).1
  rw [e_join edge la (M:=p::C) (y:=p) rfl, e_left edge p bc,e_join edge la bc,
    erase_insert miss, union_insert]

lemma add_at {Q : List V} (nd : Q.Nodup) {a b : V} (e : s(a,b) ∈ E Q)
    {p : V} (np : p ∉ Q) :
    ∃ W : List V, W.Nodup ∧ W.head? = Q.head? ∧ W.getLast? = Q.getLast? ∧
      W.length = Q.length + 1 ∧ E W = insert s(a,p) (insert s(p,b) ((E Q).erase s(a,b))) := by
  have go (u v : V) (m : (u,v) ∈ Q.zip Q.tail) :
      ∃ W : List V, W.Nodup ∧ W.head? = Q.head? ∧ W.getLast? = Q.getLast? ∧
        W.length = Q.length + 1 ∧ E W = insert s(u,p) (insert s(p,v) ((E Q).erase s(u,v))) := by
    obtain ⟨A,C,h,la,bc⟩ := cut_edge m
    subst Q
    refine ⟨_,avoid_middle nd np,by rw [head_join la,head_join la],?_,
      by simp [Nat.add_assoc],triangle edge nd la bc p⟩
    rw [last_join bc,last_join (M:=p::C) (x:=p) rfl]
    change ([p] ++ C).getLast? = _
    exact last_join bc
  rcases (edge Q a b).mp e with h|h
  · exact go a b h
  obtain ⟨W,d,w,r,l,z⟩ := go b a h
  refine ⟨W,d,w,r,l,?_⟩
  rw [z,Sym2.eq_swap (a:=b) (b:=p),Sym2.eq_swap (a:=p) (b:=a),
    Sym2.eq_swap (a:=b) (b:=a),Finset.insert_comm]

/-! ## Induction with prescribed edges and holes -/

omit [DecidableEq V] in
lemma on_list {L Q : List V} {B : Finset V} {F : V → Finset V}
    (sub : ∀ h ∈ B, ∀ x ∈ F h, x ∈ L)
    {s : V} (ls : L.head? = some s) (qs : Q.head? = some s)
    (walk : Q.IsChain (fun x y => s(x,y) ∈ E L ∨ x ∈ B ∧ y ∈ F x ∨ y ∈ B ∧ x ∈ F y)) :
    ∀ x ∈ Q, x ∈ L ∨ x ∈ B := by
  refine all_mem ?_ walk qs (Or.inl (List.mem_of_head? ls))
  rintro x y (e|⟨i,m⟩|⟨i,_⟩)
  · exact Or.inl (endpoints edge e).2
  · exact Or.inl (sub x i y m)
  exact Or.inr i

section Success

variable {solved : List V → V → V → Finset V → (V → Finset V) → Finset (Sym2 V) → Prop}
variable (state : ∀ L s t B F D, solved L s t B F D ↔
    ∃ (Q : List V) (z : V), Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some z ∧
      Q.IsChain (fun x y => s(x,y) ∈ E L ∨ x ∈ B ∧ y ∈ F x ∨ y ∈ B ∧ x ∈ F y) ∧
      L.length ≤ Q.length ∧
      ((z = t ∧ L.length < Q.length ∧ D ⊆ E Q) ∨
        (z ∈ L ∧ (∀ h ∈ B, z ∉ F h) ∧ D ⊆ E Q) ∨
        ∃ u, s(z,u) ∈ D ∧ s(z,u) ∉ E Q ∧ D ⊆ insert s(z,u) (E Q)))
include state

set_option maxHeartbeats 1200000 in
/-- Insert an uncovered position in a required edge. A path releasing
this edge ends on one side and can simply walk to the new position. -/
lemma put_back {L : List V} {s t : V} {B : Finset V} {F : V → Finset V}
    {D : Finset (Sym2 V)} {a b p : V}
    {M : List V} (big : E M = insert s(a,p) (insert s(p,b) ((E L).erase s(a,b))))
    (length : M.length = L.length + 1) (sub : L ⊆ M)
    (ls : L.head? = some s) (de : D ⊆ E M)
    (pm : p ∈ M) (pn : p ∉ L) (pb : p ∉ B) (hole : ∀ h ∈ B, p ∉ F h)
    (rows : ∀ h ∈ B, F h ⊆ L.toFinset)
    (ok : solved L s t B F (insert s(a,b) (D ∩ (E L).erase s(a,b)))) :
    solved M s t B F D := by
  let Z := (E L).erase s(a,b)
  let K := insert s(a,b) (D ∩ Z)
  obtain ⟨Q,z,nd,sh,zt,w,len,good⟩ := (state _ _ _ _ _ _).mp ok
  have np : p ∉ Q := by
    intro e
    exact (on_list edge (fun h i x m => List.mem_toFinset.mp (rows h i m)) ls sh w p e).elim pn pb
  let R := fun x y => s(x,y) ∈ E M ∨ x ∈ B ∧ y ∈ F x ∨ y ∈ B ∧ x ∈ F y
  have sym (x y : V) (e : s(x,y) ∈ E L ∨ x ∈ B ∧ y ∈ F x ∨ y ∈ B ∧ x ∈ F y) :
      s(y,x) ∈ E L ∨ y ∈ B ∧ x ∈ F y ∨ x ∈ B ∧ y ∈ F x := by
    rw [Sym2.eq_swap]
    tauto
  have back (x y : V) (m : s(x,y) ∈ (E Q).erase s(a,b)) : R x y := by
    obtain ⟨ne,e⟩ := mem_erase.mp m
    rcases along edge w sym e with u|u
    · exact Or.inl (by rw [big]; exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨ne,u⟩)))
    exact Or.inr u
  apply (state _ _ _ _ _ _).mpr
  by_cases used : s(a,b) ∈ E Q
  · obtain ⟨W,wn,ws,we,wl,ew⟩ := add_at edge nd used np
    have wc : W.IsChain R := by
      apply sub_edges edge
      intro x y m
      rw [ew] at m
      rcases mem_insert.mp m with h|h
      · exact Or.inl (by rw [big,h]; exact mem_insert_self _ _)
      rcases mem_insert.mp h with h|h
      · exact Or.inl (by rw [big,h]; simp)
      exact back x y h
    refine ⟨W,z,wn,ws.trans sh,we.trans zt,wc,by omega,?_⟩
    have carry (e : Sym2 V) (m : e ∈ D) : e ∈ E W ∨ (e ∈ K ∧ e ∉ E Q) := by
      have a0 := de m
      rw [big] at a0
      rw [ew]
      rcases mem_insert.mp a0 with rfl|h
      · exact Or.inl (mem_insert_self _ _)
      rcases mem_insert.mp h with rfl|h
      · left; simp
      by_cases q : e ∈ E Q
      · exact Or.inl (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp h).1,q⟩)))
      exact Or.inr ⟨mem_insert_of_mem (mem_inter.mpr ⟨m,h⟩),q⟩
    have all (r : K ⊆ E Q) : D ⊆ E W :=
      fun e m => (carry e m).resolve_right (fun h => h.2 (r h.1))
    rcases good with ⟨e,q,r⟩|⟨f,g,r⟩|⟨u,h,v,r⟩
    · exact Or.inl ⟨e,by omega,all r⟩
    · exact Or.inr (Or.inl ⟨sub f,g,all r⟩)
    right; right
    have ne : s(z,u) ≠ s(a,b) := by intro c; exact v (c.symm ▸ used)
    have e := mem_inter.mp ((mem_insert.mp h).resolve_left ne)
    have notp (x y : V) (e : s(x,y) ∈ Z) : x ≠ p ∧ y ≠ p := by
      obtain ⟨m,f⟩ := endpoints edge (mem_erase.mp e).2
      exact ⟨fun a0 => pn (a0 ▸ m),fun a0 => pn (a0 ▸ f)⟩
    have zv := notp z u e.2
    refine ⟨u,e.1,?_,?_⟩
    · rw [ew,mem_insert,mem_insert,mem_erase,Sym2.eq_iff,Sym2.eq_iff]
      tauto
    intro f m
    rcases carry f m with a0|⟨a0,b0⟩
    · exact mem_insert_of_mem a0
    exact mem_insert.mpr (Or.inl ((mem_insert.mp (r a0)).resolve_right b0))
  · have h : z = a ∨ z = b := by
      rcases good with ⟨_,_,r⟩|⟨_,_,r⟩|⟨u,_,_,r⟩
      · exact False.elim (used (r (mem_insert_self _ _)))
      · exact False.elim (used (r (mem_insert_self _ _)))
      have c : s(a,b) = s(z,u) := (mem_insert.mp (r (mem_insert_self _ _))).resolve_right used
      exact (Sym2.eq_iff.mp c).elim (fun g => Or.inl g.1.symm) (fun g => Or.inr g.2.symm)
    have mem : s(z,p) ∈ E M := by
      rw [big]
      rcases h with rfl|rfl
      · simp
      exact mem_insert_of_mem (mem_insert.mpr (Or.inl Sym2.eq_swap))
    have q : Q.IsChain R := by
      apply sub_edges edge
      intro x y m
      exact back x y (mem_erase.mpr ⟨fun eq => used (eq ▸ m),m⟩)
    have endp : (Q ++ [p]).Nodup := List.nodup_append.mpr
      ⟨nd,by simp,by simp; intro x m f; exact np (f ▸ m)⟩
    have wc : (Q ++ [p]).IsChain R := by
      refine List.isChain_append.mpr ⟨q,by simp,?_⟩
      simp [zt]
      exact Or.inl mem
    refine ⟨Q ++ [p],p,endp,(head_join zt).trans sh,by simp,wc,by simp [length,len],Or.inr ?_⟩
    have keep (e : Sym2 V) (m : e ∈ D ∩ Z) : e ∈ E Q := by
      have r : e ∈ K := mem_insert_of_mem m
      rcases good with ⟨_,_,c⟩|⟨_,_,c⟩|⟨u,_,_,c⟩
      · exact c r
      · exact c r
      have f := (mem_insert.mp (c (mem_insert_self _ _))).resolve_right used
      rw [← f] at c
      exact (mem_insert.mp (c r)).resolve_left (mem_erase.mp (mem_inter.mp m).2).1
    obtain ⟨u,d⟩ : ∃ u, D ⊆ insert s(p,u) (E (Q ++ [p])) := by
      rw [e_right edge zt]
      have z1 : ∃ u, E M = insert s(p,u) (insert s(z,p) Z) := by
        rw [big]
        rcases h with rfl|rfl
        · exact ⟨b,insert_comm ..⟩
        exact ⟨a,by rw [Sym2.eq_swap (a:=p) (b:=a),Sym2.eq_swap (a:=z) (b:=p)]⟩
      obtain ⟨u,m⟩ := z1
      refine ⟨u,?_⟩
      intro e k
      have f := de k
      rw [m] at f
      rcases mem_insert.mp f with f|f
      · exact mem_insert.mpr (Or.inl f)
      rcases mem_insert.mp f with f|f
      · exact mem_insert_of_mem (mem_insert.mpr (Or.inl f))
      exact mem_insert_of_mem (mem_insert_of_mem (keep e (mem_inter.mpr ⟨k,f⟩)))
    by_cases whole : D ⊆ E (Q ++ [p])
    · exact Or.inl ⟨pm,hole,whole⟩
    right
    have no : s(p,u) ∈ D ∧ s(p,u) ∉ E (Q ++ [p]) := by
      by_contra bad
      apply whole
      intro e m
      rcases mem_insert.mp (d m) with e1|e1
      · subst e
        by_contra f
        exact bad ⟨m,f⟩
      exact e1
    exact ⟨u,no.1,no.2,d⟩

section Smaller

variable {n : ℕ}
variable (short : ∀ (L : List V) (s t : V) (B : Finset V) (F : V → Finset V) (D : Finset (Sym2 V)),
    L.length + B.card < n → L.Nodup → L.head? = some s → L.getLast? = some t →
    D ⊆ E L → (∀ h ∈ B, h ∉ L ∧ 3 ≤ (F h).card ∧ F h ⊆ L.toFinset) →
    solved L s t B F D)
include short

set_option maxHeartbeats 900000 in
/-- The minimum obstruction is covered. In particular, no input bound
on the number of uncovered positions has to be assumed. -/
lemma full {L : List V} {s t : V} {B : Finset V} {F : V → Finset V}
    {D : Finset (Sym2 V)} (nd : L.Nodup) (ls : L.head? = some s) (lt : L.getLast? = some t)
    (de : D ⊆ E L) (size : ∀ h ∈ B, h ∉ L ∧ 3 ≤ (F h).card ∧ F h ⊆ L.toFinset)
    (cost : L.length + B.card = n) (bad : ¬solved L s t B F D) :
    ∀ p ∈ L, ∃ h ∈ B, p ∈ F h := by
  have endcov : ∃ h ∈ B, t ∈ F h := by
    by_contra! k
    apply bad
    exact (state _ _ _ _ _ _).mpr ⟨L,t,nd,ls,lt,
      (all_edges edge _).imp (fun _ _ m => Or.inl m),le_rfl,
      Or.inr (Or.inl ⟨List.mem_of_getLast? lt,k,de⟩)⟩
  intro p pm
  by_contra! hole
  have pb : p ∉ B := fun i => (size p i).1 pm
  have pt : p ≠ t := by
    rintro rfl
    obtain ⟨j,i,m⟩ := endcov
    exact hole j i m
  obtain ⟨A,C,h⟩ := List.append_of_mem pm
  subst L
  obtain ⟨small,np⟩ := omit_middle nd
  have cn : C ≠ [] := by
    rintro rfl
    exact pt (by simpa using lt)
  have ch := List.head?_eq_some_head cn
  let b := C.head cn
  have ct : C.getLast? = some t := by
    have e : (A ++ [p] ++ C).getLast? = some t := by simpa using lt
    rwa [last_join ch] at e
  have sub : A ++ C ⊆ A ++ p :: C := by
    intro x m
    simp at m ⊢
    tauto
  have rows (h : V) (i : h ∈ B) : h ∉ A ++ C ∧ 3 ≤ (F h).card ∧ F h ⊆ (A++C).toFinset := by
    refine ⟨fun m => (size h i).1 (sub m),(size h i).2.1,?_⟩
    intro x m
    have x0 := List.mem_toFinset.mp ((size h i).2.2 m)
    simp at x0 ⊢
    have ne : x ≠ p := fun g => hole h i (g ▸ m)
    tauto
  have len : (A ++ C).length + B.card < n := by
    simp only [List.length_append,List.length_cons] at *
    omega
  apply bad
  by_cases an : A = []
  · subst A
    simp only [List.nil_append] at *
    obtain rfl : p = s := Option.some.inj ls
    have k := short C b t B F (D ∩ E C) len small ch ct inter_subset_right rows
    obtain ⟨Q,z,d,h,f,c,l,g⟩ := (state _ _ _ _ _ _).mp k
    have nq : p ∉ Q := fun m => (on_list edge (fun x i y r =>
      List.mem_toFinset.mp ((rows x i).2.2 r)) ch h c p m).elim np pb
    have chain : (p :: Q).IsChain
        (fun x y => s(x,y) ∈ E (p :: C) ∨ x ∈ B ∧ y ∈ F x ∨ y ∈ B ∧ x ∈ F y) := by
      rw [e_left edge p ch]
      change ([p] ++ Q).IsChain _
      apply List.isChain_append.mpr
      refine ⟨by simp, c.imp ?_,?_⟩
      · rintro x y (e|e)
        · exact Or.inl (mem_insert_of_mem e)
        exact Or.inr e
      · intro x hx y hy
        obtain rfl : p = x := Option.some.inj hx
        obtain rfl : b = y := Option.some.inj (h.symm.trans hy)
        exact Or.inl (mem_insert_self _ _)
    have ret (e : Sym2 V) (i : e ∈ D) : e = s(p,b) ∨ e ∈ D ∩ E C := by
      have j := de i
      rw [e_left edge p ch] at j
      exact (mem_insert.mp j).imp_right fun m => mem_inter.mpr ⟨i,m⟩
    have lift (r : D ∩ E C ⊆ E Q) : D ⊆ E (p :: Q) := by
      rw [e_left edge p h]
      exact fun e i => mem_insert.mpr ((ret e i).imp_right fun m => r m)
    apply (state _ _ _ _ _ _).mpr
    have f' : (p :: Q).getLast? = some z :=
      (last_join (L:=[p]) h).trans f
    refine ⟨_,z,List.nodup_cons.mpr ⟨nq,d⟩,rfl,f',chain,by simpa using l,?_⟩
    rcases g with ⟨eq,u,r⟩|⟨i,u,r⟩|⟨v,i,j,r⟩
    · exact Or.inl ⟨eq,by simpa using u,lift r⟩
    · exact Or.inr (Or.inl ⟨List.mem_cons_of_mem _ i,u,lift r⟩)
    obtain ⟨k1,k2⟩ := mem_inter.mp i
    have ne : s(z,v) ≠ s(p,b) := fun m => np (endpoints edge (m ▸ k2 : s(p,b) ∈ E C)).1
    rw [e_left edge p h]
    refine Or.inr (Or.inr ⟨v,k1,by simp [ne,j],?_⟩)
    intro e i
    rcases ret e i with rfl|f0
    · exact mem_insert_of_mem (mem_insert_self _ _)
    simp only [mem_insert]
    exact (mem_insert.mp (r f0)).imp_right fun m => Or.inr m
  have la := List.getLast?_eq_some_getLast an
  let a := A.getLast an
  have hd : (A ++ C).head? = some s := by
    rw [head_join la]
    rwa [head_join la] at ls
  have req : insert s(a,b) (D ∩ (E (A ++ C)).erase s(a,b)) ⊆ E (A ++ C) := by
    refine insert_subset ?_ (Subset.trans inter_subset_right (erase_subset _ _))
    exact (edge _ _ _).mpr (Or.inl (corner la ch))
  have k := short _ s t B F _ len small hd ((last_join ch).trans ct) req rows
  exact put_back edge state (triangle edge small la ch p) (by simp [Nat.add_assoc]) sub hd de
    pm np pb hole (fun h i => (rows h i).2.2) k

/-- Every proper subfamily has a long path to a position it leaves uncovered.
The path still uses every prescribed edge. -/
lemma proper {L : List V} {s t : V} {B : Finset V} {F : V → Finset V}
    {D : Finset (Sym2 V)} (nd : L.Nodup) (ls : L.head? = some s) (lt : L.getLast? = some t)
    (de : D ⊆ E L) (size : ∀ h ∈ B, h ∉ L ∧ 3 ≤ (F h).card ∧ F h ⊆ L.toFinset)
    (cost : L.length + B.card = n) (bad : ¬solved L s t B F D) :
    let path := fun (Q : List V) z =>
      Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some z ∧
      Q.IsChain (fun x y => s(x,y) ∈ E L ∨ x ∈ B ∧ y ∈ F x ∨ y ∈ B ∧ x ∈ F y)
    (∀ J ⊂ B, ∃ Q z, path Q z ∧ D ⊆ E Q ∧ L.length ≤ Q.length ∧ z ∈ L ∧
      (∀ h ∈ B, h ∈ Q → h ∈ J) ∧ ∀ h ∈ J, z ∉ F h) := by
  intro path J ss
  have incl : J ⊆ B := ss.1
  have near := card_lt_card ss
  have ok := short L s t J F D (by omega) nd ls lt de (fun h i => size h (incl i))
  obtain ⟨Q,z,d,a,b,c,len,g⟩ := (state _ _ _ _ _ _).mp ok
  have wc : Q.IsChain (fun x y => s(x,y) ∈ E L ∨ x ∈ B ∧ y ∈ F x ∨ y ∈ B ∧ x ∈ F y) := by
    apply c.imp
    rintro x y (e|⟨i,e⟩|⟨i,e⟩)
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨incl i,e⟩)
    exact Or.inr (Or.inr ⟨incl i,e⟩)
  rcases g with win|⟨m,no,r⟩|rel
  · exact False.elim (bad ((state _ _ _ _ _ _).mpr ⟨Q,z,d,a,b,wc,len,Or.inl win⟩))
  · refine ⟨Q,z,⟨d,a,b,wc⟩,r,len,m,?_,no⟩
    intro h i f
    exact (on_list edge (fun x j y u => List.mem_toFinset.mp
      ((size x (incl j)).2.2 u)) ls a c h f).resolve_left (size h i).1
  exact False.elim (bad ((state _ _ _ _ _ _).mpr ⟨Q,z,d,a,b,wc,len,Or.inr (Or.inr rel)⟩))

set_option maxHeartbeats 700000 in
/-- With no requirements, remove the last position and its labels.
Any of the possible shorter outcomes extends to a win. -/
lemma requires_edge {L : List V} {s t : V} {B : Finset V} {F : V → Finset V}
    {D : Finset (Sym2 V)} (nd : L.Nodup) (ls : L.head? = some s) (lt : L.getLast? = some t)
    (size : ∀ h ∈ B, h ∉ L ∧ 3 ≤ (F h).card ∧ F h ⊆ L.toFinset)
    (cov : ∀ x ∈ L, ∃ h ∈ B, x ∈ F h)
    (cost : L.length + B.card = n) (bad : ¬solved L s t B F D) :
    D.Nonempty := by
  by_contra no
  rw [not_nonempty_iff_eq_empty] at no
  subst D
  obtain ⟨g,i,m⟩ := cov t (List.mem_of_getLast? lt)
  have lo : 1 < L.length := by
    have a := card_le_card (size g i).2.2
    rw [List.toFinset_card_of_nodup nd] at a
    have := (size g i).2.1
    omega
  obtain ⟨A,v,e,an,ah,av,_,nt,_⟩ := snoc nd ls lt (all_edges edge L) lo
  subst L
  let J := B.filter fun h => t ∉ F h
  have sub : J ⊆ B := filter_subset _ _
  have jc : J.card ≤ B.card := card_le_card sub
  have rows (h : V) (j : h ∈ J) : h ∉ A ∧ 3 ≤ (F h).card ∧ F h ⊆ A.toFinset := by
    obtain ⟨u,k,f⟩ := size h (sub j)
    refine ⟨fun r => u (List.mem_append_left _ r),k,?_⟩
    intro x b
    have a := List.mem_toFinset.mp (f b)
    rw [List.mem_append,List.mem_singleton] at a
    exact List.mem_toFinset.mpr (a.resolve_right fun r => (mem_filter.mp j).2 (r ▸ b))
  have less : A.length + J.card < n := by simp at cost; omega
  obtain ⟨Q,z,d,a,b,c,len,good⟩ := (state _ _ _ _ _ _).mp
    (short A s v J F ∅ less an ah av (empty_subset _) rows)
  let R := fun x y => s(x,y) ∈ E (A ++ [t]) ∨ x ∈ B ∧ y ∈ F x ∨ y ∈ B ∧ x ∈ F y
  have wc : Q.IsChain R := by
    apply c.imp
    rintro x y (e|⟨j,e⟩|⟨j,e⟩)
    · exact Or.inl (by rw [e_right edge av]; exact mem_insert_of_mem e)
    · exact Or.inr (Or.inl ⟨sub j,e⟩)
    exact Or.inr (Or.inr ⟨sub j,e⟩)
  have seen := on_list edge (fun x j y u => List.mem_toFinset.mp ((rows x j).2.2 u)) ah a c
  have ntb : t ∉ B := fun i0 => (size t i0).1 (by simp)
  have ntq : t ∉ Q := fun e => (seen t e).elim nt (fun k => ntb (sub k))
  apply bad
  have finish (W : List V) (wn : W.Nodup) (wh : W.head? = some s)
      (wt : W.getLast? = some t) (wk : W.IsChain R) (gain : (A ++ [t]).length < W.length) :
      solved (A ++ [t]) s t B F ∅ :=
    (state _ _ _ _ _ _).mpr ⟨W,t,wn,wh,wt,wk,gain.le,Or.inl ⟨rfl,gain,empty_subset _⟩⟩
  rcases good with ⟨rfl,gt,_⟩|⟨zm,miss,_⟩|⟨u,f,_⟩
  · refine finish (Q ++ [t]) ?_ ((head_join b).trans a) (by simp) ?_ (by simpa using gt)
    · exact List.nodup_append.mpr ⟨d,by simp,by simp; intro x f r; exact ntq (r ▸ f)⟩
    apply List.isChain_append.mpr
    refine ⟨wc,by simp,?_⟩
    simp [b]
    exact Or.inl (by rw [e_right edge av]; exact mem_insert_self _ _)
  · obtain ⟨h,i0,zh⟩ := cov z (List.mem_append_left _ zm)
    have nj : h ∉ J := fun f => miss h f zh
    have th : t ∈ F h := by
      by_contra e
      exact nj (mem_filter.mpr ⟨i0,e⟩)
    have hq : h ∉ Q := fun f => nj ((seen h f).resolve_left (fun k =>
      (size h i0).1 (List.mem_append_left _ k)))
    have ht : h ≠ t := fun e => ntb (e ▸ i0)
    refine finish (Q ++ [h,t]) ?_ ((head_join b).trans a) (by simp) ?_ (by simp; omega)
    · apply List.nodup_append.mpr
      refine ⟨d,by simp [ht],?_⟩
      intro x f y r eq
      subst y
      simp at r
      rcases r with rfl|rfl
      · exact hq f
      exact ntq f
    apply List.isChain_append.mpr
    refine ⟨wc,by simp [R,i0,th],?_⟩
    simp [b]
    exact Or.inr (Or.inr ⟨i0,zh⟩)
  exact False.elim (notMem_empty _ f)

end Smaller

/-! ## A direction constraint from the end of a path -/

set_option maxHeartbeats 900000 in
/-- At every contact of an unused label available from the end of Q,
a prescribed edge must be traversed toward the contact. Reversing a
suffix would otherwise yield an arm releasing just that edge. -/
lemma orient {L : List V} {s t : V} {B : Finset V} {F : V → Finset V}
    {D : Finset (Sym2 V)}
    (bad : ¬solved L s t B F D) :
    let path := fun (Q : List V) z =>
      Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some z ∧
      Q.IsChain (fun x y => s(x,y) ∈ E L ∨ x ∈ B ∧ y ∈ F x ∨ y ∈ B ∧ x ∈ F y)
    (∀ h ∈ B, ∀ Q z, path Q z → D ⊆ E Q → L.length ≤ Q.length → h ∉ Q → z ∈ F h →
      ∀ x ∈ F h, ∀ y, s(x,y) ∈ D → (y,x) ∈ Q.zip Q.tail) := by
  intro path h i Q z good req len hq zh x xh y xy
  obtain ⟨nd,sh,zt,w⟩ := good
  rcases (edge Q x y).mp (req xy) with out|back
  · exfalso
    obtain ⟨A,C,hac,ax,cy⟩ := cut_edge out
    subst Q
    rw [head_join ax] at sh
    rw [last_join cy] at zt
    have d := (List.nodup_append.mp nd).2.2
    have ya : y ∉ A := fun m => d _ m _ (List.mem_of_head? cy) rfl
    have xc : x ∉ C := fun m => d _ (List.mem_of_getLast? ax) _ m rfl
    have hn : h ≠ x := fun e => hq (e.symm ▸ List.mem_append_left _ (List.mem_of_getLast? ax))
    have hy : h ≠ y := fun e => hq (e.symm ▸ List.mem_append_right _ (List.mem_of_head? cy))
    have rc : C.reverse.head? = some z := by simpa using zt
    have cr : C.reverse.getLast? = some y := by simpa using cy
    let W := A ++ h :: C.reverse
    have nd' : (A ++ C.reverse).Nodup := List.nodup_append.mpr
      ⟨nd.of_append_left,List.nodup_reverse.mpr nd.of_append_right,
        fun u mu v mv => d u mu v (List.mem_reverse.mp mv)⟩
    have wn : W.Nodup := avoid_middle nd' (by simpa using hq)
    have wh : W.head? = some s := (head_join ax).trans sh
    have wt : W.getLast? = some y := by
      unfold W
      rw [last_join (M:=h::C.reverse) (x:=h) rfl]
      exact (last_join (L:=[h]) rc).trans cr
    have ew : E W = insert s(x,h) (insert s(h,z) (E A ∪ E C)) := by
      unfold W
      rw [e_join edge ax (M:=h::C.reverse) (y:=h) rfl,
        e_left edge h rc,e_rev edge,union_insert]
    have miss : s(y,x) ∉ E W := by
      rw [ew,mem_insert,mem_insert,mem_union]
      rintro (g|g|g|g)
      · rcases Sym2.eq_iff.mp g with ⟨_,e⟩|⟨e,_⟩
        · exact hn e.symm
        exact hy e.symm
      · rcases Sym2.eq_iff.mp g with ⟨e,_⟩|⟨_,e⟩
        · exact hy e.symm
        exact hn e.symm
      · exact ya (endpoints edge g).1
      exact xc (endpoints edge g).2
    have keep : D ⊆ insert s(y,x) (E W) := by
      intro e m
      have g := req m
      rw [e_join edge ax cy] at g
      rw [ew,Sym2.eq_swap (a:=y) (b:=x)]
      rcases mem_insert.mp g with eq|v
      · exact mem_insert.mpr (Or.inl eq)
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem v))
    let R := fun a b => s(a,b) ∈ E L ∨ a ∈ B ∧ b ∈ F a ∨ b ∈ B ∧ a ∈ F b
    have wc : W.IsChain R := by
      obtain ⟨u,v,_⟩ := List.isChain_append.mp w
      have c : C.reverse.IsChain R := by
        rw [List.isChain_reverse]
        apply v.imp
        intro a b f
        dsimp [R]
        rw [Sym2.eq_swap]
        tauto
      apply List.isChain_append.mpr
      refine ⟨u,?_,?_⟩
      · change ([h] ++ C.reverse).IsChain R
        refine List.isChain_append.mpr ⟨by simp,c,?_⟩
        simp [rc]
        exact Or.inr (Or.inl ⟨i,zh⟩)
      simp [ax]
      exact Or.inr (Or.inr ⟨i,xh⟩)
    apply bad
    apply (state _ _ _ _ _ _).mpr
    have wl : L.length ≤ W.length := by simp only [W,List.length_append,List.length_cons,List.length_reverse] at len ⊢; omega
    exact ⟨W,y,wn,wh,wt,wc,wl,Or.inr (Or.inr ⟨x,by rwa [Sym2.eq_swap],miss,keep⟩)⟩
  exact back

/-- Use the private endpoint path of a label at x to determine all
directions at x at once. In particular, matching is forced. -/
lemma matched {L : List V} {s t : V} {B : Finset V} {F : V → Finset V}
    {D : Finset (Sym2 V)} (nd : L.Nodup) (ls : L.head? = some s) (lt : L.getLast? = some t)
    (de : D ⊆ E L) (size : ∀ h ∈ B, h ∉ L ∧ 3 ≤ (F h).card ∧ F h ⊆ L.toFinset)
    (cov : ∀ x ∈ L, ∃ h ∈ B, x ∈ F h) (bad : ¬solved L s t B F D) :
    let path := fun (Q : List V) z =>
      Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some z ∧
      Q.IsChain (fun x y => s(x,y) ∈ E L ∨ x ∈ B ∧ y ∈ F x ∨ y ∈ B ∧ x ∈ F y)
    (∀ J ⊂ B, ∃ Q z, path Q z ∧ D ⊆ E Q ∧ L.length ≤ Q.length ∧ z ∈ L ∧
      (∀ h ∈ B, h ∈ Q → h ∈ J) ∧ ∀ h ∈ J, z ∉ F h) →
    (∀ h ∈ B, ∃ Q z, path Q z ∧ D ⊆ E Q ∧ L.length ≤ Q.length ∧ h ∉ Q ∧
      z ∈ F h ∧ ∀ g ∈ B, z ∈ F g → g = h) ∧
    (∀ x, s(s,x) ∉ D) ∧ (∀ x y z, s(x,y) ∈ D → s(x,z) ∈ D → y = z) ∧
    (∀ h ∈ B, ∀ x ∈ F h, ∀ y ∈ F h, s(x,y) ∉ E L) := by
  intro path smaller
  have found :
    (∀ h ∈ B, ∃ Q z, path Q z ∧ D ⊆ E Q ∧ L.length ≤ Q.length ∧ h ∉ Q ∧
      z ∈ F h ∧ ∀ g ∈ B, z ∈ F g → g = h) := by
    intro h i
    obtain ⟨Q,z,d,r,l,m,c,u⟩ := smaller (B.erase h) (erase_ssubset i)
    have z0 : ∀ g ∈ B, z ∈ F g → g = h := by
      intro g j f
      by_contra n
      exact u g (mem_erase.mpr ⟨n,j⟩) f
    obtain ⟨g,j,e⟩ := cov z m
    rw [z0 g j e] at e
    exact ⟨Q,z,d,r,l,fun q => notMem_erase h B (c h i q),e,z0⟩
  have atx (x : V) (m : x ∈ L) :
      ∃ Q : List V, Q.Nodup ∧ Q.head? = some s ∧
        ∀ y, s(x,y) ∈ D → (y,x) ∈ Q.zip Q.tail := by
    obtain ⟨h,i,f⟩ := cov x m
    obtain ⟨Q,z,d,r,l,c,u,_⟩ := found h i
    exact ⟨Q,d.1,d.2.1,orient edge state bad h i Q z d r l c u x f⟩
  refine ⟨found,?_,?_,?_⟩
  · intro x e
    obtain ⟨Q,d,a,r⟩ := atx s (List.mem_of_head? ls)
    exact no_enter_start d a (r x e)
  · intro x y z e f
    obtain ⟨Q,d,_,r⟩ := atx x (endpoints edge (de e)).1
    exact incoming d (r y e) (r z f)
  intro h i x xh y yh xy
  by_cases k : s(x,y) ∈ D
  · obtain ⟨Q,z,d,r,l,c,u,_⟩ := found h i
    have way := orient edge state bad h i Q z d r l c u
    exact not_both d.1 (way x xh y k) (way y yh x (by rwa [Sym2.eq_swap]))
  obtain ⟨Q,d,a,b,l,c⟩ := add_at edge nd xy (size h i).1
  have walk : Q.IsChain (fun x y => s(x,y) ∈ E L ∨ x ∈ B ∧ y ∈ F x ∨ y ∈ B ∧ x ∈ F y) := by
    apply sub_edges edge
    intro u v m
    rw [c,mem_insert,mem_insert] at m
    rcases m with m|m|m
    · rcases Sym2.eq_iff.mp m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
    · rcases Sym2.eq_iff.mp m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
    exact Or.inl (mem_erase.mp m).2
  have keep : D ⊆ E Q := by
    intro e m
    rw [c]
    exact mem_insert_of_mem (mem_insert_of_mem
      (mem_erase.mpr ⟨fun eq => k (eq ▸ m),de m⟩))
  exact bad ((state _ _ _ _ _ _).mpr ⟨Q,t,d,a.trans ls,b.trans lt,walk,by omega,
    Or.inl ⟨rfl,by omega,keep⟩⟩)

set_option maxHeartbeats 1400000 in
/-- Two distinct free edges cannot display the same ordered pair
of covering labels. Reverse the middle and use two new labels. -/
lemma reverse_between {L : List V} {s t : V} {B : Finset V} {F : V → Finset V}
    {D : Finset (Sym2 V)} (nd : L.Nodup) (ls : L.head? = some s) (lt : L.getLast? = some t)
    (de : D ⊆ E L) (size : ∀ h ∈ B, h ∉ L ∧ 3 ≤ (F h).card ∧ F h ⊆ L.toFinset)
    (bad : ¬solved L s t B F D)
    {A M C : List V} (parts : L = A ++ M ++ C)
    {x y u v h g : V} (ax : A.getLast? = some x) (ym : M.head? = some y)
    (mu : M.getLast? = some u) (vc : C.head? = some v)
    (k : s(x,y) ∉ D) (j : s(u,v) ∉ D)
    (i : h ∈ B) (l : g ∈ B) (ne : h ≠ g)
    (x0 : x ∈ F h) (u0 : u ∈ F h) (y0 : y ∈ F g) (v0 : v ∈ F g) :
    False := by
  subst L
  have am : (A ++ M).getLast? = some u := (last_join ym).trans mu
  rw [head_join am,head_join ax] at ls
  rw [last_join vc] at lt
  let P := A ++ h :: M.reverse
  let Q := P ++ g :: C
  have rh : M.reverse.head? = some u := by simpa using mu
  have rl : M.reverse.getLast? = some y := by simpa using ym
  have py : P.getLast? = some y :=
    (last_join (L:=A) (M:=h::M.reverse) (x:=h) rfl).trans ((last_join (L:=[h]) rh).trans rl)
  have gd : (g::C).head? = some g := rfl
  have qh : Q.head? = some s := (head_join py).trans ((head_join ax).trans ls)
  have qt : Q.getLast? = some t := (last_join gd).trans ((last_join (L:=[g]) vc).trans lt)
  have qn : Q.Nodup := two_fresh nd (size h i).1 (size g l).1 ne
  have e : E (A ++ M ++ C) = insert s(u,v) (insert s(x,y) (E A ∪ E M) ∪ E C) := by
    rw [e_join edge am vc,e_join edge ax ym]
  have f : E Q = insert s(y,g) (insert s(x,h) (E A ∪ insert s(h,u) (E M)) ∪
      insert s(g,v) (E C)) := by
    unfold Q
    rw [e_join edge py gd,e_left edge g vc]
    unfold P
    rw [e_join edge ax (M:=h::M.reverse) (y:=h) rfl,e_left edge h rh,e_rev edge]
  have keep : D ⊆ E Q := by
    intro a b
    have res := de b
    have nu : a ≠ s(u,v) := fun c => j (c ▸ b)
    have nx : a ≠ s(x,y) := fun c => k (c ▸ b)
    rw [e] at res
    rw [f]
    simp only [mem_insert,mem_union] at res ⊢
    tauto
  have w : Q.IsChain
      (fun x y => s(x,y) ∈ E (A ++ M ++ C) ∨ x ∈ B ∧ y ∈ F x ∨ y ∈ B ∧ x ∈ F y) := by
    apply sub_edges edge
    intro a b m
    rw [f] at m
    simp only [mem_insert,mem_union] at m
    rcases m with r|((r|m|r|m)|r|m)
    · rcases Sym2.eq_iff.mp r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr (Or.inr ⟨l,y0⟩)
      exact Or.inr (Or.inl ⟨l,y0⟩)
    · rcases Sym2.eq_iff.mp r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr (Or.inr ⟨i,x0⟩)
      exact Or.inr (Or.inl ⟨i,x0⟩)
    · left; rw [e]; simp [m]
    · rcases Sym2.eq_iff.mp r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr (Or.inl ⟨i,u0⟩)
      exact Or.inr (Or.inr ⟨i,u0⟩)
    · left; rw [e]; simp [m]
    · rcases Sym2.eq_iff.mp r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr (Or.inl ⟨l,v0⟩)
      exact Or.inr (Or.inr ⟨l,v0⟩)
    · left; rw [e]; simp [m]
  have gain : (A ++ M ++ C).length < Q.length := by simp [Q,P]
  exact bad ((state _ _ _ _ _ _).mpr ⟨Q,t,qn,qh,qt,w,gain.le,Or.inl ⟨rfl,gain,keep⟩⟩)

lemma different {L : List V} {s t : V} {B : Finset V} {F : V → Finset V}
    {D : Finset (Sym2 V)} (nd : L.Nodup) (ls : L.head? = some s) (lt : L.getLast? = some t)
    (de : D ⊆ E L) (size : ∀ h ∈ B, h ∉ L ∧ 3 ≤ (F h).card ∧ F h ⊆ L.toFinset)
    (no : ∀ h ∈ B, ∀ x ∈ F h, ∀ y ∈ F h, s(x,y) ∉ E L)
    (bad : ¬solved L s t B F D) :
    (∀ h ∈ B, ∀ g ∈ B, ∀ x y u v, (x,y) ∈ L.zip L.tail → (u,v) ∈ L.zip L.tail →
      s(x,y) ∉ D → s(u,v) ∉ D → x ∈ F h → u ∈ F h → y ∈ F g → v ∈ F g → x = u) := by
  intro h i g l x y u v e f k j x0 u0 y0 v0
  have ne : h ≠ g := by
    rintro rfl
    exact no h i x x0 y y0 ((edge _ _ _).mpr (Or.inl e))
  obtain ⟨A,C,p,ax,yc⟩ := cut_edge e
  subst L
  rcases joined ax yc f with a|b|eq
  · obtain ⟨U,M,q,uu,vm⟩ := cut_edge a
    subst A
    have mx : M.getLast? = some x := (last_join vm).symm.trans ax
    exact False.elim (reverse_between edge state nd ls lt de size bad rfl uu vm mx yc j k i l
      ne u0 x0 v0 y0)
  · obtain ⟨M,W,q,mu,vw⟩ := cut_edge b
    subst C
    have ym : M.head? = some y := (head_join mu).symm.trans yc
    exact False.elim (reverse_between edge state nd ls lt de size bad
      (List.append_assoc A M W).symm ax ym mu vw k j i l ne x0 u0 y0 v0)
  exact eq.1.symm

end Success

/-! ## Counting the spine positions -/

set_option maxHeartbeats 1000000 in
/-- There are at most k(k-1) free edges. Their endpoints include
every position other than possibly the last. -/
lemma bound {L : List V} {s t : V} {B : Finset V} {F : V → Finset V}
    {D : Finset (Sym2 V)} (nd : L.Nodup)
    (ls : L.head? = some s) (lt : L.getLast? = some t)
    (cov : ∀ x ∈ L, ∃ h ∈ B, x ∈ F h)
    (start : ∀ x, s(s,x) ∉ D)
    (mat : ∀ x y z, s(x,y) ∈ D → s(x,z) ∈ D → y = z)
    (no : ∀ h ∈ B, ∀ x ∈ F h, ∀ y ∈ F h, s(x,y) ∉ E L)
    (diff : (∀ h ∈ B, ∀ g ∈ B, ∀ x y u v, (x,y) ∈ L.zip L.tail → (u,v) ∈ L.zip L.tail →
      s(x,y) ∉ D → s(u,v) ∉ D → x ∈ F h → u ∈ F h → y ∈ F g → v ∈ F g → x = u)) :
    L.length ≤ 2 * (B.card * (B.card - 1)) + 1 := by
  classical
  let P := (L.zip L.tail).toFinset.filter fun p => s(p.1,p.2) ∉ D
  have entry (x y : V) : (x,y) ∈ P ↔ (x,y) ∈ L.zip L.tail ∧ s(x,y) ∉ D := by
    simp [P]
  have on (x : V) : ∃ h : V, x ∈ L → h ∈ B ∧ x ∈ F h := by
    by_cases e : x ∈ L
    · obtain ⟨h,i,u⟩ := cov x e
      exact ⟨h,fun _ => ⟨i,u⟩⟩
    exact ⟨s,fun m => False.elim (e m)⟩
  choose f rep using on
  have bd : P.card ≤ B.offDiag.card := by
    apply card_le_card_of_injOn (fun p : V × V => (f p.1,f p.2))
    · rintro ⟨x,y⟩ m
      have k := ((entry _ _).mp m).1
      obtain ⟨a,b⟩ := pairs k
      obtain ⟨i,g⟩ := rep x a
      obtain ⟨j,h⟩ := rep y b
      apply mem_offDiag.mpr
      refine ⟨i,j,?_⟩
      change f x ≠ f y
      intro eq
      exact no _ i _ g _ (eq.symm ▸ h) ((edge _ _ _).mpr (Or.inl k))
    · rintro ⟨x,y⟩ m ⟨u,v⟩ r eq
      change (f x,f y) = (f u,f v) at eq
      obtain ⟨ex,ey⟩ := Prod.mk.inj eq
      obtain ⟨a,b⟩ := (entry _ _).mp m
      obtain ⟨c,d⟩ := (entry _ _).mp r
      obtain ⟨i,g⟩ := rep x (pairs a).1
      obtain ⟨j,h⟩ := rep y (pairs a).2
      have gu : u ∈ F (f x) := by rw [ex]; exact (rep u (pairs c).1).2
      have hv : v ∈ F (f y) := by rw [ey]; exact (rep v (pairs c).2).2
      obtain rfl := diff _ i _ j x y u v a c b d g gu h hv
      exact Prod.ext rfl (outgoing nd a c)
  have sub : L.toFinset ⊆ insert t (P.image Prod.fst ∪ P.image Prod.snd) := by
    intro x m
    have u := List.mem_toFinset.mp m
    by_cases e : x = t
    · exact mem_insert.mpr (Or.inl e)
    obtain ⟨y,h⟩ := successor lt u e
    apply mem_insert_of_mem
    by_cases k : s(x,y) ∈ D
    · have xs : x ≠ s := by rintro rfl; exact start y k
      obtain ⟨z,j⟩ := predecessor ls u xs
      have free : s(z,x) ∉ D := by
        intro f
        have eq := mat x z y (by rwa [Sym2.eq_swap]) k
        subst z
        exact not_both nd h j
      exact mem_union_right _ (mem_image.mpr ⟨(z,x),(entry _ _).mpr ⟨j,free⟩,rfl⟩)
    exact mem_union_left _ (mem_image.mpr ⟨(x,y),(entry _ _).mpr ⟨h,k⟩,rfl⟩)
  have d := (card_le_card sub).trans (card_insert_le _ _)
  rw [List.toFinset_card_of_nodup nd] at d
  have r := (card_union_le (P.image Prod.fst) (P.image Prod.snd)).trans
    (Nat.add_le_add card_image_le card_image_le)
  rw [offDiag_card] at bd
  rw [Nat.mul_sub,Nat.mul_one]
  omega

end Graph

/-! ## Applying the two hypotheses in the size induction -/

section Induction

variable {V : Type} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 2400000 in
/-- The induction permits an arbitrary subset of ordinary edges
to be required and arbitrary positions to be uncovered. -/
lemma solve (reroute : H1) (residual : H2) :
    let E := fun W : List V => ((W.zip W.tail).map fun p => s(p.1,p.2)).toFinset
    ∀ (n : ℕ) (L : List V) (s t : V) (B : Finset V) (F : V → Finset V) (D : Finset (Sym2 V)),
      L.length + B.card = n → L.Nodup → L.head? = some s → L.getLast? = some t → D ⊆ E L →
      (∀ h ∈ B, h ∉ L ∧ 3 ≤ (F h).card ∧ F h ⊆ L.toFinset) →
      ∃ (Q : List V) (z : V), Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some z ∧
        Q.IsChain (fun x y => s(x,y) ∈ E L ∨ x ∈ B ∧ y ∈ F x ∨ y ∈ B ∧ x ∈ F y) ∧
        L.length ≤ Q.length ∧
        ((z = t ∧ L.length < Q.length ∧ D ⊆ E Q) ∨
          (z ∈ L ∧ (∀ h ∈ B, z ∉ F h) ∧ D ⊆ E Q) ∨
          ∃ u, s(z,u) ∈ D ∧ s(z,u) ∉ E Q ∧ D ⊆ insert s(z,u) (E Q)) := by
  intro E
  let solved := fun (L : List V) (s t : V) (B : Finset V) (F : V → Finset V)
      (D : Finset (Sym2 V)) =>
      ∃ (Q : List V) (z : V), Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some z ∧
        Q.IsChain (fun x y => s(x,y) ∈ E L ∨ x ∈ B ∧ y ∈ F x ∨ y ∈ B ∧ x ∈ F y) ∧
        L.length ≤ Q.length ∧
        ((z = t ∧ L.length < Q.length ∧ D ⊆ E Q) ∨
          (z ∈ L ∧ (∀ h ∈ B, z ∉ F h) ∧ D ⊆ E Q) ∨
          ∃ u, s(z,u) ∈ D ∧ s(z,u) ∉ E Q ∧ D ⊆ insert s(z,u) (E Q))
  have state : ∀ L s t B F D, solved L s t B F D ↔
      ∃ (Q : List V) (z : V), Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some z ∧
        Q.IsChain (fun x y => s(x,y) ∈ E L ∨ x ∈ B ∧ y ∈ F x ∨ y ∈ B ∧ x ∈ F y) ∧
        L.length ≤ Q.length ∧
        ((z = t ∧ L.length < Q.length ∧ D ⊆ E Q) ∨
          (z ∈ L ∧ (∀ h ∈ B, z ∉ F h) ∧ D ⊆ E Q) ∨
          ∃ u, s(z,u) ∈ D ∧ s(z,u) ∉ E Q ∧ D ⊆ insert s(z,u) (E Q)) := fun _ _ _ _ _ _ => Iff.rfl
  have edge : ∀ (L : List V) x y, s(x,y) ∈ E L ↔ (x,y) ∈ L.zip L.tail ∨ (y,x) ∈ L.zip L.tail :=
    listed
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have short : ∀ (L : List V) (s t : V) (B : Finset V) (F : V → Finset V)
        (D : Finset (Sym2 V)), L.length + B.card < n → L.Nodup → L.head? = some s →
        L.getLast? = some t → D ⊆ E L →
        (∀ h ∈ B, h ∉ L ∧ 3 ≤ (F h).card ∧ F h ⊆ L.toFinset) →
        solved L s t B F D := by
      intro L s t B F D smaller
      exact ih _ smaller L s t B F D rfl
    intro L s t B F D cost nd ls lt de size
    change solved L s t B F D
    by_contra fail
    have cv := full edge state short nd ls lt de size cost fail
    have cov : L.toFinset ⊆ B.biUnion F := by
      intro x m
      exact mem_biUnion.mpr (cv x (List.mem_toFinset.mp m))
    obtain ⟨J,incl,G,cover,trim,_,tight⟩ :=
      thin L.toFinset B F (fun h i => (size h i).2.1) cov
    have all (x : V) (m : x ∈ L) : ∃ h ∈ J, x ∈ G h :=
      mem_biUnion.mp (cover (List.mem_toFinset.mpr m))
    have rows (h : V) (i : h ∈ J) : h ∉ L ∧ 3 ≤ (G h).card ∧ G h ⊆ L.toFinset :=
      ⟨(size h (incl i)).1,(trim h i).2,(trim h i).1.trans (size h (incl i)).2.2⟩
    have bad : ¬solved L s t J G D := by
      intro ok
      obtain ⟨Q,z,d,a,b,c,k,g⟩ := (state _ _ _ _ _ _).mp ok
      apply fail
      apply (state _ _ _ _ _ _).mpr
      refine ⟨Q,z,d,a,b,?_,k,?_⟩
      · apply c.imp
        rintro x y (m|⟨i,m⟩|⟨i,m⟩)
        · exact Or.inl m
        · exact Or.inr (Or.inl ⟨incl i,(trim x i).1 m⟩)
        exact Or.inr (Or.inr ⟨incl i,(trim y i).1 m⟩)
      rcases g with win|⟨m,no,_⟩|rel
      · exact Or.inl win
      · obtain ⟨h,i,r⟩ := all z m
        exact False.elim (no h i r)
      exact Or.inr (Or.inr rel)
    have price : L.length + J.card = n := by
      have u := card_le_card incl
      have v : ¬L.length + J.card < n :=
        fun low => bad (short L s t J G D low nd ls lt de rows)
      omega
    have nonempty := requires_edge edge state short (D:=D) nd ls lt rows all price bad
    have subfamily := proper edge state short nd ls lt de rows price bad
    obtain ⟨privatePath,start,matching,no⟩ :=
      matched edge state nd ls lt de rows all bad subfamily
    have direction := orient edge state bad
    have pairs0 := different edge state nd ls lt de rows no bad
    have length := bound edge nd ls lt all start matching no pairs0
    let free := fun x y => s(x,y) ∈ E L ∧ s(x,y) ∉ D
    let serves := fun (X : Set V) y => ∃ h ∈ J, y ∈ G h ∧ ∃ z ∈ X, z ∈ G h
    let path := fun (Q : List V) z =>
      Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some z ∧
      Q.IsChain (fun x y => s(x,y) ∈ E L ∨ x ∈ J ∧ y ∈ G x ∨ y ∈ J ∧ x ∈ G y)
    have reject :
        ¬∃ Q z, path Q z ∧ L.length ≤ Q.length ∧
          ((z = t ∧ L.length < Q.length ∧ D ⊆ E Q) ∨
           ∃ u, s(z,u) ∈ D ∧ s(z,u) ∉ E Q ∧ D ⊆ insert s(z,u) (E Q)) := by
      rintro ⟨Q,z,⟨d,a,b,c⟩,k,w⟩
      exact bad ((state _ _ _ _ _ _).mpr ⟨Q,z,d,a,b,c,k,w.imp_right Or.inr⟩)
    apply reject
    apply residual V L s t J G D nd ls lt de all rows nonempty start matching length tight
      privatePath no direction subfamily pairs0
    intro X sub ind ante
    by_contra missing
    have serve : ∀ x ∈ X, ∀ y, free x y → serves X y := by
      intro x m y k
      by_contra e
      exact missing ⟨x,m,y,k,e⟩
    exact reject (reroute V L s t J G D nd ls lt de
      (fun h i => ⟨(rows h i).1,(rows h i).2.2⟩) ⟨X,sub,ind,ante,serve⟩)

end Induction

theorem main : H1 → H2 → OMA.R_mo_251558_R3_H2_R1.H2 := by
  intro reroute residual V _ _ L s t B _ F E nd ls lt cov size _ _ _ _ _ _ _ _ _
  obtain ⟨Q,z,d,qs,qt,c,k,g⟩ := solve reroute residual _ L s t B F ∅ rfl nd ls lt
    (empty_subset _) size
  have win : z = t ∧ L.length < Q.length := by
    rcases g with ⟨e,m,_⟩|⟨m,u,_⟩|⟨p,e,_⟩
    · exact ⟨e,m⟩
    · obtain ⟨h,i,f⟩ := cov z m
      exact False.elim (u h i f)
    exact False.elim (notMem_empty _ e)
  have out : ∀ h ∈ B, h ∉ L := fun h i => (size h i).1
  have sub : ∀ h ∈ B, ∀ x ∈ F h, x ∈ L :=
    fun h i _ m => List.mem_toFinset.mp ((size h i).2.2 m)
  have walk : Q.IsChain (fun x y => E x y ∨ (x ∈ B ∧ y ∈ F x) ∨ (y ∈ B ∧ x ∈ F y)) :=
    c.imp (fun x y f => f.imp_left (listed L x y).mp)
  obtain ⟨W,J,f,wn,ws,wt,wm,jm,tj,inj,fb,wc,len,_,_⟩ :=
    compress L B F out sub t (List.mem_of_getLast? lt) Q s (List.mem_of_head? ls) qs
      (qt.trans (congrArg some win.1)) d walk
  exact ⟨W,J,f,wn,ws,wt,wm,jm,tj,inj,fb,wc,len.symm ▸ win.2⟩

end OMA.R_mo_251558_R3_H2_R1_H2_R2
