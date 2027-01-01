import OMAReductions.R_mo_251558_R3_H2_R1_H2_R2

-- Step mo-251558.R3.H2.R1.H2.R2.H1
-- Credit: @Dirac-sea1
-- Source: https://mathoverflow.net/questions/251558 (Joao Costalonga)

/-!
# Terminal service with prescribed edges

We prove only the first premise of the prescribed-edge reduction.
A position is served when it shares a label with a center. Subdivide
every prescribed edge by a fresh marker. In the resulting list the
centers are independent and every unserved neighbor is a marker.
If the terminal is served from outside the centers, append a new
terminal and make it a center. Its unique neighbor is served.

Add a chord from each neighbor of a center. For a served neighbor
choose a label and use that label's fixed center. An unserved neighbor
gets a direct chord to the terminal. The latter chord is free: it
adds no label vertex and may be used only at the last step. Thus a
strict gain ending with that chord gives an arm to the marker when
we drop the terminal.

The two-pairing argument is a variant of the lollipop argument used
in @bigdegenenergy's rerouting proof, adapted by @MonMothma1ABY in
the R3 reduction. Here it works on a minimal set closed under the
chosen centers. Any second permutation must use a paid chord at an
end other than the global terminal, or beside a retained ordinary
edge at its center. This ensures a strict gain even with a free chord
at the other end. Reusing a paid label on both sides of its center
calls for replacing the center by that label. Every noncenter
survives, in particular every marker. This is what allows just one
marker per prescription.

The proof works with actual vertex lists. Its elementary interval
extension is reused from our earlier reduction in PR 409953. Neither
the other premise nor any assumption on the sizes of the rows enters.
-/

namespace OMA.PrescribedPath

open Finset
open OMA.R_mo_251558_R3_H2_R1_H2_R2

/-! ## Two pairings on endpoint moves -/

lemma paired {α : Type} (U : Finset α) (R : α → α → Prop)
    (away : ∀ x y, R x y → x ≠ y)
    (symm : ∀ x y, R x y → R y x)
    (uniq : ∀ x ∈ U, ∀ y z, R x y → R x z → y = z)
    (all : ∀ x ∈ U, ∃ y ∈ U, R x y) : Even U.card := by
  classical
  induction U using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with eq|⟨x,m⟩
    · simp [eq]
    obtain ⟨y,j,h⟩ := all x m
    have n := away _ _ h
    have y0 : y ∈ S.erase x := mem_erase.mpr ⟨n.symm,j⟩
    let K := (S.erase x).erase y
    have sub : K ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have lt : K ⊂ S :=
      Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e => notMem_erase y (S.erase x) (show y ∈ K by rw [e];exact j)⟩
    have rest : ∀ a ∈ K, ∃ b ∈ K, R a b := by
      intro a ma
      obtain ⟨b,mb,k⟩ := all a (sub ma)
      obtain ⟨ny,m0⟩ := mem_erase.mp ma
      have nx := (mem_erase.mp m0).1
      have bx : b ≠ x := by
        rintro rfl
        exact ny (uniq _ m _ _ (symm _ _ k) h)
      have by0 : b ≠ y := by
        rintro rfl
        exact nx (uniq _ j _ _ (symm _ _ k) (symm _ _ h))
      exact ⟨b,mem_erase.mpr ⟨by0,mem_erase.mpr ⟨bx,mb⟩⟩,k⟩
    obtain ⟨u,eq⟩ := ih K lt (fun a ma => uniq a (sub ma)) rest
    have a := card_erase_add_one y0
    have b := card_erase_add_one m
    change K.card + 1 = _ at a
    exact ⟨u+1, by omega⟩

/-- Every state has two moves. A move at a nonterminal pivot has a
unique inverse with that pivot. A terminal move cannot be unique. -/
lemma another {α β : Type} [Fintype β] (X : Finset α) (b : β)
    (move : α → β → Prop) (turn : α → β → α → Prop)
    (two : ∀ x ∈ X, ∃ u v, u ≠ v ∧ ∀ w, move x w ↔ w = u ∨ w = v)
    (sym : ∀ x w y, turn x w y → turn y w x)
    (away : ∀ x w y, turn x w y → x ≠ y)
    (uniq : ∀ x ∈ X, ∀ w y z, turn x w y → turn x w z → y = z)
    (pair : ∀ x ∈ X, ∀ w, move x w → w ≠ b → ∃ y ∈ X, move y w ∧ turn x w y)
    (a : α) (i : a ∈ X) (m : move a b) :
    ∃ z ∈ X, move z b ∧ z ≠ a := by
  classical
  let U := (X ×ˢ (univ : Finset β)).filter fun p => move p.1 p.2
  have mem (p : α × β) : p ∈ U ↔ p.1 ∈ X ∧ move p.1 p.2 := by simp [U]
  have home : (a,b) ∈ U := (mem _).mpr ⟨i,m⟩
  have even : Even U.card := by
    apply paired U (fun p q => p.1 = q.1 ∧ p.2 ≠ q.2 ∧ move p.1 p.2 ∧ move q.1 q.2)
    · exact fun p q h e => h.2.1 (congrArg Prod.snd e)
    · exact fun _ _ h => ⟨h.1.symm,h.2.1.symm,h.2.2.2,h.2.2.1⟩
    · rintro ⟨x,w⟩ h ⟨y,f⟩ ⟨z,g⟩ ⟨rfl,n,hw,hf⟩ ⟨rfl,k,_,hg⟩
      obtain ⟨u,v,_,d⟩ := two x ((mem _).mp h).1
      have h1 := (d w).mp hw
      have h2 := (d f).mp hf
      have h3 := (d g).mp hg
      exact Prod.ext rfl (show f = g by grind)
    · rintro ⟨x,w⟩ h
      obtain ⟨i0,hw⟩ := (mem _).mp h
      obtain ⟨u,v,n,d⟩ := two x i0
      have hu := (d u).mpr (Or.inl rfl)
      have hv := (d v).mpr (Or.inr rfl)
      rcases (d w).mp hw with rfl|rfl
      · exact ⟨(x,v),(mem _).mpr ⟨i0,hv⟩,rfl,n,hu,hv⟩
      exact ⟨(x,u),(mem _).mpr ⟨i0,hu⟩,rfl,n.symm,hv,hu⟩
  by_contra only
  have odd : Even (U.erase (a,b)).card := by
    apply paired _ (fun p q => p.2 = q.2 ∧ turn p.1 p.2 q.1)
    · exact fun _ _ h e => away _ _ _ h.2 (congrArg Prod.fst e)
    · rintro ⟨x,p⟩ ⟨y,q⟩ ⟨rfl,r⟩
      exact ⟨rfl,sym _ _ _ r⟩
    · rintro ⟨x,p⟩ m0 ⟨y,q⟩ ⟨z,r⟩ ⟨rfl,u⟩ ⟨rfl,v⟩
      have hx := ((mem _).mp (mem_erase.mp m0).2).1
      exact Prod.ext (uniq x hx p y z u v) rfl
    · rintro ⟨x,p⟩ h
      obtain ⟨n,r⟩ := mem_erase.mp h
      obtain ⟨i0,k⟩ := (mem _).mp r
      have np : p ≠ b := by
        rintro rfl
        exact only ⟨x,i0,k,fun e => n (Prod.ext e rfl)⟩
      obtain ⟨y,j,l,d⟩ := pair x i0 p k np
      exact ⟨(y,p),mem_erase.mpr ⟨fun e => np (congrArg Prod.snd e),(mem _).mpr ⟨j,l⟩⟩,rfl,d⟩
  obtain ⟨u,hu⟩ := even
  obtain ⟨v,hv⟩ := odd
  have := card_erase_add_one home
  omega

section
variable {V : Type} [DecidableEq V]

def spine (L : List V) : Finset (Sym2 V) :=
  ((L.zip L.tail).map fun p => s(p.1,p.2)).toFinset

def flank (L : List V) (S : Finset V) (x : V) : Prop :=
  ∃ u ∈ S, s(x,u) ∈ spine L

def link (L : List V) (S : Finset V) (c : V → V) (x y : V) : Prop :=
  s(x,y) ∈ spine L ∨ (flank L S x ∧ y = c x) ∨ (flank L S y ∧ x = c y)

def keep (L : List V) (S : Finset V) (Q : List V) : Prop :=
  ∀ x y, x ∉ S → y ∉ S → s(x,y) ∈ spine L → s(x,y) ∈ spine Q

def allowed (L : List V) (S : Finset V) (c : V → V) (Q : List V) : Prop :=
  Q.IsChain (link L S c) ∧ keep L S Q

def nextMove (L : List V) (S : Finset V) (c : V → V) (Q : List V) (w : V) : Prop :=
  ∃ x, Q.getLast? = some x ∧ w ∈ S ∧ link L S c x w ∧ s(x,w) ∉ spine Q

lemma es (L : List V) (x y : V) :
    s(x,y) ∈ spine L ↔ (x,y) ∈ L.zip L.tail ∨ (y,x) ∈ L.zip L.tail :=
  listed L x y

lemma swap_mem {L : List V} {x y : V} (h : s(x,y) ∈ spine L) : s(y,x) ∈ spine L :=
  by rwa [Sym2.eq_swap]

lemma irrefl {L : List V} (nd : L.Nodup) {x y : V} (h : s(x,y) ∈ spine L) :
    x ≠ y := by
  rintro rfl
  obtain ⟨A,C,rfl⟩ := unzip.mp (or_self_iff.mp ((es L x x).mp h))
  exact nd.of_append_right.notMem List.mem_cons_self

lemma link_flip {L : List V} {S : Finset V} {c : V → V} (x y : V)
    (e : link L S c x y) : link L S c y x := by
  unfold link at *
  rw [Sym2.eq_swap]
  tauto

lemma last_unique {Q : List V} (nd : Q.Nodup) {x y z : V}
    (lt : Q.getLast? = some x) (e : s(x,y) ∈ spine Q) (f : s(x,z) ∈ spine Q) : y = z :=
  incoming nd (((es _ _ _).mp e).resolve_left (no_exit nd lt))
    (((es _ _ _).mp f).resolve_left (no_exit nd lt))

lemma first_unique {Q : List V} (nd : Q.Nodup) {x y z : V}
    (sh : Q.head? = some x) (e : s(x,y) ∈ spine Q) (f : s(x,z) ∈ spine Q) : y = z :=
  outgoing nd (((es _ _ _).mp e).resolve_right (no_enter_start nd sh))
    (((es _ _ _).mp f).resolve_right (no_enter_start nd sh))

/-- At an internal position, list the two possible incident edges. -/
lemma two_sides {L : List V} (nd : L.Nodup) {a b x : V}
    (sh : L.head? = some a) (lt : L.getLast? = some b)
    (m : x ∈ L) (xa : x ≠ a) (xb : x ≠ b) :
    ∃ u v, u ≠ v ∧ ∀ w, s(x,w) ∈ spine L ↔ w = u ∨ w = v := by
  obtain ⟨u,r⟩ := predecessor sh m xa
  obtain ⟨v,l⟩ := successor lt m xb
  have n : u ≠ v := by rintro rfl; exact not_both nd r l
  refine ⟨u,v,n,?_⟩
  intro w
  rw [es]
  constructor
  · rintro (e|e)
    · exact Or.inr (outgoing nd e l)
    exact Or.inl (incoming nd e r)
  rintro (rfl|rfl)
  · exact Or.inr r
  exact Or.inl l

lemma saturated {L : List V} (nd : L.Nodup) {x y z : V}
    (e : s(x,y) ∈ spine L) (f : s(x,z) ∈ spine L) (n : y ≠ z) :
    L.head? ≠ some x ∧ L.getLast? ≠ some x ∧
    ∀ w, s(x,w) ∈ spine L → w = y ∨ w = z := by
  have h : L.head? ≠ some x := fun s0 => n (first_unique nd s0 e f)
  have t : L.getLast? ≠ some x := fun t0 => n (last_unique nd t0 e f)
  have m := (endpoints es e).1
  have ne : L ≠ [] := List.ne_nil_of_mem m
  have a := List.head?_eq_some_head ne
  have b := List.getLast?_eq_some_getLast ne
  obtain ⟨u,v,_,r⟩ := two_sides nd a b m (fun g => h (g.symm ▸ a)) (fun g => t (g.symm ▸ b))
  refine ⟨h,t,?_⟩
  intro w k
  have c := (r w).mp k
  have d := (r y).mp e
  have j := (r z).mp f
  grind

lemma cut_away {A C : List V} {x y : V} (nd : (A++C).Nodup)
    (a : A.getLast? = some x) (c : C.head? = some y) :
    s(x,y) ∉ spine A ∪ spine C := by
  intro h
  have d := (List.nodup_append.mp nd).2.2
  rcases mem_union.mp h with m|m
  · exact d _ (endpoints es m).2 _ (List.mem_of_head? c) rfl
  exact d _ (List.mem_of_getLast? a) _ (endpoints es m).1 rfl

end

/-! ## Endpoint rotations -/

section
variable {V : Type} [DecidableEq V]

def good (L : List V) (S : Finset V) (c : V → V) (a b : V) : Prop :=
  L.Nodup ∧ L.head? = some a ∧ L.getLast? = some b ∧ a ∈ S ∧ b ∈ S ∧ a ≠ b ∧
  (∀ x ∈ S, x ∈ L) ∧ (∀ x ∈ S, ∀ y ∈ S, s(x,y) ∉ spine L) ∧
  (∀ x, flank L S x → c x ∈ S ∧ s(x,c x) ∉ spine L)

def ready (L : List V) (S : Finset V) (c : V → V) (a : V) (Q : List V) : Prop :=
  Q.head? = some a ∧ allowed L S c Q ∧ ∃ x, Q.getLast? = some x ∧ flank L S x

def reversal (Q : List V) (w : V) (P : List V) : Prop :=
  Q ≠ P ∧ ∃ A C, Q = A ++ C ∧ A.getLast? = some w ∧ P = A ++ C.reverse

omit [DecidableEq V] in
lemma reverse_again {Q P : List V} {w : V} (r : reversal Q w P) :
    reversal P w Q := by
  obtain ⟨ne,A,C,rfl,h,rfl⟩ := r
  exact ⟨ne.symm,A,C.reverse,rfl,h,by simp⟩

omit [DecidableEq V] in
lemma split_same {A B C D : List V} {w : V} (eq : A ++ B = C ++ D)
    (nd : (A ++ B).Nodup) (wa : A.getLast? = some w) (wc : C.getLast? = some w) :
    A = C ∧ B = D := by
  have aux : ∀ (A B C D : List V), A ++ B = C ++ D →
      (A ++ B).Nodup → A.getLast? = some w → C.getLast? = some w →
      C = A ∨ ¬∃ F, C = A ++ F ∧ B = F ++ D := by
    intro L M N P _ d a b
    by_cases e : N = L
    · exact Or.inl e
    right
    rintro ⟨F,rfl,rfl⟩
    have f : F ≠ [] := by intro h; simp [h] at e
    rw [last_join (List.head?_eq_some_head f)] at b
    exact (List.nodup_append.mp d).2.2 _ (List.mem_of_getLast? a) _
      (List.mem_append_left _ (List.mem_of_getLast? b)) rfl
  have d' : (C ++ D).Nodup := eq ▸ nd
  have e : A = C := by
    rcases List.append_eq_append_iff.mp eq with h|h
    · have f := (aux A B C D eq nd wa wc).resolve_right (not_not.mpr h)
      exact f.symm
    have f := (aux C D A B eq.symm d' wc wa).resolve_right (not_not.mpr h)
    exact f
  subst C
  exact ⟨rfl,List.append_cancel_left eq⟩

omit [DecidableEq V] in
lemma reverse_unique {Q P U : List V} {w : V} (nd : Q.Nodup)
    (u : reversal Q w P) (v : reversal Q w U) : P = U := by
  obtain ⟨_,A,C,rfl,h,rfl⟩ := u
  obtain ⟨_,B,D,e,j,rfl⟩ := v
  obtain ⟨rfl,rfl⟩ := split_same e nd h j
  rfl

variable {L Q P : List V} {S : Finset V} {c : V → V} {a b : V}

lemma not_center (g : good L S c a b) {x : V} (f : flank L S x) : x ∉ S := by
  obtain ⟨_,_,_,_,_,_,_,ind,_⟩ := g
  obtain ⟨w,m,r⟩ := f
  exact fun q => ind _ q _ m r

lemma at_center (g : good L S c a b) {w x : V} (m : w ∈ S) (h : link L S c x w) :
    flank L S x ∧ (s(x,w) ∈ spine L ∨ w = c x) := by
  rcases h with v|⟨f,r⟩|⟨f,_⟩
  · exact ⟨⟨w,m,v⟩,Or.inl v⟩
  · exact ⟨f,Or.inr r⟩
  exact False.elim (not_center g f m)

set_option maxHeartbeats 700000 in
lemma choices (g : good L S c a b) (nd : Q.Nodup) (r : ready L S c a Q) :
    ∃ u v, u ≠ v ∧ ∀ w, nextMove L S c Q w ↔ w = u ∨ w = v := by
  obtain ⟨sh,⟨wc,fixed⟩,x,lt,f⟩ := r
  have xn := not_center g f
  obtain ⟨dn,ll,rr,as0,bs,_,_,_,dest⟩ := g
  have xa : x ≠ a := by rintro rfl; exact xn as0
  have xb : x ≠ b := by rintro rfl; exact xn bs
  obtain ⟨w0,m0,r0⟩ := f
  have xl := (endpoints es r0).1
  obtain ⟨u,v,ne,p⟩ := two_sides dn ll rr xl xa xb
  obtain ⟨cs,n⟩ := dest x ⟨w0,m0,r0⟩
  have nu : c x ≠ u := fun e => n ((p _).mpr (Or.inl e))
  have nv : c x ≠ v := fun e => n ((p _).mpr (Or.inr e))
  obtain ⟨z,t⟩ := predecessor sh (List.mem_of_getLast? lt) xa
  have qz : s(x,z) ∈ spine Q := (es _ _ _).mpr (Or.inr t)
  have pos (y : V) : link L S c x y ↔ y = u ∨ y = v ∨ y = c x := by
    constructor
    · rintro (e|⟨_,h⟩|⟨k,r⟩)
      · have := (p y).mp e; tauto
      · exact Or.inr (Or.inr h)
      exact False.elim (xn (r.symm ▸ (dest y k).1))
    rintro (h|h|h)
    · exact Or.inl ((p y).mpr (Or.inl h))
    · exact Or.inl ((p y).mpr (Or.inr h))
    exact Or.inr (Or.inl ⟨⟨w0,m0,r0⟩,h⟩)
  have pz := (pos z).mp (along es wc link_flip qz)
  have el (y : V) : nextMove L S c Q y ↔ y ≠ z ∧ (y = u ∨ y = v ∨ y = c x) := by
    constructor
    · rintro ⟨w,ew,_,h,k⟩
      obtain rfl := Option.some.inj (ew.symm.trans lt)
      exact ⟨by rintro rfl; exact k qz,(pos _).mp h⟩
    rintro ⟨h,e⟩
    have d : s(x,y) ∉ spine Q := fun e0 => h (last_unique nd lt e0 qz)
    refine ⟨x,lt,?_,(pos y).mpr e,d⟩
    by_contra bad
    apply d
    apply fixed x y xn bad
    exact (p y).mpr (by rcases e with h|h|h;exact Or.inl h;exact Or.inr h;exact False.elim (bad (h.symm ▸ cs)))
  rcases pz with rfl|rfl|rfl
  · refine ⟨v,c x,nv.symm,fun w => ?_⟩
    rw [el]
    grind
  · refine ⟨u,c x,nu.symm,fun w => ?_⟩
    rw [el]
    grind
  · refine ⟨u,v,ne,fun w => ?_⟩
    rw [el]
    grind

end

section
variable {V : Type} [DecidableEq V]

variable {L Q P : List V} {S : Finset V} {c : V → V} {a b : V}

set_option maxHeartbeats 900000 in
lemma turn_at (g : good L S c a b) (nd : Q.Nodup) (r : ready L S c a Q)
    {w : V} (move : nextMove L S c Q w) (m : w ∈ Q) :
    ∃ W : List V, W.Perm Q ∧ ready L S c a W ∧ nextMove L S c W w ∧ reversal Q w W := by
  obtain ⟨x,lt,ws,h,n⟩ := move
  obtain ⟨sh,⟨wc,fixed⟩,_⟩ := r
  have xn := not_center g (at_center g ws h).1
  have wx : w ≠ x := by rintro rfl; exact xn ws
  obtain ⟨y,t⟩ := successor lt m wx
  have yx : y ≠ x := by rintro rfl; exact n ((es _ _ _).mpr (Or.inr t))
  have wy := chain_edges.mp wc w y t
  have flankY := (at_center g ws (link_flip _ _ wy)).1
  obtain ⟨A,C,eq,aw,cy⟩ := cut_edge t
  subst Q
  rw [last_join cy] at lt
  rw [head_join aw] at sh
  have cx : C.reverse.head? = some x := by simpa using lt
  have yt : C.reverse.getLast? = some y := by simpa using cy
  have pe : (A ++ C.reverse).Perm (A ++ C) := (List.reverse_perm C).append_left A
  have e : spine (A ++ C.reverse) = insert s(w,x) (spine A ∪ spine C) := by
    rw [e_join es aw cx,e_rev es]
  have lost : s(y,w) ∉ spine (A ++ C.reverse) := by
    intro q
    have f := swap_mem q
    rw [e] at f
    rcases mem_insert.mp f with j|j
    · rcases Sym2.eq_iff.mp j with ⟨_,u⟩|⟨u,_⟩
      · exact yx u
      exact wx u
    exact cut_away nd aw cy j
  have chain : (A ++ C.reverse).IsChain (link L S c) := by
    obtain ⟨d,k,_⟩ := List.isChain_append.mp wc
    apply List.isChain_append.mpr
    refine ⟨d,?_,?_⟩
    · rw [List.isChain_reverse]
      exact k.imp link_flip
    simp [aw,cx]
    exact link_flip _ _ h
  have kept : keep L S (A ++ C.reverse) := by
    intro u v un vn k
    have old := fixed u v un vn k
    rw [e_join es aw cy] at old
    rw [e]
    apply mem_insert_of_mem
    rcases mem_insert.mp old with z|z
    · rcases Sym2.eq_iff.mp z with ⟨rfl,_⟩|⟨_,rfl⟩
      · exact False.elim (un ws)
      exact False.elim (vn ws)
    exact z
  have ne : A ++ C ≠ A ++ C.reverse := by
    intro eq
    have old := (es _ _ _).mpr (Or.inr (corner aw cy))
    exact lost (eq ▸ old)
  exact ⟨_,pe,⟨(head_join aw).trans sh,⟨chain,kept⟩,y,(last_join cx).trans yt,flankY⟩,
    ⟨y,(last_join cx).trans yt,ws,link_flip _ _ wy,lost⟩,ne,A,C,rfl,aw,rfl⟩

end

/-! ## A second permutation -/

section
variable {V : Type} [DecidableEq V]

variable {L Q P : List V} {S : Finset V} {c : V → V} {a b : V}

set_option maxHeartbeats 1200000 in
/-- The direct chords join each neighbor of a center to one new
center. There is a second permutation between the extreme centers,
retaining every ordinary edge between noncenters. -/
lemma alternate [Fintype V] (g : good L S c a b) :
    ∃ W : List V, W.Perm L ∧ W.head? = some a ∧ W.getLast? = some b ∧
      allowed L S c W ∧ W ≠ L := by
  classical
  have nd := g.1
  have sh := g.2.1
  have lt := g.2.2.1
  have bs := g.2.2.2.2.1
  have ab := g.2.2.2.2.2.1
  have n : 1 < L.length := by
    obtain ⟨R,rfl⟩ := List.head?_eq_some_iff.mp sh
    cases R with
    | nil => exact False.elim (ab (by simpa using lt))
    | cons => simp
  obtain ⟨M,y,e,d,h,f,_,nb,yb⟩ := snoc nd sh lt (all_edges es L) n
  have em : spine L = insert s(y,b) (spine M) := by rw [e,e_right es f]
  have ip : M.IsChain (link L S c) :=
    sub_edges es (fun _ _ m => Or.inl (by rw [em];exact mem_insert_of_mem m))
  have fixed : keep L S M := by
    intro x z nx nz r
    rw [em] at r
    rcases mem_insert.mp r with t|t
    · rcases Sym2.eq_iff.mp t with ⟨_,rfl⟩|⟨rfl,_⟩
      · exact False.elim (nz bs)
      exact False.elim (nx bs)
    exact t
  have rt : ready L S c a M := ⟨h,⟨ip,fixed⟩,y,f,b,bs,yb⟩
  have bm : nextMove L S c M b := ⟨y,f,bs,Or.inl yb,fun k => nb (endpoints es k).2⟩
  let X := M.permutations.toFinset.filter (ready L S c a)
  have mem (P : List V) : P ∈ X ↔ P.Perm M ∧ ready L S c a P := by
    simp only [X,mem_filter,List.mem_toFinset,List.mem_permutations]
  have qnd (P : List V) (i : P ∈ X) : P.Nodup := ((mem _).mp i).1.nodup_iff.mpr d
  have pair : ∀ Z ∈ X, ∀ w, nextMove L S c Z w → w ≠ b →
      ∃ U ∈ X, nextMove L S c U w ∧ reversal Z w U := by
    intro Z i w k ne
    have ws : w ∈ S := by obtain ⟨_,_,t,_⟩ := k;exact t
    have wl := g.2.2.2.2.2.2.1 w ws
    rw [e,List.mem_append,List.mem_singleton] at wl
    have wm := ((mem _).mp i).1.mem_iff.mpr (wl.resolve_right ne)
    obtain ⟨U,pe,r,mv,rev⟩ := turn_at g (qnd Z i) ((mem Z).mp i).2 k wm
    exact ⟨U,(mem U).mpr ⟨pe.trans ((mem Z).mp i).1,r⟩,mv,rev⟩
  obtain ⟨Z,i,k,nz⟩ := another X b (nextMove L S c) reversal
    (fun z j => choices g (qnd z j) ((mem z).mp j).2)
    (fun _ _ _ => reverse_again)
    (fun _ _ _ u => u.1)
    (fun z j _ _ _ => reverse_unique (qnd z j)) pair M
    ((mem M).mpr ⟨List.Perm.refl _,rt⟩) bm
  obtain ⟨pe,qh,⟨qc,fixed'⟩,_⟩ := (mem Z).mp i
  obtain ⟨u,ul,_,link0,_⟩ := k
  refine ⟨Z ++ [b],?_,(head_join ul).trans qh,by simp,⟨?_,?_⟩,?_⟩
  · rw [e]; exact pe.append_right _
  · apply List.isChain_append.mpr
    refine ⟨qc,by simp,?_⟩
    simpa [ul] using link0
  · intro x z nx ny r
    rw [e_right es ul]
    exact mem_insert_of_mem (fixed' x z nx ny r)
  rw [e]
  exact fun eq => nz (List.append_cancel_right eq)

end

section
variable {V : Type} [DecidableEq V]

lemma forced_order {L P : List V} (nd : L.Nodup) (pe : P.Perm L)
    (h : P.head? = L.head?) (c : spine P ⊆ spine L) : P = L := by
  induction L generalizing P with
  | nil => simpa using pe
  | cons a A ih =>
    obtain ⟨C,rfl⟩ := List.head?_eq_some_iff.mp (show P.head? = some a from h)
    have p0 := (List.perm_cons a).mp pe
    have eq : C.head? = A.head? := by
      cases A with
      | nil => simp [List.Perm.eq_nil p0]
      | cons b B =>
        cases C with
        | nil => simp at p0
        | cons d D =>
          have r := c ((es _ a d).mpr (Or.inl (by simp)))
          have m : s(a,b) ∈ spine (a::b::B) := (es _ _ _).mpr (Or.inl (by simp))
          have f := first_unique nd rfl r m
          simp [f]
    suffices C = A by rw [this]
    apply ih (List.nodup_cons.mp nd).2 p0 eq
    intro e m
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨xm,ym⟩ := endpoints es m
      have xa : x ≠ a := fun r => nd.notMem (r ▸ (p0.mem_iff.mp xm))
      have ya : y ≠ a := fun r => nd.notMem (r ▸ (p0.mem_iff.mp ym))
      have ne : C ≠ [] := List.ne_nil_of_mem xm
      have ch := List.head?_eq_some_head ne
      have ah := eq.symm.trans ch
      have r := c (by rw [e_left es a ch];exact mem_insert_of_mem m : s(x,y) ∈ spine (a::C))
      rw [e_left es a ah,mem_insert] at r
      rcases r with r|r
      · rcases Sym2.eq_iff.mp r with ⟨f,_⟩|⟨_,f⟩
        · exact False.elim (xa f)
        exact False.elim (ya f)
      exact r

end

section
variable {V : Type} [DecidableEq V]

def paid (R : V → V → Prop) (C : V → V) (h x y : V) : Prop :=
  (x = C h ∨ y = C h) ∧ R x h ∧ R h y

def payable (R : V → V → Prop) (C : V → V) (B : Finset V) (x y : V) : Prop :=
  R x y ∨ ∃ h ∈ B, paid R C h x y

def lifted (R : V → V → Prop) (T : Finset V) (B : Finset V) (P W : List V) : Prop :=
  W.Nodup ∧ W.head? = P.head? ∧ W.getLast? = P.getLast? ∧ W.IsChain R ∧
  (∀ x ∈ W, x ∈ P ∨ x ∈ B) ∧ (∀ x ∈ P, x ∉ T → x ∈ W)

omit [DecidableEq V] in
lemma paid_flip {R : V → V → Prop} (sym : ∀ x y, R x y → R y x)
    {C : V → V} {h x y : V} (p : paid R C h x y) : paid R C h y x :=
  ⟨p.1.symm,sym _ _ p.2.2,sym _ _ p.2.1⟩

omit [DecidableEq V] in
lemma pay_flip {R : V → V → Prop} (sym : ∀ x y, R x y → R y x)
    {C : V → V} {B : Finset V} (x y : V) (p : payable R C B x y) : payable R C B y x := by
  rcases p with e|⟨j,i,e⟩
  · exact Or.inl (sym _ _ e)
  exact Or.inr ⟨j,i,paid_flip sym e⟩

end

/-! ## Charging the labels -/

section
variable {V : Type} [DecidableEq V]

lemma splice_paid {P : List V} (nd : P.Nodup) {x y h : V}
    (e : s(x,y) ∈ spine P) (n : h ∉ P) :
    ∃ Q : List V, Q.Nodup ∧ Q.head? = P.head? ∧ Q.getLast? = P.getLast? ∧
      Q.length = P.length + 1 ∧ (∀ z, z ∈ Q ↔ z = h ∨ z ∈ P) ∧
      spine Q = insert s(x,h) (insert s(h,y) ((spine P).erase s(x,y))) := by
  have go (a b : V) (p : (a,b) ∈ P.zip P.tail) :
      ∃ Q : List V, Q.Nodup ∧ Q.head? = P.head? ∧ Q.getLast? = P.getLast? ∧
        Q.length = P.length + 1 ∧ (∀ z, z ∈ Q ↔ z = h ∨ z ∈ P) ∧
        spine Q = insert s(a,h) (insert s(h,b) ((spine P).erase s(a,b))) := by
    obtain ⟨A,C,rfl,ax,cy⟩ := cut_edge p
    refine ⟨_,avoid_middle nd n,by rw [head_join ax,head_join ax],?_,
      by simp [Nat.add_assoc],?_,triangle es nd ax cy h⟩
    · rw [last_join cy,last_join (M:=h::C) (x:=h) rfl]
      exact last_join (L:=[h]) cy
    intro z
    simp
    tauto
  rcases (es _ _ _).mp e with p|p
  · exact go x y p
  obtain ⟨W,d,u,v,r,m,t⟩ := go y x p
  refine ⟨W,d,u,v,r,m,?_⟩
  rw [t,Sym2.eq_swap (a:=y) (b:=h),Sym2.eq_swap (a:=h) (b:=x),
    Sym2.eq_swap (a:=y) (b:=x),Finset.insert_comm]

variable {P Q : List V} {B T : Finset V} {R : V → V → Prop} {C : V → V}
variable (sym : ∀ x y, R x y → R y x)
include sym

lemma charge {x y h : V} (i : h ∈ B) (n : h ∉ P) (cx : C h = x)
    (nd : P.Nodup) (c : P.IsChain (payable R C B))
    (e : s(x,y) ∈ spine P) (r : R x h) (u : R h y)
    (other : ∀ z, s(x,z) ∈ spine P → y ≠ z → payable R C (B.erase h) x z) :
    ∃ W : List V, lifted (payable R C (B.erase h)) T B P W ∧ P.length < W.length ∧
      ∀ j ∈ B.erase h, j ∈ W → j ∈ P := by
  obtain ⟨W,d,a,b,l,m,f⟩ := splice_paid nd e n
  refine ⟨W,⟨d,a,b,?_,?_,?_⟩,by omega,?_⟩
  · apply sub_edges es
    intro v w k
    rw [f,mem_insert,mem_insert,mem_erase] at k
    rcases k with k|k|⟨ne,k⟩
    · rcases Sym2.eq_iff.mp k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl r
      exact Or.inl (sym _ _ r)
    · rcases Sym2.eq_iff.mp k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl u
      exact Or.inl (sym _ _ u)
    rcases along es c (pay_flip sym) k with v|⟨j,fj,p⟩
    · exact Or.inl v
    by_cases eq : j = h
    · subst j
      rcases p.1 with v0|w0
      · obtain rfl := v0.trans cx
        exact other _ k (fun eq => ne (by rw [eq]))
      obtain rfl := w0.trans cx
      exact pay_flip sym _ _ (other _ (swap_mem k) (fun eq => ne (by rw [eq,Sym2.eq_swap])))
    exact Or.inr ⟨j,mem_erase.mpr ⟨eq,fj⟩,p⟩
  · intro z g
    rcases (m z).mp g with rfl|q
    · exact Or.inr i
    exact Or.inl q
  · exact fun z k _ => (m z).mpr (Or.inr k)
  exact fun j k g => ((m _).mp g).resolve_left (mem_erase.mp k).1

set_option maxHeartbeats 900000 in
/-- If both edges at a center require a single label, replace that
center by the label and keep the length. -/
lemma exchange {x y z h : V} (i : h ∈ B) (n : h ∉ P) (cx : C h = x) (xt : x ∈ T)
    (nd : P.Nodup) (c : P.IsChain (payable R C B))
    (e : s(x,y) ∈ spine P) (f : s(x,z) ∈ spine P) (ne : y ≠ z)
    (u : R h y) (v : R h z) :
    ∃ W : List V, lifted (payable R C (B.erase h)) T B P W ∧ P.length = W.length ∧
      ∀ j ∈ B.erase h, j ∈ W → j ∈ P := by
  let τ := Equiv.swap x h
  have sat := saturated nd e f ne
  have stable (j : V) (m : j ∈ P) (jx : j ≠ x) : τ j = j :=
    Equiv.swap_apply_of_ne_of_ne jx (fun eq => n (eq ▸ m))
  have all (j : V) (m : j ∈ P) : τ j = h ∨ τ j = j := by
    by_cases jx : j = x
    · subst j
      left; exact Equiv.swap_apply_left _ _
    exact Or.inr (stable j m jx)
  have members (a : V) (m : a ∈ P.map τ) : a = h ∨ a ∈ P := by
    obtain ⟨j,k,rfl⟩ := List.mem_map.mp m
    exact (all j k).imp_right (fun eq : τ j = j => by rw [eq];exact k)
  have side (w : V) (k : s(x,w) ∈ spine P) :
      payable R C (B.erase h) (τ x) (τ w) := by
    have eq : τ x = h := Equiv.swap_apply_left _ _
    rw [eq,stable w (endpoints es k).2 (irrefl nd k).symm]
    exact Or.inl ((sat.2.2 w k).elim (fun q => q.symm ▸ u) (fun q => q.symm ▸ v))
  refine ⟨P.map τ,⟨nd.map τ.injective,?_,?_,?_,?_,?_⟩,by simp,?_⟩
  · rw [List.head?_map]
    cases g : P.head? with
    | none => rfl
    | some a =>
      have ax : a ≠ x := fun j => sat.1 (j ▸ g)
      simp [stable a (List.mem_of_head? g) ax]
  · rw [List.getLast?_map]
    cases g : P.getLast? with
    | none => rfl
    | some a =>
      have ax : a ≠ x := fun j => sat.2.1 (j ▸ g)
      simp [stable a (List.mem_of_getLast? g) ax]
  · rw [List.isChain_map]
    apply sub_edges es
    intro a b m
    by_cases ax : a = x
    · subst a; exact side _ m
    by_cases bx : b = x
    · subst b; exact pay_flip sym _ _ (side _ (swap_mem m))
    rw [stable a (endpoints es m).1 ax,stable b (endpoints es m).2 bx]
    rcases along es c (pay_flip sym) m with r|⟨j,k,p⟩
    · exact Or.inl r
    have jh : j ≠ h := by
      rintro rfl
      exact p.1.elim (fun g => ax (g.trans cx)) (fun g => bx (g.trans cx))
    exact Or.inr ⟨j,mem_erase.mpr ⟨jh,k⟩,p⟩
  · intro a m
    rcases members a m with rfl|g
    · exact Or.inr i
    exact Or.inl g
  · intro a m nt
    exact List.mem_map.mpr ⟨a,m,stable a m (fun g => nt (g.symm ▸ xt))⟩
  exact fun j k g => (members j g).resolve_left (mem_erase.mp k).1

end

section
variable {V : Type} [DecidableEq V]

variable {P Q W : List V} {B T : Finset V} {R : V → V → Prop} {C : V → V}

omit [DecidableEq V] in
lemma combine {H : V → V → Prop} {J : Finset V} (sub : J ⊆ B)
    (a : lifted H T B P Q) (b : lifted R T J Q W) : lifted R T B P W := by
  obtain ⟨_,u,v,_,f,g⟩ := a
  obtain ⟨d,u',v',w,f',g'⟩ := b
  exact ⟨d,u'.trans u,v'.trans v,w,fun x m =>
    (f' x m).elim (f x) (fun i => Or.inr (sub i)),
    fun x m n => g' x (g x m n) n⟩

variable (sym : ∀ x y, R x y → R y x)
include sym

lemma pay_one {x y h : V} (i : h ∈ B) (n : h ∉ P) (cx : C h = x) (xt : x ∈ T)
    (nd : P.Nodup) (c : P.IsChain (payable R C B))
    (e : s(x,y) ∈ spine P) (r : R x h) (u : R h y) :
    ∃ W : List V, lifted (payable R C (B.erase h)) T B P W ∧ P.length ≤ W.length ∧
      ∀ j ∈ B.erase h, j ∈ W → j ∈ P := by
  by_cases other : ∀ z, s(x,z) ∈ spine P → y ≠ z → payable R C (B.erase h) x z
  · obtain ⟨W,l,k,g⟩ := charge (T:=T) sym i n cx nd c e r u other
    exact ⟨W,l,k.le,g⟩
  push Not at other
  obtain ⟨z,f,ne,k⟩ := other
  have hz : R h z := by
    rcases along es c (pay_flip sym) f with j|⟨g,b,w⟩
    · exact False.elim (k (Or.inl j))
    by_cases gh : g = h
    · subst g
      exact w.2.2
    exact False.elim (k (Or.inr ⟨g,mem_erase.mpr ⟨gh,b⟩,w⟩))
  obtain ⟨W,l,a,g⟩ := exchange sym i n cx xt nd c e f ne u hz
  exact ⟨W,l,a.le,g⟩

lemma expand (nd : P.Nodup) (c : P.IsChain (payable R C B))
    (centers : ∀ h ∈ B, C h ∈ T) (fresh : ∀ h ∈ B, h ∉ P) :
    ∃ W : List V, lifted R T B P W ∧ P.length ≤ W.length := by
  induction B using Finset.strongInductionOn generalizing P with
  | _ B ih =>
    by_cases actual : P.IsChain R
    · exact ⟨P,⟨nd,rfl,rfl,actual,fun _ m => Or.inl m,fun _ m _ => m⟩,le_rfl⟩
    rw [chain_edges] at actual
    push Not at actual
    obtain ⟨x,y,j,n⟩ := actual
    obtain ⟨h,i,p⟩ := (chain_edges.mp c x y j).resolve_left n
    have e := (es _ x y).mpr (Or.inl j)
    have one :
        ∃ W : List V, lifted (payable R C (B.erase h)) T B P W ∧ P.length ≤ W.length ∧
          ∀ g ∈ B.erase h, g ∈ W → g ∈ P := by
      rcases p with ⟨eq|eq,r,u⟩
      · exact pay_one sym i (fresh h i) eq.symm (eq.symm ▸ centers h i) nd c e r u
      exact pay_one sym i (fresh h i) eq.symm (eq.symm ▸ centers h i) nd c
        (swap_mem e) (sym _ _ u) (sym _ _ r)
    obtain ⟨Q,g,k,l⟩ := one
    have sub := erase_subset h B
    obtain ⟨W,m,q⟩ := ih _ (erase_ssubset i) g.1 g.2.2.2.1
      (fun u j => centers _ (sub j)) (fun u j v => fresh _ (sub j) (l u j v))
    exact ⟨W,combine sub g m,k.trans q⟩

end

section
variable {V : Type} [DecidableEq V]

variable {P : List V} {B T : Finset V} {R : V → V → Prop} {C : V → V}

/-- A single paid edge at an end, or a paid edge beside a retained
ordinary edge at its center, gives a strict increase. -/
lemma profit (sym : ∀ x y, R x y → R y x) (nd : P.Nodup) (c : P.IsChain (payable R C B))
    (centers : ∀ h ∈ B, C h ∈ T) (fresh : ∀ h ∈ B, h ∉ P)
    {x y h : V} (i : h ∈ B) (cx : C h = x)
    (e : s(x,y) ∈ spine P) (r : R x h) (u : R h y)
    (spare : P.head? = some x ∨ P.getLast? = some x ∨
      ∃ z, s(x,z) ∈ spine P ∧ z ≠ y ∧ R x z) :
    ∃ W : List V, lifted R T B P W ∧ P.length < W.length := by
  have other (z : V) (f : s(x,z) ∈ spine P) (n : y ≠ z) : payable R C (B.erase h) x z := by
    obtain ⟨a,b,g⟩ := saturated nd e f n
    obtain ⟨w,k,ne,q⟩ := (spare.resolve_left a).resolve_left b
    rw [← (g w k).resolve_left ne]
    exact Or.inl q
  obtain ⟨Q,d,l,rest⟩ := charge (T:=T) sym i (fresh _ i) cx nd c e r u other
  have sub := erase_subset h B
  obtain ⟨W,g,m⟩ := expand sym d.1 d.2.2.2.1
    (fun v j => centers _ (sub j)) (fun v j k => fresh _ (sub j) (rest v j k))
  exact ⟨W,combine sub d g,l.trans_le m⟩

end

/-! ## Centers incident to a new edge -/

section
variable {V : Type} [DecidableEq V]

/-- A closed subset in the chosen interval must either contain the
left extreme or contain the right extreme away from the terminal. -/
def boundary (M : List V) (S : Finset V) (c : V → V) (a b t : V) : Prop :=
  ∀ K ⊆ S, K.Nonempty → (∀ v, flank M K v → c v ∈ K) →
    a ∈ K ∨ b ∈ K ∧ b ≠ t

variable {M Q : List V} {S : Finset V} {c : V → V} {a b t : V}

set_option maxHeartbeats 1000000 in
lemma activation (g : good M S c a b) (minim : boundary M S c a b t)
    (last : t ∈ S → b = t)
    (pe : Q.Perm M) (qh : Q.head? = some a) (qt : Q.getLast? = some b)
    (wc : Q.IsChain (link M S c)) (dif : Q ≠ M) :
    ∃ x ∈ S, x ≠ t ∧ ∃ y, s(x,y) ∈ spine Q ∧ s(x,y) ∉ spine M ∧
      (Q.head? = some x ∨ Q.getLast? = some x ∨
       ∃ z, s(x,z) ∈ spine Q ∧ s(x,z) ∈ spine M) := by
  classical
  let K := S.filter fun x => ∃ y, s(x,y) ∈ spine Q ∧ s(x,y) ∉ spine M
  have sub : K ⊆ S := filter_subset _ _
  have qn := pe.nodup_iff.mpr g.1
  have destination := g.2.2.2.2.2.2.2.2
  have live : K.Nonempty := by
    by_contra no
    apply dif
    apply forced_order g.1 pe (qh.trans g.2.1.symm)
    intro e m
    induction e using Sym2.inductionOn with
    | _ x y =>
      by_contra n
      have r := along es wc link_flip m
      rcases r with z|⟨f,eq⟩|⟨f,eq⟩
      · exact n z
      · apply no
        have sy := destination x f
        exact ⟨y,mem_filter.mpr ⟨eq.symm ▸ sy.1,x,swap_mem m,fun k => n (swap_mem k)⟩⟩
      · apply no
        have sx := destination y f
        exact ⟨x,mem_filter.mpr ⟨eq.symm ▸ sx.1,y,m,n⟩⟩
  by_contra no
  have off (x : V) (i : x ∈ K) (z : V) (e : s(x,z) ∈ spine M) :
      s(x,z) ∉ spine Q := by
    obtain ⟨j,y,k,n⟩ := mem_filter.mp i
    intro f
    by_cases eq : x = t
    · subst x
      have yz := last_unique qn (qt.trans (congrArg some (last j))) k f
      exact n (yz.symm ▸ e)
    exact no ⟨x,j,eq,y,k,n,Or.inr (Or.inr ⟨z,f,e⟩)⟩
  have closed : ∀ v, flank M K v → c v ∈ K := by
    rintro v ⟨x,i,e⟩
    have miss := off x i v (swap_mem e)
    have f : flank M S v := ⟨x,sub i,e⟩
    have nv := not_center g f
    have va : v ≠ a := fun p => nv (p.symm ▸ g.2.2.2.1)
    have vb : v ≠ b := fun p => nv (p.symm ▸ g.2.2.2.2.1)
    have qm := pe.mem_iff.mpr (endpoints es e).1
    obtain ⟨u,w,d,r⟩ := two_sides qn qh qt qm va vb
    have one : ∃ z, s(v,z) ∈ spine Q ∧ s(v,z) ∉ spine M := by
      by_contra! all
      have q1 := (r u).mpr (Or.inl rfl)
      have q2 := (r w).mpr (Or.inr rfl)
      have s0 := saturated g.1 (all u q1) (all w q2) d
      exact miss (swap_mem ((r x).mpr (s0.2.2 x e)))
    obtain ⟨z,m,n⟩ := one
    have step := along es wc link_flip m
    have target : z = c v := by
      rcases step with k|⟨_,k⟩|⟨k,vz⟩
      · exact False.elim (n k)
      · exact k
      exact False.elim (nv (vz.symm ▸ (destination z k).1))
    subst z
    exact mem_filter.mpr ⟨(destination _ f).1,v,swap_mem m,fun k => n (swap_mem k)⟩
  rcases minim K sub live closed with h|⟨h,k⟩
  · obtain ⟨j,y,m,r⟩ := mem_filter.mp h
    have at0 : a ≠ t := by
      rintro rfl
      exact g.2.2.2.2.2.1 (last j).symm
    exact no ⟨a,j,at0,y,m,r,Or.inl qh⟩
  obtain ⟨j,y,m,r⟩ := mem_filter.mp h
  exact no ⟨b,j,k,y,m,r,Or.inr (Or.inl qt)⟩

end

/-! ## Minimizing and extending the interval -/

section
variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
lemma first_of_set (S : Finset V) (ne : S.Nonempty) (L : List V)
    (all : ∀ x ∈ S, x ∈ L) :
    ∃ (U M : List V) (a : V), L = U ++ M ∧ M.head? = some a ∧ a ∈ S ∧
      ∀ x ∈ S, x ∈ M := by
  classical
  induction L with
  | nil =>
    obtain ⟨x,i⟩ := ne
    exact False.elim (List.not_mem_nil (all x i))
  | cons x L ih =>
    by_cases m : x ∈ S
    · exact ⟨[],x::L,x,rfl,rfl,m,all⟩
    have rest (a : V) (i : a ∈ S) : a ∈ L :=
      (List.mem_cons.mp (all a i)).resolve_left (fun eq => m (eq ▸ i))
    obtain ⟨U,M,a,e,f,g,j⟩ := ih rest
    exact ⟨x::U,M,a,by rw [List.cons_append,e],f,g,j⟩

omit [DecidableEq V] in
lemma interval {L : List V} {S : Finset V}
    (ne : S.Nonempty) (all : ∀ x ∈ S, x ∈ L) :
    ∃ (U M W : List V) (a b : V), L = U ++ M ++ W ∧
      M.head? = some a ∧ M.getLast? = some b ∧ a ∈ S ∧ b ∈ S ∧ ∀ x ∈ S, x ∈ M := by
  obtain ⟨U,P,a,rfl,d,i,j⟩ := first_of_set S ne L all
  obtain ⟨W,M,b,k,l,m,u⟩ := first_of_set S ne P.reverse
    (fun x mx => List.mem_reverse.mpr (j x mx))
  have e : P = M.reverse ++ W.reverse := by
    simpa using congrArg List.reverse k
  have t : M.reverse.getLast? = some b := by simpa using l
  rw [e] at d
  rw [head_join t] at d
  exact ⟨U,M.reverse,W.reverse,a,b,by rw [e,List.append_assoc],d,t,i,m,
    fun x r => List.mem_reverse.mpr (u x r)⟩

omit [DecidableEq V] in
lemma single_point {M : List V} (nd : M.Nodup) {a : V}
    (s0 : M.head? = some a) (t0 : M.getLast? = some a) {x : V} (m : x ∈ M) : x = a := by
  obtain ⟨U,rfl⟩ := List.head?_eq_some_iff.mp s0
  cases U with
  | nil => simpa using m
  | cons y U =>
    rw [List.getLast?_cons_cons] at t0
    exact False.elim (nd.notMem (List.mem_of_getLast? t0))

lemma interval_edges (U M W : List V) : spine M ⊆ spine (U ++ M ++ W) := by
  have c := List.isChain_append.mp (all_edges es (U ++ M ++ W))
  exact (edge_chain es _ _).mpr (List.isChain_append.mp c.1).2.1

lemma interior_edge {M L : List V} {a b t x y : V}
    (nd : L.Nodup) (dn : M.Nodup) (lt : L.getLast? = some t)
    (ma : M.head? = some a) (mb : M.getLast? = some b) (incl : spine M ⊆ spine L)
    (m : x ∈ M) (na : x ≠ a) (last : x = b → b = t)
    (xy : s(x,y) ∈ spine L) : s(x,y) ∈ spine M := by
  by_cases bx : x = b
  · subst x
    obtain ⟨u,f⟩ := predecessor ma m na
    have p := (es _ b u).mpr (Or.inr f)
    have yu := last_unique nd (lt.trans (congrArg some (last rfl).symm)) xy (incl p)
    exact yu.symm ▸ p
  obtain ⟨u,v,d,r⟩ := two_sides dn ma mb m na bx
  have u0 := incl ((r u).mpr (Or.inl rfl))
  have v0 := incl ((r v).mpr (Or.inr rfl))
  exact (r _).mpr ((saturated nd u0 v0 d).2.2 y xy)

end

section
variable {V : Type} [DecidableEq V]

set_option maxHeartbeats 1000000 in
/-- Minimize a nonempty set closed under the assigned centers. All
edges incident to a smaller set missing the indicated extremes are
still in this interval, so that such a set cannot be closed. -/
lemma select_interval {L : List V} {T : Finset V} {t : V} {c : V → V}
    (nd : L.Nodup) (lt : L.getLast? = some t) (nontriv : 1 < L.length)
    (mem : t ∈ T) (inside : ∀ x ∈ T, x ∈ L)
    (ind : ∀ x ∈ T, ∀ y ∈ T, s(x,y) ∉ spine L)
    (dest : ∀ v, flank L T v → c v ∈ T ∧ s(v,c v) ∉ spine L) :
    ∃ U M W a b S, L = U ++ M ++ W ∧ S ⊆ T ∧ good M S c a b ∧
      boundary M S c a b t ∧ (t ∈ S → b = t) := by
  classical
  let legal := fun S : Finset V => S.Nonempty ∧ ∀ v, flank L S v → c v ∈ S
  let sets := T.powerset.filter legal
  have initial : T ∈ sets :=
    mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,⟨t,mem⟩,fun v f => (dest v f).1⟩
  obtain ⟨S,i,min0⟩ := exists_min_image sets Finset.card ⟨T,initial⟩
  obtain ⟨u,pos,z⟩ := mem_filter.mp i
  have sub := mem_powerset.mp u
  obtain ⟨A,M,W,a,b,eq,ma,mb,sa,sb,gnd⟩ :=
    interval pos (L:=L) (fun x j => inside x (sub j))
  have dn : M.Nodup := by rw [eq] at nd;exact nd.of_append_left.of_append_right
  have incl : spine M ⊆ spine L := by rw [eq]; exact interval_edges _ _ _
  have last : t ∈ S → b = t := by
    intro ts
    by_contra h
    obtain ⟨v,e⟩ := successor mb (gnd _ ts) (Ne.symm h)
    have q : (t,v) ∈ L.zip L.tail := by
      rw [eq]
      obtain ⟨U,Z,rfl⟩ := unzip.mp e
      exact unzip.mpr ⟨A ++ U,Z ++ W,by simp⟩
    exact no_exit nd lt q
  have diff : a ≠ b := by
    intro h
    have only : ∀ x ∈ S, x = a :=
      fun _ m => single_point dn ma (mb.trans (congrArg some h.symm)) (gnd _ m)
    have neighbor : ∃ y, s(y,a) ∈ spine L := by
      by_cases eq0 : a = t
      · rw [eq0]
        have ne : L ≠ [] := List.ne_nil_of_mem (inside _ (sub sa))
        have sh := List.head?_eq_some_head ne
        obtain ⟨_,v,_,_,_,_,_,_,e⟩ := snoc nd sh lt (all_edges es L) nontriv
        exact ⟨v,e⟩
      obtain ⟨v,e⟩ := successor lt (inside _ (sub sa)) eq0
      exact ⟨v,(es _ _ _).mpr (Or.inr e)⟩
    obtain ⟨v,e⟩ := neighbor
    have u0 := only _ (z v ⟨a,sa,e⟩)
    exact (dest v ⟨a,sub sa,e⟩).2 (u0.symm ▸ e)
  have g : good M S c a b := by
    refine ⟨dn,ma,mb,sa,sb,diff,gnd,fun x j y k r => ind x (sub j) y (sub k) (incl r),?_⟩
    rintro v ⟨x,j,e⟩
    exact ⟨z v ⟨x,j,incl e⟩,fun r => (dest v ⟨x,sub j,incl e⟩).2 (incl r)⟩
  refine ⟨A,M,W,a,b,S,eq,sub,g,?_,last⟩
  intro K sk pn close
  by_contra bad
  have nx : a ∉ K := fun k => bad (Or.inl k)
  have lt0 : K.card < S.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨sk,fun e => nx (e.symm ▸ sa)⟩)
  apply lt0.not_ge
  apply min0
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr (sk.trans sub),pn,?_⟩
  rintro v ⟨x,j,f⟩
  have na : x ≠ a := fun e => nx (e ▸ j)
  have tail (e : x = b) : b = t := by
    by_contra n
    exact bad (Or.inr ⟨e ▸ j,n⟩)
  have near := interior_edge nd dn lt ma mb incl (gnd x (sk j)) na tail (swap_mem f)
  exact close v ⟨x,j,swap_mem near⟩

end

section
variable {V : Type}

lemma extend_block {R : V → V → Prop} {A D U W : List V} {s t : V}
    (nd : (A ++ U ++ D).Nodup) (chain : (A ++ U ++ D).IsChain R)
    (u0 : U.head? = some s) (u1 : U.getLast? = some t)
    (w0 : W.head? = some s) (w1 : W.getLast? = some t)
    (wn : W.Nodup) (wc : W.IsChain R)
    (extra : ∀ x ∈ W, x ∉ U → x ∉ A ∧ x ∉ D) :
    (A ++ W ++ D).head? = (A ++ U ++ D).head? ∧
    (A ++ W ++ D).getLast? = (A ++ U ++ D).getLast? ∧
    (A ++ W ++ D).Nodup ∧ (A ++ W ++ D).IsChain R := by
  obtain ⟨au,d,ad⟩ := List.nodup_append.mp nd
  obtain ⟨a,_,away⟩ := List.nodup_append.mp au
  obtain ⟨cu,cd,last⟩ := List.isChain_append.mp chain
  obtain ⟨ca,_,first⟩ := List.isChain_append.mp cu
  refine ⟨by simp only [List.head?_append,w0,u0],by simp only [List.getLast?_append,w1,u1],
    List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨a,wn,?_⟩,d,?_⟩,?_⟩
  · intro x hx y hy e
    subst y
    exact (extra x hy (fun m => away x hx x m rfl)).1 hx
  · intro x hx y hy e
    subst y
    rcases List.mem_append.mp hx with k|k
    · exact ad x (List.mem_append_left _ k) x hy rfl
    exact (extra x k (fun m => ad x (List.mem_append_right _ m) x hy rfl)).2 hy
  · simp only [List.isChain_append,List.getLast?_append,w0,w1]
    simp only [List.getLast?_append,u1] at last
    rw [u0] at first
    exact ⟨⟨ca,wc,first⟩,cd,last⟩

end

section
variable {V : Type} [DecidableEq V]

set_option maxHeartbeats 1500000 in
/-- The ordinary edges are all available. A neighbor of a center
is linked either to the terminal for free or to a fixed center via
a paid label. Keep every original position outside the center set. -/
lemma local_gain [Fintype V] {L : List V} {T B : Finset V} {t : V} {c C : V → V}
    {R : V → V → Prop}
    (nd : L.Nodup) (lt : L.getLast? = some t) (nontriv : 1 < L.length)
    (mem : t ∈ T) (inside : ∀ x ∈ T, x ∈ L)
    (ind : ∀ x ∈ T, ∀ y ∈ T, s(x,y) ∉ spine L)
    (dest : ∀ v, flank L T v → c v ∈ T ∧ s(v,c v) ∉ spine L)
    (sym : ∀ x y, R x y → R y x) (ordinary : ∀ x y, s(x,y) ∈ spine L → R x y)
    (centers : ∀ h ∈ B, C h ∈ T) (fresh : ∀ h ∈ B, h ∉ L)
    (tag : ∀ v, flank L T v →
      (R v (c v) ∧ c v = t) ∨ ∃ h ∈ B, C h = c v ∧ R v h ∧ R h (c v)) :
    ∃ W : List V, lifted R T B L W ∧ L.length < W.length := by
  obtain ⟨U,M,D,a,b,S,e,sub,g,bd,tail⟩ :=
    select_interval nd lt nontriv mem inside ind dest
  have incl : spine M ⊆ spine L := by rw [e]; exact interval_edges _ _ _
  have req (y : V) (f : flank M S y) : flank L T y := by
    obtain ⟨u,i,m⟩ := f
    exact ⟨u,sub i,incl m⟩
  have cut (y : V) (f : flank M S y) : payable R C B y (c y) := by
    rcases tag y (req _ f) with ⟨r,_⟩|⟨h,i,j,u,v⟩
    · exact Or.inl r
    exact Or.inr ⟨h,i,Or.inr j.symm,u,v⟩
  obtain ⟨Q,pe,qh,qt,⟨wc,_⟩,dif⟩ := alternate g
  have qn := pe.nodup_iff.mpr g.1
  have paidQ : Q.IsChain (payable R C B) := by
    apply wc.imp
    rintro x y (r|⟨f,rfl⟩|⟨f,rfl⟩)
    · exact Or.inl (ordinary _ _ (incl r))
    · exact cut _ f
    exact pay_flip sym _ _ (cut _ f)
  have freshQ (h : V) (i : h ∈ B) : h ∉ Q := by
    intro m
    apply fresh h i
    rw [e]
    simp [pe.mem_iff.mp m]
  obtain ⟨x,i,nx,y,k,miss,spare⟩ := activation g bd tail pe qh qt wc dif
  obtain ⟨f,option⟩ := at_center g i (link_flip _ _ (along es wc link_flip k))
  have xy : x = c y := option.resolve_left (fun m => miss (swap_mem m))
  obtain ⟨h,j,c0,r,u⟩ := (tag _ (req _ f)).resolve_left (fun k => nx (xy.trans k.2))
  have extra : Q.head? = some x ∨ Q.getLast? = some x ∨
      ∃ z, s(x,z) ∈ spine Q ∧ z ≠ y ∧ R x z := by
    rcases spare with w|w|⟨z,m,p⟩
    · exact Or.inl w
    · exact Or.inr (Or.inl w)
    exact Or.inr (Or.inr ⟨z,m,fun q => miss (q ▸ p),ordinary _ _ (incl p)⟩)
  obtain ⟨W,⟨wn,wh,wt,wc',set,ret⟩,win⟩ :=
    profit sym qn paidQ centers freshQ j (c0.trans xy.symm) k
      (sym _ _ (xy.symm ▸ u)) (sym _ _ r) extra
  have extraW (z : V) (m : z ∈ W) (n : z ∉ M) : z ∉ U ∧ z ∉ D := by
    have h0 := fresh z ((set z m).resolve_left (fun g => n (pe.mem_iff.mp g)))
    rw [e] at h0
    exact ⟨fun i => h0 (by simp [i]),fun i => h0 (by simp [i])⟩
  have walk : L.IsChain R := sub_edges es ordinary
  rw [e] at nd walk ⊢
  obtain ⟨a0,b0,ok,path⟩ := extend_block nd walk g.2.1 g.2.2.1
    (wh.trans qh) (wt.trans qt) wn wc' extraW
  refine ⟨_,⟨ok,a0,b0,path,?_,?_⟩,?_⟩
  · intro z m
    simp only [List.mem_append] at m ⊢
    rcases m with (m|m)|m
    · exact Or.inl (Or.inl (Or.inl m))
    · rcases set z m with m|m
      · exact Or.inl (Or.inl (Or.inr (pe.mem_iff.mp m)))
      exact Or.inr m
    exact Or.inl (Or.inr m)
  · intro z m q
    simp only [List.mem_append] at m ⊢
    rcases m with (m|m)|m
    · exact Or.inl (Or.inl m)
    · exact Or.inl (Or.inr (ret _ (pe.mem_iff.mpr m) q))
    exact Or.inr m
  rw [pe.length_eq] at win
  simp [win]

end

/-! ## Replacing a free chord by an arm -/

section
variable {V : Type} [DecidableEq V]

def road (L : List V) (B : Finset V) (F : V → Finset V) (x y : V) : Prop :=
  s(x,y) ∈ spine L ∨ x ∈ B ∧ y ∈ F x ∨ y ∈ B ∧ x ∈ F y

def served (X B : Finset V) (F : V → Finset V) (y : V) : Prop :=
  ∃ h ∈ B, y ∈ F h ∧ ∃ z ∈ X, z ∈ F h

def hit (D : Finset (Sym2 V)) (Q : List V) (z : V) : Prop :=
  ∃ u, s(z,u) ∈ D ∧ s(z,u) ∉ spine Q ∧ D ⊆ insert s(z,u) (spine Q)

def found (L : List V) (s t : V) (B : Finset V) (F : V → Finset V)
    (D : Finset (Sym2 V)) (U : Finset V) : Prop :=
  ∃ (Q : List V) (z : V), Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some z ∧
    Q.IsChain (road L B F) ∧ L.length ≤ Q.length ∧ (∀ u ∈ U, u ∈ Q) ∧
      ((z = t ∧ L.length < Q.length ∧ D ⊆ spine Q) ∨
       (z ∈ U ∧ D ⊆ spine Q) ∨ hit D Q z)

lemma road_rev {L : List V} {B : Finset V} {F : V → Finset V}
    (x y : V) (h : road L B F x y) : road L B F y x := by
  unfold road at *
  rw [Sym2.eq_swap]
  tauto

end

section
variable {V : Type} [DecidableEq V]

variable {L : List V} {s t : V} {B U T : Finset V} {F : V → Finset V}

/-- An available label along an ordinary edge already gives the
desired gain without any omissions. -/
lemma immediate (nd : L.Nodup) (ls : L.head? = some s) (lt : L.getLast? = some t)
    (us : ∀ u ∈ U, u ∈ L)
    {h x y : V} (i : h ∈ B) (fresh : h ∉ L) (e : s(x,y) ∈ spine L)
    (hx : x ∈ F h) (hy : y ∈ F h) : found L s t B F ∅ U := by
  obtain ⟨Q,d,a,b,k,m,q⟩ := splice_paid nd e fresh
  refine ⟨Q,t,d,a.trans ls,b.trans lt,?_,by omega,fun u j =>
    (m u).mpr (Or.inr (us u j)),Or.inl ⟨rfl,by omega,empty_subset _⟩⟩
  apply sub_edges es
  intro v w f
  rw [q,mem_insert,mem_insert] at f
  rcases f with f|f|f
  · rcases Sym2.eq_iff.mp f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inr (Or.inr ⟨i,hx⟩)
    exact Or.inr (Or.inl ⟨i,hx⟩)
  · rcases Sym2.eq_iff.mp f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨i,hy⟩)
    exact Or.inr (Or.inr ⟨i,hy⟩)
  exact Or.inl (mem_erase.mp f).2

def direct (L : List V) (t : V) (B U : Finset V) (F : V → Finset V) (x y : V) : Prop :=
  road L B F x y ∨ (x ∈ U ∧ y = t) ∨ (y ∈ U ∧ x = t)

lemma expose (n : 1 < L.length) (nt : t ∉ U)
    {W : List V} (d : W.Nodup) (a : W.head? = some s) (b : W.getLast? = some t)
    (c : W.IsChain (direct L t B U F)) (gain : L.length < W.length)
    (us : ∀ u ∈ U, u ∈ W) : found L s t B F ∅ U := by
  obtain ⟨Q,z,rfl,nd,h,f,w,r,k⟩ := snoc d a b c (by omega)
  have ordinary : Q.IsChain (road L B F) := by
    apply chain_edges.mpr
    intro x y e
    rcases chain_edges.mp w x y e with g|⟨_,eq⟩|⟨_,eq⟩
    · exact g
    · exact False.elim (r (eq ▸ (pairs e).2))
    exact False.elim (r (eq ▸ (pairs e).1))
  rcases k with k|⟨m,_⟩|⟨m,_⟩
  · refine ⟨Q ++ [t],t,d,a,b,?_,gain.le,us,Or.inl ⟨rfl,gain,empty_subset _⟩⟩
    refine List.isChain_append.mpr ⟨ordinary,by simp,?_⟩
    simpa [f] using k
  · have len : L.length ≤ Q.length := by simpa using gain
    refine ⟨Q,z,nd,h,f,ordinary,len,?_,Or.inr (Or.inl ⟨m,empty_subset _⟩)⟩
    intro u j
    have u0 := us u j
    rw [List.mem_append,List.mem_singleton] at u0
    exact u0.resolve_right (fun q => nt (q ▸ j))
  exact False.elim (nt m)

end

section
variable {V : Type} [DecidableEq V]

variable {L : List V} {s t : V} {B U T : Finset V} {F : V → Finset V}

set_option maxHeartbeats 900000 in
lemma terminal [Fintype V] (nd : L.Nodup) (ls : L.head? = some s) (lt : L.getLast? = some t)
    (n : 1 < L.length)
    (us : ∀ u ∈ U, u ∈ L ∧ u ∉ T ∧ s(u,t) ∉ spine L)
    (rows : ∀ h ∈ B, h ∉ L)
    (ts : ∀ x ∈ T, x ∈ L) (t0 : t ∈ T)
    (ind : ∀ x ∈ T, ∀ y ∈ T, s(x,y) ∉ spine L)
    (serve : ∀ x ∈ T, ∀ y, s(x,y) ∈ spine L → y ∈ U ∨ served T B F y) :
    found L s t B F ∅ U := by
  classical
  by_contra fail
  have far {h x y : V} (i : h ∈ B) (m : x ∈ F h) (k : y ∈ F h) : s(x,y) ∉ spine L :=
    fun e => fail (immediate nd ls lt (fun u j => (us u j).1) i (rows _ i) e m k)
  have center (h : V) : ∃ x ∈ T, (∃ z ∈ T, z ∈ F h) → x ∈ F h := by
    by_cases e : ∃ z ∈ T, z ∈ F h
    · obtain ⟨x,i,j⟩ := e
      exact ⟨x,i,fun _ => j⟩
    exact ⟨t,t0,fun k => False.elim (e k)⟩
  choose C cent star using center
  let R := direct L t B U F
  have sym : ∀ x y, R x y → R y x := by
    rintro x y (d|⟨i,e⟩|⟨i,e⟩)
    · exact Or.inl (road_rev x y d)
    · exact Or.inr (Or.inr ⟨i,e⟩)
    exact Or.inr (Or.inl ⟨i,e⟩)
  have chooseTarget (v : V) : ∃ x, flank L T v → x ∈ T ∧ s(v,x) ∉ spine L ∧
      ((R v x ∧ x = t) ∨ ∃ h ∈ B, C h = x ∧ R v h ∧ R h x) := by
    by_cases f : flank L T v
    · obtain ⟨w,i,k⟩ := f
      rcases serve w i v (swap_mem k) with j|⟨h,j,m,u⟩
      · exact ⟨t,fun _ => ⟨t0,(us v j).2.2,Or.inl ⟨Or.inr (Or.inl ⟨j,rfl⟩),rfl⟩⟩⟩
      have a := star h u
      have vh : road L B F v h := Or.inr (Or.inr ⟨j,m⟩)
      have hc : road L B F h (C h) := Or.inr (Or.inl ⟨j,a⟩)
      exact ⟨C h,fun _ => ⟨cent h,far j m a,Or.inr ⟨h,j,rfl,Or.inl vh,Or.inl hc⟩⟩⟩
    exact ⟨t,fun i => False.elim (f i)⟩
  choose c tag using chooseTarget
  obtain ⟨W,⟨d,a,b,wc,_,ret⟩,gain⟩ := local_gain (c:=c) (C:=C) (R:=R) nd lt n t0 ts ind
    (fun v f => ⟨(tag v f).1,(tag v f).2.1⟩) sym (fun _ _ g => Or.inl (Or.inl g))
    (fun h _ => cent h) rows (fun v f => (tag v f).2.2)
  exact fail (expose n (fun j => (us t j).2.1 t0) d (a.trans ls) (b.trans lt) wc gain
    (fun u j => ret u (us u j).1 (us u j).2.1))

end

section
variable {V : Type} [DecidableEq V]

variable {L M Q : List V} {a b p s t : V} {B T U : Finset V} {F : V → Finset V}
variable {D : Finset (Sym2 V)}

lemma through_marker
    (shape : spine M = insert s(a,p) (insert s(p,b) ((spine L).erase s(a,b))))
    (np : p ∉ L) (pb : p ∉ B) (hole : ∀ h ∈ B, p ∉ F h)
    {y : V} (q : road M B F y p) : y = a ∨ y = b := by
  rcases q with q|⟨i,k⟩|⟨i,_⟩
  · rw [shape,mem_insert,mem_insert] at q
    rcases q with e|e|e
    · rcases Sym2.eq_iff.mp e with ⟨u,_⟩|⟨u,v⟩
      · exact Or.inl u
      exact Or.inl (u.trans v)
    · rcases Sym2.eq_iff.mp e with ⟨u,v⟩|⟨u,_⟩
      · exact Or.inr (u.trans v)
      exact Or.inr u
    exact False.elim (np (endpoints es (mem_erase.mp e).2).2)
  · exact False.elim (hole _ i k)
  exact False.elim (pb i)

lemma clean_part
    (shape : spine M = insert s(a,p) (insert s(p,b) ((spine L).erase s(a,b))))
    (n : p ∉ Q) (c : Q.IsChain (road M B F)) :
    Q.IsChain (road L B F) := by
  apply sub_edges es
  intro x y m
  have xp : x ≠ p := fun e => n (e ▸ (endpoints es m).1)
  have yp : y ≠ p := fun e => n (e ▸ (endpoints es m).2)
  rcases along es c road_rev m with h|h
  · rw [shape,mem_insert,mem_insert] at h
    rcases h with u|u|u
    · rcases Sym2.eq_iff.mp u with ⟨_,r⟩|⟨r,_⟩
      · exact False.elim (yp r)
      exact False.elim (xp r)
    · rcases Sym2.eq_iff.mp u with ⟨r,_⟩|⟨_,r⟩
      · exact False.elim (xp r)
      exact False.elim (yp r)
    exact Or.inl (mem_erase.mp u).2
  exact Or.inr h

lemma no_direct
    (shape : spine M = insert s(a,p) (insert s(p,b) ((spine L).erase s(a,b))))
    (np : p ∉ L) (ab : s(a,b) ∈ spine L)
    (rows : ∀ h ∈ B, h ∉ L)
    (c : Q.IsChain (road M B F)) : s(a,b) ∉ spine Q := by
  intro e
  obtain ⟨ma,mb⟩ := endpoints es ab
  have na : a ≠ p := fun k => np (k ▸ ma)
  have nb : b ≠ p := fun k => np (k ▸ mb)
  rcases along es c road_rev e with f|⟨i,_⟩|⟨i,_⟩
  · rw [shape,mem_insert,mem_insert,mem_erase,Sym2.eq_iff,Sym2.eq_iff] at f
    tauto
  · exact rows _ i ma
  exact rows _ i mb

end

/-! ## Removing the markers -/

section
variable {V : Type} [DecidableEq V]

variable {L M : List V} {a b p s t : V} {B U : Finset V} {F : V → Finset V}
variable {D : Finset (Sym2 V)}

set_option maxHeartbeats 1600000 in
/-- Undo one subdivision. A path ending at the marker releases the
corresponding requirement. All other paths must pass through it. -/
lemma shorten
    (shape : spine M = insert s(a,p) (insert s(p,b) ((spine L).erase s(a,b))))
    (len : M.length = L.length + 1) (ls : L.head? = some s) (lt : L.getLast? = some t)
    (de : D ⊆ spine L) (ab : s(a,b) ∈ D)
    (np : p ∉ L) (pb : p ∉ B) (hole : ∀ h ∈ B, p ∉ F h) (rows : ∀ h ∈ B, h ∉ L)
    (us : ∀ x ∈ U, x ∈ L)
    (f : found M s t B F (D.erase s(a,b)) (insert p U)) : found L s t B F D U := by
  have ps : p ≠ s := fun e => np (e.symm ▸ List.mem_of_head? ls)
  have pt : p ≠ t := fun e => np (e.symm ▸ List.mem_of_getLast? lt)
  have up (x : V) (j : x ∈ U) : x ≠ p := fun e => np (e ▸ us _ j)
  have notD (x : V) : s(x,p) ∉ D := fun i => np (endpoints es (de i)).2
  obtain ⟨Q,z,d,qh,qt,c,k,hits,ok⟩ := f
  obtain ⟨A,C,e⟩ := List.append_of_mem (hits _ (mem_insert_self _ _))
  subst Q
  have ne : A ≠ [] := by
    intro empty; rw [empty,List.nil_append] at qh;exact ps (Option.some.inj qh)
  have ax := List.getLast?_eq_some_getLast ne
  let x := A.getLast ne
  have ax' : A.getLast? = some x := ax
  have ps0 : (p :: C).head? = some p := rfl
  have x0 : x = a ∨ x = b :=
    through_marker shape np pb hole (chain_edges.mp c _ _ (corner ax' ps0))
  have xn := (List.nodup_append.mp d).2.2
  have npx : p ∉ A := fun j => xn _ j _ List.mem_cons_self rfl
  have ac := clean_part shape npx (List.isChain_append.mp c).1
  rw [head_join ax'] at qh
  rw [last_join ps0] at qt
  by_cases empty : C = []
  · subst C
    obtain rfl : p = z := Option.some.inj qt
    have r : D.erase s(a,b) ⊆ spine (A ++ [p]) := by
      rcases ok with ⟨r,_,_⟩|⟨_,r⟩|⟨u,g,_⟩
      · exact False.elim (pt r)
      · exact r
      exact False.elim (notD u (by rw [Sym2.eq_swap];exact (mem_erase.mp g).2))
    have carry : D ⊆ insert s(a,b) (spine A) := by
      intro e i
      by_cases j : e = s(a,b)
      · exact mem_insert.mpr (Or.inl j)
      have m := r (mem_erase.mpr ⟨j,i⟩)
      rw [e_right es ax'] at m
      exact mem_insert_of_mem ((mem_insert.mp m).resolve_left (fun f => notD x (f ▸ i)))
    have miss : s(a,b) ∉ spine A :=
      no_direct shape np (de ab) rows (List.isChain_append.mp c).1
    have rel : hit D A x := by
      rcases x0 with h|h
      · rw [h];exact ⟨b,ab,miss,carry⟩
      rw [h]
      exact ⟨a,by rwa [Sym2.eq_swap],by rwa [Sym2.eq_swap],by rwa [Sym2.eq_swap]⟩
    refine ⟨A,x,d.of_append_left,qh,ax',ac,?_,?_,Or.inr (Or.inr rel)⟩
    · simp at k;omega
    intro u j
    have i := hits u (mem_insert_of_mem j)
    rw [List.mem_append,List.mem_singleton] at i
    exact i.resolve_right (up u j)
  have cy := List.head?_eq_some_head empty
  let y := C.head empty
  have cy' : C.head? = some y := cy
  have e1 : (p,y) ∈ (A ++ p :: C).zip (A ++ p :: C).tail := by
    obtain ⟨H,h⟩ := List.head?_eq_some_iff.mp cy'
    exact unzip.mpr ⟨A,H,by rw [h]⟩
  have y0 : y = a ∨ y = b := through_marker shape np pb hole (road_rev _ _ (chain_edges.mp c _ _ e1))
  have xy : x ≠ y := xn _ (List.mem_of_getLast? ax') _ (List.mem_cons_of_mem _ (List.mem_of_head? cy'))
  have id : s(x,y) = s(a,b) := by
    rw [Sym2.eq_iff]
    grind
  obtain ⟨dn,n0⟩ := omit_middle d
  have el := triangle es dn ax' cy' p
  rw [id] at el
  have ct : C.getLast? = some z := (last_join (L:=[p]) cy').symm.trans qt
  have cc : C.IsChain (road L B F) :=
    clean_part shape (fun m => n0 (List.mem_append_right _ m)) (List.isChain_append.mp
      (show ([p] ++ C).IsChain (road M B F) from (List.isChain_append.mp c).2.1)).2.1
  have wc : (A ++ C).IsChain (road L B F) := by
    refine List.isChain_append.mpr ⟨ac,cc,?_⟩
    simp [ax',cy']
    exact Or.inl (id.symm ▸ de ab)
  have wlen : (A ++ p :: C).length = (A ++ C).length + 1 := by simp [Nat.add_assoc]
  have both : s(a,b) ∈ spine (A ++ C) := by rw [e_join es ax' cy',id];simp
  have keep (e : Sym2 V) (m : e ∈ D) (j : e ∈ spine (A ++ p :: C)) :
      e ∈ spine (A ++ C) := by
    rw [el,mem_insert,mem_insert] at j
    rcases j with rfl|rfl|j
    · exact False.elim (notD x m)
    · exact False.elim (notD y (by rwa [Sym2.eq_swap]))
    exact (mem_erase.mp j).2
  have whole (r : D.erase s(a,b) ⊆ spine (A ++ p :: C)) : D ⊆ spine (A ++ C) := by
    intro e m
    by_cases eq : e = s(a,b)
    · exact eq.symm ▸ both
    exact keep e m (r (mem_erase.mpr ⟨eq,m⟩))
  refine ⟨A ++ C,z,dn,(head_join ax').trans qh,(last_join cy').trans ct,wc,by omega,?_,?_⟩
  · intro u i
    have h := hits u (mem_insert_of_mem i)
    simp [up u i] at h
    exact List.mem_append.mpr h
  rcases ok with ⟨e,g,r⟩|⟨i,r⟩|⟨v,i,j,r⟩
  · exact Or.inl ⟨e,by omega,whole r⟩
  · have nz : z ≠ p := fun m => n0 (List.mem_append_right _ (m ▸ List.mem_of_getLast? ct))
    exact Or.inr (Or.inl ⟨(mem_insert.mp i).resolve_left nz,whole r⟩)
  obtain ⟨e0,i0⟩ := mem_erase.mp i
  refine Or.inr (Or.inr ⟨v,i0,?_,?_⟩)
  · intro f0
    apply j
    rw [el]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨e0,f0⟩))
  intro e m
  by_cases eq : e = s(a,b)
  · exact mem_insert_of_mem (eq.symm ▸ both)
  rcases mem_insert.mp (r (mem_erase.mpr ⟨eq,m⟩)) with g|g
  · exact mem_insert.mpr (Or.inl g)
  exact mem_insert_of_mem (keep e m g)

end

section
variable {V : Type} [DecidableEq V]

variable [Fintype V]

lemma unused (L : List V) (B : Finset V) (low : L.length + B.card < Fintype.card V) :
    ∃ p, p ∉ L ∧ p ∉ B := by
  have n : (L.toFinset ∪ B).card < (univ : Finset V).card := by
    rw [card_univ]
    exact lt_of_le_of_lt ((card_union_le ..).trans
      (Nat.add_le_add (List.toFinset_card_le L) le_rfl)) low
  obtain ⟨p,_,m⟩ := exists_mem_notMem_of_card_lt_card n
  exact ⟨p,by simpa using m⟩

variable {L : List V} {s t : V} {B T U : Finset V} {F : V → Finset V}
  {D : Finset (Sym2 V)}

set_option maxHeartbeats 1600000 in
/-- Spend one spare vertex on each required edge. The terminal is
a center. Its last ordinary edge is free and its neighbor is served. -/
lemma gaps
    (rows : ∀ h ∈ B, h ∉ L ∧ F h ⊆ L.toFinset)
    (nd : L.Nodup) (ls : L.head? = some s) (lt : L.getLast? = some t)
    (n : 1 < L.length)
    (us : ∀ u ∈ U, u ∈ L ∧ u ∉ T ∧ s(u,t) ∉ spine L)
    (ts : ∀ x ∈ T, x ∈ L) (t0 : t ∈ T)
    (de : D ⊆ spine L) (nt : ∀ x, s(t,x) ∉ D)
    (test : ∀ x ∈ T, ∀ y, s(x,y) ∈ spine L → s(x,y) ∉ D →
      y ∉ T ∧ (y ∈ U ∨ served T B F y))
    (room : L.length + B.card + D.card ≤ Fintype.card V) :
    found L s t B F D U := by
  induction D using Finset.strongInductionOn generalizing L U with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with eq|pos
    · subst D
      have cond (x : V) (m : x ∈ T) (y : V) (e : s(x,y) ∈ spine L) :=
        test x m y e (notMem_empty _)
      exact terminal nd ls lt n us (fun h i => (rows h i).1) ts t0
        (fun x i y j k => (cond x i y k).1 j)
        (fun x i y k => (cond x i y k).2)
    have l := card_pos.mpr pos
    obtain ⟨p,np,pb⟩ := unused L B (by omega)
    have hole : ∀ h ∈ B, p ∉ F h :=
      fun h i k => np (List.mem_toFinset.mp ((rows h i).2 k))
    have pt : p ≠ t := fun e => np (e.symm ▸ List.mem_of_getLast? lt)
    have noT : p ∉ T := fun e => np (ts _ e)
    obtain ⟨e,ed⟩ := pos
    induction e using Sym2.inductionOn with
    | _ a b =>
      have ab := de ed
      obtain ⟨M,d,h,f,len,m,shape⟩ := splice_paid nd ab np
      let J := D.erase s(a,b)
      have sub : J ⊆ D := erase_subset _ _
      have ka : a ≠ t := fun eq => nt b (eq ▸ ed)
      have kb : b ≠ t := by
        intro eq
        apply nt a
        rw [Sym2.eq_swap]
        exact eq ▸ ed
      have new : ∀ x y, s(x,y) ∈ spine M →
          s(x,y) = s(a,p) ∨ s(x,y) = s(p,b) ∨ (s(x,y) ≠ s(a,b) ∧ s(x,y) ∈ spine L) := by
        intro x y m0
        simpa only [shape,mem_insert,mem_erase] using m0
      have us' : ∀ u ∈ insert p U, u ∈ M ∧ u ∉ T ∧ s(u,t) ∉ spine M := by
        intro u u0
        rcases mem_insert.mp u0 with rfl|i
        · refine ⟨(m _).mpr (Or.inl rfl),noT,?_⟩
          intro e0
          rcases new _ _ e0 with k|k|k
          · rcases Sym2.eq_iff.mp k with ⟨_,q⟩|⟨_,q⟩
            · exact pt q.symm
            exact ka q.symm
          · rcases Sym2.eq_iff.mp k with ⟨_,q⟩|⟨_,q⟩
            · exact kb q.symm
            exact pt q.symm
          exact np (endpoints es k.2).1
        obtain ⟨g,i0,k⟩ := us _ i
        have up : u ≠ p := fun eq => np (eq ▸ g)
        refine ⟨(m _).mpr (Or.inr g),i0,?_⟩
        intro f0
        rcases new _ _ f0 with r|r|r
        · rcases Sym2.eq_iff.mp r with ⟨_,q⟩|⟨q,_⟩
          · exact pt q.symm
          exact up q
        · rcases Sym2.eq_iff.mp r with ⟨q,_⟩|⟨_,q⟩
          · exact up q
          exact pt q.symm
        exact k r.2
      have inJ : J ⊆ spine M := by
        intro u i
        rw [shape]
        exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp i).1,de (sub i)⟩))
      have rowM : ∀ g ∈ B, g ∉ M ∧ F g ⊆ M.toFinset := by
        intro g i
        refine ⟨?_,?_⟩
        · intro k
          exact ((m _).mp k).elim (fun eq => pb (eq ▸ i)) (rows g i).1
        intro x r
        exact List.mem_toFinset.mpr ((m _).mpr (Or.inr (List.mem_toFinset.mp ((rows g i).2 r))))
      have less : M.length + B.card + J.card ≤ Fintype.card V := by
        have k := card_erase_add_one ed
        unfold J
        omega
      apply shorten shape len ls lt de ed np pb hole (fun g i => (rows g i).1) (fun g i => (us g i).1)
      apply ih J (erase_ssubset ed) rowM d (h.trans ls) (f.trans lt) (by omega) us'
        (fun x i => (m _).mpr (Or.inr (ts _ i))) inJ (fun x k => nt x (sub k)) _ less
      intro x i y r k
      by_cases yp : y = p
      · subst y
        exact ⟨noT,Or.inl (mem_insert_self _ _)⟩
      have xp : x ≠ p := fun eq => np (eq ▸ ts x i)
      rcases new _ _ r with g|g|⟨g,d0⟩
      · rcases Sym2.eq_iff.mp g with ⟨_,q⟩|⟨q,_⟩
        · exact False.elim (yp q)
        exact False.elim (xp q)
      · rcases Sym2.eq_iff.mp g with ⟨q,_⟩|⟨_,q⟩
        · exact False.elim (xp q)
        exact False.elim (yp q)
      obtain ⟨q,w⟩ := test x i y d0 (fun j => k (mem_erase.mpr ⟨g,j⟩))
      exact ⟨q,w.imp_left (fun i0 => mem_insert_of_mem i0)⟩

end

section
variable {V : Type} [DecidableEq V]

variable {L : List V} {s t p : V} {B T : Finset V} {F : V → Finset V}
  {D : Finset (Sym2 V)}

lemma ordinary_end
    (ls : L.head? = some s) (lt : L.getLast? = some t)
    (rows : ∀ h ∈ B, F h ⊆ L.toFinset) (de : D ⊆ spine L)
    (np : p ∉ L) (pb : p ∉ B)
    (f : found (L ++ [p]) s p B F D ∅) : found L s t B F D ∅ := by
  have ps : p ≠ s := fun e => np (e.symm ▸ List.mem_of_head? ls)
  have last (x : V) (m : road (L ++ [p]) B F x p) : x = t := by
    rcases m with e|⟨i,m⟩|⟨i,_⟩
    · rw [e_right es lt] at e
      rcases mem_insert.mp e with g|g
      · rcases Sym2.eq_iff.mp g with ⟨a,_⟩|⟨a,b⟩
        · exact a
        exact a.trans b
      exact False.elim (np (endpoints es g).2)
    · exact False.elim (np (List.mem_toFinset.mp (rows _ i m)))
    exact False.elim (pb i)
  have strip (Q : List V) (n : p ∉ Q) (k : Q.IsChain (road (L ++ [p]) B F)) :
      Q.IsChain (road L B F) := by
    apply sub_edges es
    intro x y q
    rcases along es k road_rev q with e|e
    · rw [e_right es lt] at e
      rcases mem_insert.mp e with g|g
      · rcases Sym2.eq_iff.mp g with ⟨_,a⟩|⟨a,_⟩
        · exact False.elim (n (a ▸ (endpoints es q).2))
        exact False.elim (n (a ▸ (endpoints es q).1))
      exact Or.inl g
    exact Or.inr e
  obtain ⟨Q,z,d,a,b,c,k,_,ok⟩ := f
  simp only [List.length_append,List.length_singleton] at k ok
  rcases ok with ⟨e,g,r⟩|⟨m,_⟩|h
  · subst z
    obtain ⟨A,x,rfl,d',sh,et,k0,n,q⟩ := snoc d a b c (by omega)
    obtain rfl := last _ q
    have keep : D ⊆ spine A := by
      intro j i
      have u := r i
      rw [e_right es et] at u
      rcases mem_insert.mp u with rfl|j
      · exact False.elim (np (endpoints es (de i)).2)
      exact j
    have gain : L.length < A.length := by simp at g;omega
    exact ⟨A,x,d',sh,et,strip _ n k0,gain.le,by simp,Or.inl ⟨rfl,gain,keep⟩⟩
  · exact False.elim (notMem_empty _ m)
  have nz : p ≠ z := by
    obtain ⟨u,i,_⟩ := h
    exact fun e => np (e.symm ▸ (endpoints es (de i)).1)
  have nq : p ∉ Q := by
    intro i
    obtain ⟨u,v,n,q⟩ := two_sides d a b i ps nz
    have one := last _ (road_rev _ _ (along es c road_rev ((q u).mpr (Or.inl rfl))))
    have two := last _ (road_rev _ _ (along es c road_rev ((q v).mpr (Or.inr rfl))))
    exact n (one.trans two.symm)
  exact ⟨Q,z,d,a,b,strip _ nq c,by omega,by simp,Or.inr (Or.inr h)⟩

end

section
variable {V : Type} [DecidableEq V]

variable [Fintype V]

/-- It suffices temporarily to have room for the subdivisions and
one optional new terminal. -/
lemma space {L : List V} {s t : V} {B T : Finset V} {F : V → Finset V} {D : Finset (Sym2 V)}
    (nd : L.Nodup) (ls : L.head? = some s) (lt : L.getLast? = some t)
    (de : D ⊆ spine L)
    (rows : ∀ h ∈ B, h ∉ L ∧ F h ⊆ L.toFinset)
    (ts : ∀ x ∈ T, x ∈ L)
    (test : ∀ x ∈ T, ∀ y, s(x,y) ∈ spine L → s(x,y) ∉ D →
      y ∉ T ∧ served T B F y)
    (end0 : t ∉ T ∧ served T B F t ∨ t ∈ T ∧ ∃ y, s(t,y) ∈ spine L ∧ s(t,y) ∉ D)
    (room : L.length + B.card + D.card < Fintype.card V) :
    found L s t B F D ∅ := by
  rcases end0 with ⟨out,c⟩|⟨i,y,m,k⟩
  · obtain ⟨p,np,pb⟩ := unused L B (by omega)
    have pt : p ≠ t := fun e => np (e.symm ▸ List.mem_of_getLast? lt)
    have tt : t ∉ insert p T := by simp [out,pt.symm]
    have ne : L ≠ [] := by rintro rfl;simp at lt
    have n : 0 < L.length := List.length_pos_iff.mpr ne
    have next (x : V) (e : served T B F x) : served (insert p T) B F x := by
      obtain ⟨h,j,k,y,r,v⟩ := e
      exact ⟨h,j,k,y,mem_insert_of_mem r,v⟩
    have rows' (h : V) (j : h ∈ B) : h ∉ L ++ [p] ∧ F h ⊆ (L ++ [p]).toFinset := by
      refine ⟨?_,?_⟩
      · rw [List.mem_append,List.mem_singleton]
        exact fun q => q.elim (rows h j).1 (fun e => pb (e ▸ j))
      intro x m
      exact List.mem_toFinset.mpr
        (List.mem_append_left _ (List.mem_toFinset.mp ((rows _ j).2 m)))
    have nd' : (L ++ [p]).Nodup :=
      List.nodup_append.mpr ⟨nd,by simp,by simp;intro x m eq;exact np (eq ▸ m)⟩
    have sub : D ⊆ spine (L ++ [p]) := by
      rw [e_right es lt];exact fun _ j => mem_insert_of_mem (de j)
    have inT (x : V) (m : x ∈ insert p T) : x ∈ L ++ [p] := by
      rcases mem_insert.mp m with rfl|j
      · simp
      exact List.mem_append_left _ (ts _ j)
    apply ordinary_end ls lt (fun h j => (rows h j).2) de np pb
    apply gaps rows' nd' ((head_join lt).trans ls) (by simp) (by simp [n]) (by simp) inT
      (mem_insert_self _ _) sub (fun _ g => np (endpoints es (de g)).1) _ (by simp; omega)
    intro x i y e k
    rw [e_right es lt,mem_insert] at e
    rcases e with e|e
    · rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact False.elim (tt i)
      exact ⟨tt,Or.inr (next _ c)⟩
    have x0 := (mem_insert.mp i).resolve_left (fun eq => np (eq ▸ (endpoints es e).1))
    have yp : y ≠ p := fun eq => np (eq ▸ (endpoints es e).2)
    obtain ⟨u,v⟩ := test x x0 y e k
    exact ⟨by simp [yp,u],Or.inr (next y v)⟩
  have nt : ∀ x, s(t,x) ∉ D := by
    intro x p
    obtain rfl := last_unique nd lt m (de p)
    exact k p
  have n : 1 < L.length := by
    have ne := irrefl nd m
    obtain ⟨A,rfl⟩ := List.getLast?_eq_some_iff.mp lt
    have mem := (endpoints es m).2
    cases A with
    | nil => exact False.elim (ne (show y = t by simpa using mem).symm)
    | cons => simp
  exact gaps rows nd ls lt n (by simp) ts i de nt (fun x j z e q =>
    ⟨(test x j z e q).1,Or.inr (test x j z e q).2⟩) room.le

end

/-! ## Removing the auxiliary space -/

section
variable {V W : Type} [DecidableEq V] [DecidableEq W]

omit [DecidableEq V] [DecidableEq W] in
lemma map_pair {Q : List V} {x y : V} (f : V → W) (e : (x,y) ∈ Q.zip Q.tail) :
    (f x,f y) ∈ (Q.map f).zip (Q.map f).tail := by
  obtain ⟨A,C,rfl⟩ := unzip.mp e
  exact unzip.mpr ⟨A.map f,C.map f,by simp⟩

lemma mapped {Q : List V} (f : V → W) {e : Sym2 V} (m : e ∈ spine Q) :
    Sym2.map f e ∈ spine (Q.map f) := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [Sym2.map_mk,es]
    exact ((es _ _ _).mp m).imp (map_pair f) (map_pair f)

omit [DecidableEq V] [DecidableEq W] in
lemma cancel_map {i : V → W} {r : W → V} (left : Function.LeftInverse r i) (P : List V) :
    (P.map i).map r = P := by
  rw [List.map_map]
  exact List.map_id'' left P

omit [DecidableEq V] [DecidableEq W] in
lemma cancel_edge {i : V → W} {r : W → V} (left : Function.LeftInverse r i) (e : Sym2 V) :
    Sym2.map r (Sym2.map i e) = e := by
  induction e using Sym2.inductionOn with
  | _ a b => simp only [Sym2.map_mk,left a,left b]

variable {L : List V} {B T : Finset V} {F : V → Finset V}
  {D : Finset (Sym2 V)} {s t : V} {i : V → W} {r : W → V}

lemma map_requirement (de : D ⊆ spine L) (i : V → W) :
    D.image (Sym2.map i) ⊆ spine (L.map i) := by
  intro e m
  obtain ⟨u,j,rfl⟩ := mem_image.mp m
  exact mapped i (de j)

lemma to_small (left : Function.LeftInverse r i) {x y : W}
    (m : s(x,y) ∈ spine (L.map i)) : s(r x,r y) ∈ spine L := by
  have j := mapped r m
  rwa [cancel_map left,Sym2.map_mk] at j

omit [DecidableEq V] in
lemma lower_label (left : Function.LeftInverse r i) {x y : W}
    (h : x ∈ B.image i) (m : y ∈ (F (r x)).image i) :
    r x ∈ B ∧ r y ∈ F (r x) := by
  obtain ⟨a,j,rfl⟩ := mem_image.mp h
  obtain ⟨b,k,rfl⟩ := mem_image.mp m
  exact ⟨by rwa [left a],by rw [left b];exact k⟩

omit [DecidableEq V] in
lemma map_served (left : Function.LeftInverse r i) {x : V} (m : served T B F x) :
    served (T.image i) (B.image i) (fun h => (F (r h)).image i) (i x) := by
  obtain ⟨h,j,f,y,q,k⟩ := m
  refine ⟨i h,mem_image_of_mem _ j,?_,i y,mem_image_of_mem _ q,?_⟩
  · simp only [left h];exact mem_image_of_mem _ f
  simp only [left h];exact mem_image_of_mem _ k

end

section
variable {V W : Type} [DecidableEq V] [DecidableEq W]
variable {L : List V} {B T : Finset V} {F : V → Finset V}
  {D : Finset (Sym2 V)} {s t : V} {i : V → W} {r : W → V}

lemma push_rows (i : V → W) (r : W → V) (left : Function.LeftInverse r i)
    (rows : ∀ h ∈ B, h ∉ L ∧ F h ⊆ L.toFinset) :
    ∀ h ∈ B.image i, h ∉ L.map i ∧ (F (r h)).image i ⊆ (L.map i).toFinset := by
  intro h m
  obtain ⟨g,k,rfl⟩ := mem_image.mp m
  refine ⟨?_,?_⟩
  · intro u
    obtain ⟨y,d,eq⟩ := List.mem_map.mp u
    exact (rows g k).1 (left.injective eq ▸ d)
  rw [left g]
  intro y q
  obtain ⟨z,e,rfl⟩ := mem_image.mp q
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨z,List.mem_toFinset.mp ((rows g k).2 e),rfl⟩)

set_option maxHeartbeats 1400000 in
/-- The extra vertices were only for the subdivisions. No such
vertex can occur in the final path. -/
lemma pull (left : Function.LeftInverse r i) (ls : L.head? = some s)
    (de : D ⊆ spine L) (rows : ∀ h ∈ B, h ∉ L ∧ F h ⊆ L.toFinset)
    (big : found (L.map i) (i s) (i t) (B.image i)
      (fun h => (F (r h)).image i) (D.image (Sym2.map i)) ∅) :
    found L s t B F D ∅ := by
  obtain ⟨P,z,nd,h,f,c,k,_,ok⟩ := big
  have largeRows := push_rows i r left rows
  have lh : (L.map i).head? = some (i s) := by simp [ls]
  have ground := on_list es (L:=L.map i) (B:=B.image i) (F:=fun h => (F (r h)).image i)
    (fun g j y e => List.mem_toFinset.mp ((largeRows g j).2 e)) lh h c
  have fixed (x : W) (m : x ∈ P) : i (r x) = x := by
    rcases ground x m with u|u
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp u
      rw [left a]
    obtain ⟨a,_,rfl⟩ := mem_image.mp u
    rw [left a]
  have undo : (P.map r).map i = P := by
    rw [List.map_map]
    exact (List.map_congr_left (f:=i ∘ r) (g:=id) fixed).trans (List.map_id _)
  have walk : (P.map r).IsChain (road L B F) := by
    rw [List.isChain_map]
    apply c.imp
    rintro x y (u|⟨a,b⟩|⟨a,b⟩)
    · exact Or.inl (to_small left u)
    · exact Or.inr (Or.inl (lower_label left a b))
    exact Or.inr (Or.inr (lower_label left a b))
  have keep (e : Sym2 V) (m : Sym2.map i e ∈ spine P) : e ∈ spine (P.map r) := by
    have u := mapped r m
    rwa [cancel_edge left] at u
  have d : (P.map r).Nodup := List.Nodup.of_map i (by rw [undo];exact nd)
  have a : (P.map r).head? = some s := by simp [h,left s]
  have b : (P.map r).getLast? = some (r z) := by simp [f]
  refine ⟨P.map r,r z,d,a,b,walk,by simpa using k,by simp,?_⟩
  rcases ok with ⟨e,g,u⟩|⟨e,_⟩|⟨y,m,n,j⟩
  · exact Or.inl ⟨by rw [e,left t],by simpa using g,
      fun _ q => keep _ (u (mem_image_of_mem _ q))⟩
  · exact False.elim (notMem_empty _ e)
  have zp := fixed _ (List.mem_of_getLast? f)
  have yp : i (r y) = y := by
    have d0 := (endpoints es (map_requirement de i m)).2
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp d0
    rw [left u]
  refine Or.inr (Or.inr ⟨r y,?_,?_,?_⟩)
  · obtain ⟨e,d0,e0⟩ := mem_image.mp m
    have eq := congrArg (Sym2.map r) e0
    rw [cancel_edge left,Sym2.map_mk] at eq
    exact eq ▸ d0
  · intro u
    have v := mapped i u
    rw [undo,Sym2.map_mk,zp,yp] at v
    exact n v
  intro e q
  rcases mem_insert.mp (j (mem_image_of_mem _ q)) with u|u
  · have z0 := congrArg (Sym2.map r) u
    rw [cancel_edge left,Sym2.map_mk] at z0
    exact mem_insert.mpr (Or.inl z0)
  exact mem_insert_of_mem (keep e u)

end

section
variable {V : Type} [DecidableEq V] [Fintype V]

set_option maxHeartbeats 1200000 in
lemma enough {L : List V} {s t : V} {B T : Finset V} {F : V → Finset V}
    {D : Finset (Sym2 V)}
    (nd : L.Nodup) (ls : L.head? = some s) (lt : L.getLast? = some t)
    (de : D ⊆ spine L)
    (rows : ∀ h ∈ B, h ∉ L ∧ F h ⊆ L.toFinset)
    (ts : ∀ x ∈ T, x ∈ L)
    (test : ∀ x ∈ T, ∀ y, s(x,y) ∈ spine L → s(x,y) ∉ D →
      y ∉ T ∧ served T B F y)
    (end0 : t ∉ T ∧ served T B F t ∨ t ∈ T ∧ ∃ y, s(t,y) ∈ spine L ∧ s(t,y) ∉ D) :
    found L s t B F D ∅ := by
  let N := L.length + B.card + D.card + 1
  let i : V → V ⊕ Fin N := Sum.inl
  let r : V ⊕ Fin N → V := Sum.elim id (fun _ => s)
  have left : Function.LeftInverse r i := fun _ => rfl
  have im (v : V) : i v ∈ T.image i ↔ v ∈ T := by
    constructor
    · intro m
      obtain ⟨a,j,h⟩ := mem_image.mp m
      exact left.injective h ▸ j
    exact fun m => mem_image_of_mem _ m
  apply pull left ls de rows
  apply space (T:=T.image i) (nd.map left.injective) (by simp [ls]) (by simp [lt])
    (map_requirement de i) (push_rows i r left rows)
  · intro x m
    obtain ⟨a,j,rfl⟩ := mem_image.mp m
    exact List.mem_map.mpr ⟨a,ts a j,rfl⟩
  · intro x m y e n
    obtain ⟨a,j,rfl⟩ := mem_image.mp m
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (endpoints es e).2
    have ev : s(a,v) ∈ spine L := to_small left e
    have notD : s(a,v) ∉ D := fun k => n (mem_image_of_mem (Sym2.map i) k)
    obtain ⟨u,w⟩ := test a j v ev notD
    exact ⟨fun f => u ((im _).mp f),map_served left w⟩
  · rcases end0 with ⟨n,q⟩|⟨m,u,k,n⟩
    · exact Or.inl ⟨fun f => n ((im _).mp f),map_served left q⟩
    refine Or.inr ⟨(im t).mpr m,i u,mapped i k,?_⟩
    intro h
    obtain ⟨g,j,eq⟩ := mem_image.mp h
    have same := congrArg (Sym2.map r) eq
    rw [cancel_edge left,Sym2.map_mk] at same
    exact n (same ▸ j)
  · have h : (B.image i).card ≤ B.card := card_image_le
    have j : (D.image (Sym2.map i)).card ≤ D.card := card_image_le
    rw [List.length_map,Fintype.card_sum,Fintype.card_fin]
    unfold N
    omega

end

end OMA.PrescribedPath

open OMA.PrescribedPath

theorem OMA.solution : OMA.R_mo_251558_R3_H2_R1_H2_R2.H1 := by
  classical
  intro V _ _ L s t B F D E free path serves nd ls lt de rows trigger
  obtain ⟨X,sub,ind,ante,service⟩ := trigger
  let T := Finset.univ.filter (fun x => x ∈ X)
  have mem (x : V) : x ∈ T ↔ x ∈ X := by simp [T]
  have convert0 (x : V) (p : serves X x) : served T B F x := by
    obtain ⟨h,i,j,y,m,k⟩ := p
    exact ⟨h,i,j,y,(mem _).mpr m,k⟩
  have test (x : V) (i : x ∈ T) (y : V) (m : s(x,y) ∈ spine L) (q : s(x,y) ∉ D) :
      y ∉ T ∧ served T B F y :=
    ⟨fun j => ind x ((mem _).mp i) y ((mem _).mp j) ⟨m,q⟩,
     convert0 y (service x ((mem _).mp i) y ⟨m,q⟩)⟩
  have trigger0 : t ∉ T ∧ served T B F t ∨ t ∈ T ∧ ∃ y, s(t,y) ∈ spine L ∧ s(t,y) ∉ D := by
    rcases ante with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨fun m => a ((mem _).mp m),convert0 _ b⟩
    exact Or.inr ⟨(mem _).mpr a,b⟩
  obtain ⟨P,z,u,v,w,k,b,_,result⟩ :=
    enough nd ls lt de rows (fun x i => sub x ((mem _).mp i)) test trigger0
  refine ⟨P,z,⟨u,v,w,k⟩,b,?_⟩
  rcases result with win|⟨i,_⟩|release
  · exact Or.inl win
  · exact False.elim (Finset.notMem_empty _ i)
  exact Or.inr release
