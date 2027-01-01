import OMAReductions.R_mo_251558_R3_H2_R1_H2_R2_H2_R1

-- Step mo-251558.R3.H2.R1.H2.R2.H2.R1.H1
-- Credit: @Dirac-sea1
-- Source: https://mathoverflow.net/questions/251558 (Joao Costalonga)

/-!
# Path parity with a rooted forest left over

In the graph G on U, require the vertices in A, including t. Suppose
no path through A can end at a released prescription while keeping
all other prescriptions. We count paths from s to t keeping A and D
whose unused edges form a forest with one root per component. The
roots are the vertices on the path outside A.

Sum over subgraphs M of G. Use even degree at t and odd degree on
the rest of A. Count paths keeping all prescriptions and containing
A and all vertices of odd degree in M. Pair endpoint moves, allowing
a deletion at an even vertex outside A. No allowed move can lose a
prescription, so this count is even for each M.

For a fixed path the possible subgraphs are instead described by
degree parity conditions at the nonroots on subsets of unused edges.
The number of unknowns equals the number of conditions. If a nonempty
subset is even at every nonroot, toggling it pairs the completions.
Otherwise distinct subsets give distinct parity vectors, and equal
finite cardinalities give exactly one solution. This proves precisely
the nonempty edge-subset test used in the statement.

The elementary finite pairing and suffix reversal lemmas are adapted
from our earlier step PR 426045. The endpoint moves use the classical
path parity argument as in R3 by @MonMothma1ABY, crediting
@bigdegenenergy. This proof uses no ordered-cover or row-size assumption.
-/

namespace OMA.RootedParity

open Finset
open OMA.R_mo_251558_R3_H2_R1_H2_R2

/-! ## Finite counts -/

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

lemma zero (n : ℕ) : ((n : ZMod 2) = 0) ↔ Even n := by
  rw [ZMod.natCast_eq_zero_iff,even_iff_two_dvd]

/-- Count the same relation by its two coordinates. -/
lemma by_rows {α β : Type} (X : Finset α) (Y : Finset β)
    (R : α → β → Prop) [∀ a b, Decidable (R a b)] (P : α → Prop) [DecidablePred P]
    (col : ∀ y ∈ Y, Even (X.filter (fun x => R x y)).card)
    (row : ∀ x ∈ X, Odd (Y.filter (R x)).card ↔ P x) :
    Even (X.filter P).card := by
  have bit (x : α) (hx : x ∈ X) :
      (((Y.filter (R x)).card : ℕ) : ZMod 2) = if P x then 1 else 0 := by
    split
    · rename_i h
      obtain ⟨k,e⟩ := (row x hx).mpr h
      rw [e,Nat.cast_add,Nat.cast_mul,Nat.cast_one,(zero 2).mpr (by decide)]
      simp
    · rename_i h
      exact (zero _).mpr (by
        by_contra no
        exact h ((row x hx).mp (Nat.not_even_iff_odd.mp no)))
  rw [← zero, ← sum_boole]
  rw [← sum_congr rfl bit]
  simp_rw [← sum_boole]
  rw [sum_comm]
  exact sum_eq_zero fun y m => by
    rw [sum_boole]
    exact (zero _).mpr (col y m)

def edges {V : Type} [DecidableEq V] (Q : List V) : Finset (Sym2 V) :=
  ((Q.zip Q.tail).map fun p => s(p.1,p.2)).toFinset

def deg {V : Type} [DecidableEq V] (G : Finset (Sym2 V)) (x : V) : ℕ :=
  (G.filter (x ∈ ·)).card

def rooted {V : Type} [DecidableEq V] (S : Finset V) (G : Finset (Sym2 V)) : Prop :=
  ∀ H ⊆ G, H.Nonempty → ∃ x ∈ S, Odd (deg H x)

def route {V : Type} [DecidableEq V] (s t : V)
    (A Gv : Finset V) (D M : Finset (Sym2 V)) (Q : List V) : Prop :=
  Q.Nodup ∧ Q.head? = some s ∧ Q.getLast? = some t ∧ edges Q ⊆ M ∧
  A ⊆ Q.toFinset ∧ D ⊆ edges Q ∧ Q.toFinset ⊆ Gv

section
variable {V : Type} [DecidableEq V]

lemma ee (L : List V) (x y : V) : s(x,y) ∈ edges L ↔
    (x,y) ∈ L.zip L.tail ∨ (y,x) ∈ L.zip L.tail := listed L x y

lemma lists [Fintype V] : ∃ U : Finset (List V), ∀ Q, Q ∈ U ↔ Q.Nodup := by
  classical
  let U := (univ : Finset V).powerset.biUnion (fun T => T.toList.permutations.toFinset)
  refine ⟨U,fun Q => ?_⟩
  simp only [U,mem_biUnion,List.mem_toFinset,List.mem_permutations]
  constructor
  · rintro ⟨T,_,pe⟩
    exact pe.nodup_iff.mpr (nodup_toList _)
  intro n
  exact ⟨Q.toFinset,mem_powerset.mpr (subset_univ _),
    (List.perm_ext_iff_of_nodup n (nodup_toList _)).mpr (by simp)⟩

end

/-! ## Toggling even sets -/

section
variable {V : Type} [DecidableEq V]

lemma xor_degree (H K : Finset (Sym2 V)) (x : V) :
    Odd (deg (symmDiff H K) x) ↔ ¬(Odd (deg H x) ↔ Odd (deg K x)) := by
  let A := H.filter (x ∈ ·)
  let B := K.filter (x ∈ ·)
  have w : (symmDiff H K).filter (x ∈ ·) = A \ B ∪ B \ A := by
    ext e
    simp only [A,B,mem_filter,mem_symmDiff,mem_sdiff,mem_union]
    tauto
  have j : Disjoint (A \ B) (B \ A) := by
    exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  have c := card_sdiff_add_card_inter A B
  have d := card_sdiff_add_card_inter B A
  rw [inter_comm] at d
  unfold deg
  rw [w,card_union_of_disjoint j]
  change Odd _ ↔ ¬(Odd A.card ↔ Odd B.card)
  simp only [Nat.odd_iff]
  omega

lemma xor_sub {A B C : Finset (Sym2 V)} (a : A ⊆ C) (b : B ⊆ C) :
    symmDiff A B ⊆ C := by
  intro _ e
  rcases mem_symmDiff.mp e with h|h
  · exact a h.1
  exact b h.1

lemma xor_loop (A B : Finset (Sym2 V)) : symmDiff (symmDiff A B) B = A := by
  ext
  simp only [mem_symmDiff]
  tauto

lemma no_root {S : Finset V} {H : Finset (Sym2 V)}
    (h : ¬rooted S H) (X : Finset V) :
    Even ((H.powerset.filter (fun Y => S.filter (fun x => Odd (deg Y x)) = X)).card) := by
  unfold rooted at h
  push Not at h
  obtain ⟨W,w,n,c⟩ := h
  apply paired _ (fun A B => symmDiff A W = B)
  · rintro A _ rfl k
    obtain ⟨e,m⟩ := n
    have a : e ∈ A ↔ e ∈ symmDiff A W := by rw [← k]
    simp [mem_symmDiff,m] at a
  · rintro A _ rfl
    exact xor_loop _ _
  · exact fun _ _ _ _ u v => u.symm.trans v
  intro Y y
  obtain ⟨m,eq⟩ := mem_filter.mp y
  refine ⟨symmDiff Y W,mem_filter.mpr ⟨mem_powerset.mpr
    (xor_sub (mem_powerset.mp m) w),?_⟩,rfl⟩
  rw [← eq]
  ext z
  simp only [mem_filter,xor_degree]
  by_cases a : z ∈ S
  · have u : ¬Odd (deg W z) := by simpa using c z a
    simp only [u,iff_false,not_not]
  simp [a]

end

/-! ## Injectivity and the unique completion -/

section
variable {V : Type} [DecidableEq V]

lemma one_root {S : Finset V} {H : Finset (Sym2 V)}
    (h : rooted S H) (num : H.card = S.card) (X : Finset V) (sub : X ⊆ S) :
    (H.powerset.filter (fun Y => S.filter (fun x => Odd (deg Y x)) = X)).card = 1 := by
  let f (Y : Finset (Sym2 V)) := S.filter (fun x => Odd (deg Y x))
  have inj : Set.InjOn f (H.powerset : Set (Finset (Sym2 V))) := by
    intro U u W w eq
    by_contra n
    have z : (symmDiff U W).Nonempty := nonempty_iff_ne_empty.mpr
      (fun e => n (symmDiff_eq_empty.mp e))
    obtain ⟨x,m,p⟩ := h _ (xor_sub (mem_powerset.mp u) (mem_powerset.mp w)) z
    apply (xor_degree U W x).mp p
    have e : x ∈ f U ↔ x ∈ f W := by rw [eq]
    simpa [f,m] using e
  have e : H.powerset.image f = S.powerset := by
    apply eq_of_subset_of_card_le
    · intro a ma
      obtain ⟨b,_,rfl⟩ := mem_image.mp ma
      exact mem_powerset.mpr (filter_subset ..)
    rw [card_image_of_injOn inj,card_powerset,card_powerset,num]
  have x : X ∈ H.powerset.image f := e.symm ▸ mem_powerset.mpr sub
  obtain ⟨W,w,y⟩ := mem_image.mp x
  apply card_eq_one.mpr
  refine ⟨W,?_⟩
  ext Z
  rw [mem_filter,mem_singleton]
  exact ⟨fun a => inj a.1 w (a.2.trans y.symm),by rintro rfl; exact ⟨w,y⟩⟩

end

/-! ## The count on unused edges -/

section
variable {V : Type} [DecidableEq V]

/-- An affine system on the unused edges. The co-domain consists of
degree parities at the prescribed set S of vertices. -/
lemma completions (G P : Finset (Sym2 V)) (S Z : Finset V)
    (sub : P ⊆ G) (num : (G \ P).card = S.card) :
    Odd ((G.powerset.filter (fun M => P ⊆ M ∧
      ∀ x ∈ S, Odd (deg M x) ↔ x ∈ Z)).card) ↔ rooted S (G \ P) := by
  let X := S.filter (fun x => ¬(Odd (deg P x) ↔ x ∈ Z))
  let U := G.powerset.filter (fun M => P ⊆ M ∧ ∀ x ∈ S, Odd (deg M x) ↔ x ∈ Z)
  let T := (G \ P).powerset.filter (fun Y => S.filter (fun x => Odd (deg Y x)) = X)
  have mt (Y : Finset (Sym2 V)) :
      Y ∈ T ↔ Y ⊆ G \ P ∧ ∀ x ∈ S, Odd (deg (symmDiff Y P) x) ↔ x ∈ Z := by
    simp only [T,X,mem_filter,mem_powerset]
    refine and_congr_right fun _ => ?_
    constructor
    · intro k x m
      have e := Finset.ext_iff.mp k x
      simp only [mem_filter,m,true_and] at e
      rw [xor_degree]
      tauto
    · intro k
      ext x
      simp only [mem_filter]
      refine and_congr_right fun m => ?_
      have e := k x m
      rw [xor_degree] at e
      tauto
  have card : U.card = T.card := by
    apply card_bij' (fun M _ => symmDiff M P) (fun Y _ => symmDiff Y P)
    · intro M m
      obtain ⟨j,p,d⟩ := mem_filter.mp m
      have g := mem_powerset.mp j
      rw [mt,xor_loop]
      refine ⟨?_,d⟩
      intro z i
      rcases mem_symmDiff.mp i with h|h
      · exact mem_sdiff.mpr ⟨g h.1,h.2⟩
      exact False.elim (h.2 (p h.1))
    · intro Y y
      obtain ⟨j,k⟩ := (mt Y).mp y
      refine mem_filter.mpr ⟨mem_powerset.mpr (xor_sub (j.trans sdiff_subset) sub),?_,k⟩
      intro z m
      exact mem_symmDiff.mpr (Or.inr ⟨m,fun i => (mem_sdiff.mp (j i)).2 m⟩)
    · exact fun M _ => xor_loop M P
    exact fun Y _ => xor_loop Y P
  change Odd U.card ↔ _
  rw [card]
  constructor
  · intro h
    by_contra n
    exact Nat.not_even_iff_odd.mpr h (no_root n X)
  intro h
  have e : T.card = 1 := one_root h num X (filter_subset ..)
  rw [e]
  exact ⟨0,rfl⟩

end

/-! ## Endpoint moves -/

section
variable {V : Type} [DecidableEq V]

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

lemma last_unique {Q : List V} (nd : Q.Nodup) {x y z : V}
    (lt : Q.getLast? = some x) (e : s(x,y) ∈ edges Q) (f : s(x,z) ∈ edges Q) : y = z :=
  incoming nd (((ee _ _ _).mp e).resolve_left (no_exit nd lt))
    (((ee _ _ _).mp f).resolve_left (no_exit nd lt))

lemma cut_away {A C : List V} {x y : V} (nd : (A++C).Nodup)
    (a : A.getLast? = some x) (c : C.head? = some y) :
    s(x,y) ∉ edges A ∪ edges C := by
  intro h
  have d := (List.nodup_append.mp nd).2.2
  rcases mem_union.mp h with m|m
  · exact d _ (endpoints ee m).2 _ (List.mem_of_head? c) rfl
  exact d _ (List.mem_of_getLast? a) _ (endpoints ee m).1 rfl

def follows (s : V) (H : Finset V) (M : Finset (Sym2 V)) (Q : List V) : Prop :=
  Q.Nodup ∧ Q.head? = some s ∧ edges Q ⊆ M ∧ H ⊆ Q.toFinset

def can (H : Finset V) (M : Finset (Sym2 V)) (Q : List V) (w : V) : Prop :=
  ∃ x, Q.getLast? = some x ∧ ((w = x ∧ x ∉ H) ∨ (s(x,w) ∈ M ∧ s(x,w) ∉ edges Q))

def safe (s : V) (H : Finset V) (M D : Finset (Sym2 V)) : Prop :=
  ∀ Q, follows s H M Q → ∀ z, Q.getLast? = some z → ∀ u,
    s(z,u) ∈ D → s(z,u) ∉ edges Q → D ⊆ insert s(z,u) (edges Q) → False

def step (Q : List V) (w : V) (P : List V) : Prop :=
  w ∉ Q ∧ P = Q ++ [w] ∨ w ∉ P ∧ Q = P ++ [w] ∨
  w ∈ Q ∧ Q.getLast? ≠ some w ∧ w ∈ P ∧ P.getLast? ≠ some w ∧ reversal Q w P

omit [DecidableEq V] in
lemma step_back {Q P : List V} {w : V} (t : step Q w P) :
    step P w Q := by
  rcases t with a|b|⟨m,n,i,j,k⟩
  · exact Or.inr (Or.inl a)
  · exact Or.inl b
  exact Or.inr (Or.inr ⟨i,j,m,n,reverse_again k⟩)

omit [DecidableEq V] in
lemma step_changes {Q P : List V} {w : V} (t : step Q w P) : Q ≠ P := by
  rintro rfl
  rcases t with ⟨n,e⟩|⟨n,e⟩|⟨_,_,_,_,k⟩
  · exact n (by rw [e]; simp)
  · exact n (by rw [e]; simp)
  exact k.1 rfl

omit [DecidableEq V] in
lemma step_unique {Q P U : List V} {w : V} (nd : Q.Nodup)
    (t : step Q w P) (r : step Q w U) : P = U := by
  have ext₁ {A : List V} (k : step Q w A) (n : w ∉ Q) : A = Q ++ [w] := by
    rcases k with a|⟨_,e⟩|⟨m,_⟩
    · exact a.2
    · exact False.elim (n (by rw [e];simp))
    exact False.elim (n m)
  have ext₂ {A : List V} (k : step Q w A) (l : Q.getLast? = some w) : Q = A ++ [w] := by
    rcases k with ⟨n,_⟩|a|⟨_,n,_⟩
    · exact False.elim (n (List.mem_of_getLast? l))
    · exact a.2
    exact False.elim (n l)
  by_cases n : w ∈ Q
  · by_cases l : Q.getLast? = some w
    · exact List.append_cancel_right ((ext₂ t l).symm.trans (ext₂ r l))
    have rev {A : List V} (k : step Q w A) : reversal Q w A := by
      rcases k with ⟨m,_⟩|⟨_,e⟩|⟨_,_,_,_,j⟩
      · exact False.elim (m n)
      · exact False.elim (l (by rw [e];simp))
      exact j
    exact reverse_unique nd (rev t) (rev r)
  exact (ext₁ t n).trans (ext₁ r n).symm

end

/-! ## Preserving prescriptions -/

section
variable {V : Type} [DecidableEq V]

variable {s t : V} {Q : List V} {H : Finset V} {M D : Finset (Sym2 V)}

lemma keep_all (ok : safe s H M D) {P : List V} (a : follows s H M P)
    {z u : V} (lt : P.getLast? = some z) (sub : D ⊆ insert s(z,u) (edges P)) :
    D ⊆ edges P := by
  intro e m
  rcases mem_insert.mp (sub m) with rfl|i
  · by_contra n
    exact ok P a z lt u m n sub
  exact i

lemma pivot (ok : safe s H M D) (q : follows s H M Q) (k : D ⊆ edges Q)
    {x w : V} (lt : Q.getLast? = some x) (m : w ∈ Q)
    (wx : w ≠ x) (h : s(x,w) ∈ M) (n : s(x,w) ∉ edges Q) :
    ∃ P, follows s H M P ∧ D ⊆ edges P ∧ can H M P w ∧ step Q w P := by
  obtain ⟨nd,sh,em,ha⟩ := q
  obtain ⟨y,t0⟩ := successor lt m wx
  have yx : y ≠ x := by rintro rfl; exact n ((ee _ _ _).mpr (Or.inr t0))
  have yw : y ≠ w := by rintro rfl; exact not_both nd t0 t0
  have wy := em ((ee _ _ _).mpr (Or.inr t0))
  obtain ⟨A,C,eq,aw,cy⟩ := cut_edge t0
  subst Q
  rw [last_join cy] at lt
  rw [head_join aw] at sh
  have cx : C.reverse.head? = some x := by simpa using lt
  have yt : C.reverse.getLast? = some y := by simpa using cy
  have pe : (A ++ C.reverse).Perm (A ++ C) := (List.reverse_perm C).append_left A
  have e : edges (A ++ C.reverse) = insert s(w,x) (edges A ∪ edges C) := by
    rw [e_join ee aw cx,e_rev ee]
  have lost : s(y,w) ∉ edges (A ++ C.reverse) := by
    intro z
    rw [Sym2.eq_swap,e] at z
    rcases mem_insert.mp z with r|j
    · rcases Sym2.eq_iff.mp r with ⟨_,u⟩|⟨u,_⟩
      · exact yx u
      exact wx u
    exact cut_away nd aw cy j
  have diff : A ++ C ≠ A ++ C.reverse := by
    intro eq
    have old := (ee _ _ _).mpr (Or.inr (corner aw cy))
    exact lost (eq ▸ old)
  rw [e_join ee aw cy] at em k
  have fa : follows s H M (A ++ C.reverse) := by
    refine ⟨pe.nodup_iff.mpr nd,(head_join aw).trans sh,?_,?_⟩
    · rw [e]
      exact insert_subset (by rwa [Sym2.eq_swap]) ((subset_insert ..).trans em)
    intro z i
    exact List.mem_toFinset.mpr (pe.mem_iff.mpr (List.mem_toFinset.mp (ha i)))
  have last := (last_join (M := C.reverse) (L := A) cx).trans yt
  refine ⟨_,fa,keep_all ok fa (u:=w) last ?_,⟨y,last,Or.inr ⟨wy,lost⟩⟩,
    Or.inr (Or.inr ⟨m,?_,pe.mem_iff.mpr m,?_,diff,A,C,rfl,aw,rfl⟩)⟩
  · rw [Sym2.eq_swap,e]
    exact k.trans (insert_subset (mem_insert_self ..)
      ((subset_insert ..).trans (subset_insert ..)))
  · exact fun g => wx (Option.some.inj (g.symm.trans ((last_join cy).trans lt)))
  exact fun g => yw (Option.some.inj (last.symm.trans g))

end

/-! ## Partners for all moves -/

section
variable {V : Type} [DecidableEq V]

variable {s t : V} {Q : List V} {H : Finset V} {M D : Finset (Sym2 V)}

lemma min_length (st : s ≠ t) (th : t ∈ H) (q : follows s H M Q) :
    1 < Q.length := by
  have a := List.mem_toFinset.mp (q.2.2.2 th)
  obtain ⟨L,rfl⟩ := List.head?_eq_some_iff.mp q.2.1
  cases L with
  | nil => exact False.elim (st (List.mem_singleton.mp a).symm)
  | cons => simp

lemma partner (ok : safe s H M D) (st : s ≠ t) (th : t ∈ H)
    (loop : ∀ x, s(x,x) ∉ M)
    (q : follows s H M Q) (k : D ⊆ edges Q) {w : V} (m : can H M Q w) :
    ∃ P, follows s H M P ∧ D ⊆ edges P ∧ can H M P w ∧ step Q w P := by
  have len := min_length st th q
  obtain ⟨x,lt,c⟩ := m
  rcases c with ⟨rfl,xh⟩ | ⟨r,n⟩
  · obtain ⟨U,y,eq,d,h,f,_,ne,e⟩ :=
      snoc q.1 q.2.1 lt (all_edges ee Q) len
    obtain ⟨_,_,p,b⟩ := q
    subst Q
    have em := p e
    rw [e_right ee f] at p k
    have a : follows s H M U := by
      refine ⟨d,h,(subset_insert ..).trans p,?_⟩
      intro z i
      have j := List.mem_toFinset.mp (b i)
      rw [List.mem_append,List.mem_singleton] at j
      exact List.mem_toFinset.mpr (j.resolve_right (by rintro rfl; exact xh i))
    refine ⟨U,a,keep_all ok a f k,⟨y,f,Or.inr ⟨em,?_⟩⟩,Or.inr (Or.inl ⟨ne,rfl⟩)⟩
    exact fun g => ne (endpoints ee g).2
  by_cases wm : w ∈ Q
  · exact pivot ok q k lt wm (by rintro rfl; exact loop _ r) r n
  obtain ⟨d,h,p,a⟩ := q
  have wh : w ∉ H := fun i => wm (List.mem_toFinset.mp (a i))
  have one : follows s H M (Q ++ [w]) := by
    refine ⟨?_,(head_join lt).trans h,?_,?_⟩
    · exact List.nodup_append.mpr ⟨d,by simp,by
        intro u i v j g
        exact wm ((g.trans (List.mem_singleton.mp j)) ▸ i)⟩
    · rw [e_right ee lt]
      exact insert_subset r p
    intro z i
    exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp (a i)))
  refine ⟨_,one,?_,⟨w,by simp,Or.inl ⟨rfl,wh⟩⟩,Or.inl ⟨wm,rfl⟩⟩
  rw [e_right ee lt]
  exact k.trans (subset_insert ..)

end

/-! ## Counting the moves at one end -/

section
variable {V : Type} [DecidableEq V]

variable {s t : V} {Q : List V} {H : Finset V} {M D : Finset (Sym2 V)}

lemma neighbor_degree [Fintype V] (M : Finset (Sym2 V)) (x : V) :
    (univ.filter (fun w => s(x,w) ∈ M)).card = deg M x := by
  let U := univ.filter (fun w => s(x,w) ∈ M)
  let f (w : V) := s(x,w)
  have inj : Set.InjOn f (↑U : Set V) := by
    intro a _ b _ eq
    rcases Sym2.eq_iff.mp eq with h|h
    · exact h.2
    exact h.2.trans h.1
  have eq : U.image f = M.filter (x ∈ ·) := by
    ext z
    constructor
    · intro m
      obtain ⟨y,b,rfl⟩ := mem_image.mp m
      exact mem_filter.mpr ⟨(mem_filter.mp b).2,Sym2.mem_mk_left ..⟩
    intro m
    obtain ⟨b,k⟩ := mem_filter.mp m
    refine mem_image.mpr ⟨Sym2.Mem.other k,mem_filter.mpr ⟨mem_univ _,?_⟩,Sym2.other_spec k⟩
    rwa [Sym2.other_spec k]
  exact (card_image_of_injOn inj).symm.trans (congrArg Finset.card eq)

lemma move_count [Fintype V] [DecidablePred (can H M Q)]
    (st : s ≠ t) (th : t ∈ H) (loop : ∀ x, s(x,x) ∉ M)
    (q : follows s H M Q) {x : V} (lt : Q.getLast? = some x) :
    (univ.filter (can H M Q)).card + 1 = deg M x + if x ∈ H then 0 else 1 := by
  obtain ⟨U,y,_,_,_,_,_,_,h⟩ :=
    snoc q.1 q.2.1 lt (all_edges ee Q) (min_length st th q)
  let W := univ.filter (fun a => s(x,a) ∈ M)
  have xy : s(x,y) ∈ edges Q := by rwa [Sym2.eq_swap]
  have yw : y ∈ W := mem_filter.mpr ⟨mem_univ _,q.2.2.1 xy⟩
  have xw : x ∉ W := fun m => loop x (mem_filter.mp m).2
  have eq (a : V) : a ∈ univ.filter (can H M Q) ↔
      (a = x ∧ x ∉ H) ∨ a ∈ W.erase y := by
    rw [mem_filter,mem_erase]
    constructor
    · rintro ⟨_,b,e,p|⟨i,j⟩⟩
      · obtain rfl := Option.some.inj (e.symm.trans lt)
        exact Or.inl p
      obtain rfl := Option.some.inj (e.symm.trans lt)
      exact Or.inr ⟨by rintro rfl; exact j xy,mem_filter.mpr ⟨mem_univ _,i⟩⟩
    rintro (m|⟨n,i⟩)
    · exact ⟨mem_univ _,x,lt,Or.inl m⟩
    exact ⟨mem_univ _,x,lt,Or.inr ⟨(mem_filter.mp i).2,fun k => n (last_unique q.1 lt k xy)⟩⟩
  have wc := card_erase_add_one yw
  have w : W.card = deg M x := neighbor_degree M x
  by_cases m : x ∈ H
  · have e : univ.filter (can H M Q) = W.erase y := by ext a; rw [eq]; simp [m]
    rw [e,if_pos m,add_zero,wc,w]
  have e : univ.filter (can H M Q) = insert x (W.erase y) := by
    ext a
    rw [eq,mem_insert]
    simp [m]
  rw [e,card_insert_of_notMem (fun h => xw (mem_erase.mp h).2),wc,w,if_neg m]

end

/-! ## Parity for one subgraph -/

section
variable {V : Type} [DecidableEq V]

variable {s t : V} {Q : List V} {H : Finset V} {M D : Finset (Sym2 V)}

lemma local_parity [Fintype V] (ok : safe s H M D) (st : s ≠ t) (th : t ∈ H)
    (loop : ∀ x, s(x,x) ∉ M)
    (X : Finset (List V)) (mem : ∀ W, W ∈ X ↔ follows s H M W ∧ D ⊆ edges W)
    (test : ∀ W ∈ X, ∀ x ∈ W, Odd (deg M x) ↔ x ∈ H ∧ x ≠ t) :
    Even (X.filter (fun W => W.getLast? = some t)).card := by
  classical
  apply by_rows X (univ : Finset V) (can H M)
  · intro w _
    apply paired _ (fun Q P => step Q w P)
    · exact fun _ _ => step_changes
    · exact fun _ _ => step_back
    · intro Q j _ _ a b
      exact step_unique ((mem _).mp (mem_filter.mp j).1).1.1 a b
    intro Q q
    obtain ⟨i,a⟩ := mem_filter.mp q
    obtain ⟨r,k⟩ := (mem Q).mp i
    obtain ⟨W,j,b,c,d⟩ := partner ok st th loop r k a
    exact ⟨W,mem_filter.mpr ⟨(mem W).mpr ⟨j,b⟩,c⟩,d⟩
  intro Q q
  obtain ⟨r,_⟩ := (mem Q).mp q
  have ne := List.ne_nil_of_mem (List.mem_of_head? r.2.1)
  let x := Q.getLast ne
  have lt : Q.getLast? = some x := List.getLast?_eq_some_getLast ne
  have c := move_count st th loop r lt
  have d := test Q q x (List.mem_of_getLast? lt)
  rw [lt,Option.some.injEq]
  by_cases h : x ∈ H
  · rw [if_pos h,add_zero] at c
    rw [← c] at d
    simp only [h,true_and,Nat.odd_iff] at d
    by_cases n : x = t
    · have a : ¬x ≠ t := not_not.mpr n
      have b := mt d.mp a
      rw [Nat.odd_iff]
      exact iff_of_true (by omega) n
    have b := d.mpr n
    rw [Nat.odd_iff]
    exact iff_of_false (by omega) n
  have n : x ≠ t := by rintro rfl; exact h th
  have j : ¬Odd (deg M x) := fun i => h (d.mp i).1
  rw [if_neg h] at c
  rw [Nat.add_right_cancel c]
  exact iff_of_false j n

end

/-! ## Degree requirements at the nonroots -/

section
variable {V : Type} [DecidableEq V]

variable {s t : V} {A U : Finset V} {M D G : Finset (Sym2 V)}

def checks (A U : Finset V) (Q : List V) := A ∪ (U \ Q.toFinset)

def testRow (t : V) (A U : Finset V) (Q : List V) (M : Finset (Sym2 V)) : Prop :=
  edges Q ⊆ M ∧ ∀ x ∈ checks A U Q, Odd (deg M x) ↔ x ∈ A.erase t

lemma inside (su : s ∈ U) (gr : ∀ x y, s(x,y) ∈ G → x ∈ U ∧ x ≠ y)
    {Q : List V} (sh : Q.head? = some s) (g : edges Q ⊆ G) : Q.toFinset ⊆ U := by
  have r := all_mem (R:=fun x y => s(x,y) ∈ G) (P:=fun x => x ∈ U)
    (fun x y m => (gr y x (by rwa [Sym2.eq_swap])).1) ((edge_chain ee Q _).mp g) sh su
  exact fun _ h => r _ (List.mem_toFinset.mp h)

lemma square {Q : List V} (n : G.card + 1 = U.card + A.card)
    (r : route s t A U D G Q) : (G \ edges Q).card = (checks A U Q).card := by
  obtain ⟨nd,sh,_,g,a,_,u⟩ := r
  have d : Disjoint A (U \ Q.toFinset) :=
    disjoint_left.mpr fun _ i m => (mem_sdiff.mp m).2 (a i)
  have ge := card_le_card g
  have qu := card_le_card u
  have e := OMA.R_mo_251558_R3_H2_R1_H2_R2_H2_R1.edge_number ee nd
    (List.ne_nil_of_mem (List.mem_of_head? sh))
  rw [card_sdiff_of_subset g,checks,card_union_of_disjoint d,card_sdiff_of_subset u]
  rw [List.toFinset_card_of_nodup nd] at qu ⊢
  omega

lemma test_count {Q : List V} [DecidablePred (testRow t A U Q)]
    (n : G.card + 1 = U.card + A.card)
    (r : route s t A U D G Q) :
    Odd (G.powerset.filter (testRow t A U Q)).card ↔
      rooted (checks A U Q) (G \ edges Q) := by
  have eq : G.powerset.filter (testRow t A U Q) =
      G.powerset.filter (fun M => edges Q ⊆ M ∧ ∀ x ∈ checks A U Q,
        Odd (deg M x) ↔ x ∈ A.erase t) := by
    ext Y
    simp only [mem_filter,testRow]
  rw [eq]
  exact completions G (edges Q) (checks A U Q) (A.erase t) r.2.2.2.1 (square n r)

end

/-! ## The subgraphs in the double count -/

section
variable {V : Type} [DecidableEq V]

variable {s t : V} {A U : Finset V} {M D G : Finset (Sym2 V)}

lemma one_graph [Fintype V] [DecidablePred (fun Q => testRow t A U Q M)]
    (st : s ≠ t) (su : s ∈ U) (ta : t ∈ A)
    (gr : ∀ x y, s(x,y) ∈ G → x ∈ U ∧ x ≠ y) (ok : safe s A G D) (mg : M ⊆ G)
    (X : Finset (List V)) (mem : ∀ Q, Q ∈ X ↔ route s t A U D G Q) :
    Even (X.filter (fun Q => testRow t A U Q M)).card := by
  classical
  by_cases good : ∀ x ∈ A, Odd (deg M x) ↔ x ∈ A.erase t
  swap
  · have none : X.filter (fun Q => testRow t A U Q M) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro Q i
      exact good (fun x m => (mem_filter.mp i).2.2 x (mem_union_left _ m))
    rw [none,card_empty]
    exact Even.zero
  let H := A ∪ U.filter (fun x => Odd (deg M x))
  have ah : A ⊆ H := subset_union_left
  have th := ah ta
  have sf : safe s H M D := by
    rintro Q ⟨n,h,m,c⟩ z e u i j k
    exact ok Q ⟨n,h,m.trans mg,ah.trans c⟩ z e u i j k
  obtain ⟨L,all⟩ := lists (V := V)
  let Z := L.filter (fun Q => follows s H M Q ∧ D ⊆ edges Q)
  have mz (Q : List V) : Q ∈ Z ↔ follows s H M Q ∧ D ⊆ edges Q := by
    dsimp only [Z]
    rw [mem_filter,all]
    exact ⟨And.right,fun l => ⟨l.1.1,l⟩⟩
  have loop : ∀ x, s(x,x) ∉ M := fun x m => (gr x x (mg m)).2 rfl
  have pat : ∀ W ∈ Z, ∀ x ∈ W, Odd (deg M x) ↔ x ∈ H ∧ x ≠ t := by
    intro W w x j
    obtain ⟨⟨_,a,m,_⟩,_⟩ := (mz W).mp w
    have xu := inside su gr a (m.trans mg) (List.mem_toFinset.mpr j)
    by_cases i : x ∈ A
    · rw [good x i,mem_erase]
      exact ⟨fun b => ⟨ah i,b.1⟩,fun b => ⟨b.2,i⟩⟩
    have n : x ≠ t := by rintro rfl; exact i ta
    simp [H,i,xu,n]
  have same : X.filter (fun Q => testRow t A U Q M) =
      Z.filter (fun Q => Q.getLast? = some t) := by
    ext Q
    rw [mem_filter,mem_filter,mem,mz]
    constructor
    · rintro ⟨⟨n,h,l,_,a,d,_⟩,b,c⟩
      refine ⟨⟨⟨n,h,b,?_⟩,d⟩,l⟩
      intro x i
      rcases mem_union.mp i with u|u
      · exact a u
      obtain ⟨xu,o⟩ := mem_filter.mp u
      by_contra nq
      have v := (c x (mem_union_right _ (mem_sdiff.mpr ⟨xu,nq⟩))).mp o
      exact nq (a (mem_erase.mp v).2)
    rintro ⟨⟨⟨n,h,b,c⟩,d⟩,l⟩
    refine ⟨⟨n,h,l,b.trans mg,ah.trans c,d,inside su gr h (b.trans mg)⟩,b,?_⟩
    intro x i
    rcases mem_union.mp i with xa|v
    · exact good x xa
    obtain ⟨u,q⟩ := mem_sdiff.mp v
    exact iff_of_false (fun o => q (c (mem_union_right _ (mem_filter.mpr ⟨u,o⟩))))
      (fun j => q (c (ah (mem_erase.mp j).2)))
  rw [same]
  exact local_parity sf st th loop Z mz pat

end

/-! ## Summing over the subgraphs -/

section
variable {V : Type} [DecidableEq V]

variable {s t : V} {A U : Finset V} {M D G : Finset (Sym2 V)}

lemma count_rooted [Fintype V] (st : s ≠ t) (su : s ∈ U) (ta : t ∈ A)
    (gr : ∀ x y, s(x,y) ∈ G → x ∈ U ∧ x ≠ y)
    (n : G.card + 1 = U.card + A.card) (ok : safe s A G D) :
    ∃ C : Finset (List V), Even C.card ∧ ∀ Q, Q ∈ C ↔
      route s t A U D G Q ∧ rooted (checks A U Q) (G \ edges Q) := by
  classical
  obtain ⟨L,all⟩ := lists (V := V)
  let X := L.filter (route s t A U D G)
  have mem (Q : List V) : Q ∈ X ↔ route s t A U D G Q := by
    dsimp only [X]
    rw [mem_filter,all]
    exact ⟨And.right,fun r => ⟨r.1,r⟩⟩
  let f (Q : List V) := rooted (checks A U Q) (G \ edges Q)
  refine ⟨X.filter f,?_,fun Q => by rw [mem_filter,mem]⟩
  apply by_rows X G.powerset (testRow t A U)
  · intro M m
    exact one_graph st su ta gr ok (mem_powerset.mp m) X mem
  intro Q m
  exact test_count n ((mem Q).mp m)

end

end OMA.RootedParity

open OMA.RootedParity
open OMA.R_mo_251558_R3_H2_R1_H2_R2

theorem OMA.solution : OMA.R_mo_251558_R3_H2_R1_H2_R2_H2_R1.H1 := by
  intro V _ _ s t U A G D E path st su ta au _ gr n stop
  have ok : safe s A G D := by
    rintro Q ⟨a,b,c,d⟩ z h
    exact stop Q z ⟨a,b,h,c,d⟩
  obtain ⟨C,ev,eq⟩ := count_rooted st su ta gr n ok
  refine ⟨C,ev,fun Q => (eq Q).trans ?_⟩
  have test : rooted (checks A U Q) (G \ edges Q) ↔
      ∀ Y ⊆ G \ E Q, Y.Nonempty → ∃ x ∈ U, (x ∈ A ∨ x ∉ Q) ∧ Odd (Y.filter (x ∈ ·)).card := by
    have ms (x : V) : x ∈ checks A U Q ↔ x ∈ U ∧ (x ∈ A ∨ x ∉ Q) := by
      simp only [checks,Finset.mem_union,Finset.mem_sdiff,List.mem_toFinset]
      exact ⟨fun h => h.elim (fun i => ⟨au i,Or.inl i⟩)
        (fun k => ⟨k.1,Or.inr k.2⟩),fun k => k.2.imp_right (fun i => ⟨k.1,i⟩)⟩
    simp only [rooted,ms,deg,and_assoc,edges,E]
  rw [test]
  constructor
  · rintro ⟨⟨a,b,c,d,e,f,_⟩,g⟩
    exact ⟨⟨a,b,c,d,e⟩,f,g⟩
  rintro ⟨⟨a,b,c,d,e⟩,f,g⟩
  exact ⟨⟨a,b,c,d,e,f,inside su gr b d⟩,g⟩
