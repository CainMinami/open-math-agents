import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2_H2_R1

-- Reduction opg-monochromatic-reachability-vs-rainbow-triangles.R2.H2.R1.H2.R4.H1.R2.H2.R1.H1.R1
-- Credit: @Dirac-sea1
-- Source: https://openproblemgarden.org/op/monochromatic_reachability_vs_rainbow_triangles
-- SPDX-License-Identifier: Apache-2.0

/-!
# Two orders and the cycles obstructing them

This reduces only H1 of #426000. All three new premises remain open.
They keep the marked two-arc configuration with either spoke, the
single orbit and the exact system of cyclic misses. There is no minimality
assumption on the tournament. We minimize only finite sets carrying a
cycle in a specified auxiliary relation.

F i u v means that i is the only walk colour from u to a different v.
Call a pair with F i in both directions mates in i.

* For three different colours a,b,h try to rank all vertices in h-order
  between components, using a forward and b backward within each
  h-component. Failure gives H1. A minimal cycle has two parts X,Y.
  Its non-h reaches go from X to Y. Each part contains h-mates,
  and so do their lists of shifted vertices, strictly before and
  after the original h-component. The order is at least 14.
  Every h-incomparable vertex has uniform non-h colours on the
  available directions to and from the cycle.
* With those ranks available, remove both directions of every mate
  pair from its exclusive relation. A remaining cycle gives H2.
  On the reversed cycle each edge has one extra colour. The
  comparison ranks force changes of both kinds. Each change gives
  mates at distance two on this auxiliary cycle and constraints on
  the two adjacent steps in the original order.
* In H3 a second ranking realizes strict transitive subrelations.
  Every step keeps its full palette. Exactly one direction is lost
  per pair of mates, and no other direction is lost. For any chosen
  w the losses from w can be restricted to its mates having a path
  back to w in the corresponding exclusive relation after the removal.
  No generation by arcs of a new tournament is required.

Original statement by @LAPRAI. The cyclic miss setting and marked step
are inherited through @zxcipo753's R4. We use the shifts and local
rankings from the earlier reductions by @Dirac-sea1.
-/

namespace OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2_H2_R1_H1_R1

open Relation
open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles

variable {V : Type} {E R : Fin 3 → V → V → Prop} {f g : V → V}
variable {x y z t u v w r s p q : V} {a b k i j : Fin 3}
variable {S X Y : Set V} {C : V → V → Prop}

private lemma third (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (ia : i ≠ a) (ib : i ≠ b) : i = k := by omega

private lemma cols (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k) (i : Fin 3) :
    i = a ∨ i = b ∨ i = k := by omega

private lemma pair (k : Fin 3) : ∃ a b : Fin 3, a ≠ b ∧ a ≠ k ∧ b ≠ k := by
  by_cases h : k = 0
  · exact ⟨1,2,by omega⟩
  by_cases e : k = 1
  · exact ⟨0,2,by omega⟩
  exact ⟨0,1,by omega⟩

private lemma ranked [Fintype V] {C : V → V → Prop}
    (dag : ∀ u, ¬ TransGen C u u) :
    ∃ H : V → ℕ, Function.Injective H ∧ ∀ ⦃u v⦄, C u v → H u < H v := by
  classical
  let B := fun v => {u | TransGen C u v}
  let m := Fintype.card V
  let e := Fintype.equivFin V
  let H := fun v => (B v).ncard * m + (e v).val
  have inc {u v} (l : (B u).ncard < (B v).ncard) : H u < H v := by
    have t := Nat.mul_le_mul_right m (show (B u).ncard + 1 ≤ (B v).ncard from l)
    rw [Nat.add_mul, one_mul] at t
    have a : (e u).val < m := (e u).isLt
    unfold H
    omega
  refine ⟨H,?_,?_⟩
  · intro u v eq
    rcases lt_trichotomy (B u).ncard (B v).ncard with h|h|h
    · exact (ne_of_lt (inc h) eq).elim
    · apply e.injective
      apply Fin.ext
      unfold H at eq
      rw [h] at eq
      omega
    exact (ne_of_lt (inc h) eq.symm).elim
  intro u v c
  have d : B u ⊂ B v :=
    ⟨fun _ p => (show TransGen C _ u from p).tail c,
     fun l => dag u (l (show u ∈ B v from TransGen.single c))⟩
  exact inc (Set.ncard_lt_ncard d (Set.toFinite _))

/-- Minimize a nonempty set in which every vertex has some successor.
Finite cardinality then forces a unique successor and one orbit. -/
private lemma circuit [Fintype V] (bad : ¬∃ H : V → ℕ,
    Function.Injective H ∧ ∀ ⦃u v⦄, C u v → H u < H v) :
    ∃ S : Set V, S.Nonempty ∧
      (∀ u ∈ S, ∃ v ∈ S, C u v) ∧ (∀ u ∈ S, ∃ v ∈ S, C v u) ∧
      (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, C u v → C u w → v = w) ∧
      (∀ u ∈ S, ∀ v ∈ S, TransGen C u v) ∧
      (∀ P : V → Prop, (∃ u ∈ S, P u) →
        (∀ u ∈ S, ∀ v ∈ S, C u v → P u → P v) → ∀ u ∈ S, P u) := by
  classical
  have has : ∃ u, TransGen C u u := by
    by_contra! h
    exact bad (ranked h)
  obtain ⟨r,rr⟩ := has
  let good := fun S : Set V => S.Nonempty ∧ ∀ u ∈ S, ∃ v ∈ S, C u v
  let M := fun n => ∃ S : Set V, S.ncard = n ∧ good S
  have start : ∃ n, M n := by
    refine ⟨_,{v | TransGen C v r},rfl,⟨r,rr⟩,?_⟩
    intro u hu
    obtain ⟨v,uv,q⟩ := TransGen.head'_iff.mp (show TransGen C u r from hu)
    refine ⟨v,?_,uv⟩
    rcases reflTransGen_iff_eq_or_transGen.mp q with e|e
    · subst v
      exact rr
    exact e
  obtain ⟨S,eq,ne,go⟩ := Nat.find_spec start
  have min (U : Set V) (sub : U ⊆ S) (h : good U) : S ⊆ U := by
    by_contra hn
    have lt := Set.ncard_lt_ncard (show U ⊂ S from ⟨sub,hn⟩) (Set.toFinite _)
    exact (not_lt_of_ge (Nat.find_min' start ⟨U,rfl,h⟩)) (eq ▸ lt)
  have pre (w : S) : ∃ u : S, ∀ v ∈ S, C u v → v = w.val := by
    by_contra! no
    have step (u : S) : ∃ v ∈ S, C u v ∧ v ≠ w.val := no u
    let U := {v | v ∈ S ∧ v ≠ w.val}
    have g : good U := by
      obtain ⟨v,hv,_,nw⟩ := step w
      refine ⟨⟨v,hv,nw⟩,?_⟩
      intro a ha
      obtain ⟨b,hb,ab,bw⟩ := step ⟨a,ha.1⟩
      exact ⟨b,⟨hb,bw⟩,ab⟩
    exact (min U (fun _ h => h.1) g w.property).2 rfl
  choose p pn using pre
  have cp (v : S) : C (p v) v := by
    obtain ⟨w,sw,d⟩ := go _ (p v).property
    rwa [← pn v _ sw d]
  have inj : Function.Injective p := by
    intro v w e
    apply Subtype.ext
    exact pn w _ v.property (e ▸ cp v)
  have onto := Finite.injective_iff_surjective.mp inj
  have close (P : V → Prop) (ex : ∃ u ∈ S, P u)
      (st : ∀ u ∈ S, ∀ v ∈ S, C u v → P u → P v) : ∀ u ∈ S, P u := by
    let U := {u | u ∈ S ∧ P u}
    have g : good U := by
      obtain ⟨a,sa,pa⟩ := ex
      refine ⟨⟨a,sa,pa⟩,?_⟩
      intro u hu
      obtain ⟨v,sv,c⟩ := go _ hu.1
      exact ⟨v,⟨sv,st _ hu.1 _ sv c hu.2⟩,c⟩
    exact fun _ h => (min U (fun _ e => e.1) g h).2
  refine ⟨S,ne,go,fun u su => ⟨_,(p ⟨u,su⟩).property,cp ⟨u,su⟩⟩,?_,?_,close⟩
  · intro u su v sv w sw a b
    obtain ⟨z,e⟩ := onto ⟨u,su⟩
    have d : (p z).val = u := congrArg Subtype.val e
    exact (pn z v sv (d.symm ▸ a)).trans (pn z w sw (d.symm ▸ b)).symm
  intro u su
  obtain ⟨v,sv,c⟩ := go u su
  exact close (TransGen C u) ⟨v,sv,.single c⟩ (fun _ _ _ _ e h => h.tail e)

private lemma walk_out {D T : V → V → Prop}
    (join : ∀ ⦃u v w⦄, T u v → T v w → T u w)
    (edge : ∀ ⦃u v⦄, D u v → T u v) (p : TransGen D x y) : T x y := by
  induction p with
  | single e => exact edge e
  | tail _ e ih => exact join ih (edge e)

private lemma both_k (tr : ∀ ⦃i u v w⦄, R i u v → R i v w → R i u w)
    (link : ∀ ⦃u v⦄, C u v → R k u v)
    (path : ∀ u ∈ S, ∀ v ∈ S, TransGen C u v) :
    ∀ u ∈ S, ∀ v ∈ S, R k u v :=
  fun _ su _ sv => walk_out (@tr k) link (path _ su _ sv)

private lemma split_cycle
    (tr : ∀ ⦃i u v w⦄, R i u v → R i v w → R i u w)
    (dc : ∀ u v i j, u ≠ v → i ≠ j →
      R i u v → R i v u → R j u v → R j v u → False)
    (ak : a ≠ k) (bk : b ≠ k)
    (ne : S.Nonempty)
    (go : ∀ u ∈ S, ∃ v ∈ S, C u v) (back : ∀ u ∈ S, ∃ v ∈ S, C v u)
    (single : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, C u v → C u w → v = w)
    (all : ∀ u ∈ S, ∀ v ∈ S, R k u v)
    (rel : ∀ u ∈ S, ∀ v ∈ S, C u v ↔ u ≠ v ∧ (R a u v ∨ R b v u)) :
    ∃ X Y : Set V, S = X ∪ Y ∧ Disjoint X Y ∧ X.Nonempty ∧ Y.Nonempty ∧
      (∀ u ∈ X, (∃ v ∈ Y, R a u v) ∧ ∃ v ∈ Y, R b u v) ∧
      (∀ v ∈ Y, (∃ u ∈ X, R a u v) ∧ ∃ u ∈ X, R b u v) ∧
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → R a u v ∨ R b u v → u ∈ X ∧ v ∈ Y) := by
  classical
  let X := {u | u ∈ S ∧ ∃ v ∈ S, u ≠ v ∧ R a u v}
  let Y := {u | u ∈ S ∧ u ∉ X}
  have noA {u v w} (su : u ∈ S) (sv : v ∈ S) (sw : w ∈ S)
      (uv : u ≠ v) (vw : v ≠ w) (p : R a u v) (q : R a v w) : False := by
    have uw : u ≠ w := by
      intro e
      subst w
      exact dc u v a k uv ak p q (all _ su _ sv) (all _ sv _ su)
    exact vw (single u su v sv w sw ((rel _ su _ sv).mpr ⟨uv,Or.inl p⟩)
      ((rel _ su _ sw).mpr ⟨uw,Or.inl (tr p q)⟩))
  have noB {u v w} (su : u ∈ S) (sv : v ∈ S) (sw : w ∈ S)
      (uv : u ≠ v) (vw : v ≠ w) (p : R b u v) (q : R b v w) : False := by
    have uw : u ≠ w := by
      intro e
      subst w
      exact dc u v b k uv bk p q (all _ su _ sv) (all _ sv _ su)
    exact uv.symm (single w sw v sv u su ((rel _ sw _ sv).mpr ⟨vw.symm,Or.inr q⟩)
      ((rel _ sw _ su).mpr ⟨uw.symm,Or.inr (tr p q)⟩))
  have axy {u v} (su : u ∈ S) (sv : v ∈ S) (uv : u ≠ v) (p : R a u v) :
      u ∈ X ∧ v ∈ Y := by
    refine ⟨⟨su,v,sv,uv,p⟩,sv,?_⟩
    rintro ⟨_,w,sw,vw,q⟩
    exact noA su sv sw uv vw p q
  have bx {u v} (su : u ∈ S) (sv : v ∈ S) (uv : u ≠ v) (p : R b u v) :
      u ∈ X := by
    obtain ⟨w,sw,c⟩ := go _ su
    obtain ⟨uw,h|h⟩ := (rel _ su _ sw).mp c
    · exact (axy su sw uw h).1
    exact (noB sw su sv uw.symm uv h p).elim
  have bxy {u v} (su : u ∈ S) (sv : v ∈ S) (uv : u ≠ v) (p : R b u v) :
      u ∈ X ∧ v ∈ Y := by
    refine ⟨bx su sv uv p,sv,?_⟩
    rintro ⟨_,w,sw,vw,q⟩
    have cw := (rel _ sv _ sw).mpr ⟨vw,.inl q⟩
    have cu := (rel _ sv _ su).mpr ⟨uv.symm,.inr p⟩
    have e := single _ sv _ sw _ su cw cu
    subst w
    obtain ⟨_,z,sz,uz,r⟩ := bx su sv uv p
    exact noA sv su sz uv.symm uz q r
  have xy : ∃ u ∈ X, ∃ v ∈ Y, True := by
    obtain ⟨u,su⟩ := ne
    obtain ⟨v,sv,c⟩ := go _ su
    obtain ⟨uv,h|h⟩ := (rel _ su _ sv).mp c
    · have t := axy su sv uv h
      exact ⟨u,t.1,v,t.2,trivial⟩
    have t := bxy sv su uv.symm h
    exact ⟨v,t.1,u,t.2,trivial⟩
  obtain ⟨u,xu,v,yv,_⟩ := xy
  refine ⟨X,Y,?_,Set.disjoint_left.mpr (fun _ h e => e.2 h),⟨u,xu⟩,⟨v,yv⟩,?_,?_,?_⟩
  · ext t
    exact ⟨fun h => or_iff_not_imp_left.mpr (fun l => ⟨h,l⟩),
      fun h => h.elim (fun e => e.1) (fun e => e.1)⟩
  · intro x hx
    obtain ⟨sx,y,sy,xy,aa⟩ := hx
    obtain ⟨z,sz,c⟩ := back _ sx
    have ex := (rel _ sz _ sx).mp c
    refine ⟨⟨y,(axy sx sy xy aa).2,aa⟩,?_⟩
    have bb := ex.2.resolve_left (fun q => noA sz sx sy ex.1 xy q aa)
    exact ⟨z,(bxy sx sz ex.1.symm bb).2,bb⟩
  · intro y hy
    obtain ⟨x,sx,c⟩ := go _ hy.1
    obtain ⟨z,sz,d⟩ := back _ hy.1
    have ex := (rel _ hy.1 _ sx).mp c
    have ez := (rel _ sz _ hy.1).mp d
    have bb := ex.2.resolve_left (fun q => hy.2 (axy hy.1 sx ex.1 q).1)
    have aa := ez.2.resolve_right (fun q => hy.2 (bx hy.1 sz ez.1.symm q))
    exact ⟨⟨z,(axy sz hy.1 ez.1 aa).1,aa⟩,x,bx sx hy.1 ex.1.symm bb,bb⟩
  intro i si j sj ij h
  exact h.elim (axy si sj ij) (bxy si sj ij)

/-- Propagate colour a along the cycle starting from a shifted vertex.
Success everywhere would hit its miss, so a double forces a new shift. -/
private lemma shifted_list
    (tr : ∀ ⦃i u v w⦄, R i u v → R i v w → R i u w)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (lock : ∀ u v i j t, u ≠ v → i ≠ j → i ≠ t → j ≠ t → R i u v → R j u v →
      R t (g v) u ∧ ∀ l, R l (g v) u → l = t)
    (gg : ∀ u, g u ≠ u)
    (sg : ∀ u, ∃ i, R i u (g u))
    (qhit : ∀ u v, u ≠ v → u ≠ g v → ∃ i, R i (g v) u)
    (qno : ∀ u i, ¬ R i (g u) u)
    (all : ∀ u ∈ S, ∀ v ∈ S, R k u v)
    (rel : ∀ u ∈ S, ∀ v ∈ S, C u v ↔ u ≠ v ∧ (R a u v ∨ R b v u))
    (close : ∀ P : V → Prop, (∃ u ∈ S, P u) →
        (∀ u ∈ S, ∀ v ∈ S, C u v → P u → P v) → ∀ u ∈ S, P u)
    (eq : S = X ∪ Y) (dis : Disjoint X Y)
    (side : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R a u v ∨ R b u v → u ∈ X ∧ v ∈ Y)
    (ends : ∀ v ∈ Y, (∃ u ∈ X, R a u v) ∧ ∃ u ∈ X, R b u v) :
    let F := fun k u v => u ≠ v ∧ R k u v ∧ ∀ ⦃i⦄, R i u v → i = k
    ∀ y ∈ Y, F k y (g y) ∧ ∃ z ∈ Y, F k (g z) (g y) := by
  intro F
  have sx : X ⊆ S := by rw [eq]; exact Set.subset_union_left
  have sy : Y ⊆ S := by rw [eq]; exact Set.subset_union_right
  have apart {x y} (hx : x ∈ X) (hy : y ∈ Y) : x ≠ y :=
    fun e => Set.disjoint_left.mp dis hx (e.symm ▸ hy)
  intro y hy
  have gy : g y ∉ S := fun h => qno y k (all _ h _ (sy hy))
  have yd (z) (hz : z ∈ X) : ¬(R a y z ∨ R b y z) :=
    fun e => Set.disjoint_left.mp dis
      (side _ (sy hy) _ (sx hz) (apart hz hy).symm e).1 hy
  obtain ⟨⟨x,hx,ax⟩,⟨t,ht,bt⟩⟩ := ends y hy
  have bx := (lock x y a k b (apart hx hy) ak ab bk.symm ax (all _ (sx hx) _ (sy hy))).1
  have at' := (lock t y b k a (apart ht hy) bk ab.symm ak.symm bt (all _ (sx ht) _ (sy hy))).1
  have mono (i) (r : R i y (g y)) : i = k := by
    refine third ab ak bk ?_ ?_
    · intro e
      exact yd _ ht (.inl (tr (e ▸ r) at'))
    · intro e
      exact yd _ hx (.inr (tr (e ▸ r) bx))
  obtain ⟨i,step⟩ := sg y
  refine ⟨⟨(gg _).symm,mono _ step ▸ step,fun {_} l => mono _ l⟩,?_⟩
  have target : ∃ z ∈ Y, R a (g y) z ∧ R b (g y) z := by
    by_contra no
    have up : ∀ u ∈ S, ∀ v ∈ S, C u v → R a (g y) u → R a (g y) v := by
      intro u hu v hv c e
      obtain ⟨uv,r|r⟩ := (rel _ hu _ hv).mp c
      · exact tr e r
      obtain ⟨vx,uy⟩ := side _ hv _ hu uv.symm (.inr r)
      obtain ⟨l,p⟩ := qhit _ _ (apart vx hy) (fun h => gy (h ▸ hv))
      rcases cols ab ak bk l with h|h|h
      · exact h ▸ p
      · exact (no ⟨u,uy,e,tr (h ▸ p) r⟩).elim
      exact (qno _ k (tr (h ▸ p) (all _ hv _ (sy hy)))).elim
    exact qno y a (close (R a (g y)) ⟨t,sx ht,at'⟩ up _ (sy hy))
  obtain ⟨z,hz,az,bz⟩ := target
  have zy : g y ≠ z := fun h => gy (h.symm ▸ sy hz)
  have gzy : g z ≠ g y := by
    intro e
    exact qno z a (e.symm ▸ az)
  obtain ⟨kz,m⟩ := lock (g y) z a b k zy ab ak bk az bz
  exact ⟨z,hz,gzy,kz,fun {_} t => m _ t⟩

private lemma same_side (tr : ∀ ⦃i u v w⦄, R i u v → R i v w → R i u w)
    (lim : ∀ u v i j t, u ≠ v → i ≠ j → i ≠ t → j ≠ t →
      R i u v → R j u v → ¬ R t u v)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (all : ∀ u ∈ S, ∀ v ∈ S, R k u v)
    (eq : S = X ∪ Y) (dis : Disjoint X Y)
    (side : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R a u v ∨ R b u v → u ∈ X ∧ v ∈ Y)
    (starts : ∀ u ∈ X, (∃ v ∈ Y, R a u v) ∧ ∃ v ∈ Y, R b u v)
    (ends : ∀ v ∈ Y, (∃ u ∈ X, R a u v) ∧ ∃ u ∈ X, R b u v)
    (twoX : ∃ x ∈ X, ∃ y ∈ X, x ≠ y) (twoY : ∃ x ∈ Y, ∃ y ∈ Y, x ≠ y)
    (ix : ∀ u ∈ S, ¬ R k u t) (iy : ∀ u ∈ S, ¬ R k t u)
    (rx : ∀ x ∈ X, R a x t) (ry : ∀ y ∈ Y, R b t y) :
    ∀ u ∈ S, (∀ i, R i u t → i = a) ∧ (∀ i, R i t u → i = b) := by
  have sx : X ⊆ S := by rw [eq]; exact Set.subset_union_left
  have sy : Y ⊆ S := by rw [eq]; exact Set.subset_union_right
  have apart {x y} (hx : x ∈ X) (hy : y ∈ Y) : x ≠ y :=
    fun e => Set.disjoint_left.mp dis hx (e.symm ▸ hy)
  intro u su
  constructor
  · intro l p
    refine third bk ab.symm ak.symm ?_ (fun e => ix u su (e ▸ p))
    intro e
    have d : R b u t := e ▸ p
    rcases (show u ∈ X ∪ Y from eq ▸ su) with h|h
    · obtain ⟨v,hv,q⟩ := (starts u h).1
      exact lim u v a b k (apart h hv) ab ak bk q (tr d (ry _ hv)) (all _ su _ (sy hv))
    obtain ⟨v,hv,w,hw,vw⟩ := twoY
    have same (z) (hz : z ∈ Y) : u = z := by
      by_contra ne
      exact Set.disjoint_left.mp dis (side _ su _ (sy hz) ne (.inr (tr d (ry _ hz)))).1 h
    exact vw ((same _ hv).symm.trans (same _ hw))
  intro l p
  refine third ak ab bk.symm ?_ (fun e => iy u su (e ▸ p))
  intro e
  have d : R a t u := e ▸ p
  rcases (show u ∈ X ∪ Y from eq ▸ su) with h|h
  · obtain ⟨v,hv,w,hw,vw⟩ := twoX
    have same (z) (hz : z ∈ X) : z = u := by
      by_contra ne
      exact Set.disjoint_left.mp dis h (side _ (sx hz) _ su ne (.inl (tr (rx _ hz) d))).2
    exact vw ((same _ hv).trans (same _ hw).symm)
  obtain ⟨x,hx,q⟩ := (ends u h).2
  exact lim x u a b k (apart hx h) ab ak bk (tr (rx _ hx) d) q (all _ (sx hx) _ su)

/-- The alternatives B out of X and A into Y propagate together. -/
private lemma opposite_spokes (tr : ∀ ⦃i u v w⦄, R i u v → R i v w → R i u w)
    (lim : ∀ u v i j t, u ≠ v → i ≠ j → i ≠ t → j ≠ t →
      R i u v → R j u v → ¬ R t u v)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (all : ∀ u ∈ S, ∀ v ∈ S, R k u v)
    (rel : ∀ u ∈ S, ∀ v ∈ S, C u v ↔ u ≠ v ∧ (R a u v ∨ R b v u))
    (close : ∀ P : V → Prop, (∃ u ∈ S, P u) →
        (∀ u ∈ S, ∀ v ∈ S, C u v → P u → P v) → ∀ u ∈ S, P u)
    (eq : S = X ∪ Y) (dis : Disjoint X Y)
    (side : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R a u v ∨ R b u v → u ∈ X ∧ v ∈ Y)
    (starts : ∀ u ∈ X, (∃ v ∈ Y, R a u v) ∧ ∃ v ∈ Y, R b u v)
    (ends : ∀ v ∈ Y, (∃ u ∈ X, R a u v) ∧ ∃ u ∈ X, R b u v)
    (twoX : ∃ x ∈ X, ∃ y ∈ X, x ≠ y) (twoY : ∃ x ∈ Y, ∃ y ∈ Y, x ≠ y)
    (ix : ∀ u ∈ S, ¬ R k u t) (iy : ∀ u ∈ S, ¬ R k t u)
    (total : ∀ x ∈ X, ∃ l, R l x t) (other : ∀ y ∈ Y, ∃ l, R l t y) :
    ∃ i j, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ∀ u ∈ S, (∀ l, R l u t → l = i) ∧ (∀ l, R l t u → l = j) := by
  classical
  have sx : X ⊆ S := by rw [eq]; exact Set.subset_union_left
  have sy : Y ⊆ S := by rw [eq]; exact Set.subset_union_right
  have pickX (u) (hx : u ∈ X) : R a u t ∨ R b u t := by
    obtain ⟨i,p⟩ := total _ hx
    rcases cols ab ak bk i with e|e|e
    · exact .inl (e ▸ p)
    · exact .inr (e ▸ p)
    exact (ix _ (sx hx) (e ▸ p)).elim
  have pickY (v) (hy : v ∈ Y) : R a t v ∨ R b t v := by
    obtain ⟨i,p⟩ := other _ hy
    rcases cols ab ak bk i with e|e|e
    · exact .inl (e ▸ p)
    · exact .inr (e ▸ p)
    exact (iy _ (sy hy) (e ▸ p)).elim
  let P := fun u => (u ∈ X ∧ R b u t) ∨ (u ∈ Y ∧ R a t u)
  by_cases some : ∃ u ∈ S, P u
  · have fill : ∀ u ∈ S, P u := by
      apply close P some
      intro u hu v hv c h
      obtain ⟨uv,p|p⟩ := (rel _ hu _ hv).mp c
      · obtain ⟨ux,vy⟩ := side _ hu _ hv uv (.inl p)
        have bt := (h.resolve_right (fun e => Set.disjoint_left.mp dis ux e.1)).2
        exact .inr ⟨vy,(pickY _ vy).resolve_right (fun d =>
          lim u v a b k uv ab ak bk p (tr bt d) (all _ hu _ hv))⟩
      obtain ⟨vx,uy⟩ := side _ hv _ hu uv.symm (.inr p)
      have at' := (h.resolve_left (fun e => Set.disjoint_left.mp dis e.1 uy)).2
      exact .inl ⟨vx,(pickX _ vx).resolve_left (fun d =>
        lim v u a b k uv.symm ab ak bk (tr d at') p (all _ hv _ hu))⟩
    refine ⟨b,a,ab.symm,bk,ak,same_side tr lim ab.symm bk ak all eq dis
      (fun _ su _ sv d h => side _ su _ sv d (Or.symm h)) (fun v hv => And.symm (starts v hv))
      (fun w hw => And.symm (ends w hw)) twoX twoY ix iy ?_ ?_⟩
    · exact fun _ h => ((fill _ (sx h)).resolve_right (fun e =>
        Set.disjoint_left.mp dis h e.1)).2
    exact fun _ h => ((fill _ (sy h)).resolve_left (fun e => Set.disjoint_left.mp dis e.1 h)).2
  refine ⟨a,b,ab,ak,bk,same_side tr lim ab ak bk all eq dis side starts ends twoX twoY ix iy ?_ ?_⟩
  · exact fun u h => (pickX u h).resolve_right (fun p => some ⟨u,sx h,.inl ⟨h,p⟩⟩)
  exact fun v h => (pickY v h).resolve_left (fun p => some ⟨v,sy h,.inr ⟨h,p⟩⟩)

private lemma shifted_mates [Fintype V] {F : Fin 3 → V → V → Prop}
    (rk : ∀ i (U : Set V), (∀ u ∈ U, ∀ v ∈ U, F i u v → F i v u → False) →
      ∃ H : V → ℕ, ∀ u ∈ U, ∀ v ∈ U, F i u v → H v < H u) (nx : X.Nonempty)
    (out : ∀ x ∈ X, ∃ y ∈ X, F k (f x) (f y)) :
    ∃ x ∈ X, ∃ y ∈ X, F k (f x) (f y) ∧ F k (f y) (f x) := by
  classical
  by_contra no
  have free : ∀ u ∈ f '' X, ∀ v ∈ f '' X, F k u v → F k v u → False := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ p q
    exact no ⟨x,hx,y,hy,p,q⟩
  obtain ⟨H,r⟩ := rk k _ free
  obtain ⟨x,hx,lo⟩ := Set.exists_min_image X (fun x => H (f x)) (Set.toFinite _) nx
  obtain ⟨y,hy,p⟩ := out _ hx
  exact (r _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ p).not_ge (lo y hy)

private lemma entered_mates [Fintype V] {F : Fin 3 → V → V → Prop}
    (rk : ∀ i (U : Set V), (∀ u ∈ U, ∀ v ∈ U, F i u v → F i v u → False) →
      ∃ H : V → ℕ, ∀ u ∈ U, ∀ v ∈ U, F i u v → H v < H u) (ny : Y.Nonempty)
    (enter : ∀ y ∈ Y, ∃ z ∈ Y, F k (g z) (g y)) :
    ∃ y ∈ Y, ∃ z ∈ Y, F k (g y) (g z) ∧ F k (g z) (g y) := by
  classical
  by_contra no
  have free : ∀ u ∈ g '' Y, ∀ v ∈ g '' Y, F k u v → F k v u → False := by
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ p q
    exact no ⟨y,hy,z,hz,p,q⟩
  obtain ⟨H,r⟩ := rk k _ free
  obtain ⟨y,hy,hi⟩ := Set.exists_max_image Y (fun v => H (g v)) (Set.toFinite _) ny
  obtain ⟨z,hz,p⟩ := enter _ hy
  exact (r _ ⟨z,hz,rfl⟩ _ ⟨y,hy,rfl⟩ p).not_ge (hi z hz)

private lemma third_vertex (opp : ∀ ⦃i x y⦄, E i x y → E i y x → False)
    (p : TransGen (E k) x y) (q : TransGen (E k) y x) :
    ∃ z, z ≠ x ∧ z ≠ y ∧ TransGen (E k) x z ∧ TransGen (E k) z x := by
  have mid {u v} (h : TransGen (E k) u v) (n : ¬ E k u v) :
      ∃ z, z ≠ u ∧ z ≠ v ∧ TransGen (E k) u z ∧ TransGen (E k) z v := by
    obtain ⟨z,e,l⟩ := TransGen.head'_iff.mp h
    have zu : z ≠ u := fun eq => opp e (by subst z; exact e)
    have zv : z ≠ v := fun eq => n (eq ▸ e)
    exact ⟨z,zu,zv,.single e,(reflTransGen_iff_eq_or_transGen.mp l).resolve_left zv.symm⟩
  by_cases h : E k x y
  · obtain ⟨z,zy,zx,a,b⟩ := mid q (opp h)
    exact ⟨z,zx,zy,p.trans a,b⟩
  obtain ⟨z,zx,zy,a,b⟩ := mid p h
  exact ⟨z,zx,zy,a,b.trans q⟩

private lemma count_three [Fintype V] {U : Set V}
    (sub : S ⊆ U) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (nx : x ∉ S) (ny : y ∉ S) (nz : z ∉ S) (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) :
    S.ncard + 3 ≤ U.ncard := by
  have h : insert z (insert x (insert y S)) ⊆ U :=
    Set.insert_subset hz (Set.insert_subset hx (Set.insert_subset hy sub))
  have a := Set.ncard_mono h
  rw [Set.ncard_insert_of_notMem (by simp [zx,zy,nz]),
      Set.ncard_insert_of_notMem (by simp [xy,nx]),
      Set.ncard_insert_of_notMem ny] at a
  exact a

private lemma wings [Fintype V] (tr : ∀ ⦃i u v w⦄, R i u v → R i v w → R i u w)
    (opp : ∀ ⦃i x y⦄, E i x y → E i y x → False)
    (mat : ∀ i x y, R i x y ↔ TransGen (E i) x y)
    (all : ∀ u ∈ S, ∀ v ∈ S, R k u v) (ss : s ∈ S)
    (uv : u ≠ v) (p : R k u v) (q : R k v u)
    (side : (R k u s ∧ ¬R k s u) ∨ (R k s u ∧ ¬R k u s)) :
    S.ncard + 3 ≤ {x | R k x s}.ncard ∧ R k u s ∨
    S.ncard + 3 ≤ {x | R k s x}.ncard ∧ R k s u := by
  obtain ⟨z,zu,zv,l,r⟩ := third_vertex opp ((mat _ _ _).mp p) ((mat _ _ _).mp q)
  have a := (mat _ _ _).mpr l
  have b := (mat _ _ _).mpr r
  have nu : u ∉ S := fun e => side.elim (fun h => h.2 (all _ ss _ e)) (fun h => h.2 (all _ e _ ss))
  have nv : v ∉ S := fun e =>
    side.elim (fun h => h.2 (tr (all _ ss _ e) q)) (fun h => h.2 (tr p (all _ e _ ss)))
  have nz : z ∉ S := fun e =>
    side.elim (fun h => h.2 (tr (all _ ss _ e) b)) (fun h => h.2 (tr a (all _ e _ ss)))
  rcases side with h|h
  · exact .inl ⟨count_three (fun _ e => all _ e _ ss) h.1 (tr q h.1) (tr b h.1) nu nv nz uv zu zv,h.1⟩
  exact .inr ⟨count_three (fun _ e => all _ ss _ e) h.1 (tr h.1 p) (tr h.1 a) nu nv nz uv zu zv,h.1⟩

/-- Predecessors of vertices reaching s are disjoint from vertices reached by s. -/
private lemma reach_bound [Fintype V] (tr : ∀ ⦃i u v w⦄, R i u v → R i v w → R i u w)
    (fn : ∀ x i, ¬ R i x (f x)) (inj : Function.Injective f)
    (k : Fin 3) (s : V) :
    {x | R k x s}.ncard + {x | R k s x}.ncard ≤ Fintype.card V := by
  let P := {x | R k x s}
  let Q := {x | R k s x}
  have dj : Disjoint (f '' P) Q := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ h
    exact fn _ _ (tr hx h)
  have d := Set.ncard_mono (Set.subset_univ (f '' P ∪ Q))
  rw [Set.ncard_union_eq dj, Set.ncard_image_of_injective _ inj, Set.ncard_univ,Nat.card_eq_fintype_card] at d
  exact d

private lemma four_in [Fintype V] (eq : S = X ∪ Y) (dis : Disjoint X Y)
    (twoX : ∃ x ∈ X, ∃ y ∈ X, x ≠ y) (twoY : ∃ x ∈ Y, ∃ y ∈ Y, x ≠ y) : 4 ≤ S.ncard := by
  have two {U : Set V} (h : ∃ x ∈ U, ∃ y ∈ U, x ≠ y) : 2 ≤ U.ncard := by
    obtain ⟨x,hx,y,hy,ne⟩ := h
    have sub : ({x,y} : Set V) ⊆ U := Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
    have d := Set.ncard_mono sub
    rw [Set.ncard_insert_of_notMem (by simp [ne]), Set.ncard_singleton] at d
    exact d
  rw [eq,Set.ncard_union_eq dis]
  exact Nat.add_le_add (two twoX) (two twoY)

private lemma sides_count [Fintype V]
    (tr : ∀ ⦃i u v w⦄, R i u v → R i v w → R i u w)
    (opp : ∀ ⦃i x y⦄, E i x y → E i y x → False)
    (fn : ∀ x i, ¬ R i x (f x))
    (fg : Function.LeftInverse f g) (gf : Function.LeftInverse g f)
    (all : ∀ u ∈ S, ∀ v ∈ S, R k u v)
    (mat : ∀ i x y, R i x y ↔ TransGen (E i) x y)
    (ux : u ∈ S) (vy : v ∈ S)
    (l : R k (f u) u) (r : R k v (g v))
    (d : f u ≠ x) (h : R k (f u) x) (j : R k x (f u))
    (e : g v ≠ y) (i : R k (g v) y) (w : R k y (g v)) :
    2 * S.ncard + 6 ≤ Fintype.card V := by
  have back : ¬ R k u (f u) := fn u k
  have front : ¬ R k (g v) u := fun t => fn (g v) k (by rw [fg];exact tr t (all _ ux _ vy))
  have a := (wings tr opp mat all ux d h j (.inl ⟨l,back⟩)).resolve_right (fun z => back z.2)
  have b := (wings tr opp mat all ux e i w (.inr ⟨tr (all _ ux _ vy) r,front⟩)).resolve_left
    (fun z => front z.2)
  have total := reach_bound tr fn gf.injective k u
  omega

private lemma against_cycle [Fintype V]
    (tr : ∀ ⦃i u v w⦄, R i u v → R i v w → R i u w)
    (dc : ∀ u v i j, u ≠ v → i ≠ j →
      R i u v → R i v u → R j u v → R j v u → False)
    (lim : ∀ u v i j t, u ≠ v → i ≠ j → i ≠ t → j ≠ t →
      R i u v → R j u v → ¬ R t u v)
    (opp : ∀ ⦃i x y⦄, E i x y → E i y x → False)
    (mat : ∀ i x y, R i x y ↔ TransGen (E i) x y)
    (fg : Function.LeftInverse f g) (gf : Function.LeftInverse g f)
    (ng : ∀ t, f t ≠ t)
    (fn : ∀ x i, ¬ R i x (f x))
    (se : ∀ t, ∃ i, R i (f t) t)
    (hit : ∀ u v, v ≠ u → ((∃ i, R i u v) ↔ v ≠ f u))
    (locks : ∀ u v i j t, u ≠ v → i ≠ j → i ≠ t → j ≠ t → R i u v → R j u v →
      (R t v (f u) ∧ ∀ l, R l v (f u) → l = t) ∧
      (R t (g v) u ∧ ∀ l, R l (g v) u → l = t))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k) :
    let F := fun k u v => u ≠ v ∧ R k u v ∧ ∀ ⦃i⦄, R i u v → i = k
    let C := fun u v => u ≠ v ∧ R k u v ∧ (R k v u → R a u v ∨ R b v u)
    (∀ i (U : Set V), (∀ u ∈ U, ∀ v ∈ U, F i u v → F i v u → False) →
      ∃ H : V → ℕ, ∀ u ∈ U, ∀ v ∈ U, F i u v → H v < H u) →
    (¬∃ H : V → ℕ, Function.Injective H ∧ ∀ ⦃u v⦄, C u v → H u < H v) →
    (∀ X Y : Set V,
    let W := X ∪ Y
    let J := fun u v => u ≠ v ∧ (R a u v ∨ R b v u)
    Disjoint X Y → 4 ≤ W.ncard → 2 * W.ncard + 6 ≤ Fintype.card V →
    (∀ x ∈ W, ∀ y ∈ W, R k x y ∧
      (x ≠ y → R a x y ∨ R b x y → x ∈ X ∧ y ∈ Y)) →
    (∀ P : V → Prop, (∃ u ∈ W, P u) →
      (∀ u ∈ W, ∀ v ∈ W, J u v → P u → P v) → ∀ u ∈ W, P u) →
    (∀ u ∈ W, ∀ v ∈ W, ∀ z ∈ W, J u v → J u z → v = z) →
    (∀ x ∈ X, (∃ y ∈ Y, R a x y) ∧ (∃ y ∈ Y, R b x y) ∧ F k (f x) x ∧
      ∃ z ∈ X, F k (f x) (f z)) →
    (∀ y ∈ Y, (∃ x ∈ X, R a x y) ∧ (∃ x ∈ X, R b x y) ∧ F k y (g y) ∧
      ∃ z ∈ Y, F k (g z) (g y)) →
    (∃ u ∈ X, ∃ v ∈ X, F k u v ∧ F k v u ∧ F k (f u) (f v) ∧ F k (f v) (f u)) →
    (∃ u ∈ Y, ∃ v ∈ Y, F k u v ∧ F k v u ∧ F k (g u) (g v) ∧ F k (g v) (g u)) →
    (∀ t, (∀ u ∈ W, ¬R k u t ∧ ¬R k t u) → ∃ i j, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ∀ u ∈ W, (∀ l, R l u t → l = i) ∧ (∀ l, R l t u → l = j)) → False) → False := by
  intro F C rk bad goal
  obtain ⟨S,ne,go,back,uniq,paths,close⟩ := circuit bad
  have all : ∀ u ∈ S, ∀ v ∈ S, R k u v :=
    both_k tr (fun {_ _} h => h.2.1) paths
  have rel (u) (su : u ∈ S) (v) (sv : v ∈ S) :
      C u v ↔ u ≠ v ∧ (R a u v ∨ R b v u) :=
    ⟨fun h => ⟨h.1,h.2.2 (all _ sv _ su)⟩,
      fun h => ⟨h.1,all _ su _ sv,fun _ => h.2⟩⟩
  obtain ⟨X,Y,eq,dis,nx,ny,starts,ends,side⟩ :=
    split_cycle tr dc ak bk ne go back uniq all rel
  have sx : X ⊆ S := by rw [eq]; exact Set.subset_union_left
  have sy : Y ⊆ S := by rw [eq]; exact Set.subset_union_right
  have gg (u) : g u ≠ u := fun e => ng u ((congrArg f e).symm.trans (fg u))
  have sn (u) (i) : ¬R i (g u) u := fun e => fn (g u) i (by rwa [fg])
  have sh (u v) (ne : u ≠ v) (d : u ≠ g v) : ∃ i, R i (g v) u :=
    (hit _ _ d).mpr (by rwa [fg])
  have sg (u) : ∃ i, R i u (g u) := by
    simpa only [fg u] using se (g u)
  have yshift : ∀ y ∈ Y, F k y (g y) ∧ ∃ z ∈ Y, F k (g z) (g y) :=
    shifted_list tr ab ak bk (fun u v i j t h ij it jt p q => (locks u v i j t h ij it jt p q).2)
      gg sg sh sn all rel close eq dis side ends
  have xshift : ∀ x ∈ X, F k (f x) x ∧ ∃ z ∈ X, F k (f x) (f z) := by
    have s := shifted_list (R := fun i u v => R i v u) (C := C) (g := f)
      (fun {_ _ _ _} p q => tr q p) ab.symm bk ak
      (fun u v i j t h ij it jt p q => (locks v u i j t h.symm ij it jt p q).1)
      ng se (fun u v ne d => (hit _ _ d.symm).mpr (fun e => ne (gf.injective e.symm))) fn
      (fun u hu v hv => all v hv u hu)
      (fun u hu v hv => (rel u hu v hv).trans (and_congr_right (fun _ => or_comm)))
      close (eq.trans (Set.union_comm X Y)) dis.symm
      (fun u hu v hv d h => And.symm (side v hv u hu d.symm (Or.symm h)))
      (fun u hu => And.symm (starts u hu))
    intro x hx
    obtain ⟨h,z,hz,e⟩ := s x hx
    exact ⟨⟨h.1.symm,h.2⟩,z,hz,e.1.symm,e.2⟩
  obtain ⟨l,xl,r,xr,lr,rl⟩ := shifted_mates (F := F) rk nx (fun x hx => (xshift x hx).2)
  obtain ⟨u,yu,v,yv,uv,vu⟩ := entered_mates (F := F) rk ny (fun y hy => (yshift y hy).2)
  have dl : l ≠ r := fun e => lr.1 (congrArg f e)
  have du : u ≠ v := fun e => uv.1 (congrArg g e)
  have twoX : ∃ i ∈ X, ∃ j ∈ X, i ≠ j := ⟨l,xl,r,xr,dl⟩
  have twoY : ∃ i ∈ Y, ∃ j ∈ Y, i ≠ j := ⟨u,yu,v,yv,du⟩
  have bound := sides_count tr opp fn fg gf all mat (sx xl) (sy yu)
    (xshift _ xl).1.2.1 (yshift _ yu).1.2.1 lr.1 lr.2.1 rl.2.1 uv.1 uv.2.1 vu.2.1
  have psame {i j} (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j)
      (ss : i ∈ X ∧ j ∈ X ∨ i ∈ Y ∧ j ∈ Y) : F k i j := by
    refine ⟨ij,all _ hi _ hj,?_⟩
    intro t p
    have forbid (h : R a i j ∨ R b i j) : False := by
      obtain ⟨ix,jy⟩ := side _ hi _ hj ij h
      exact ss.elim (fun l => Set.disjoint_left.mp dis l.2 jy)
        (fun l => Set.disjoint_left.mp dis ix l.1)
    exact third ab ak bk (fun e => forbid (.inl (e ▸ p))) (fun e => forbid (.inr (e ▸ p)))
  specialize goal X Y
  dsimp only at goal
  rw [← eq] at goal
  refine goal dis (four_in eq dis twoX twoY) bound
    (fun i hi j hj => ⟨all i hi j hj,side i hi j hj⟩)
    (fun P ex step => close P ex (fun i hi j hj e => step i hi j hj ((rel _ hi _ hj).mp e)))
    (fun i hi j hj d hd c e => uniq i hi j hj d hd ((rel _ hi _ hj).mpr c) ((rel _ hi _ hd).mpr e))
    (fun i hi => ⟨(starts i hi).1,(starts i hi).2,xshift i hi⟩)
    (fun i hi => ⟨(ends i hi).1,(ends i hi).2,yshift i hi⟩)
    ⟨l,xl,r,xr,psame (sx xl) (sx xr) dl (.inl ⟨xl,xr⟩),
      psame (sx xr) (sx xl) dl.symm (.inl ⟨xr,xl⟩),lr,rl⟩
    ⟨u,yu,v,yv,psame (sy yu) (sy yv) du (.inr ⟨yu,yv⟩),
      psame (sy yv) (sy yu) du.symm (.inr ⟨yv,yu⟩),uv,vu⟩ ?_
  intro t out
  have outside (d) (hd : d ∈ S) : d ≠ t := fun e => (out _ hd).1 (e ▸ all _ hd _ hd)
  apply opposite_spokes tr lim ab ak bk all rel close eq dis side starts ends twoX twoY
    (fun _ h => (out _ h).1) (fun _ h => (out _ h).2)
  · intro i hi
    exact (hit _ _ (outside _ (sx hi)).symm).mpr (fun e =>
      (out _ (sx hi)).2 (e.symm ▸ (xshift _ hi).1.2.1))
  intro j hj
  exact (hit _ _ (outside _ (sy hj))).mpr (fun e =>
    (out _ (sy hj)).1 (by simpa only [e,gf t] using (yshift _ hj).1.2.1))

private lemma options_left (i k : Fin 3) : ∃ j, i ≠ j ∧ j ≠ k := by
  obtain ⟨a,b,ab,ak,bk⟩ := pair k
  by_cases e : i = a
  · exact ⟨b,e.symm ▸ ab,bk⟩
  exact ⟨a,e,ak⟩

private lemma no_neighbour (tr : ∀ ⦃i u v w⦄, R i u v → R i v w → R i u w)
    (locks : ∀ u v i j t, u ≠ v → i ≠ j → i ≠ t → j ≠ t → R i u v → R j u v →
      (R t v (f u) ∧ ∀ l, R l v (f u) → l = t) ∧
      (R t (g v) u ∧ ∀ l, R l (g v) u → l = t))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (vu : v ≠ u) (h : R a u v) (e : R k u v)
    (only : ∀ ⦃j⦄, R j v u → j = k) : ¬R b (f u) u ∧ ¬R b v (g v) := by
  obtain ⟨⟨p,_⟩,q,_⟩ := locks u v a k b vu.symm ak ab bk.symm h e
  exact ⟨fun t => bk (only (tr p t)),fun t => bk (only (tr t q))⟩

private lemma turn
    (tr : ∀ ⦃i u v w⦄, R i u v → R i v w → R i u w)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (fg : Function.LeftInverse f g) (gf : Function.LeftInverse g f)
    (ng : ∀ t, f t ≠ t)
    (fn : ∀ x i, ¬ R i x (f x))
    (se : ∀ t, ∃ i, R i (f t) t)
    (hit : ∀ u v, v ≠ u → ((∃ i, R i u v) ↔ v ≠ f u))
    (tw : ∀ u, f (f u) ≠ u)
    (na : ¬R a (f v) v) (nb : ¬R b v (g v)) :
    let F := fun k u v => u ≠ v ∧ R k u v ∧ ∀ ⦃i⦄, R i u v → i = k
    F k (f v) v ∨ F k v (g v) ∨ F b (f v) v ∧ F a v (g v) := by
  intro F
  have n : g v ≠ v := fun h => ng v ((congrArg f h).symm.trans (fg v))
  obtain ⟨i,l⟩ := se v
  obtain ⟨j,r⟩ : ∃ j, R j v (g v) := by simpa only [fg v] using se (g v)
  by_cases left : ∀ ⦃c⦄, R c (f v) v → c = k
  · exact Or.inl ⟨ng _,left l ▸ l,left⟩
  by_cases right : ∀ ⦃c⦄, R c v (g v) → c = k
  · exact .inr (.inl ⟨n.symm,right r ▸ r,right⟩)
  have ll : R b (f v) v := by
    by_contra bad
    exact left (fun {_} d => third ab ak bk (fun e => na (e ▸ d)) (fun e => bad (e ▸ d)))
  have rr : R a v (g v) := by
    by_contra bad
    exact right (fun {_} d => third ab ak bk (fun e => bad (e ▸ d)) (fun e => nb (e ▸ d)))
  have diff : f v ≠ g v := fun e => tw v ((congrArg f e).trans (fg v))
  obtain ⟨c,w⟩ := (hit _ _ diff).mpr (fun e => n (gf.injective e.symm))
  have nn (m) (d : R m (g v) (f v)) (p : R m (f v) v) : False :=
    fn (g v) m (by rw [fg];exact tr d p)
  have eq := third ab ak bk (i := c) (fun e => fn v a (tr rr (e ▸ w)))
    (fun e => nn b (e ▸ w) ll)
  have rev : R k (g v) (f v) := eq ▸ w
  refine .inr (.inr ⟨⟨ng _,ll,?_⟩,n.symm,rr,?_⟩)
  · intro m d
    exact third ak ab bk.symm (fun e => na (e ▸ d)) (fun e => nn k rev (e ▸ d))
  intro m d
  exact third bk ab.symm ak.symm (fun e => nb (e ▸ d)) (fun e => fn _ _ (tr (e ▸ d) rev))

/-- A change of extra colour forces mates. Equal colours force a
comparison in each direction, with different non-h colours. -/
private lemma two_edges
    (tr : ∀ ⦃i u v w⦄, R i u v → R i v w → R i u w)
    (locks : ∀ u v i j t, u ≠ v → i ≠ j → i ≠ t → j ≠ t → R i u v → R j u v →
      (R t v (f u) ∧ ∀ l, R l v (f u) → l = t) ∧
      (R t (g v) u ∧ ∀ l, R l (g v) u → l = t))
    (fg : Function.LeftInverse f g) (gf : Function.LeftInverse g f)
    (ng : ∀ t, f t ≠ t)
    (fn : ∀ x i, ¬ R i x (f x))
    (se : ∀ t, ∃ i, R i (f t) t)
    (hit : ∀ u v, v ≠ u → ((∃ i, R i u v) ↔ v ≠ f u))
    (tw : ∀ u, f (f u) ≠ u)
    (k : Fin 3) (S : Set V) :
    let F := fun k u v => u ≠ v ∧ R k u v ∧ ∀ ⦃i⦄, R i u v → i = k
    let L := fun u v => F k v u ∧ ¬ F k u v
    (∀ u ∈ S, ∀ v ∈ S, R k u v) →
    (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, L u v → L u w → v = w) →
    ∀ u ∈ S, ∀ v ∈ S, ∀ d ∈ S, L u v → L v d →
      (F k u d ∧ F k d u ∧ ∃ i j, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ R i u v ∧ R j v d ∧
        (F k (f v) v ∨ F k v (g v) ∨ F j (f v) v ∧ F i v (g v))) ∨
      ∃ i j, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ R i u v ∧ R i v d ∧ R i u d ∧ R j d u := by
  intro F L all single u su v sv d sd h e
  have uv := h.1.1.symm
  have vd := e.1.1.symm
  have ud : u ≠ d := by
    rintro rfl
    exact h.2 e.1
  obtain ⟨i,ik,p⟩ : ∃ i, i ≠ k ∧ R i u v := by
    by_contra no
    exact h.2 ⟨uv,all _ su _ sv,fun {_} r =>
      Classical.byContradiction (fun ne => no ⟨_,ne,r⟩)⟩
  obtain ⟨j,jk,q⟩ : ∃ j, j ≠ k ∧ R j v d := by
    by_contra no
    exact e.2 ⟨vd,all _ sv _ sd,fun {_} r =>
      Classical.byContradiction (fun ne => no ⟨_,ne,r⟩)⟩
  have skip : ¬ L u d := fun c => vd (single _ su _ sv _ sd h c)
  by_cases ij : i = j
  · subst j
    have r := tr p q
    obtain ⟨j,jk,z⟩ : ∃ j, j ≠ k ∧ R j d u := by
      by_contra no
      exact skip ⟨⟨ud.symm,all _ sd _ su,fun {_} l =>
        Classical.byContradiction (fun ne => no ⟨_,ne,l⟩)⟩,fun t => ik (t.2.2 r)⟩
    have ne : i ≠ j := fun t => ik (h.1.2.2 (tr q (t.symm ▸ z)))
    exact .inr ⟨i,j,ne,ik,jk,p,q,r,z⟩
  have du : F k d u := by
    refine ⟨ud.symm,all _ sd _ su,?_⟩
    intro l a
    exact third ij ik jk (fun b => ik (e.1.2.2 (tr (b ▸ a) p)))
      (fun b => jk (h.1.2.2 (tr q (b ▸ a))))
  have both : F k u d := Classical.byContradiction (fun n => skip ⟨du,n⟩)
  have g1 := no_neighbour tr locks ij ik jk uv.symm p (all _ su _ sv) h.1.2.2
  have g2 := no_neighbour tr locks (Ne.symm ij) jk ik vd.symm q (all _ sv _ sd) e.1.2.2
  exact .inl ⟨both,du,i,j,ij,ik,jk,p,q,turn tr ij ik jk fg gf ng fn se hit tw g2.1 g1.2⟩

private lemma against_exclusive [Fintype V]
    (tr : ∀ ⦃i u v w⦄, R i u v → R i v w → R i u w)
    (locks : ∀ u v i j t, u ≠ v → i ≠ j → i ≠ t → j ≠ t → R i u v → R j u v →
      (R t v (f u) ∧ ∀ l, R l v (f u) → l = t) ∧
      (R t (g v) u ∧ ∀ l, R l (g v) u → l = t))
    (fg : Function.LeftInverse f g) (gf : Function.LeftInverse g f)
    (ng : ∀ t, f t ≠ t)
    (fn : ∀ x i, ¬ R i x (f x))
    (se : ∀ t, ∃ i, R i (f t) t)
    (hit : ∀ u v, v ≠ u → ((∃ i, R i u v) ↔ v ≠ f u))
    (tw : ∀ u, f (f u) ≠ u)
    (ord : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      ∃ H : V → ℕ, Function.Injective H ∧ ∀ ⦃u v⦄, u ≠ v ∧ R l u v ∧
        (R l v u → R i u v ∨ R j v u) → H u < H v) (k : Fin 3) :
    let F := fun k u v => u ≠ v ∧ R k u v ∧ ∀ ⦃i⦄, R i u v → i = k
    let L := fun u v => F k v u ∧ ¬ F k u v
    (¬∃ H : V → ℕ, Function.Injective H ∧ ∀ ⦃u v⦄, L u v → H u < H v) →
    (∀ (S : Set V), let L := fun u v => F k v u ∧ ¬F k u v
    4 ≤ S.ncard → 2 * S.ncard ≤ Fintype.card V →
    (∀ u ∈ S, ∀ v ∈ S, R k u v) →
    (∀ u ∈ S, ∃! v, v ∈ S ∧ L u v) →
    (∀ P : V → Prop, (∃ u ∈ S, P u) →
      (∀ u ∈ S, ∀ v ∈ S, L u v → P u → P v) → ∀ u ∈ S, P u) →
    (∀ u ∈ S, ∀ v ∈ S, L u v → ∃ i j, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      R i u v ∧ ¬R j (f u) u ∧ ¬R j v (g v)) →
    (∀ u ∈ S, ∀ v ∈ S, ∀ d ∈ S, L u v → L v d →
      (F k u d ∧ F k d u ∧ ∃ i j, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ R i u v ∧ R j v d ∧
        (F k (f v) v ∨ F k v (g v) ∨ F j (f v) v ∧ F i v (g v))) ∨
      ∃ i j, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ R i u v ∧ R i v d ∧ R i u d ∧ R j d u) →
    (∀ i j, i ≠ j → i ≠ k → j ≠ k →
      ∃ u ∈ S, ∃ v ∈ S, ∃ d ∈ S, L u v ∧ L v d ∧ R i u v ∧ R j v d ∧
        F k u d ∧ F k d u) → False) → False := by
  classical
  intro F L bad goal
  obtain ⟨S,ne,go,back,uniq,paths,close⟩ := circuit bad
  have all (u) (hu : u ∈ S) (v) (hv : v ∈ S) : R k u v :=
    walk_out (T := fun x y => R k y x)
      (fun {_ _ _} p q => tr q p) (fun {_ _} e => e.1.2.1) (paths _ hv _ hu)
  have extra (u) (hu : u ∈ S) (v) (hv : v ∈ S) (c : L u v) :
      ∃ i, i ≠ k ∧ R i u v := by
    by_contra no
    exact c.2 ⟨c.1.1.symm,all _ hu _ hv,fun {_} r =>
      Classical.byContradiction fun n => no ⟨_,n,r⟩⟩
  have two := two_edges tr locks fg gf ng fn se hit tw k S all uniq
  have switch (i j) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      ∃ u ∈ S, ∃ v ∈ S, ∃ d ∈ S, L u v ∧ L v d ∧ R i u v ∧ R j v d ∧
        F k u d ∧ F k d u := by
    obtain ⟨H,_,less⟩ := ord i j k ij ik jk
    obtain ⟨v,sv,hi⟩ := Set.exists_max_image S H (Set.toFinite _) ne
    obtain ⟨u,su,h⟩ := back _ sv
    obtain ⟨d,sd,e⟩ := go _ sv
    have nu : ¬R j u v := fun p =>
      (less ⟨h.1.1,all _ sv _ su,fun _ => .inr p⟩).not_ge (hi _ su)
    have nd : ¬R i v d := fun p =>
      (less ⟨e.1.1.symm,all _ sv _ sd,fun _ => .inl p⟩).not_ge (hi _ sd)
    have both : F k u d ∧ F k d u := by
      rcases two _ su _ sv _ sd h e with t|⟨a,_,_,ak,_,p,q,_⟩
      · exact ⟨t.1,t.2.1⟩
      rcases cols ij ik jk a with z|z|z
      · exact (nd (z ▸ q)).elim
      · exact (nu (z ▸ p)).elim
      exact (ak z).elim
    obtain ⟨a,ak,p⟩ := extra _ su _ sv h
    obtain ⟨b,bk,q⟩ := extra _ sv _ sd e
    have ai := third jk ij.symm ik.symm (i := a) (fun z => nu (z ▸ p)) ak
    have bj := third ik ij jk.symm (i := b) (fun z => nd (z ▸ q)) bk
    exact ⟨u,su,v,sv,d,sd,h,e,ai ▸ p,bj ▸ q,both⟩
  obtain ⟨a,b,ab,ak,bk⟩ := pair k
  obtain ⟨u,su,v,sv,d,sd,h,e,_,_,ud,du⟩ := switch a b ab ak bk
  obtain ⟨w,sw,l⟩ := go _ sd
  have wn : w ≠ u := fun z => l.2 (z.symm ▸ du)
  have wv : w ≠ v := fun z => l.2 (z.symm ▸ e.1)
  have wd := l.1.1
  have uv := h.1.1.symm
  have vd := e.1.1.symm
  have sub : ({w,u,v,d} : Set V) ⊆ S := by
    intro x t
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at t
    rcases t with rfl|rfl|rfl|rfl <;> assumption
  have bound := Set.ncard_mono sub
  have un := ud.1
  rw [Set.ncard_insert_of_notMem (by simp [wn,wv,wd]),
      Set.ncard_insert_of_notMem (by simp [uv,un]),Set.ncard_insert_of_notMem (by simp [vd]),
      Set.ncard_singleton] at bound
  have count : 2 * S.ncard ≤ Fintype.card V := by
    have t := reach_bound tr fn gf.injective k u
    have r := Set.ncard_mono (show S ⊆ {x | R k x u} from fun _ h => all _ h _ su)
    have s := Set.ncard_mono (show S ⊆ {x | R k u x} from fun _ h => all _ su _ h)
    omega
  refine goal S bound count all ?_ close ?_ two switch
  · intro i si
    obtain ⟨j,sj,c⟩ := go _ si
    exact ⟨j,⟨sj,c⟩,fun t l => uniq _ si _ l.1 _ sj l.2 c⟩
  intro x sx y sy g
  obtain ⟨i,ik,f⟩ := extra _ sx _ sy g
  obtain ⟨j,ij,jk⟩ := options_left i k
  exact ⟨i,j,ij,ik,jk,f,no_neighbour tr locks ij ik jk g.1.1 f (all _ sx _ sy) g.1.2.2⟩

/-- Add arrows from w to everything else with no path to w, then rank. -/
private lemma priority [Fintype V]
    (down : ∃ H : V → ℕ, Function.Injective H ∧ ∀ ⦃u v⦄, C v u → H u < H v) (w : V) :
    ∃ H : V → ℕ, Function.Injective H ∧ (∀ ⦃u v⦄, C u v → H v < H u) ∧
      ∀ v, H w < H v ↔ TransGen C v w := by
  classical
  obtain ⟨Z,_,z⟩ := down
  let B := fun v => ReflTransGen C v w
  let D := fun u v => C u v ∨ u = w ∧ ¬B v
  have one {x y} (e : D x y) (hy : B y) : C x y :=
    e.resolve_right (fun t => t.2 hy)
  have reach {x y} (p : TransGen D x y) : B y → B x := by
    induction p with
    | single e => exact fun q => .head (one e q) q
    | tail _ e ih => exact fun q => ih (.head (one e q) q)
  have good {x y} (p : TransGen D x y) : B y → Z y < Z x := by
    induction p with
    | single e => exact fun q => z (one e q)
    | tail _ e ih =>
      intro q
      have t := one e q
      exact lt_trans (z t) (ih (.head t q))
  have out {x y} (p : TransGen D x y) : ¬B x → Z y < Z x := by
    induction p with
    | single e =>
      intro q
      exact z (e.resolve_right (fun t => q (by rw [t.1])))
    | tail p e ih =>
      intro q
      have a := e.resolve_right (fun t => q (reach p (by rw [t.1])))
      exact lt_trans (z a) (ih q)
  have dag (x) (p : TransGen (fun u v => D v u) x x) : False := by
    have rev {x y} (h : TransGen (fun u v => D v u) x y) : TransGen D y x := by
      induction h with
      | single e => exact .single e
      | tail _ e ih => exact ih.head e
    have a := rev p
    exact lt_irrefl (Z x) ((Classical.em (B x)).elim (good a) (out a))
  obtain ⟨H,inj,inc⟩ := ranked dag
  have mono : ∀ ⦃x y⦄, C x y → H y < H x := fun {_ _} h => inc (.inl h)
  refine ⟨H,inj,mono,?_⟩
  intro v
  constructor
  · intro lt
    have b : B v := Classical.byContradiction fun no => lt.asymm (inc (.inr ⟨rfl,no⟩))
    exact (reflTransGen_iff_eq_or_transGen.mp b).resolve_left
      (fun e => (ne_of_lt lt) (congrArg H e))
  exact walk_out (T := fun u v => H v < H u) (fun {_ _ _} a b => lt_trans b a) mono

private lemma refined [Fintype V]
    (tr : ∀ ⦃i u v w⦄, R i u v → R i v w → R i u w)
    (dc : ∀ u v i j, u ≠ v → i ≠ j →
      R i u v → R i v u → R j u v → R j v u → False)
    (hit : ∀ u v, v ≠ u → ((∃ i, R i u v) ↔ v ≠ f u))
    (fn : ∀ x i, ¬ R i x (f x)) :
    let F := fun k u v => u ≠ v ∧ R k u v ∧ ∀ ⦃i⦄, R i u v → i = k
    (∀ i, ∃ H : V → ℕ, Function.Injective H ∧ ∀ ⦃u v⦄, F i v u ∧ ¬ F i u v → H u < H v) →
    (∀ w, ∃ X : Fin 3 → V → ℕ,
      (∀ i, Function.Injective (X i)) ∧
      let L := fun i u v => F i u v ∧ ¬F i v u
      let P := fun i u v => R i u v ∧ (R i v u → X i v < X i u)
      (∀ i x, ¬P i x x) ∧
      (∀ i u v z, P i u v → P i v z → P i u z) ∧
      (∀ i x, R i (f x) x → P i (f x) x) ∧
      (∀ i u v, L i u v → X i v < X i u) ∧
      (∀ i u v, F i u v → F i v u →
        ((∃ j, P j u v) ↔ ¬∃ j, P j v u)) ∧
      (∀ u v, v ≠ u → ((∃ i, P i u v) ↔
        v ≠ f u ∧ ∀ i, F i u v → F i v u → X i v < X i u)) ∧
      (∀ i v, X i w < X i v ↔ TransGen (L i) v w) ∧
      (∀ v, v ≠ w → ((∃ i, P i w v) ↔
        v ≠ f w ∧ ∀ i, F i w v → F i v w → ¬TransGen (L i) v w))) := by
  intro F can w
  let L := fun i u v => F i u v ∧ ¬ F i v u
  have each (i) : ∃ H : V → ℕ,
      Function.Injective H ∧ (∀ ⦃u v⦄, L i u v → H v < H u) ∧
        ∀ v, H w < H v ↔ TransGen (L i) v w :=
    priority (C := L i) (can i) w
  choose X inj rev view using each
  let P := fun i u v => R i u v ∧ (R i v u → X i v < X i u)
  have see {i u v} (h : F i u v) (g : F i v u) :
      (∃ j, P j u v) ↔ X i v < X i u := by
    constructor
    · rintro ⟨j,e,l⟩
      have eq := h.2.2 e
      subst j
      exact l g.2.1
    intro lt
    exact ⟨i,h.2.1,fun _ => lt⟩
  have cover (u v) (vu : v ≠ u) :
      (∃ i, P i u v) ↔ v ≠ f u ∧ ∀ i, F i u v → F i v u → X i v < X i u := by
    constructor
    · rintro ⟨i,p⟩
      exact ⟨(hit _ _ vu).mp ⟨i,p.1⟩,fun _ h g => (see h g).mp ⟨i,p⟩⟩
    rintro ⟨vf,m⟩
    obtain ⟨k,p⟩ := (hit u v vu).mpr vf
    by_cases single : ∀ ⦃i⦄, R i u v → i = k
    · have h : F k u v := ⟨vu.symm,p,single⟩
      by_cases g : F k v u
      · exact (see h g).mpr (m k h g)
      exact ⟨k,p,fun _ => rev k ⟨h,g⟩⟩
    push Not at single
    obtain ⟨i,q,d⟩ := single
    by_cases r : R k v u
    · exact ⟨i,q,fun s => (dc u v k i vu.symm d.symm p r q s).elim⟩
    exact ⟨k,p,fun s => (r s).elim⟩
  refine ⟨X,inj,fun _ _ p => lt_irrefl _ (p.2 p.1),?_,?_,fun i _ _ e => rev i e,?_,cover,view,?_⟩
  · intro i u v z p q
    exact ⟨tr p.1 q.1,fun l => lt_trans (q.2 (tr l p.1)) (p.2 (tr q.1 l))⟩
  · exact fun i x p => ⟨p,fun r => (fn x i r).elim⟩
  · intro i u v h g
    change (∃ j, P j u v) ↔ ¬∃ j, P j v u
    rw [see h g,see g h]
    exact ⟨fun lt => lt.asymm,fun no =>
      lt_of_le_of_ne (le_of_not_gt no) (fun e => h.1 ((inj i) e.symm))⟩
  intro v vw
  refine (cover _ _ vw).trans (and_congr_right fun _ => ?_)
  exact ⟨fun h i l r => fun c => (h i l r).asymm ((view i v).mpr c),
    fun h i l r => lt_of_le_of_ne (le_of_not_gt (fun t => h i l r ((view i v).mp t)))
      (fun t => vw (inj i t))⟩

/-- An alternating comparison cycle and two more components with mutually exclusive pairs. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → Fin 3)
    (f : V → V), let E := fun i u v => G.Adj u v ∧ c u v = i
    let R := fun i => TransGen (E i)
    IsTournament G →
    (∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a) →
    (∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ) →
    (∀ v, G.Adj (f v) v) →
    (∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v)) →
    ∀ z, let y := f z; let x := f y; let a := c x y; let b := c y z
    a ≠ b → G.Adj x z → ∀ k, k ≠ a → k ≠ b →
    ∀ w, E k z w → E k w x → E a y w ∨ E b w y →
    (∀ r i, ∃ s, E i r s ∨ E i s r) →
    (∀ u v i j, u ≠ v → i ≠ j → R i u v → R i v u → R j u v → R j v u → False) →
    let F := fun k u v => u ≠ v ∧ R k u v ∧ ∀ ⦃i⦄, R i u v → i = k
    ∀ g : V → V, (∀ v, f (g v) = v) → (∀ v, g (f v) = v) →
    ∀ a b h, a ≠ b → a ≠ h → b ≠ h → ∀ X Y : Set V,
    let W := X ∪ Y
    let J := fun u v => u ≠ v ∧ (R a u v ∨ R b v u)
    Disjoint X Y → 4 ≤ W.ncard → 2 * W.ncard + 6 ≤ Fintype.card V →
    (∀ x ∈ W, ∀ y ∈ W, R h x y ∧
      (x ≠ y → R a x y ∨ R b x y → x ∈ X ∧ y ∈ Y)) →
    (∀ P : V → Prop, (∃ u ∈ W, P u) →
      (∀ u ∈ W, ∀ v ∈ W, J u v → P u → P v) → ∀ u ∈ W, P u) →
    (∀ u ∈ W, ∀ v ∈ W, ∀ z ∈ W, J u v → J u z → v = z) →
    (∀ x ∈ X, (∃ y ∈ Y, R a x y) ∧ (∃ y ∈ Y, R b x y) ∧ F h (f x) x ∧
      ∃ z ∈ X, F h (f x) (f z)) →
    (∀ y ∈ Y, (∃ x ∈ X, R a x y) ∧ (∃ x ∈ X, R b x y) ∧ F h y (g y) ∧
      ∃ z ∈ Y, F h (g z) (g y)) →
    (∃ u ∈ X, ∃ v ∈ X, F h u v ∧ F h v u ∧ F h (f u) (f v) ∧ F h (f v) (f u)) →
    (∃ u ∈ Y, ∃ v ∈ Y, F h u v ∧ F h v u ∧ F h (g u) (g v) ∧ F h (g v) (g u)) →
    (∀ t, (∀ u ∈ W, ¬R h u t ∧ ¬R h t u) → ∃ i j, i ≠ j ∧ i ≠ h ∧ j ≠ h ∧
      ∀ u ∈ W, (∀ l, R l u t → l = i) ∧ (∀ l, R l t u → l = j)) → False

/-- A cycle of exclusive reaches whose reverses have extra colours. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → Fin 3)
    (f : V → V), let E := fun i u v => G.Adj u v ∧ c u v = i
    let R := fun i => TransGen (E i)
    IsTournament G →
    (∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a) →
    (∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ) →
    (∀ v, G.Adj (f v) v) →
    (∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v)) →
    ∀ z, let y := f z; let x := f y; let a := c x y; let b := c y z
    a ≠ b → G.Adj x z → ∀ k, k ≠ a → k ≠ b →
    ∀ w, E k z w → E k w x → E a y w ∨ E b w y →
    (∀ r i, ∃ s, E i r s ∨ E i s r) →
    (∀ u v i j, u ≠ v → i ≠ j → R i u v → R i v u → R j u v → R j v u → False) →
    let F := fun k u v => u ≠ v ∧ R k u v ∧ ∀ ⦃i⦄, R i u v → i = k
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      ∃ H : V → ℕ, Function.Injective H ∧ ∀ ⦃u v⦄, u ≠ v ∧ R l u v ∧
        (R l v u → R i u v ∨ R j v u) → H u < H v) →
    ∀ g : V → V, (∀ v, f (g v) = v) → (∀ v, g (f v) = v) →
    ∀ h (S : Set V), let L := fun u v => F h v u ∧ ¬F h u v
    4 ≤ S.ncard → 2 * S.ncard ≤ Fintype.card V →
    (∀ u ∈ S, ∀ v ∈ S, R h u v) →
    (∀ u ∈ S, ∃! v, v ∈ S ∧ L u v) →
    (∀ P : V → Prop, (∃ u ∈ S, P u) →
      (∀ u ∈ S, ∀ v ∈ S, L u v → P u → P v) → ∀ u ∈ S, P u) →
    (∀ u ∈ S, ∀ v ∈ S, L u v → ∃ i j, i ≠ j ∧ i ≠ h ∧ j ≠ h ∧
      R i u v ∧ ¬R j (f u) u ∧ ¬R j v (g v)) →
    (∀ u ∈ S, ∀ v ∈ S, ∀ d ∈ S, L u v → L v d →
      (F h u d ∧ F h d u ∧ ∃ i j, i ≠ j ∧ i ≠ h ∧ j ≠ h ∧ R i u v ∧ R j v d ∧
        (F h (f v) v ∨ F h v (g v) ∨ F j (f v) v ∧ F i v (g v))) ∨
      ∃ i j, i ≠ j ∧ i ≠ h ∧ j ≠ h ∧ R i u v ∧ R i v d ∧ R i u d ∧ R j d u) →
    (∀ i j, i ≠ j → i ≠ h → j ≠ h →
      ∃ u ∈ S, ∃ v ∈ S, ∃ d ∈ S, L u v ∧ L v d ∧ R i u v ∧ R j v d ∧
        F h u d ∧ F h d u) → False

/-- Both rankings exist. The strict subrelations preserve every nonmate direction. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → Fin 3)
    (f : V → V), let E := fun i u v => G.Adj u v ∧ c u v = i
    let R := fun i => TransGen (E i)
    IsTournament G →
    (∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a) →
    (∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ) →
    (∀ v, G.Adj (f v) v) →
    (∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v)) →
    ∀ z, let y := f z; let x := f y; let a := c x y; let b := c y z
    a ≠ b → G.Adj x z → ∀ k, k ≠ a → k ≠ b →
    ∀ w, E k z w → E k w x → E a y w ∨ E b w y →
    (∀ r i, ∃ s, E i r s ∨ E i s r) →
    (∀ u v i j, u ≠ v → i ≠ j → R i u v → R i v u → R j u v → R j v u → False) →
    let F := fun k u v => u ≠ v ∧ R k u v ∧ ∀ ⦃i⦄, R i u v → i = k
    (∃ i j u v, u ≠ v ∧ i ≠ j ∧ R i u v ∧ R j u v) →
    (∃ i u v, F i u v ∧ F i v u) →
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      ∃ H : V → ℕ, Function.Injective H ∧ ∀ ⦃u v⦄, u ≠ v ∧ R l u v ∧
        (R l v u → R i u v ∨ R j v u) → H u < H v) →
    (∀ w, ∃ X : Fin 3 → V → ℕ,
      (∀ i, Function.Injective (X i)) ∧
      let L := fun i u v => F i u v ∧ ¬F i v u
      let P := fun i u v => R i u v ∧ (R i v u → X i v < X i u)
      (∀ i x, ¬P i x x) ∧
      (∀ i u v z, P i u v → P i v z → P i u z) ∧
      (∀ i x, R i (f x) x → P i (f x) x) ∧
      (∀ i u v, L i u v → X i v < X i u) ∧
      (∀ i u v, F i u v → F i v u →
        ((∃ j, P j u v) ↔ ¬∃ j, P j v u)) ∧
      (∀ u v, v ≠ u → ((∃ i, P i u v) ↔
        v ≠ f u ∧ ∀ i, F i u v → F i v u → X i v < X i u)) ∧
      (∀ i v, X i w < X i v ↔ TransGen (L i) v w) ∧
      (∀ v, v ≠ w → ((∃ i, P i w v) ↔
        v ≠ f w ∧ ∀ i, F i w v → F i v w → ¬TransGen (L i) v w))) → False

theorem main : H1 → H2 → H3 →
    OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2_H2_R1.H1 := by
  classical
  intro h1 h2 h3 V inst nv G c f
  dsimp only
  intro ht nr orb adj hit z ab xz k ka kb w zw ck wx cl spoke incident dc locks
    multi mate _ rank _
  let E := fun i u v => G.Adj u v ∧ c u v = i
  let R := fun i => TransGen (E i)
  let F := fun i u v => u ≠ v ∧ R i u v ∧ ∀ ⦃j⦄, R j u v → j = i
  have onto : Function.Surjective f := by
    intro x
    have t := orb (Set.range f) ⟨f x,x,rfl⟩ (fun v _ => ⟨v,rfl⟩)
    exact (show x ∈ Set.range f from t.symm ▸ Set.mem_univ x)
  let g := Function.surjInv onto
  have fg : Function.LeftInverse f g := Function.rightInverse_surjInv onto
  have inj : Function.Injective f := Finite.injective_iff_surjective.mpr onto
  have gf : Function.LeftInverse g f := fun v => inj (fg (f v))
  have ne (v) : f v ≠ v := by
    intro e
    have a := adj v
    rw [e] at a
    exact ht.1 _ a
  have two (v) : f (f v) ≠ v := by
    intro eq
    have a := adj (f v)
    rw [eq] at a
    exact (ht.2 _ _ (ne v)).mp (adj v) a
  have tr : ∀ ⦃i u v t⦄, R i u v → R i v t → R i u t :=
    fun {_ _ _ _} a b => a.trans b
  have fn (v i) : ¬R i v (f v) :=
    fun h => ((hit _ _ (ne _)).mp ⟨i,h⟩) rfl
  have se (t) : ∃ i, R i (f t) t := ⟨_,.single ⟨adj t,rfl⟩⟩
  have opp : ∀ ⦃i x y⦄, E i x y → E i y x → False := by
    intro i x y g p
    by_cases e : x = y
    · subst y
      exact ht.1 _ g.1
    exact (ht.2 _ _ e).mp g.1 p.1
  have mat (i x y) : R i x y ↔ TransGen (E i) x y := Iff.rfl
  have sh : ∀ u v i j t, u ≠ v → i ≠ j → i ≠ t → j ≠ t → R i u v → R j u v →
      (R t v (f u) ∧ ∀ l, R l v (f u) → l = t) ∧
      (R t (g v) u ∧ ∀ l, R l (g v) u → l = t) := by
    intro u v i j t uv ij it jt r q
    obtain ⟨p,m,l⟩ := locks u v i j t uv ij it jt r q
    exact ⟨⟨p,m⟩,l _ (fg _)⟩
  have lim (u v i j t) (uv : u ≠ v) (ij : i ≠ j) (it : i ≠ t) (jt : j ≠ t)
      (p : R i u v) (q : R j u v) : ¬R t u v :=
    fun r => fn u t (tr r (sh u v i j t uv ij it jt p q).1.1)
  have ord : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      ∃ H : V → ℕ, Function.Injective H ∧ ∀ ⦃u v⦄, u ≠ v ∧ R l u v ∧
        (R l v u → R i u v ∨ R j v u) → H u < H v := by
    intro i j l ij il jl
    by_contra bad
    refine against_cycle tr dc lim opp mat fg gf ne fn se hit sh ij il jl ?_ bad ?_
    · intro d U free
      obtain ⟨Z,rev,_⟩ := rank d U free
      exact ⟨Z,rev⟩
    exact h1 V G c f ht nr orb adj hit z ab xz k ka kb w ⟨zw,ck⟩ ⟨wx,cl⟩ spoke incident dc
      g fg gf i j l ij il jl
  have can (i) : ∃ H : V → ℕ, Function.Injective H ∧
      ∀ ⦃u v⦄, F i v u ∧ ¬ F i u v → H u < H v := by
    by_contra bad
    apply against_exclusive tr sh fg gf ne fn se hit two ord i bad
    exact h2 V G c f ht nr orb adj hit z ab xz k ka kb w ⟨zw,ck⟩ ⟨wx,cl⟩ spoke incident dc
      ord g fg gf i
  exact h3 V G c f ht nr orb adj hit z ab xz k ka kb w ⟨zw,ck⟩ ⟨wx,cl⟩ spoke incident dc
    multi mate ord (refined tr dc hit fn can)

end OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2_H2_R1_H1_R1
