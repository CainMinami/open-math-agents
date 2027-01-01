import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2_H2_R1

-- Reduction opg-monochromatic-reachability-vs-rainbow-triangles.R2.H2.R1.H2.R4.H1.R2.H2.R1.H3.R1
-- Credit: @Dirac-sea1
-- Source: https://openproblemgarden.org/op/monochromatic_reachability_vs_rainbow_triangles
-- SPDX-License-Identifier: Apache-2.0

/-!
# Crossed steps and alternative colours in the strict case

This reduction addresses only H3 of the strict-order split in #426000.
Both new premises remain open. The marked two-arc return, either spoke,
the exact missed pairs, the single orbit and strictness are retained.
Other consequences already proved in the parent need not be repeated.

An exclusive direction admits a single walk colour. A doubled step has
an actual colour and a second walk colour. We obtain two restrictions
for every permutation of the three colours a,b,k.

* There is a positive chain from an exclusive a-step to an exclusive
  k-step. A link from x to y requires an a-reach from x to its successor,
  a k-reach from y to its successor, and paths of exclusive b-reaches
  from each successor to the other start. Every internal step admits
  both a and k.
* There is also a cycle of actual arcs with one a and one k, separated
  by two possibly empty strings of b-arcs. Each b-arc is exclusive or
  a spanning step. Neither of the two remaining pairs is comparable
  by such strings. In the absence of rainbow triangles this cycle
  has at least four arcs.

The order argument completes a relation to a tournament and minimizes
only inside that auxiliary source problem. A path in the third colour at
a doubled step forces a crossing. No mark is needed in that minimization.

H1 has two doubled steps of different actual colours with the two
orders nested in opposite ways. Six directions are exclusive. In each
of the three rankings, both steps go up across one threshold and two
different pure steps go down across it. There are at least 12 vertices.
In H2, on every alternate path for a doubled step there is a doubled
arc outside the spanning steps. It has a specified position in both
orders and an indirect exclusive return. Each colour occurs as the
secondary colour on such an arc.

Original statement by @LAPRAI. The exclusive-source and change lemmas
are taken from the parent reduction by @Dirac-sea1. We use crossing
from @zxcipo753 in R4. Background for the deletion argument is
Georgakopoulos and Sprüssel, arXiv:0904.1967, section 2.
-/

namespace OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2_H2_R1_H3_R1

open Relation
open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles
open OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4 (crossing)

variable {V : Type} {E : Fin 3 → V → V → Prop} {f g : V → V}
variable {x y z t u v w r s p q : V} {a b k i j : Fin 3}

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

private lemma pos_path (h : ReflTransGen (E k) u v) (uv : u ≠ v) :
    TransGen (E k) u v :=
  (reflTransGen_iff_eq_or_transGen.mp h).resolve_left uv.symm

private lemma source_order [Fintype V] {S : V → Prop} {R : Fin 3 → V → V → Prop}
    (tr : ∀ ⦃i u v w⦄, R i u v → R i v w → R i u w)
    (irr : ∀ ⦃i u⦄, ¬ R i u u)
    (full : ∀ ⦃u v⦄, S u → S v → u ≠ v →
      (R a u v ∨ R b v u) ∨ (R a v u ∨ R b u v))
    (sep : ∀ ⦃u t⦄, S u → S t → R a u t → R b u t → False) :
    ∃ X : V → ℤ, (∀ ⦃u v⦄, S u → S v → R a u v → X u < X v) ∧
      (∀ ⦃u v⦄, S u → S v → R b u v → X v < X u) ∧
      ∀ ⦃u v⦄, S u → S v → X u = X v → u = v := by
  let C := fun u v => R a u v ∨ R b v u
  have asym {u v} (su : S u) (sv : S v) (e : C u v) (l : C v u) : False := by
    rcases e with p|p <;> rcases l with q|q
    · exact irr (tr p q)
    · exact sep su sv p q
    · exact sep sv su q p
    · exact irr (tr q p)
  have step {u v w} (su : S u) (sv : S v) (sw : S w) (e : C u v) (l : C v w) :
      C u w := by
    have uw : u ≠ w := fun eq => asym su sv e (eq.symm ▸ l)
    rcases e with p|p <;> rcases l with q|q
    · exact .inl (tr p q)
    · rcases full su sw uw with h|r|r
      · exact h
      · exact (sep sw sv (tr r p) q).elim
      · exact (sep su sv p (tr r q)).elim
    · rcases full su sw uw with h|r|r
      · exact h
      · exact (sep sv su (tr q r) p).elim
      · exact (sep sv sw q (tr p r)).elim
    exact .inr (tr q p)
  let L := fun u => {v | S v ∧ C v u}
  let X := fun u => ((L u).ncard : ℤ)
  have inc {u v} (su : S u) (sv : S v) (h : C u v) : X u < X v := by
    have lt : L u ⊂ L v :=
      ⟨fun _ e => ⟨e.1,step e.1 su sv e.2 h⟩,
        fun q => asym su su (q (show u ∈ L v from ⟨su,h⟩)).2
          (q (show u ∈ L v from ⟨su,h⟩)).2⟩
    exact Int.ofNat_lt.mpr (Set.ncard_lt_ncard lt (Set.toFinite _))
  refine ⟨X,fun {_ _} su sv p => inc su sv (.inl p),
    fun {_ _} su sv p => inc sv su (.inr p),?_⟩
  intro u v su sv eq
  by_contra no
  rcases full su sv no with h|h
  · exact (inc su sv h).ne eq
  exact (inc sv su h).ne eq.symm

private lemma collect {R F : V → V → Prop}
    (tr : ∀ ⦃u v w⦄, R u v → R v w → R u w)
    (sub : ∀ ⦃u v⦄, F u v → R u v) {u v} (path : TransGen F u v) : R u v := by
  induction path with
  | single h => exact sub h
  | tail _ h ih => exact tr ih (sub h)

/-- Every source of an exclusive path to the successor must be strictly
    farther along the source order in the direction of its step label. -/
private lemma farther {R : Fin 3 → V → V → Prop} {S : V → Prop} {F : V → V → Prop}
    {X : V → ℤ}
    (tr : ∀ ⦃i u v w⦄, R i u v → R i v w → R i u w)
    (irr : ∀ ⦃i u⦄, ¬ R i u u)
    (gi : Function.Injective g)
    (block : ∀ ⦃i u⦄, ¬ R i (g u) u)
    (pure : ∀ ⦃u v⦄, F u v → R k u v ∧ ¬ R a u v)
    (se : ∀ ⦃u t⦄, S u → ¬ F t u)
    (cov : ∀ ⦃t u⦄, t ≠ u → t ≠ g u → ¬ F t u → R a t u ∨ R b t u)
    (inc : ∀ ⦃u v⦄, S u → S v → R a u v → X u < X v)
    (dec : ∀ ⦃u v⦄, S u → S v → R b u v → X v < X u)
    (su : S u) (lab : R a u (g u)) (sp : S p)
    (path : ReflTransGen F p (g u)) : X u < X p := by
  by_contra! le
  have pne : p ≠ g u := by
    rintro rfl
    exact (inc su sp lab).not_ge le
  let L := fun x => x = u ∨ R a x u
  have left : L p := by
    by_cases pu : p = u
    · exact .inl pu
    exact .inr ((cov pu pne (se su)).resolve_right (fun h => (dec sp su h).not_ge le))
  have right : ¬ L (g u) := by
    rintro (h|h)
    · exact irr (h ▸ lab)
    exact block h
  have walk := (reflTransGen_iff_eq_or_transGen.mp path).resolve_left pne.symm
  obtain ⟨x,y,_,e,t,h,n⟩ := crossing walk left right
  have xt : R a x (g u) := h.elim (fun eq => eq.symm ▸ lab) (fun p => tr p lab)
  apply (pure e).2
  by_cases eq : y = g u
  · exact eq.symm ▸ xt
  have yu : y ≠ u := fun h => n (.inl h)
  have byu := (cov yu eq (se su)).resolve_left (fun p => n (.inr p))
  have neq : g u ≠ g y := fun h => yu (gi h.symm)
  have notF : ¬ F (g u) y := by
    intro e'
    exact irr (collect (R := R k) (fun {_ _ _} a b => tr a b)
      (fun {_ _} l => (pure l).1) (TransGen.tail' t e'))
  have aty := (cov (Ne.symm eq) neq notF).resolve_right (fun p => block (tr p byu))
  exact tr xt aty

/-- An exclusive k-step starts at a source of the exclusive k-relation. -/
private lemma source_step [Fintype V] [Nonempty V]
    (R : Fin 3 → V → V → Prop) (g : V → V)
    (tr : ∀ ⦃i u v w⦄, R i u v → R i v w → R i u w)
    (irr : ∀ ⦃i u⦄, ¬ R i u u)
    (gi : Function.Injective g) (two : ∀ u, g (g u) ≠ u)
    (hit : ∀ u v, u ≠ v → ((∃ i, R i u v) ↔ u ≠ g v)) (k : Fin 3) :
    let F := fun u v => R k u v ∧ ∀ ⦃i⦄, R i u v → i = k
    ∃ u, (∀ t, ¬ F t u) ∧ F u (g u) := by
  intro F
  obtain ⟨a,b,ab,ak,bk⟩ := pair k
  let S := fun u => ∀ t, ¬ F t u
  have gn (x) : g x ≠ x := fun h => two x (by rw [h,h])
  have block : ∀ ⦃i u⦄, ¬ R i (g u) u :=
    fun {i u} p => ((hit _ _ (gn u)).mp ⟨i,p⟩) rfl
  have cov {t u} (tu : t ≠ u) (tg : t ≠ g u) (no : ¬ F t u) :
      R a t u ∨ R b t u := by
    by_contra none
    have eq {i} (p : R i t u) : i = k :=
      third ab ak bk (fun h => none (.inl (h ▸ p))) (fun h => none (.inr (h ▸ p)))
    obtain ⟨i,p⟩ := (hit _ _ tu).mpr tg
    exact no ⟨eq p ▸ p,fun {_} => eq⟩
  have sep {u t} (su : S u) (au : R a u t) (bu : R b u t) : False := by
    have gt : g t ≠ u := fun h => block (h.symm ▸ au)
    have ut : t ≠ u := fun h => irr (h ▸ au)
    rcases cov gt (fun e => ut (gi e)) (su _) with r|r
    · exact block (tr r au)
    exact block (tr r bu)
  have full : ∀ ⦃u v⦄, S u → S v → u ≠ v →
      (R a u v ∨ R b v u) ∨ (R a v u ∨ R b u v) := by
    intro u v su sv e
    by_cases h : u = g v
    · have j : v ≠ g u := fun q => two v (by rw [← h,← q])
      rcases cov e.symm j (su _) with r|r
      · exact .inr (.inl r)
      exact .inl (.inr r)
    rcases cov e h (sv _) with r|r
    · exact .inl (.inl r)
    exact .inr (.inr r)
  obtain ⟨X,inc,dec,_⟩ := source_order tr irr full (fun {_ _} h _ => sep h)
  have reach (v) : ∃ u, S u ∧ ReflTransGen F u v := by
    let I := fun u => {t | ReflTransGen F t u}
    obtain ⟨u,h,lo⟩ := Set.exists_min_image (I v) (fun u => (I u).ncard)
      (Set.toFinite _) ⟨v,ReflTransGen.refl⟩
    refine ⟨u,?_,h⟩
    intro x e
    have sub : I x ⊂ I u := by
      refine ⟨fun _ p => (show ReflTransGen F _ x from p).tail e,fun incl => ?_⟩
      exact irr (collect (R := R k) (fun {_ _ _} a b => tr a b) (fun {_ _} (p : F _ _) => p.1)
        (TransGen.tail' (incl (show u ∈ I u from ReflTransGen.refl)) e))
    exact (Set.ncard_lt_ncard sub (Set.toFinite _)).not_ge (lo x (ReflTransGen.head e h))
  have right {u p} (su : S u) (au : R a u (g u)) (sp : S p)
      (walk : ReflTransGen F p (g u)) : X u < X p :=
    farther tr irr gi block
      (fun {_ _} (e : F _ _) => ⟨e.1,fun h => ak (e.2 h)⟩)
      (fun {_ t} (s : S _) => s t) (@cov) inc dec su au sp walk
  have left {u p} (su : S u) (bu : R b u (g u)) (sp : S p)
      (walk : ReflTransGen F p (g u)) : X p < X u := by
    apply lt_of_neg_lt_neg
    exact farther (X := fun v => -X v) tr irr gi block
      (fun {_ _} (e : F _ _) => ⟨e.1,fun h => bk (e.2 h)⟩)
      (fun {_ t} (s : S _) => s t) (fun {_ _} n m f => (cov n m f).symm)
      (fun {_ _} h j p => neg_lt_neg (dec h j p)) (fun {_ _} h j p => neg_lt_neg (inc h j p))
      su bu sp walk
  by_contra no
  have lab {u} (su : S u) : R a u (g u) ∨ R b u (g u) :=
    cov (gn u).symm (two u).symm (fun h => no ⟨u,su,h⟩)
  let L := {u | S u ∧ R a u (g u)}
  have ne : L.Nonempty := by
    obtain ⟨w⟩ := (inferInstance : Nonempty V)
    obtain ⟨s,ss,_⟩ := reach w
    obtain ⟨h,sh,lo⟩ := Set.exists_min_image {u | S u} X (Set.toFinite _) ⟨s,ss⟩
    rcases lab sh with r|r
    · exact ⟨h,sh,r⟩
    obtain ⟨p,sp,wk⟩ := reach (g h)
    exact ((left sh r sp wk).not_ge (lo p sp)).elim
  obtain ⟨u,⟨su,au⟩,hi⟩ := Set.exists_max_image L X (Set.toFinite _) ne
  obtain ⟨p,sp,walk⟩ := reach (g u)
  obtain ⟨v,⟨sv,lt⟩,first⟩ := Set.exists_min_image {v | S v ∧ X u < X v} X
    (Set.toFinite _) ⟨p,sp,right su au sp walk⟩
  have bv := (lab sv).resolve_left (fun r => lt.not_ge (hi _ ⟨sv,r⟩))
  have uv : u ≠ v := fun e => lt.ne (congrArg X e)
  have pside {t} (st : S t) (l : ReflTransGen F t (g u)) : X v ≤ X t :=
    first _ ⟨st,right su au st l⟩
  have low {t} (st : S t) (l : ReflTransGen F t (g u)) :
      ¬ ReflTransGen F t (g v) := fun r => (left sv bv st r).not_ge (pside st l)
  have pg : p ≠ g v := fun h => low sp walk (h.symm ▸ ReflTransGen.refl)
  have full : R b p (g v) := by
    by_cases e : p = v
    · exact e.symm ▸ bv
    have r := (cov e pg (sv _)).resolve_left (fun h => (inc sp sv h).not_ge (pside sp walk))
    exact tr r bv
  have ug : u ≠ g v := by
    intro e
    have bg : R b v u := e.symm ▸ bv
    have gv : g u ≠ v := fun h => two v (by rw [← e,h])
    rcases cov gv (fun h => uv (gi h)) (sv _) with l|l
    · have h := tr au l
      exact block (u := v) (i := a) (by rwa [← e])
    exact block (tr l bg)
  have ua := (cov uv ug (sv _)).resolve_right (fun r => (dec su sv r).not_ge lt.le)
  have back : R b (g v) u :=
    (cov (Ne.symm ug) (fun h => uv (gi h).symm) (su _)).resolve_left (fun r => block (tr r ua))
  have deny : ¬ R b (g u) (g v) := fun r => block (tr r back)
  have np : g u ≠ p := fun e => deny (e.symm ▸ full)
  have edge := (reflTransGen_iff_eq_or_transGen.mp walk).resolve_left np
  obtain ⟨x,y,_,e,l,yes,n⟩ := crossing (P := fun t => R b t (g v)) edge full deny
  have yv : y ≠ v := fun h => n (h.symm ▸ bv)
  have stop : ¬ ReflTransGen F (g v) y := by
    intro lt'
    obtain ⟨s,ss,path⟩ := reach (g v)
    exact low ss ((path.trans lt').trans l) path
  have yg : y ≠ g v := fun h => stop (h.symm ▸ ReflTransGen.refl)
  have ay := (cov yv yg (sv _)).resolve_right (fun r => n (tr r bv))
  have by' := (cov (Ne.symm yg) (fun h => yv (gi h).symm)
    (fun r => stop (.single r))).resolve_left (fun h => block (tr h ay))
  exact bk (e.2 (tr yes by'))

/-- At a change of actual step colour, strictness makes the two reaches
    between the centre and a suitable interior vertex both exclusive. -/
private lemma at_change {E : Fin 3 → V → V → Prop}
    (fg : Function.LeftInverse f g) (gf : Function.LeftInverse g f)
    (ne : ∀ v, f v ≠ v)
    (hit : ∀ u v, v ≠ u → ((∃ i, TransGen (E i) u v) ↔ v ≠ f u))
    (irr : ∀ ⦃i u⦄, ¬ TransGen (E i) u u)
    (one : ∀ ⦃i j u v⦄, E i u v → E j u v → i = j)
    (opp : ∀ ⦃i j u v⦄, E i u v → E j v u → False)
    (total : ∀ ⦃u v⦄, u ≠ v → (∃ i, E i u v) ∨ ∃ i, E i v u)
    (nr : ∀ ⦃u v w i j k⦄, E i u v → E j v w → E k w u → i ≠ j → j ≠ k → i = k)
    (ax : E a (f u) u) (bz : E b u (g u)) (ab : a ≠ b) :
    let F := fun i x y => TransGen (E i) x y ∧ ∀ ⦃j⦄, TransGen (E j) x y → j = i
    ∃ t, F a u t ∧ F b t u := by
  intro F
  have miss {i v} (p : TransGen (E i) v (f v)) : False :=
    ((hit v _ (ne v)).mp ⟨i,p⟩) rfl
  have block {i v} (p : TransGen (E i) (g v) v) : False :=
    miss (i := i) (v := g v) (by rwa [fg])
  have xz : f u ≠ g u := fun e => opp (e ▸ ax) bz
  obtain ⟨k,ret⟩ := (hit (g u) _ xz).mpr (by rw [fg]; exact ne u)
  have ak : a ≠ k := fun e => block (ret.tail (e ▸ ax))
  have bk : b ≠ k := fun e => miss (ret.head (e ▸ bz))
  have target {r} (p : TransGen (E k) (g u) r) (q : TransGen (E k) r (f u))
      (ur : u ≠ r) (rg : r ≠ g u) (rf : r ≠ f u)
      (h : E a u r ∨ E b r u) : ∃ t, F a u t ∧ F b t u := by
    have ni : ¬ TransGen (E k) u r := fun z => miss (z.trans q)
    have nj : ¬ TransGen (E k) r u := fun z => block (p.trans z)
    obtain ⟨i,ir⟩ := (hit u r ur.symm).mpr rf
    obtain ⟨j,jr⟩ := (hit r u ur).mpr (fun e => rg ((gf r).symm.trans (congrArg g e.symm)))
    have h' : TransGen (E a) u r ∧ TransGen (E b) r u := by
      rcases h with e|e
      · have jb := third ak ab bk.symm (i := j)
          (fun g => irr (TransGen.head e (g ▸ jr))) (fun g => nj (g ▸ jr))
        exact ⟨.single e,jb ▸ jr⟩
      have ia := third bk ab.symm ak.symm (i := i)
        (fun g => irr (TransGen.tail (g ▸ ir) e)) (fun g => ni (g ▸ ir))
      exact ⟨ia ▸ ir,.single e⟩
    refine ⟨r,⟨h'.1,?_⟩,h'.2,?_⟩
    · intro l s
      exact third bk ab.symm ak.symm (fun e => irr (TransGen.trans (e ▸ s) h'.2))
        (fun e => ni (e ▸ s))
    intro l s
    exact third ak ab bk.symm (fun e => irr (TransGen.trans h'.1 (e ▸ s)))
      (fun e => nj (e ▸ s))
  obtain ⟨p,q,zp,pq,qx,⟨i,up⟩,nq⟩ := crossing
    (P := fun t => ∃ i, E i u t) ret ⟨b,bz⟩ (by rintro ⟨_,e⟩; exact opp ax e)
  have qu : q ≠ u := fun e => block (e ▸ TransGen.tail' zp pq)
  obtain ⟨j,qu'⟩ := (total qu).resolve_right nq
  have kj : k ≠ j := fun e => block (TransGen.tail' (zp.tail pq) (e.symm ▸ qu'))
  have ik : i ≠ k := fun e => miss (TransGen.head' (e ▸ up) (qx.head pq))
  have ij := nr up pq qu' ik kj
  by_cases ia : i = a
  · have au : E a u p := ia ▸ up
    have pz : p ≠ g u := fun e => ab (one (e ▸ au) bz)
    have px : p ≠ f u := fun e => opp ax (e ▸ au)
    have pu : u ≠ p := fun e => opp (e ▸ au) (e ▸ au)
    exact target (pos_path zp pz.symm) (.head' pq qx) pu pz px (.inl au)
  have ib := third ak ab bk.symm ia ik
  have bu : E b q u := (ij.symm.trans ib) ▸ qu'
  have qz : q ≠ g u := fun e => opp bz (e ▸ bu)
  have qp : q ≠ f u := fun e => ab (one ax (e ▸ bu))
  exact target (.tail' zp pq) (pos_path qx qp) qu.symm qz qp (.inr bu)

/-- The forbidden configuration includes both cyclic orders of a rainbow triangle. -/
private lemma no_rain
    (ban : ∀ ⦃x y r s⦄, E 0 x y → E 2 r s → (y = r ∨ E 1 y r) → (s = x ∨ E 1 s x) → False)
    (xy : E i x y) (yz : E j y z) (zx : E k z x) (ij : i ≠ j) (jk : j ≠ k) : i = k := by
  by_contra ik
  have six :
      (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
      (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
      (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by omega
  rcases six with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ban xy zx (.inr yz) (.inl rfl)
  · exact ban xy yz (.inl rfl) (.inr zx)
  · exact ban yz zx (.inl rfl) (.inr xy)
  · exact ban zx yz (.inr xy) (.inl rfl)
  · exact ban yz xy (.inr zx) (.inl rfl)
  exact ban zx xy (.inl rfl) (.inr yz)

/-- At a doubled step of actual colour 0, the second colour must be 2.
    The path in colour 2 has to cross two opposite sets of 1-arcs. -/
private lemma no_double
    (gf : Function.LeftInverse g f)
    (hit : ∀ u v, v ≠ u → ((∃ i, TransGen (E i) u v) ↔ v ≠ f u))
    (irr : ∀ ⦃i u⦄, ¬ TransGen (E i) u u)
    (one : ∀ ⦃i j u v⦄, E i u v → E j u v → i = j)
    (opp : ∀ ⦃i j u v⦄, E i u v → E j v u → False)
    (direct : ∀ ⦃u v⦄, TransGen (E 1) u v → E 1 u v)
    (ban : ∀ ⦃x y r s⦄, E 0 x y → E 2 r s → (y = r ∨ E 1 y r) → (s = x ∨ E 1 s x) → False)
    (e : E 0 x y) (pred : f y = x) (walk : TransGen (E i) x y) (extra : i ≠ 0) : False := by
  have i1 : i ≠ 1 := by
    rintro rfl
    exact extra (one (direct walk) e)
  have path : TransGen (E 2) x y := (show i = 2 by omega) ▸ walk
  have ne : y ≠ x := fun h => irr (h ▸ path)
  have interior {v : V} (a : TransGen (E 2) x v) (b : TransGen (E 2) v y) :
      E 1 y v ∨ E 1 v x := by
    have vx : v ≠ x := fun h => irr (h ▸ a)
    have vy : v ≠ y := fun h => irr (h ▸ b)
    obtain ⟨j,p⟩ := (hit y v vy).mpr (by rwa [pred])
    obtain ⟨k,q⟩ := (hit v x vx.symm).mpr
      (fun h => vy (gf.injective (h.symm.trans pred.symm)))
    by_contra n
    have j1 : j ≠ 1 := fun h => n (.inl (direct (h ▸ p)))
    have k1 : k ≠ 1 := fun h => n (.inr (direct (h ▸ q)))
    have j2 : j ≠ 2 := fun h => irr (b.trans (h ▸ p))
    have k2 : k ≠ 2 := fun h => irr (a.trans (h ▸ q))
    have j0 : j = 0 := by omega
    have k0 : k = 0 := by omega
    subst j k
    exact irr ((p.trans q).tail e)
  obtain ⟨r,s,b,h,l,yr,ns⟩ := crossing (P := fun t => t = x ∨ E 1 y t)
    path (.inl rfl) (by rintro (eq|a); exact ne eq; exact opp a a)
  have rb : E 1 y r := by
    rcases yr with eq|a
    · subst r
      by_cases sy : s = y
      · subst s
        exact (show (2 : Fin 3) ≠ 0 by decide) (one h e) |>.elim
      have sx := (interior (.single h) (pos_path l sy)).resolve_left
        (fun a => ns (.inr a))
      exact (opp h sx).elim
    exact a
  have sy : s ≠ y := fun eq => opp rb (eq ▸ h)
  have sx := (interior (.tail' b h) (pos_path l sy)).resolve_left (fun a => ns (.inr a))
  exact ban e h (.inr rb) (.inr sx)

/-- The deletion test suffices. Orbit minimality of the starting tournament is not needed. -/
private lemma no_minimal [Fintype V] [Nonempty V]
    (irr : ∀ ⦃i u⦄, ¬ TransGen (E i) u u)
    (one : ∀ ⦃i j u v⦄, E i u v → E j u v → i = j)
    (opp : ∀ ⦃i j u v⦄, E i u v → E j v u → False)
    (total : ∀ ⦃u v⦄, u ≠ v → (∃ i, E i u v) ∨ ∃ i, E i v u)
    (direct : ∀ ⦃u v⦄, TransGen (E 1) u v → E 1 u v)
    (ban : ∀ ⦃x y r s⦄, E 0 x y → E 2 r s → (y = r ∨ E 1 y r) → (s = x ∨ E 1 s x) → False)
    (bad : ∀ v, ∃ w, w ≠ v ∧ ¬ ∃ i, TransGen (E i) v w)
    (del : ∀ w, ∃ v, v ≠ w ∧ ∀ t, t ≠ w → t ≠ v → ∃ i, TransGen (E i) v t) :
    False := by
  classical
  choose f miss using bad
  have su : Function.Surjective f := by
    intro w
    obtain ⟨v,_,h⟩ := del w
    exact ⟨v,Classical.byContradiction fun e => (miss v).2 (h _ e (miss v).1)⟩
  have inj := Finite.injective_iff_surjective.mpr su
  let g := Function.surjInv su
  have fg : Function.LeftInverse f g := Function.rightInverse_surjInv su
  have gf : Function.LeftInverse g f := fun v => inj (fg _)
  have step (v) : ∃ i, E i (f v) v := (total (miss v).1).resolve_right
    (by rintro ⟨i,e⟩; exact (miss v).2 ⟨i,.single e⟩)
  have hit (u v) (vu : v ≠ u) :
      (∃ i, TransGen (E i) u v) ↔ v ≠ f u := by
    refine ⟨fun h eq => (miss u).2 (eq ▸ h),fun ne => ?_⟩
    obtain ⟨r,_,h⟩ := del (f u)
    have eq : f r = f u := Classical.byContradiction fun e => (miss r).2 (h _ e (miss r).1)
    have ru := inj eq
    subst r
    exact h _ ne vu
  have reverse (u v) (uv : u ≠ v) :
      (∃ i, TransGen (E i) u v) ↔ u ≠ g v := by
    rw [hit u v uv.symm]
    exact ⟨fun h e => h (by rw [e,fg]), fun h e => h (by rw [e,gf])⟩
  have two (v) : g (g v) ≠ v := by
    intro eq
    obtain ⟨i,p⟩ := step (g v)
    obtain ⟨j,q⟩ := step (g (g v))
    rw [fg] at p
    rw [fg,eq] at q
    exact opp p q
  obtain ⟨u,src,h⟩ := source_step (fun i => TransGen (E i)) g
    (fun {_ _ _ _} a b => a.trans b) irr fg.injective two reverse 0
  obtain ⟨i,b⟩ := step (g u)
  rw [fg] at b
  have out : E 0 u (g u) := h.2 (.single b) ▸ b
  obtain ⟨j,a⟩ := step u
  have ja : j = 0 := by
    by_contra ne
    obtain ⟨t,_,p⟩ := at_change fg gf (fun v => (miss v).1) hit irr one opp total
      (fun {_ _ _ _ _ _} => no_rain ban) a out ne
    exact src _ p
  have ax : E 0 (f u) u := ja ▸ a
  exact src (f u) ⟨.single ax,fun {_} p =>
    Classical.byContradiction fun e => no_double gf hit irr one opp direct ban ax rfl p e⟩

/-- Saturated colour 1 and strictness in all colours. The induction is
    over the auxiliary tournament, with no mark assumed or carried along. -/
private lemma saturated (n : ℕ) :
    ∀ (V : Type) [Fintype V] [Nonempty V] (E : Fin 3 → V → V → Prop),
    Fintype.card V = n →
    (∀ ⦃i u⦄, ¬ TransGen (E i) u u) →
    (∀ ⦃i j u v⦄, E i u v → E j u v → i = j) →
    (∀ ⦃i j u v⦄, E i u v → E j v u → False) →
    (∀ ⦃u v⦄, u ≠ v → (∃ i, E i u v) ∨ ∃ i, E i v u) →
    (∀ ⦃u v⦄, TransGen (E 1) u v → E 1 u v) →
    (∀ ⦃x y r s⦄, E 0 x y → E 2 r s → (y = r ∨ E 1 y r) → (s = x ∨ E 1 s x) → False) →
    ∃ v, ∀ t, t ≠ v → ∃ i, TransGen (E i) v t := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V inst ne E card irr one opp total direct ban
    by_contra h
    have bad (v) : ∃ w, w ≠ v ∧ ¬ ∃ i, TransGen (E i) v w := by
      by_contra nob
      exact h ⟨v,fun w e => Classical.byContradiction fun b => nob ⟨w,e,b⟩⟩
    apply no_minimal irr one opp total direct ban bad
    intro w
    let S := {v : V // v ≠ w}
    obtain ⟨t,tw,_⟩ := bad w
    let _ : Nonempty S := ⟨t,tw⟩
    let D := fun (i : Fin 3) (x y : S) => E i x.val y.val
    have lt : Fintype.card S < n :=
      card ▸ Fintype.card_subtype_lt (p := fun v => v ≠ w) (x := w) (fun e => e rfl)
    have lift {i u v} (p : TransGen (D i) u v) : TransGen (E i) u.val v.val :=
      TransGen.lift (p := E i) (fun x : S => x.val) (fun _ _ h => h) _ _ p
    obtain ⟨v,p⟩ := ih _ lt S D rfl
      (fun {_ _} h => irr (lift h))
      (fun {_ _ _ _} h l => one h l)
      (fun {_ _ _ _} h l => opp h l)
      (fun {_ _} h => total (fun e => h (Subtype.ext e)))
      (fun {_ _} h => direct (lift h))
      (fun {_ _ _ _} h l a b => ban h l (a.imp_left (congrArg Subtype.val))
        (b.imp_left (congrArg Subtype.val)))
    refine ⟨v.val,v.property,?_⟩
    intro r rw rv
    obtain ⟨i,path⟩ := p ⟨r,rw⟩ (fun e => rv (congrArg Subtype.val e))
    exact ⟨i,lift path⟩

/-- Turn compatible directions on the incomparable pairs into a tournament.
    A direct arc from the order P gets colour 1. -/
private lemma complete [Fintype V] [Nonempty V]
    {A K P : V → V → Prop}
    (ta : ∀ ⦃x y z⦄, A x y → A y z → A x z) (ia : ∀ x, ¬ A x x)
    (tk : ∀ ⦃x y z⦄, K x y → K y z → K x z) (ik : ∀ x, ¬ K x x)
    (tp : ∀ ⦃x y z⦄, P x y → P y z → P x z) (ip : ∀ x, ¬ P x x)
    (miss : ∀ x, ∃ y, y ≠ x ∧ ¬ A x y ∧ ¬ K x y ∧ ¬ P x y)
    (D H : V → V → Prop)
    (sub : ∀ ⦃x y⦄, D x y → A x y ∧ ¬ P x y ∧ ¬ P y x)
    (sub' : ∀ ⦃x y⦄, H x y → K x y ∧ ¬ P x y ∧ ¬ P y x)
    (cover : ∀ ⦃x y⦄, x ≠ y → ¬ P x y → ¬ P y x → D x y ∨ H x y ∨ D y x ∨ H y x)
    (ban : ∀ ⦃x y r s⦄, D x y → H r s → (y = r ∨ P y r) → (s = x ∨ P s x) → False) :
    False := by
  let E := fun (i : Fin 3) x y =>
    (i = 0 ∧ D x y) ∨ (i = 1 ∧ P x y) ∨ (i = 2 ∧ H x y ∧ ¬ D x y)
  have ea {x y} (h : E 0 x y) : D x y := by
    rcases h with ⟨_,h⟩|⟨e,_⟩|⟨e,_⟩
    · exact h
    · contradiction
    contradiction
  have eb {x y} (h : E 1 x y) : P x y := by
    rcases h with ⟨e,_⟩|⟨_,h⟩|⟨e,_⟩
    · contradiction
    · exact h
    contradiction
  have ek {x y} (h : E 2 x y) : H x y := by
    rcases h with ⟨e,_⟩|⟨e,_⟩|⟨_,h,_⟩
    · contradiction
    · contradiction
    exact h
  have ra {x y} : TransGen (E 0) x y → A x y :=
    collect ta fun {_ _} h => (sub (ea h)).1
  have rb {x y} : TransGen (E 1) x y → P x y :=
    collect tp fun {_ _} h => eb h
  have rk {x y} : TransGen (E 2) x y → K x y :=
    collect tk fun {_ _} h => (sub' (ek h)).1
  have three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have irr : ∀ ⦃i u⦄, ¬ TransGen (E i) u u := by
    intro i u r
    rcases three i with rfl|rfl|rfl
    · exact ia _ (ra r)
    · exact ip _ (rb r)
    exact ik _ (rk r)
  have one : ∀ ⦃i j u v⦄, E i u v → E j u v → i = j := by
    rintro i j u v (⟨rfl,a⟩|⟨rfl,a⟩|⟨rfl,a,n⟩) (⟨rfl,b⟩|⟨rfl,b⟩|⟨rfl,b,m⟩)
    · rfl
    · exact ((sub a).2.1 b).elim
    · exact (m a).elim
    · exact ((sub b).2.1 a).elim
    · rfl
    · exact ((sub' b).2.1 a).elim
    · exact (n b).elim
    · exact ((sub' a).2.1 b).elim
    rfl
  have opp : ∀ ⦃i j u v⦄, E i u v → E j v u → False := by
    rintro i j u v (⟨_,a⟩|⟨_,a⟩|⟨_,a,_⟩) (⟨_,b⟩|⟨_,b⟩|⟨_,b,_⟩)
    · exact ia _ (ta (sub a).1 (sub b).1)
    · exact (sub a).2.2 b
    · exact ban a b (.inl rfl) (.inl rfl)
    · exact (sub b).2.2 a
    · exact ip _ (tp a b)
    · exact (sub' b).2.2 a
    · exact ban b a (.inl rfl) (.inl rfl)
    · exact (sub' a).2.2 b
    exact ik _ (tk (sub' a).1 (sub' b).1)
  have yes {u v} (h : H u v) : ∃ i, E i u v := by
    by_cases d : D u v
    · exact ⟨0,.inl ⟨rfl,d⟩⟩
    exact ⟨2,.inr (.inr ⟨rfl,h,d⟩)⟩
  have total : ∀ ⦃u v⦄, u ≠ v → (∃ i, E i u v) ∨ ∃ i, E i v u := by
    intro u v uv
    by_cases b : P u v
    · exact .inl ⟨1,.inr (.inl ⟨rfl,b⟩)⟩
    by_cases c : P v u
    · exact .inr ⟨1,.inr (.inl ⟨rfl,c⟩)⟩
    rcases cover uv b c with a|h|a|h
    · exact .inl ⟨0,.inl ⟨rfl,a⟩⟩
    · exact .inl (yes h)
    · exact .inr ⟨0,.inl ⟨rfl,a⟩⟩
    exact .inr (yes h)
  obtain ⟨v,h⟩ := saturated _ V E rfl irr one opp total
    (fun {_ _} r => .inr (.inl ⟨rfl,rb r⟩)) (fun {_ _ _ _} a k b c =>
      ban (ea a) (ek k) (b.imp_right eb) (c.imp_right eb))
  obtain ⟨u,ne,na,nk,nb⟩ := miss v
  obtain ⟨i,p⟩ := h u ne
  rcases three i with rfl|rfl|rfl
  · exact na (ra p)
  · exact nb (rb p)
  exact nk (rk p)

/-- The abstract crossing theorem. C assigns one of the two labels
    to each required pair. The conflicting pair may depend on C. -/
private lemma orders [Fintype V] [Nonempty V]
    {A K P : V → V → Prop}
    (ta : ∀ ⦃x y z⦄, A x y → A y z → A x z) (ia : ∀ x, ¬ A x x)
    (tk : ∀ ⦃x y z⦄, K x y → K y z → K x z) (ik : ∀ x, ¬ K x x)
    (tp : ∀ ⦃x y z⦄, P x y → P y z → P x z) (ip : ∀ x, ¬ P x x)
    (miss : ∀ x, ∃ y, y ≠ x ∧ ¬ A x y ∧ ¬ K x y ∧ ¬ P x y)
    (cov : ∀ ⦃x y⦄, x ≠ y → ¬ P x y → ¬ P y x → A x y ∨ K x y ∨ A y x ∨ K y x)
    (C : V → V → Prop) :
    let M := fun x y => x ≠ y ∧ ¬ P x y ∧ ¬ P y x ∧ ¬ A y x ∧ ¬ K y x
    (∀ ⦃x y⦄, M x y → (C x y → A x y) ∧ (¬ C x y → K x y)) →
    ∃ x y r s, M x y ∧ C x y ∧ M r s ∧ ¬ C r s ∧
      (y = r ∨ P y r) ∧ (s = x ∨ P s x) := by
  intro M label
  by_contra deny
  let L := fun x y => x = y ∨ P x y
  have tr {x y z} (a : L x y) (b : L y z) : L x z := by
    rcases a with rfl|a
    · exact b
    rcases b with rfl|b
    · exact .inr a
    exact .inr (tp a b)
  let U := fun x y => ∃ a b, M a b ∧ C a b ∧ L x a ∧ L b y
  have extend {x y r s} (h : U x y) (b : L y r) (a : L s x) : U s r := by
    obtain ⟨u,v,m,c,l,n⟩ := h
    exact ⟨u,v,m,c,tr a l,tr n b⟩
  let D := fun x y => A x y ∧ ¬ P x y ∧ ¬ P y x ∧ U x y
  let H := fun x y => K x y ∧ ¬ P x y ∧ ¬ P y x ∧ ¬ U y x
  apply complete ta ia tk ik tp ip miss D H
    (fun {_ _} h => ⟨h.1,h.2.1,h.2.2.1⟩)
    (fun {_ _} h => ⟨h.1,h.2.1,h.2.2.1⟩)
  · have useOne {x y} (xy : x ≠ y) (f : ¬ P x y) (b : ¬ P y x)
        (ok : A x y ∨ K x y) : D x y ∨ H x y ∨ D y x ∨ H y x := by
      by_cases m : M x y
      · by_cases c : C x y
        · exact .inl ⟨(label m).1 c,f,b,x,y,m,c,.inl rfl,.inl rfl⟩
        refine .inr (.inl ⟨(label m).2 c,f,b,?_⟩)
        rintro ⟨a,z,h,l,g,j⟩
        exact deny ⟨a,z,x,y,h,l,m,c,j,g⟩
      rcases ok with a|k
      · have ky : K y x := Classical.byContradiction fun n =>
          m ⟨xy,f,b,fun d => ia _ (ta a d),n⟩
        by_cases t : U x y
        · exact .inl ⟨a,f,b,t⟩
        exact .inr (.inr (.inr ⟨ky,b,f,t⟩))
      have ay : A y x := Classical.byContradiction fun n =>
        m ⟨xy,f,b,n,fun d => ik _ (tk k d)⟩
      by_cases t : U y x
      · exact .inr (.inr (.inl ⟨ay,b,f,t⟩))
      exact .inr (.inl ⟨k,f,b,t⟩)
    intro x y xy f b
    rcases cov xy f b with a|k|h
    · exact useOne xy f b (.inl a)
    · exact useOne xy f b (.inr k)
    rcases useOne xy.symm b f h with a|k|r|s
    · exact .inr (.inr (.inl a))
    · exact .inr (.inr (.inr k))
    · exact .inl r
    exact .inr (.inl s)
  intro x y r s d h b a
  exact h.2.2.2 (extend d.2.2.2 b a)

/-- Between two steps, put the two paths of exclusive reaches across
    opposite ends. They may have length zero at coincidence. An arrow
    of L goes from a step admitting a to one admitting k. -/
private lemma step_chain [Fintype V] [Nonempty V]
    {R : Fin 3 → V → V → Prop}
    (tr : ∀ ⦃i x y z⦄, R i x y → R i y z → R i x z)
    (irr : ∀ ⦃i x⦄, ¬ R i x x)
    (ne : ∀ v, f v ≠ v) (two : ∀ v, f (f v) ≠ v)
    (fg : Function.LeftInverse f g) (gf : Function.LeftInverse g f)
    (hit : ∀ u v, v ≠ u → ((∃ i, R i u v) ↔ v ≠ f u))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k) :
    let F := fun i x y => R i x y ∧ ∀ ⦃j⦄, R j x y → j = i
    let L := fun x y => R a x (g x) ∧ R k y (g y) ∧
      ReflTransGen (F b) (g x) y ∧ ReflTransGen (F b) (g y) x
    ∃ u v, F a u (g u) ∧ F k v (g v) ∧ TransGen L u v := by
  classical
  intro F L
  let P := TransGen (F b)
  have sub {x y} (h : P x y) : R b x y :=
    collect (R := R b) (F := F b) (u := x) (v := y) (fun {_ _ _} p q => tr p q) (fun {_ _} p => p.1) h
  have tp : ∀ ⦃x y z⦄, P x y → P y z → P x z := fun {_ _ _} p q => p.trans q
  have ip (x) : ¬ P x x := fun p => irr (sub p)
  have miss {x i} (h : R i x (f x)) : False :=
    ((hit x _ (ne x)).mp ⟨i,h⟩) rfl
  have block (x) : ¬ R b (g x) x := fun h =>
    miss (x := g x) (i := b) (by rwa [fg])
  have bad (x) : ∃ y, y ≠ x ∧ ¬ R a x y ∧ ¬ R k x y ∧ ¬ P x y :=
    ⟨f x,ne x,fun h => miss h,fun h => miss h,fun h => miss (sub h)⟩
  have cover {x y} (ex : ∃ i, R i x y) (np : ¬ P x y) : R a x y ∨ R k x y := by
    by_contra no
    have eq {i} (r : R i x y) : i = b :=
      third ak ab bk.symm (fun h => no (.inl (h ▸ r))) (fun h => no (.inr (h ▸ r)))
    obtain ⟨i,r⟩ := ex
    exact np (.single ⟨eq r ▸ r,fun {_} => eq⟩)
  have nc {x y} (xy : x ≠ y) (np : ¬ P x y) (nq : ¬ P y x) :
      R a x y ∨ R k x y ∨ R a y x ∨ R k y x := by
    by_cases n : y = f x
    · have n' : x ≠ f y := fun e => two x (by rw [← n,← e])
      exact .inr (.inr (cover ((hit _ _ xy).mpr n') nq))
    exact (cover ((hit _ _ xy.symm).mpr n) np).imp_right Or.inl
  let M := fun x y => x ≠ y ∧ ¬ P x y ∧ ¬ P y x ∧ ¬ R a y x ∧ ¬ R k y x
  have step {x y} (m : M x y) : y = g x := by
    have no : ¬ ∃ i, R i y x := by
      intro e
      rcases cover e m.2.2.1 with h|h
      · exact m.2.2.2.1 h
      exact m.2.2.2.2 h
    have e : x = f y := Classical.byContradiction fun h => no ((hit _ _ m.1).mpr h)
    exact by rw [show x = f y from e,gf]
  have nd {x y} (a : ReflTransGen (F b) (g x) y)
      (c : ReflTransGen (F b) (g y) x) (r : R b x (g x)) : False := by
    have first : R b x y := by
      rcases reflTransGen_iff_eq_or_transGen.mp a with h|h
      · exact h ▸ r
      exact tr r (sub h)
    apply block y
    rcases reflTransGen_iff_eq_or_transGen.mp c with h|h
    · rwa [← h]
    exact tr (sub h) first
  by_contra no
  let D := fun x => ¬ R k x (g x) ∨ ∃ u, F a u (g u) ∧ TransGen L u x
  have labels : ∀ ⦃x y⦄, M x y → (D x → R a x y) ∧ (¬ D x → R k x y) := by
    intro x y m
    have st := step m
    subst y
    have both := nc m.1 m.2.1 m.2.2.1
    constructor
    · rintro (n|⟨u,p,q⟩)
      · exact both.resolve_right (by
          rintro (e|e|e)
          · exact n e
          · exact m.2.2.2.1 e
          exact m.2.2.2.2 e)
      obtain ⟨z,_,_,h,b1,b2⟩ := TransGen.tail'_iff.mp q
      by_contra n
      exact no ⟨u,x,p,⟨h,fun {i} r => third ab ak bk (fun e => n (e ▸ r))
        (fun e => nd b2 b1 (e ▸ r))⟩,q⟩
    exact fun h => Classical.byContradiction fun n => h (.inl n)
  obtain ⟨x,y,r,s,m,d,l,h,left,right⟩ :=
    orders (A := R a) (K := R k) (P := P) (fun {_ _ _} p q => tr p q)
      (fun _ h => irr h) (fun {_ _ _} p q => tr p q) (fun _ h => irr h) tp ip bad
      (fun {_ _} => nc) (fun x _ => D x) labels
  have ex := step m
  have er := step l
  subst y s
  have l1 : ReflTransGen (F b) (g x) r := reflTransGen_iff_eq_or_transGen.mpr (left.imp_left Eq.symm)
  have l2 : ReflTransGen (F b) (g r) x := reflTransGen_iff_eq_or_transGen.mpr (right.imp_left Eq.symm)
  have ax := (labels m).1 d
  have z : L x r := ⟨ax,(labels l).2 h,l1,l2⟩
  apply h
  right
  rcases d with n|⟨u,p,q⟩
  · exact ⟨x,⟨ax,fun {i} p => third bk ab.symm ak.symm
      (fun e => nd l1 l2 (e ▸ p)) (fun e => n (e ▸ p))⟩,.single z⟩
  exact ⟨u,p,q.tail z⟩

/-- The actual-arc version uses only B-arcs on spanning steps or
    exclusive B-arcs to connect the two non-B arcs. -/
private lemma real_cycle [Fintype V] [Nonempty V]
    (E : Fin 3 → V → V → Prop)
    (ne : ∀ u, f u ≠ u)
    (hit : ∀ u v, v ≠ u → ((∃ i, TransGen (E i) u v) ↔ v ≠ f u))
    (irr : ∀ ⦃i v⦄, ¬ TransGen (E i) v v)
    (total : ∀ ⦃u v⦄, u ≠ v → (∃ i, E i u v) ∨ ∃ i, E i v u)
    (nr : ∀ ⦃u v w i j k⦄, E i u v → E j v w → E k w u → i ≠ j → j ≠ k → i = k)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k) :
    let R := fun i => TransGen (E i)
    let J := fun x y => E b x y ∧ (f y = x ∨ ∀ ⦃j⦄, R j x y → j = b)
    let M := fun x y => x ≠ y ∧ ¬ TransGen J x y ∧ ¬ TransGen J y x ∧ ¬ R a y x ∧ ¬ R k y x
    ∃ x y r s, M x y ∧ E a x y ∧ M r s ∧ E k r s ∧
      ReflTransGen J y r ∧ ReflTransGen J s x ∧
      (y = r → ¬ E b s x) ∧ (s = x → ¬ E b y r) := by
  intro R J M
  let P := TransGen J
  have sub {x y} (p : P x y) : R b x y :=
    collect (R := R b) (F := J) (u := x) (v := y) (fun {_ _ _} p q => TransGen.trans p q)
      (fun {_ _} h => .single h.1) p
  have tp : ∀ ⦃x y z⦄, P x y → P y z → P x z := fun {_ _ _} p q => p.trans q
  have ip (x) : ¬ P x x := fun h => irr (sub h)
  have miss {x i} (p : R i x (f x)) : False := ((hit _ _ (ne x)).mp ⟨i,p⟩) rfl
  have bad (x) : ∃ y, y ≠ x ∧ ¬ R a x y ∧ ¬ R k x y ∧ ¬ P x y :=
    ⟨f x,ne x,fun h => miss h,fun h => miss h,fun h => miss (sub h)⟩
  have pure {x y} (p : ¬ R a x y) (q : ¬ R k x y)
      {i} (h : R i x y) : i = b :=
    third ak ab bk.symm (fun e => p (e ▸ h)) (fun e => q (e ▸ h))
  have full {x y} (e : ∃ i, E i x y) (n : ¬ P x y) : R a x y ∨ R k x y := by
    by_contra no
    obtain ⟨i,h⟩ := e
    have eq {j} (t : R j x y) : j = b :=
      pure (fun p => no (.inl p)) (fun p => no (.inr p)) t
    exact n (.single ⟨eq (.single h) ▸ h,.inr (fun {_} => eq)⟩)
  have cov {x y} (xy : x ≠ y) (p : ¬ P x y) (q : ¬ P y x) :
      R a x y ∨ R k x y ∨ R a y x ∨ R k y x := by
    rcases total xy with e|e
    · exact (full e p).imp_right Or.inl
    exact .inr (.inr (full e q))
  have real {x y} (m : M x y) : E a x y ∨ E k x y := by
    rcases total m.1 with ⟨i,e⟩|e
    · rcases cols ab ak bk i with rfl|rfl|rfl
      · exact .inl e
      · exfalso
        by_cases eq : f y = x
        · exact m.2.1 (.single ⟨e,.inl eq⟩)
        obtain ⟨j,q⟩ := (hit _ _ m.1).mpr (Ne.symm eq)
        have jb := pure m.2.2.2.1 m.2.2.2.2 q
        exact irr (TransGen.head e (jb ▸ q))
      exact .inr e
    rcases full e m.2.2.1 with p|p
    · exact (m.2.2.2.1 p).elim
    exact (m.2.2.2.2 p).elim
  have labels : ∀ ⦃x y⦄, M x y → (E a x y → R a x y) ∧ (¬ E a x y → R k x y) :=
    fun {_ _} m => ⟨fun h => .single h, fun n => .single ((real m).resolve_left n)⟩
  obtain ⟨x,y,r,s,m,d,l,h,left,right⟩ :=
    orders (A := R a) (K := R k) (P := P) (fun {_ _ _} p q => p.trans q)
      (fun _ p => irr p) (fun {_ _ _} p q => p.trans q) (fun _ p => irr p) tp ip bad
      (fun {_ _} => cov) (E a) labels
  have kr := (real l).resolve_left h
  refine ⟨x,y,r,s,m,d,l,kr,reflTransGen_iff_eq_or_transGen.mpr (left.imp_left Eq.symm),
    reflTransGen_iff_eq_or_transGen.mpr (right.imp_left Eq.symm),?_,?_⟩
  · rintro rfl e
    exact ab (nr d kr e ak bk.symm)
  rintro rfl e
  exact ak (nr d e kr ab bk)

/-- Two increases across one threshold force two decreases across it
    because the predecessor map is a permutation. -/
private lemma thresholds [Fintype V] (bij : Function.Bijective f) (X : V → ℕ)
    (ys : y ≠ s) {d : ℕ}
    (a : X (f y) ≤ d) (b : d < X y) (c : X (f s) ≤ d) (e : d < X s) :
    ∃ u v, u ≠ v ∧ X u ≤ d ∧ d < X (f u) ∧ X v ≤ d ∧ d < X (f v) := by
  classical
  let L := Finset.univ.filter (fun x => d < X x)
  let R := Finset.univ.filter (fun x => d < X (f x))
  have h (u) : u ∈ L ↔ d < X u := by simp [L]
  have k (u) : u ∈ R ↔ d < X (f u) := by simp [R]
  have eq : R.card = L.card := by
    apply Finset.card_bij (fun i _ => f i)
    · exact fun i p => (h _).mpr ((k i).mp p)
    · exact fun _ _ _ _ t => bij.1 t
    intro t l
    obtain ⟨u,rfl⟩ := bij.2 t
    exact ⟨u,(k _).mpr ((h _).mp l),rfl⟩
  have good (u) : u ∈ L \ R ↔ d < X u ∧ X (f u) ≤ d := by simp [h,k]
  have many : 1 < (L \ R).card := Finset.one_lt_card_iff.mpr
    ⟨y,s,(good _).mpr ⟨b,a⟩,(good _).mpr ⟨e,c⟩,ys⟩
  rw [Finset.card_sdiff_comm eq.symm] at many
  obtain ⟨u,v,p,q,n⟩ := Finset.one_lt_card_iff.mp many
  have high (x) : x ∈ R \ L ↔ d < X (f x) ∧ X x ≤ d := by simp [h,k]
  exact ⟨u,v,n,((high _).mp p).2,((high _).mp p).1,
    ((high _).mp q).2,((high _).mp q).1⟩

private lemma twelve [Fintype V] (δ : V → Fin 3)
    (many : ∀ i, ∃ u v s t, δ u = i ∧ δ v = i ∧ δ s = i ∧ δ t = i ∧
      u ≠ v ∧ u ≠ s ∧ u ≠ t ∧ v ≠ s ∧ v ≠ t ∧ s ≠ t) :
    12 ≤ Fintype.card V := by
  choose u v s t h using many
  let e := fun (p : Fin 3 × Fin 4) =>
    if p.2 = 0 then u p.1 else if p.2 = 1 then v p.1 else if p.2 = 2 then s p.1 else t p.1
  have key (p) : δ (e p) = p.1 := by
    obtain ⟨i,j⟩ := p
    obtain ⟨a,b,c,d,_⟩ := h i
    fin_cases j <;> first | exact a | exact b | exact c | exact d
  have inj : Function.Injective e := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have same : i = j := (key _).symm.trans ((congrArg δ eq).trans (key _))
    subst j
    obtain ⟨_,_,_,_,uv,us,ut,vs,vt,st⟩ := h i
    fin_cases x <;> fin_cases y
    all_goals first | rfl | exact (uv eq).elim | exact (uv eq.symm).elim |
      exact (us eq).elim | exact (us eq.symm).elim | exact (ut eq).elim |
      exact (ut eq.symm).elim | exact (vs eq).elim | exact (vs eq.symm).elim |
      exact (vt eq).elim | exact (vt eq.symm).elim | exact (st eq).elim | exact (st eq.symm).elim
  simpa using Fintype.card_le_of_injective e inj

private lemma lower [Fintype V] (R : Fin 3 → V → V → Prop)
    (f : V → V) (δ : V → Fin 3) (arc : ∀ v, R (δ v) (f v) v)
    (many : ∀ i, ∃ s t, s ≠ t ∧ δ s = i ∧ δ t = i ∧
      (∃ j, j ≠ i ∧ R j (f s) s) ∧ ∃ j, j ≠ i ∧ R j (f t) t)
    (pair : ∀ i, ∃ u v, u ≠ v ∧ (∀ ⦃j⦄, R j (f u) u → j = i) ∧
      ∀ ⦃j⦄, R j (f v) v → j = i) : 12 ≤ Fintype.card V := by
  apply twelve δ
  intro i
  obtain ⟨u,v,uv,a,b⟩ := pair i
  obtain ⟨s,t,st,ds,dt,⟨j,jn,js⟩,l,ln,lt⟩ := many i
  refine ⟨u,v,s,t,a (arc u),b (arc v),ds,dt,uv,?_,?_,?_,?_,st⟩
  · rintro rfl
    exact jn (a js)
  · rintro rfl
    exact ln (a lt)
  · rintro rfl
    exact jn (b js)
  rintro rfl
  exact ln (b lt)

/-- On every alternate path for a doubled step, find a link which
    also admits the step colour. The optional endpoints cover the first
    and last link. D may be any subrelation of the actual second colour. -/
private lemma subpath
    (E : Fin 3 → V → V → Prop)
    (inj : Function.Injective f) (ne : ∀ u, f u ≠ u)
    (hit : ∀ u v, v ≠ u → ((∃ i, TransGen (E i) u v) ↔ v ≠ f u))
    (irr : ∀ ⦃i v⦄, ¬ TransGen (E i) v v)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (xy : E a x y) (fy : f y = x)
    {D : V → V → Prop} (sub : ∀ ⦃u v⦄, D u v → E b u v) (p : TransGen D x y) :
    let R := fun i => TransGen (E i)
    ∃ r s, ReflTransGen D x r ∧ D r s ∧ ReflTransGen D s y ∧ E b r s ∧ R a r s ∧
      (r = x ∨ R a r x ∧ R b x r ∧ R k y r) ∧
      (s = y ∨ R a y s ∧ R b s y ∧ R k s x) := by
  intro R
  have ext {u v} (p : TransGen D u v) : R b u v :=
    collect (R := R b) (F := D) (fun {_ _ _} a b => a.trans b) (fun {_ _} h => .single (sub h)) p
  have back {i} (h : R i y x) : False := ((hit _ _ (show x ≠ y from fy ▸ ne y)).mp ⟨i,h⟩) fy.symm
  have every {t : V} (a' : R b x t) (b' : R b t y) :
      (R a t x ∧ R k y t) ∨ (R a y t ∧ R k t x) := by
    have xt : x ≠ t := fun e => irr (e ▸ a')
    have ty : t ≠ y := fun e => irr (e ▸ b')
    obtain ⟨i,r⟩ := (hit t x xt).mpr (fun h => ty (inj (h.symm.trans fy.symm)))
    obtain ⟨j,s⟩ := (hit y t ty).mpr (fun h => xt (fy.symm.trans h.symm))
    have ib : i ≠ b := fun e => irr (a'.trans (e ▸ r))
    have jb : j ≠ b := fun e => irr (b'.trans (e ▸ s))
    by_cases ia : i = a
    · have ja : j ≠ a := fun e => irr (((show R a y t from e ▸ s).trans (ia ▸ r)).tail xy)
      exact .inl ⟨ia ▸ r,third ab ak bk ja jb ▸ s⟩
    have kx : R k t x := third ab ak bk ia ib ▸ r
    have jk : j ≠ k := fun e => back ((show R k y t from e ▸ s).trans kx)
    exact .inr ⟨third bk ab.symm ak.symm jb jk ▸ s,kx⟩
  obtain ⟨r,s,l,d,q,h,n⟩ := crossing (P := fun t => t = x ∨ R a t x) p
    (.inl rfl) (by rintro (rfl|e); exact irr (TransGen.single xy); exact back e)
  have left : r = x ∨ R a r x ∧ R b x r ∧ R k y r := by
    by_cases e : r = x
    · exact .inl e
    have br := ext ((reflTransGen_iff_eq_or_transGen.mp l).resolve_left e)
    have ar := h.resolve_left e
    rcases every br (ext (.head' d q)) with c|c
    · exact .inr ⟨ar,br,c.2⟩
    exact (back (c.1.trans ar)).elim
  have right : s = y ∨ R a y s ∧ R b s y ∧ R k s x := by
    by_cases e : s = y
    · exact .inl e
    have bs := ext ((reflTransGen_iff_eq_or_transGen.mp q).resolve_left (Ne.symm e))
    rcases every (ext (.tail' l d)) bs with c|c
    · exact (n (.inr c.1)).elim
    exact .inr ⟨c.1,bs,c.2⟩
  have ry : R a r y := by
    rcases left with h|h
    · subst r
      exact .single xy
    exact h.1.tail xy
  have rs : R a r s := by
    rcases right with e|h
    · exact e.symm ▸ ry
    exact ry.trans h.1
  exact ⟨r,s,l,d,q,sub d,rs,left,right⟩

/-- Six exclusive directions. Each of the other two corners admits
    both colours on the steps. -/
private lemma contacts {R : Fin 3 → V → V → Prop}
    (tr : ∀ ⦃i x y z⦄, R i x y → R i y z → R i x z)
    (irr : ∀ ⦃i v⦄, ¬ R i v v)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (ax : R a x y) (br : R b r s)
    (rx : R a r x) (xr : R b x r) (ys : R a y s) (sy : R b s y)
    (yr : R k y r) (sx : R k s x)
    (yx : ¬ R k y x) (sr : ¬ R k s r) :
    let F := fun i u v => u ≠ v ∧ R i u v ∧ ∀ ⦃j⦄, R j u v → j = i
    F a r x ∧ F b x r ∧ F a y s ∧ F b s y ∧ F k y r ∧ F k s x ∧
      R a x s ∧ R b x s ∧ R a r y ∧ R b r y := by
  intro F
  have ne {i x y} (h : R i x y) : x ≠ y := fun e => irr (e ▸ h)
  have xs := tr ax ys
  have bs := tr xr br
  have ry := tr rx ax
  have by' := tr br sy
  refine ⟨⟨ne rx,rx,?_⟩,⟨ne xr,xr,?_⟩,⟨ne ys,ys,?_⟩,⟨ne sy,sy,?_⟩,
    ⟨ne yr,yr,?_⟩,⟨ne sx,sx,?_⟩,xs,bs,ry,by'⟩
  · exact fun {_} h => third bk ab.symm ak.symm
      (fun e => irr (tr xr (e ▸ h))) (fun e => yx (tr yr (e ▸ h)))
  · exact fun {_} h => third ak ab bk.symm
      (fun e => irr (tr rx (e ▸ h))) (fun e => sr (tr sx (e ▸ h)))
  · exact fun {_} h => third bk ab.symm ak.symm
      (fun e => irr (tr sy (e ▸ h))) (fun e => yx (tr (e ▸ h) sx))
  · exact fun {_} h => third ak ab bk.symm
      (fun e => irr (tr ys (e ▸ h))) (fun e => sr (tr (e ▸ h) yr))
  · exact fun {_} h => third ab ak bk
      (fun e => irr (tr ry (e ▸ h))) (fun e => irr (tr by' (e ▸ h)))
  exact fun {_} h => third ab ak bk
    (fun e => irr (tr xs (e ▸ h))) (fun e => irr (tr bs (e ▸ h)))

/-- Both steps cross the same threshold upwards in each ranking.
    Two distinct pure steps of each colour must cross back. -/
private lemma down_pairs [Fintype V] {R : Fin 3 → V → V → Prop}
    (bij : Function.Bijective f) (ne : ∀ u, f u ≠ u)
    (step : ∀ u, ∃ j, R j (f u) u)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (fy : f y = x) (fs : f s = r)
    (ax : R a x y) (bx : R b x y) (ar : R a r s) (br : R b r s) :
    let F := fun i u v => u ≠ v ∧ R i u v ∧ ∀ ⦃j⦄, R j u v → j = i
    F a r x → F b x r → F a y s → F b s y → F k y r → F k s x →
    ∀ X : Fin 3 → V → ℕ, (∀ i u v, F i u v → X i v < X i u) →
    (∀ i u j, j ≠ i → R j (f u) u → X i (f u) < X i u) →
    ∀ i, ∃ d u v, u ≠ v ∧ F i (f u) u ∧ F i (f v) v ∧
      X i x ≤ d ∧ d < X i y ∧ X i r ≤ d ∧ d < X i s ∧
      X i u ≤ d ∧ d < X i (f u) ∧ X i v ≤ d ∧ d < X i (f v) := by
  intro F rx xr ys sy yr sx X down up i
  have above {u v} (fv : f v = u) (a' : R a u v) (b' : R b u v) :
      X i u < X i v := by
    subst u
    by_cases e : a = i
    · exact up _ _ _ (by exact fun h => ab (e.trans h.symm)) b'
    exact up _ _ _ e a'
  have xy := above fy ax bx
  have rs := above fs ar br
  have cross : X i x < X i s ∧ X i r < X i y := by
    rcases cols ab ak bk i with e|e|e
    · subst i
      exact ⟨(down _ _ _ rx).trans rs,rs.trans (down _ _ _ ys)⟩
    · subst i
      exact ⟨xy.trans (down _ _ _ sy),(down _ _ _ xr).trans xy⟩
    subst i
    exact ⟨down _ _ _ sx,down _ _ _ yr⟩
  let d := max (X i x) (X i r)
  have left : X i x ≤ d := le_max_left _ _
  have right : X i r ≤ d := le_max_right _ _
  have high := max_lt xy cross.2
  have high' := max_lt cross.1 rs
  obtain ⟨u,v,h,lu,hu,lv,hv⟩ :=
    thresholds bij (X i) ys.1 (d := d) (by rw [fy]; exact left) high (by rw [fs]; exact right) high'
  have pure {t} (l : X i t ≤ d) (h : d < X i (f t)) : F i (f t) t := by
    have eq {j} (p : R j (f t) t) : j = i :=
      Classical.byContradiction fun e => (up i t j e p).not_ge (l.trans h.le)
    obtain ⟨j,p⟩ := step t
    exact ⟨ne _,eq p ▸ p,fun {_} => eq⟩
  exact ⟨d,u,v,h,pure lu hu,pure lv hv,left,high,right,high',lu,hu,lv,hv⟩

/-- If there are no partners, every alternate path contains a doubled
    actual arc away from the steps. Its reverse is exclusive and indirect. -/
private lemma no_pair
    (E : Fin 3 → V → V → Prop)
    (inj : Function.Injective f) (ne : ∀ u, f u ≠ u)
    (hit : ∀ u v, v ≠ u → ((∃ i, TransGen (E i) u v) ↔ v ≠ f u))
    (irr : ∀ ⦃i v⦄, ¬ TransGen (E i) v v)
    (one : ∀ ⦃i j u v⦄, E i u v → E j u v → i = j)
    (opp : ∀ ⦃i j u v⦄, E i u v → E j v u → False) :
    let R := fun i => TransGen (E i)
    (∀ i j l x y r s, i ≠ j → i ≠ l → j ≠ l →
      E i x y → E j r s → f y = x → f s = r → R j x y → R i r s →
      R i r x → R j x r → R i y s → R j s y → R l y r → R l s x → False) →
    ∀ i j l x y, i ≠ j → i ≠ l → j ≠ l → E i x y → f y = x →
      ∀ D : V → V → Prop, (∀ ⦃u v⦄, D u v → E j u v) → TransGen D x y →
      ∃ r s, ReflTransGen D x r ∧ D r s ∧ ReflTransGen D s y ∧ E j r s ∧
        R i r s ∧ f s ≠ r ∧ (R l s r ∧ ∀ ⦃h⦄, R h s r → h = l) ∧
        (∃ t, R l s t ∧ R l t r) ∧
        (r = x ∨ R i r x ∧ R j x r ∧ R l y r) ∧
        (s = y ∨ R i y s ∧ R j s y ∧ R l s x) := by
  intro R no i j l x y ij il jl e fy D sub p
  have h : R j x y := collect (R := R j) (F := D)
    (fun {_ _ _} a b => a.trans b) (fun {_ _} q => .single (sub q)) p
  obtain ⟨r,s,a,d,b,c,rs,hr,hs⟩ := subpath E inj ne hit irr ij il jl e fy sub p
  have off : f s ≠ r := by
    intro eq
    have rx : r ≠ x := by
      intro q
      have y' := inj (eq.trans (q.trans fy.symm))
      exact ij (one e (show E j x y by rw [q,y'] at c; exact c))
    have sy : s ≠ y := fun q => rx (eq.symm.trans ((congrArg f q).trans fy))
    obtain ⟨ir,jr,lr⟩ := hr.resolve_left rx
    obtain ⟨is',js,ls⟩ := hs.resolve_left sy
    exact no i j l x y r s ij il jl e c fy eq h rs ir jr is' js lr ls
  have forced (t) (u : R t s r) : t = l :=
    third ij il jl (fun q => irr (rs.trans (q ▸ u))) (fun q => irr (TransGen.head c (q ▸ u)))
  have rn : r ≠ s := fun eq => irr (eq ▸ rs)
  obtain ⟨t,u⟩ := (hit _ _ rn).mpr (Ne.symm off)
  have back : R l s r := forced t u ▸ u
  obtain ⟨w,h1,h2⟩ := TransGen.head'_iff.mp back
  have rw' : r ≠ w := fun q => opp c (q.symm ▸ h1)
  exact ⟨r,s,a,d,b,c,rs,off,⟨back,fun {h} => forced h⟩,⟨w,.single h1,
    (reflTransGen_iff_eq_or_transGen.mp h2).resolve_left rw'⟩,hr,hs⟩

/-- Two partner steps, with four doubled directions, six exclusive
    directions and two downward crossings in each ranking. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → Fin 3)
    (f : V → V), let E := fun i u v => G.Adj u v ∧ c u v = i
    let R := fun i => TransGen (E i)
    let F := fun k u v => u ≠ v ∧ R k u v ∧ ∀ ⦃i⦄, R i u v → i = k
    IsTournament G →
    (∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a) →
    (∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ) →
    (∀ v, G.Adj (f v) v) →
    (∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v)) →
    ∀ z, let y := f z; let x := f y; let a := c x y; let b := c y z
    a ≠ b → G.Adj x z → ∀ k, k ≠ a → k ≠ b →
    ∀ w, E k z w → E k w x → E a y w ∨ E b w y →
    (∀ i u, ¬ R i u u) →
    ∀ g : V → V, (∀ v, f (g v) = v) → (∀ v, g (f v) = v) →
    let P := fun i u v => R i u v ∧ ∀ ⦃j⦄, R j u v → j = i
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      let L := fun u v => R i u (g u) ∧ R l v (g v) ∧
        ReflTransGen (P j) (g u) v ∧ ReflTransGen (P j) (g v) u
      ∃ u v, P i u (g u) ∧ P l v (g v) ∧ TransGen L u v) →
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      let J := fun u v => E j u v ∧ (f v = u ∨ ∀ ⦃m⦄, R m u v → m = j)
      let M := fun u v => u ≠ v ∧ ¬ TransGen J u v ∧ ¬ TransGen J v u ∧ ¬ R i v u ∧ ¬ R l v u
      ∃ p q r s, M p q ∧ E i p q ∧ M r s ∧ E l r s ∧
        ReflTransGen J q r ∧ ReflTransGen J s p ∧
        (q = r → ¬ E j s p) ∧ (s = p → ¬ E j q r)) →
    12 ≤ Fintype.card V →
    ∀ i j l p q r s, i ≠ j → i ≠ l → j ≠ l →
    E i p q → E j r s → f q = p → f s = r → R j p q → R i r s →
    F i r p → F j p r → F i q s → F j s q → F l q r → F l s p →
    R i p s → R j p s → R i r q → R j r q →
    ∀ X : Fin 3 → V → ℕ, (∀ h u v, F h u v → X h v < X h u) →
      (∀ h v m, m ≠ h → R m (f v) v → X h (f v) < X h v) →
      (∀ h, ∃ d u v, u ≠ v ∧ F h (f u) u ∧ F h (f v) v ∧
        X h p ≤ d ∧ d < X h q ∧ X h r ≤ d ∧ d < X h s ∧
        X h u ≤ d ∧ d < X h (f u) ∧ X h v ≤ d ∧ d < X h (f v)) → False

/-- No partners. Every alternate path for a doubled step has a doubled
    arc off the spanning steps with an indirect third-colour return. -/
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
    (∀ i u, ¬ R i u u) →
    9 ≤ Fintype.card V →
    ∀ g : V → V, (∀ v, f (g v) = v) → (∀ v, g (f v) = v) →
    let P := fun i u v => R i u v ∧ ∀ ⦃j⦄, R j u v → j = i
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      let L := fun u v => R i u (g u) ∧ R l v (g v) ∧
        ReflTransGen (P j) (g u) v ∧ ReflTransGen (P j) (g v) u
      ∃ u v, P i u (g u) ∧ P l v (g v) ∧ TransGen L u v) →
    (∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      let J := fun u v => E j u v ∧ (f v = u ∨ ∀ ⦃m⦄, R m u v → m = j)
      let M := fun u v => u ≠ v ∧ ¬ TransGen J u v ∧ ¬ TransGen J v u ∧ ¬ R i v u ∧ ¬ R l v u
      ∃ p q r s, M p q ∧ E i p q ∧ M r s ∧ E l r s ∧
        ReflTransGen J q r ∧ ReflTransGen J s p ∧
        (q = r → ¬ E j s p) ∧ (s = p → ¬ E j q r)) →
    (∀ i j l x y r s, i ≠ j → i ≠ l → j ≠ l →
      E i x y → E j r s → f y = x → f s = r → R j x y → R i r s →
      R i r x → R j x r → R i y s → R j s y → R l y r → R l s x → False) →
    (∀ i, ∃ j r s, i ≠ j ∧ E j r s ∧ f s ≠ r ∧ R i r s) →
    (∀ i j l x y, i ≠ j → i ≠ l → j ≠ l → E i x y → f y = x →
      ∀ D : V → V → Prop, (∀ ⦃u v⦄, D u v → E j u v) → TransGen D x y →
      ∃ r s, ReflTransGen D x r ∧ D r s ∧ ReflTransGen D s y ∧ E j r s ∧
        R i r s ∧ f s ≠ r ∧ P l s r ∧
        (∃ t, R l s t ∧ R l t r) ∧
        (r = x ∨ R i r x ∧ R j x r ∧ R l y r) ∧
        (s = y ∨ R i y s ∧ R j s y ∧ R l s x)) → False

theorem main : H1 → H2 → OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2_H2_R1.H3 := by
  classical
  intro h1 h2 V inst nv G c f
  dsimp only
  intro ht nr orb adj hit z change chord k ka kb w zw ck wx cl spoke incident dc locks
    strict ranks turns n9 ends
  let E := fun i u v => G.Adj u v ∧ c u v = i
  let R := fun i => TransGen (E i)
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
    have h := adj v
    rw [e] at h
    exact ht.1 _ h
  have two (v) : f (f v) ≠ v := by
    intro e
    have h := adj (f v)
    rw [e] at h
    exact (ht.2 _ _ (ne v)).mp (adj v) h
  have tr : ∀ ⦃i x y z⦄, R i x y → R i y z → R i x z := fun {_ _ _ _} p q => p.trans q
  have irr : ∀ ⦃i v⦄, ¬ R i v v := fun {i v} => strict i v
  have one : ∀ ⦃i j u v⦄, E i u v → E j u v → i = j :=
    fun {_ _ _ _} p q => p.2.symm.trans q.2
  have opp : ∀ ⦃i j u v⦄, E i u v → E j v u → False := by
    intro i j u v h d
    by_cases e : u = v
    · subst u
      exact ht.1 _ h.1
    exact (ht.2 _ _ e).mp h.1 d.1
  have total : ∀ ⦃u v⦄, u ≠ v → (∃ i, E i u v) ∨ ∃ i, E i v u := by
    intro u v e
    by_cases d : G.Adj v u
    · exact .inr ⟨_,d,rfl⟩
    exact .inl ⟨_,(ht.2 _ _ e).mpr d,rfl⟩
  have rain : ∀ ⦃u v w i j k⦄, E i u v → E j v w → E k w u → i ≠ j → j ≠ k → i = k := by
    rintro u v t i j l ⟨p,rfl⟩ ⟨q,rfl⟩ ⟨r,rfl⟩
    exact nr u v t p q r
  have chains (i j l : Fin 3) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :=
    step_chain tr irr ne two fg gf hit ij il jl
  have cycles (i j l : Fin 3) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :=
    real_cycle E ne hit irr total rain ij il jl
  by_cases no : ∀ i j l x y r s, i ≠ j → i ≠ l → j ≠ l →
      E i x y → E j r s → f y = x → f s = r → R j x y → R i r s →
      R i r x → R j x r → R i y s → R j s y → R l y r → R l s x → False
  · have off := no_pair E inj ne hit irr one opp no
    apply h2 V G c f ht nr orb adj hit z change chord k ka kb w ⟨zw,ck⟩ ⟨wx,cl⟩ spoke strict
      n9 g fg gf chains cycles no _ off
    intro i
    obtain ⟨u,v,s,t,j,m,_,_,_,_,_,_,_,d,_,ji,walk,_⟩ := ends i
    obtain ⟨l,il,jl⟩ : ∃ l : Fin 3, i ≠ l ∧ j ≠ l := by
      by_cases h : i ≠ 0 ∧ j ≠ 0
      · exact ⟨0,h⟩
      by_cases l : i ≠ 1 ∧ j ≠ 1
      · exact ⟨1,l⟩
      exact ⟨2,by omega⟩
    obtain ⟨r,h,_,_,_,e,ir,nh,_⟩ := off i j l (f u) u ji.symm il jl ⟨adj _,d⟩ rfl
      (E j) (fun {_ _} h => h) walk
    exact ⟨j,r,h,ji.symm,e,nh,ir⟩
  push Not at no
  obtain ⟨i,j,l,p,q,r,s,ij,il,jl,ep,er,fq,fs,bp,ar,rp,pr,qs,sq,qr,sp,_⟩ := no
  have ap : R i p q := .single ep
  have br : R j r s := .single er
  have miss {i x} (h : R i x (f x)) : False :=
    ((hit _ _ (ne x)).mp ⟨i,h⟩) rfl
  obtain ⟨a1,a2,a3,a4,a5,a6,ps,ps',rq,rq'⟩ :=
    contacts tr irr ij il jl ap br rp pr qs sq qr sp
      (fun h => miss (fq.symm ▸ h)) (fun h => miss (fs.symm ▸ h))
  have step (v) : R (c (f v) v) (f v) v := .single ⟨adj _,rfl⟩
  have drops := down_pairs (R := R) ⟨inj,onto⟩ ne (fun v => ⟨_,step v⟩)
    ij il jl fq fs ap bp ar br a1 a2 a3 a4 a5 a6
  obtain ⟨X,decr,incr⟩ := ranks
  apply h1 V G c f ht nr orb adj hit z change chord k ka kb w ⟨zw,ck⟩ ⟨wx,cl⟩ spoke strict
    g fg gf chains cycles _ i j l p q r s ij il jl ep er
    fq fs bp ar a1 a2 a3 a4 a5 a6 ps ps' rq rq' X decr incr (drops X decr incr)
  apply lower R f (fun v => c (f v) v) step
  · intro h
    obtain ⟨u,v,a,b,i,j,_,eq,apart,_,_,_,_,d,e,l,r,p,t⟩ := ends h
    exact ⟨u,b,apart.2.2.2.symm,d,by rw [eq]; exact e,⟨i,l,r⟩,j,p,by rwa [eq]⟩
  intro j
  obtain ⟨_,u,v,uv,a,b,_⟩ := drops X decr incr j
  exact ⟨u,v,uv,a.2.2,b.2.2⟩

end OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2_H2_R1_H3_R1
