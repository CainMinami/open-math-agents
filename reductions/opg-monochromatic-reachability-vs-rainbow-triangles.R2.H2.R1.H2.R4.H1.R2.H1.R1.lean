import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2

-- Reduction opg-monochromatic-reachability-vs-rainbow-triangles.R2.H2.R1.H2.R4.H1.R2.H1.R1
-- Credit: @Dirac-sea1
-- Source: https://openproblemgarden.org/op/monochromatic_reachability_vs_rainbow_triangles
-- SPDX-License-Identifier: Apache-2.0

/-!
# Two intersecting monochromatic strong components

We reduce the first case of R4.H1.R2, under the two-arc question, to
three open configurations. Both marked spoke orientations, the orbit
hypothesis and all positive and negative reach conditions are retained.
We make no minimality assumption.

Let S be the intersection of the components in two different colours
and K the third colour. The successors and predecessors give two
further disjoint copies of S. Let J be the remaining positions.
For different s,t in S there is a K-walk from the successor of s to t
and one from t to the predecessor of s.

* Some such walk factors through J. We give the forced colours at
  that intermediate vertex and its neighbours. We also bound |S| by
  2^|J|. The proof ranks short gaps by nested sets of neighbours and
  counts changes by sets of actual K-arcs at exterior vertices.
* No such walk factors through J and some contact is indirect in K.
  Then S has just two members. One is on a K-triangle with the two
  cycle neighbours of the other. All four steps touching S have the
  same colour. The last colour gives two further indirect walks, and
  the tournament has at least eleven vertices.
* Otherwise all the contacts are direct in K. Every internal arc
  has the incoming step colour at its tail and the outgoing step
  colour at its head. Both lists of step colours are constant with at
  most one exception each, with the same constant. We inject S into
  J by reassigning short gaps to exterior vertices forced by crossings.
  In particular there are at least 4|S| vertices.

For background on the cycle of misses see Georgakopoulos and Sprüssel,
On 3-coloured tournaments, arXiv:0904.1967, section 2. The original
formalization is by @LAPRAI. We use the crossing lemma of @zxcipo753
in R4 and the shifted-pair argument in the parent by @Dirac-sea1.
-/

namespace OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2_H1_R1

open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles Relation

variable {V : Type} {R : Fin 3 → V → V → Prop} {T : V → V → Prop}
  {c : V → V → Fin 3} {f g : V → V} {S : Set V}
  {i j a b k : Fin 3} {x y z s t v w r m : V}

private lemma cj (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (bi : b ≠ i) (bk : b ≠ k) : b = j := by omega

private lemma ctwo (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k) (ik : i ≠ k) : i = a ∨ i = b := by omega

private lemma csurj
    (orb : ∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ) :
    Function.Surjective f := by
  intro x
  have h := orb (Set.range f) ⟨f x, x, rfl⟩ (fun v _ => ⟨v, rfl⟩)
  exact (show x ∈ Set.range f from h.symm ▸ Set.mem_univ x)

private lemma car (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (e : T x y) : R (c x y) x y := (mat _ _ _).mpr (.single ⟨e,rfl⟩)

private lemma cjoin (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (h : R i x y) (l : R i y z) : R i x z :=
  (mat _ _ _).mpr (((mat _ _ _).mp h).trans ((mat _ _ _).mp l))

private lemma cback (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y) :
    ∀ i x y, R i y x ↔ TransGen (fun u v => T v u ∧ c v u = i) x y := by
  intro i x y
  rw [mat]
  exact ⟨fun h => TransGen.swap (r := fun u v => T u v ∧ c u v = i) x y h,
    fun h => TransGen.swap (r := fun u v => T v u ∧ c v u = i) y x h⟩

private lemma cbackhit (fg : ∀ x, f (g x) = x) (gf : ∀ x, g (f x) = x)
    (hit : ∀ x y, y ≠ x → ((∃ i, R i x y) ↔ y ≠ f x)) :
    ∀ x y, y ≠ x → ((∃ i, R i y x) ↔ y ≠ g x) := by
  intro x y yx
  rw [hit _ _ yx.symm]
  exact ⟨fun h e => h (by rw [e,fg]), fun h e => h (by rw [e,gf])⟩

private lemma cbacknr (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x) :
    ∀ x y z, T y x → T z y → T x z →
      c y x ≠ c z y → c z y ≠ c x z → c y x = c x z :=
  fun _ _ _ yx zy xz h l => (nr _ _ _ xz zy yx l.symm h.symm).symm

private lemma cbackmiss (fg : ∀ x, f (g x) = x) (miss : ∀ i x, ¬ R i x (f x)) :
    ∀ i x, ¬ R i (g x) x :=
  fun i x h => miss i (g x) (by rw [fg]; exact h)

private lemma cstepr (fg : ∀ x, f (g x) = x) (adj : ∀ x, T (f x) x) : ∀ x, T x (g x) :=
  fun x => by simpa only [fg] using adj (g x)

/-- A pair reached in two colours leaves just one colour on each shifted pair. -/
private lemma cshift
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (miss : ∀ i x, ¬ R i x (f x))
    (hit : ∀ x y, y ≠ x → ((∃ i, R i x y) ↔ y ≠ f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (xy : x ≠ y) (h : R a x y) (l : R b x y) :
    R k (g y) x ∧ (∀ i, R i (g y) x → i = k) ∧
    R k y (f x) ∧ ∀ i, R i y (f x) → i = k := by
  have fy : y ≠ f x := fun e => miss a x (e ▸ h)
  have gx : x ≠ g y := fun e => fy (by rw [e,fg])
  have one (i) (p : R i (g y) x) : i = k :=
    cj ak ab bk.symm (fun e => cbackmiss fg miss a y (cjoin mat (e ▸ p) h))
      (fun e => cbackmiss fg miss b y (cjoin mat (e ▸ p) l))
  have two (i) (p : R i y (f x)) : i = k :=
    cj ak ab bk.symm (fun e => miss a x (cjoin mat h (e ▸ p)))
      (fun e => miss b x (cjoin mat l (e ▸ p)))
  obtain ⟨i,p⟩ := (hit _ _ gx).mpr (by rw [fg]; exact xy)
  obtain ⟨j,q⟩ := (hit _ _ fy.symm).mpr (fun e => xy (Function.LeftInverse.injective gf e))
  exact ⟨one _ p ▸ p,one,two _ q ▸ q,two⟩

private lemma cnothree
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (miss : ∀ i x, ¬ R i x (f x))
    (hit : ∀ x y, y ≠ x → ((∃ i, R i x y) ↔ y ≠ f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (xy : x ≠ y) (h : R a x y) (l : R b x y) (t : R k x y) : False :=
  cbackmiss fg miss k y (cjoin mat (cshift mat fg gf miss hit ab ak bk xy h l).1 t)

/-- The exterior positions are the complement of three disjoint copies. -/
private lemma ccount [Fintype V]
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S) :
    3 * S.ncard + {v | v ∉ S ∧ f v ∉ S ∧ g v ∉ S}.ncard = Fintype.card V := by
  have a : Disjoint S (g '' S) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨x,hx,rfl⟩
    exact (outside _ hx).2.1 h
  have b : Disjoint (S ∪ g '' S) (f '' S) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨x,hx,rfl⟩
    rcases h with h|⟨y,hy,e⟩
    · exact (outside _ hx).1 h
    · exact (outside _ hy).2.2 (by rw [e,gf]; exact hx)
  let J := {v | v ∉ S ∧ f v ∉ S ∧ g v ∉ S}
  have d : Disjoint (S ∪ g '' S ∪ f '' S) J := by
    rw [Set.disjoint_left]
    rintro v ((hv|⟨x,hx,rfl⟩)|⟨y,hy,rfl⟩) h
    · exact h.1 hv
    · exact h.2.1 (by rw [fg]; exact hx)
    · exact h.2.2 (by rw [gf]; exact hy)
  have all : S ∪ g '' S ∪ f '' S ∪ J = Set.univ := by
    refine Set.eq_univ_of_forall fun v => ?_
    by_cases h : v ∈ S
    · exact .inl (.inl (.inl h))
    by_cases l : f v ∈ S
    · exact .inl (.inl (.inr ⟨_,l,gf v⟩))
    by_cases t : g v ∈ S
    · exact .inl (.inr ⟨_,t,fg v⟩)
    exact .inr ⟨h,l,t⟩
  have n := congrArg Set.ncard all
  rw [Set.ncard_union_eq d, Set.ncard_union_eq b, Set.ncard_union_eq a,
      Set.ncard_image_of_injective _ (Function.LeftInverse.injective fg),
      Set.ncard_image_of_injective _ (Function.LeftInverse.injective gf),
      Set.ncard_univ, Nat.card_eq_fintype_card] at n
  change 3 * S.ncard + J.ncard = _
  omega

/-- Recentring a nontrivial intersection and moving one step on the cycle. -/
private lemma ccenter
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (base : ∀ y, (y ∈ S ↔ R a s y ∧ R a y s ∧ R b s y ∧ R b y s))
    (xs : x ∈ S) (y) : y ∈ S ↔ R a x y ∧ R a y x ∧ R b x y ∧ R b y x := by
  obtain ⟨ax,xa,bx,xb⟩ := (base _).mp xs
  rw [base]
  exact ⟨fun ⟨ay,ya,bv,yb⟩ =>
    ⟨cjoin mat xa ay,cjoin mat ya ax,cjoin mat xb bv,cjoin mat yb bx⟩,
    fun ⟨xy,yx,uv,vu⟩ =>
    ⟨cjoin mat ax xy,cjoin mat yx xa,cjoin mat bx uv,cjoin mat vu xb⟩⟩

private lemma cside
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (fg : ∀ x, f (g x) = x)
    (adj : ∀ x, T (f x) x)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (force : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      R k (g x) y ∧ (∀ i, R i (g x) y → i = k) ∧
      R k x (f y) ∧ ∀ i, R i x (f y) → i = k)
    (two : ∀ x ∈ S, ∃ y ∈ S, x ≠ y)
    (xs : x ∈ S) : c (f x) x ≠ k ∧ c x (g x) ≠ k := by
  obtain ⟨y,ys,xy⟩ := two _ xs
  exact ⟨fun e => unk _ ys _ xs xy.symm
    (cjoin mat (force _ ys _ xs xy.symm).2.2.1 (e ▸ car mat (adj x))),
    fun e => unk _ xs _ ys xy
      (cjoin mat (e ▸ car mat (cstepr fg adj x)) (force _ xs _ ys xy).1)⟩

private lemma csep
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (fg : ∀ x, f (g x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (xs : x ∈ S) : f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S := by
  have ex (y) (hs : y ∈ S) (ht : g y ∈ S) : False :=
    cbackmiss fg miss a y (both _ ht _ hs).1
  refine ⟨fun h => miss a x (both _ xs _ h).1,ex _ xs,?_⟩
  intro h
  have e := car mat (cstepr fg adj x)
  rcases ctwo ab ak bk (side _ xs).2 with d|d
  · exact cbackmiss fg miss a (g x) (cjoin mat (both _ h _ xs).1 (d ▸ e))
  · exact cbackmiss fg miss b (g x) (cjoin mat (both _ h _ xs).2 (d ▸ e))

private lemma cjoint
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (base : ∀ y, (y ∈ S ↔ R a s y ∧ R a y s ∧ R b s y ∧ R b y s)) :
    ∀ x ∈ S, ∀ y, (y ∈ S ↔ R a x y ∧ R a y x ∧ R b x y ∧ R b y x) :=
  fun _ xs => ccenter mat base xs

private lemma cmut
    (joint : ∀ x ∈ S, ∀ y, (y ∈ S ↔ R a x y ∧ R a y x ∧ R b x y ∧ R b y x)) :
    ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y := by
  intro x xs y ys
  have h := (joint _ xs y).mp ys
  exact ⟨h.1,h.2.2.1⟩

private lemma cforced
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (miss : ∀ i x, ¬ R i x (f x))
    (hit : ∀ x y, y ≠ x → ((∃ i, R i x y) ↔ y ≠ f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (xs : x ∈ S) (ys : y ∈ S) (xy : x ≠ y) :
    R k (g x) y ∧ (∀ i, R i (g x) y → i = k) ∧
    R k x (f y) ∧ ∀ i, R i x (f y) → i = k :=
  cshift mat fg gf miss hit ab ak bk xy.symm (both _ ys _ xs).1 (both _ ys _ xs).2

/-- A walk from a successor back to the intersection splits at an
    exterior vertex. Its colours towards the intersection are forced. -/
private lemma cdetour
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (miss : ∀ i x, ¬ R i x (f x))
    (hit : ∀ x y, y ≠ x → ((∃ i, R i x y) ↔ y ≠ f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (ss : s ∈ S) (ts : t ∈ S) (st : s ≠ t)
    (hm : m ∉ S) (mg : g m ∉ S)
    (mt : R k m t) (ms : R a m s) :
    (∀ r ∈ S, (R a r m ∨ R b r m) ∧ R a m r ∧ ¬ R b m r ∧
      R b r (f m) ∧ ¬ R a r (f m)) ∧
      (R b (g t) m ∧ ∀ i, R i (g t) m → i = b) ∧
      (R b t (f m) ∧ ∀ i, R i t (f m) → i = b) := by
  have me : m ≠ t := fun e => hm (e.symm ▸ ts)
  have at' := cjoin mat ms (both _ ss _ ts).1
  obtain ⟨u,u',v,v'⟩ := cshift mat fg gf miss hit ak ab bk.symm me at' mt
  refine ⟨?_,⟨u,u'⟩,⟨v,v'⟩⟩
  intro r rs
  have ar := cjoin mat ms (both _ ss _ rs).1
  have sr : R a s m ∨ R b s m := by
    have ne : m ≠ s := fun e => hm (e.symm ▸ ss)
    have nf : m ≠ f s := fun e => mg (by rw [e,gf]; exact ss)
    obtain ⟨i,p⟩ := (hit _ _ ne).mpr nf
    have ik : i ≠ k := fun e => unk _ ss _ ts st (cjoin mat (e ▸ p) mt)
    rcases ctwo ab ak bk ik with d|d
    · exact .inl (d ▸ p)
    · exact .inr (d ▸ p)
  refine ⟨?_,ar,fun h => cnothree mat fg gf miss hit ab ak bk me at'
    (cjoin mat h (both _ rs _ ts).2) mt,cjoin mat (both _ rs _ ts).2 v,
    fun h => miss a m (cjoin mat ar h)⟩
  exact sr.imp (cjoin mat (both _ rs _ ss).1) (cjoin mat (both _ rs _ ss).2)

private lemma cchoose
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (fg : ∀ x, f (g x) = x)
    (miss : ∀ i x, ¬ R i x (f x))
    (hit : ∀ x y, y ≠ x → ((∃ i, R i x y) ↔ y ≠ f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (ss : s ∈ S) (hm : m ∉ S) (mf : f m ∉ S)
    (qm : R k (g s) m) : R a m s ∨ R b m s := by
  have ne : s ≠ m := fun e => hm (e ▸ ss)
  have nf : s ≠ f m := fun e => mf (e ▸ ss)
  obtain ⟨i,p⟩ := (hit _ _ ne).mpr nf
  have ik : i ≠ k := fun e => cbackmiss fg miss k s (cjoin mat qm (e ▸ p))
  rcases ctwo ab ak bk ik with d|d
  · exact .inl (d ▸ p)
  · exact .inr (d ▸ p)

/-- Without any exterior intermediate, only the predecessor itself
    can occur inside a simple walk from the successor. -/
private lemma conly
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (miss : ∀ i x, ¬ R i x (f x))
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (force : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      R k (g x) y ∧ (∀ i, R i (g x) y → i = k) ∧
      R k x (f y) ∧ ∀ i, R i x (f y) → i = k)
    (nod : ∀ v, v ∉ S → f v ∉ S → g v ∉ S → R k (g s) v → R k v t → False)
    (ss : s ∈ S) (ts : t ∈ S) (st : s ≠ t)
    (mq : m ≠ g s) (me : m ≠ t) (qm : R k (g s) m) (mt : R k m t) :
    m = f s ∧ S = {s,t} := by
  have ne : m ∉ S := fun h => unk _ h _ ts me mt
  have nf : f m ∉ S := by
    intro h
    have fs : f m ≠ s := fun e => mq ((gf m).symm.trans (congrArg g e))
    have u := (force _ h _ ss fs).1
    rw [gf] at u
    exact cbackmiss fg miss k s (cjoin mat qm u)
  have ng : g m ∈ S := Classical.byContradiction fun h => nod m ne nf h qm mt
  have gs : g m = s := by
    by_contra e
    have u := (force _ ss _ ng (Ne.symm e)).2.2.1
    rw [fg] at u
    exact unk _ ss _ ts st (cjoin mat u mt)
  have ms : m = f s := (fg m).symm.trans (congrArg f gs)
  refine ⟨ms,Set.Subset.antisymm ?_ ?_⟩
  · intro z h
    by_cases zs : z = s
    · exact .inl zs
    exact .inr (Classical.byContradiction fun zt =>
      unk _ h _ ts zt (cjoin mat (force _ h _ ss zs).2.2.1 (ms ▸ mt)))
  · rintro z (rfl|h)
    · exact ss
    · exact (show z = t from h).symm ▸ ts

private lemma ctwo_arcs {E : V → V → Prop} (h : TransGen E x y)
    (no : ∀ v, ¬ E v v) (ne : ¬ E x y)
    {P : Prop}
    (one : ∀ w, w ≠ x → w ≠ y → TransGen E x w → TransGen E w y → w = z ∧ P) :
    E x z ∧ E z y ∧ P := by
  obtain ⟨u,a,b⟩ := TransGen.head'_iff.mp h
  obtain ⟨v,c,d⟩ := TransGen.tail'_iff.mp h
  have ux : u ≠ x := fun e => no x (e ▸ a)
  have uy : u ≠ y := fun e => ne (e ▸ a)
  have vx : v ≠ x := fun e => ne (e ▸ d)
  have vy : v ≠ y := fun e => no y (e ▸ d)
  obtain ⟨uz,p⟩ := one u ux uy (.single a)
    ((reflTransGen_iff_eq_or_transGen.mp b).resolve_left uy.symm)
  have vz := (one v vx vy
    ((reflTransGen_iff_eq_or_transGen.mp c).resolve_left vx) (.single d)).1
  exact ⟨uz ▸ a,vz ▸ d,p⟩

private lemma cnone
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (miss : ∀ i x, ¬ R i x (f x))
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (force : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      R k (g x) y ∧ (∀ i, R i (g x) y → i = k) ∧
      R k x (f y) ∧ ∀ i, R i x (f y) → i = k)
    (irr : ∀ x, ¬ T x x)
    (nod : ∀ v, v ∉ S → f v ∉ S → g v ∉ S → R k (g s) v → R k v t → False)
    (ss : s ∈ S) (ts : t ∈ S) (st : s ≠ t)
    (nt : ¬ (T (g s) t ∧ c (g s) t = k)) :
    (T (g s) (f s) ∧ c (g s) (f s) = k) ∧
      (T (f s) t ∧ c (f s) t = k) ∧ S = {s,t} := by
  have h := (mat _ _ _).mp (force _ ss _ ts st).1
  exact ctwo_arcs h (fun x e => irr x e.1) nt
    (fun _ mq me qm mt => conly mat fg gf miss unk force nod ss ts st mq me
      ((mat _ _ _).mpr qm) ((mat _ _ _).mpr mt))

/-- In the direct case each internal arc has the incoming step colour
    at its tail and the outgoing step colour at its head. -/
private lemma cdir
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (fg : ∀ x, f (g x) = x)
    (adj : ∀ x, T (f x) x)
    (irr : ∀ x, ¬ T x x)
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (direct : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (T (g x) y ∧ c (g x) y = k) ∧ (T x (f y) ∧ c x (f y) = k))
    (xs : x ∈ S) (ys : y ∈ S) (e : T x y) :
    c x y = c (f x) x ∧ c x y = c y (g y) := by
  have xy : x ≠ y := fun h => irr y (h ▸ e)
  have nk : c x y ≠ k := fun d => unk _ xs _ ys xy (d ▸ car mat e)
  obtain ⟨⟨gy,h⟩,p,l⟩ := direct _ ys _ xs xy.symm
  refine ⟨nr _ _ _ e p (adj _) (by rw [l]; exact nk)
    (by rw [l]; exact (side _ xs).1.symm),?_⟩
  exact (nr _ _ _ (cstepr fg adj y) gy e (by rw [h]; exact (side _ ys).2)
    (by rw [h]; exact nk.symm)).symm

private lemma cpal
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (dircol : ∀ x ∈ S, ∀ y ∈ S, T x y → c x y = c (f x) x ∧ c x y = c y (g y))
    (xs : x ∈ S) (ys : y ∈ S) (xy : x ≠ y) :
    c (f x) x = c y (g y) ∨ c (f y) y = c x (g x) := by
  by_cases h : T x y
  · obtain ⟨u,v⟩ := dircol _ xs _ ys h
    exact .inl (u.symm.trans v)
  · obtain ⟨u,v⟩ := dircol _ ys _ xs ((tour _ _ xy.symm).mpr h)
    exact .inr (u.symm.trans v)

private lemma cno3
    (fg : ∀ x, f (g x) = x)
    (two : ∀ x ∈ S, ∃ y ∈ S, x ≠ y)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (orb : ∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ)
    (xs : x ∈ S) : g (g (g x)) ≠ x := by
  intro h
  obtain ⟨y,ys,xy⟩ := two _ xs
  have fx : f x = g (g x) := (congrArg f h.symm).trans (fg _)
  let U := {u | u = x ∨ u = g x ∨ u = g (g x)}
  have all : U = Set.univ := by
    apply orb _ ⟨x,.inl rfl⟩
    rintro u (rfl|rfl|rfl)
    · exact .inr (.inr fx)
    · exact .inl (fg _)
    · exact .inr (.inl (fg _))
  have mem : y ∈ U := all.symm ▸ Set.mem_univ y
  rcases mem with e|e|e
  · exact xy e.symm
  · exact (outside _ xs).2.1 (e ▸ ys)
  · exact (outside _ xs).2.2 (e ▸ ys)

/-- The two outer colours at distance three differ, even before
    deciding how any other contacts are realised. -/
private lemma cgap
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (fg : ∀ x, f (g x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (xs : x ∈ S) (ys : y ∈ S) (e : g (g (g x)) = y) :
    c x (g x) ≠ c (f y) y := by
  have p : f y = g (g x) := (congrArg f e.symm).trans (fg _)
  intro h
  have r : R (c x (g x)) y x := by
    rcases ctwo ab ak bk (side _ xs).2 with d|d
    · rw [d]; exact (both _ ys _ xs).1
    · rw [d]; exact (both _ ys _ xs).2
  apply miss (c x (g x)) (f y)
  rw [show f (f y) = g x by rw [p,fg]]
  exact cjoin mat (show R (c x (g x)) (f y) y by rw [h]; exact car mat (adj y))
    (cjoin mat r (car mat (cstepr fg adj x)))

private lemma cshort
    (not3 : ∀ x ∈ S, g (g (g x)) ≠ x)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c (f x) x = c y (g y) ∨ c (f y) y = c x (g x))
    (gap : ∀ x ∈ S, ∀ y ∈ S, g (g (g x)) = y → c x (g x) ≠ c (f y) y)
    (xs : x ∈ S) (ys : y ∈ S) (e : g (g (g x)) = y) :
    c (f x) x = c y (g y) ∧
    (c (f x) x = c x (g x) ∨ c (f y) y = c y (g y)) := by
  have xy : x ≠ y := fun h => not3 _ xs (e.trans h.symm)
  have ne := gap _ xs _ ys e
  have l := (pal _ xs _ ys xy).resolve_right ne.symm
  refine ⟨l,?_⟩
  have r := (side _ xs).1
  have u := (side _ xs).2
  have v := (side _ ys).1
  omega

private lemma cflat
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c (f x) x = c y (g y) ∨ c (f y) y = c x (g x))
    (xs : x ∈ S) (ys : y ∈ S)
    (h : c (f x) x = c x (g x)) (l : c (f y) y = c y (g y)) :
    c x (g x) = c y (g y) := by
  by_cases e : x = y
  · rw [e]
  rcases pal _ xs _ ys e with d|d
  · exact h.symm.trans d
  · exact d.symm.trans l

private lemma cstart_unique
    (fg : ∀ x, f (g x) = x)
    (not3 : ∀ x ∈ S, g (g (g x)) ≠ x)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c (f x) x = c y (g y) ∨ c (f y) y = c x (g x))
    (gap : ∀ x ∈ S, ∀ y ∈ S, g (g (g x)) = y → c x (g x) ≠ c (f y) y)
    (xs : x ∈ S) (ys : y ∈ S)
    (xt : g (g (g x)) ∈ S) (yt : g (g (g y)) ∈ S)
    (h : c (f x) x = c x (g x)) (l : c (f y) y = c y (g y)) : x = y := by
  have u := (cshort not3 side pal gap xs xt rfl).1
  have v := (cshort not3 side pal gap ys yt rfl).1
  have w := cflat pal xs ys h l
  have ig : Function.Injective g := Function.LeftInverse.injective fg
  by_contra n
  have ne : g (g (g x)) ≠ g (g (g y)) := fun e => n (ig (ig (ig e)))
  rcases pal _ xt _ yt ne with a|b
  · exact gap _ xs _ xt rfl (w.trans (l.symm.trans (v.trans a.symm)))
  · exact gap _ ys _ yt rfl (w.symm.trans (h.symm.trans (u.trans b.symm)))

private lemma cend_unique
    (not3 : ∀ x ∈ S, g (g (g x)) ≠ x)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c (f x) x = c y (g y) ∨ c (f y) y = c x (g x))
    (gap : ∀ x ∈ S, ∀ y ∈ S, g (g (g x)) = y → c x (g x) ≠ c (f y) y)
    (xs : x ∈ S) (ys : y ∈ S)
    (xt : g (g (g x)) ∈ S) (yt : g (g (g y)) ∈ S)
    (h : c (f (g (g (g x)))) (g (g (g x))) = c (g (g (g x))) (g (g (g (g x)))))
    (l : c (f (g (g (g y)))) (g (g (g y))) = c (g (g (g y))) (g (g (g (g y))))) :
    x = y := by
  have u := (cshort not3 side pal gap xs xt rfl).1
  have v := (cshort not3 side pal gap ys yt rfl).1
  have w := cflat pal xt yt h l
  by_contra ne
  rcases pal _ xs _ ys ne with a|b
  · exact gap _ ys _ yt rfl (a.symm.trans (u.trans (w.trans l.symm)))
  · exact gap _ xs _ xt rfl (b.symm.trans (v.trans (w.symm.trans h.symm)))

private lemma cmajority
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c (f x) x = c y (g y) ∨ c (f y) y = c x (g x)) :
    ∃ i : Fin 3, i ≠ k ∧
      (∀ x ∈ S, c (f x) x = i ∨ c x (g x) = i) ∧
      (∀ x ∈ S, ∀ y ∈ S, c (f x) x ≠ i → c (f y) y ≠ i → x = y) ∧
      (∀ x ∈ S, ∀ y ∈ S, c x (g x) ≠ i → c y (g y) ≠ i → x = y) := by
  have ex : ∃ i : Fin 3, i ≠ k ∧
      ∀ x ∈ S, c (f x) x = c x (g x) → c x (g x) = i := by
    by_cases h : ∃ y ∈ S, c (f y) y = c y (g y)
    · obtain ⟨y,ys,hy⟩ := h
      exact ⟨_,(side _ ys).2,fun _ xs hx => cflat pal xs ys hx hy⟩
    obtain ⟨i,hi⟩ : ∃ i : Fin 3, i ≠ k := by
      by_cases e : k = 0
      · exact ⟨1,by omega⟩
      exact ⟨0,Ne.symm e⟩
    exact ⟨i,hi,fun x xs hx => (h ⟨x,xs,hx⟩).elim⟩
  obtain ⟨i,ik,flat⟩ := ex
  have h (x) (xs : x ∈ S) : c (f x) x = i ∨ c x (g x) = i := by
    obtain ⟨u,v⟩ := side _ xs
    by_cases e : c (f x) x = c x (g x)
    · exact .inr (flat _ xs e)
    omega
  refine ⟨i,ik,h,?_,?_⟩
  · intro x xs y ys u v
    by_contra n
    rcases pal _ xs _ ys n with e|e
    · exact u (e.trans ((h _ ys).resolve_left v))
    · exact v (e.trans ((h _ xs).resolve_left u))
  · intro x xs y ys u v
    by_contra n
    rcases pal _ xs _ ys n with e|e
    · exact v (e.symm.trans ((h _ xs).resolve_right u))
    · exact u (e.symm.trans ((h _ ys).resolve_right v))

/-- A direct K-contact with two matching starts and no b-reach
    back to the first successor forces a vertex of
    the b-component outside S reached from S in both colours. -/
private lemma cfull_rep
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (hit : ∀ x y, y ≠ x → ((∃ i, R i x y) ↔ y ≠ f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (ss : s ∈ S) (ts : t ∈ S)
    (ban : ¬ R b t (g s))
    (start : c s (g s) = a) (other : c r (g r) = a)
    (rs : r ∈ S) (kr : R k (g s) r)
    (arc : T (g s) t ∧ c (g s) t = k) :
    ∃ m, m ∉ S ∧ R a s m ∧ R b s m ∧ R b m s := by
  have bs := (both _ ts _ ss).2
  have ns : s ≠ g s := fun e => cbackmiss fg miss a s (by rw [← e]; exact (both _ ss _ ss).1)
  have nt : t ≠ g s := fun e =>
    cbackmiss fg miss b s (by rw [← e]; exact bs)
  have np := (tour _ _ ns).mp (cstepr fg adj s)
  obtain ⟨u,v,tu,uv,vs,qu,nqv⟩ :=
    OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4.crossing
      (P := T (g s)) ((mat _ _ _).mp bs) arc.1 np
  have us : R b u s := (mat _ _ _).mpr (.head' uv vs)
  have tv : R b t v := (mat _ _ _).mpr (.tail' tu uv)
  have us' : R b s u :=
    (mat _ _ _).mpr (((mat _ _ _).mp (both _ ss _ ts).2).trans_left tu)
  have vs' : R b v s :=
    (mat _ _ _).mpr (TransGen.trans_right vs ((mat _ _ _).mp (both _ ss _ ss).2))
  have nog : ¬ R b v (g s) := fun e => ban (cjoin mat tv e)
  have vg : v ≠ g s := fun e => nog (by
    rw [← e]
    exact cjoin mat vs' (cjoin mat (both _ ss _ ts).2 tv))
  have vq := (tour _ _ vg).mpr nqv
  have ub : c (g s) u ≠ b :=
    fun e => cbackmiss fg miss b s (cjoin mat (e ▸ car mat qu) us)
  have vb : c v (g s) ≠ b := fun e => nog (e ▸ car mat vq)
  have same := nr _ _ _ qu uv.1 vq (by rw [uv.2]; exact ub)
    (by rw [uv.2]; exact vb.symm)
  rcases ctwo ak ab bk.symm ub with e|e
  · have gh : R a (g s) u := e ▸ car mat qu
    have su := cjoin mat (show R a s (g s) from start ▸ car mat (cstepr fg adj s)) gh
    exact ⟨u,fun h => cbackmiss fg miss a s (cjoin mat gh (both _ h _ ss).1),
      su,us',us⟩
  · have vk : R k v (g s) := (same.symm.trans e) ▸ car mat vq
    have vt : v ≠ t := fun h => (tour _ _ nt).mp (by rw [← h]; exact vq) arc.1
    have z := cjoin mat vk (show R k (g s) t from arc.2 ▸ car mat arc.1)
    have off : v ∉ S := fun h => unk _ h _ ts vt z
    have ve := cjoin mat vs' (both _ ss _ rs).2
    have vr : v ≠ r := fun d => off (d.symm ▸ rs)
    have u' := (cshift mat fg gf miss hit bk ab.symm ak.symm vr ve (cjoin mat vk kr)).1
    have sv := cjoin mat (both _ ss _ rs).1 (cjoin mat
      (show R a r (g r) from other ▸ car mat (cstepr fg adj r)) u')
    exact ⟨v,off,sv,
      cjoin mat (both _ ss _ ts).2 tv,vs'⟩

private lemma cfull
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (hit : ∀ x y, y ≠ x → ((∃ i, R i x y) ↔ y ≠ f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (ss : s ∈ S) (ts : t ∈ S)
    (ban : ¬ R b t (g s))
    (start : c s (g s) = a) (other : c t (g t) = a)
    (arc : T (g s) t ∧ c (g s) t = k) :
    ∃ m, m ∉ S ∧ R a s m ∧ R b s m ∧ R b m s := by
  exact cfull_rep mat tour nr fg gf adj miss hit ab ak bk both unk ss ts ban
    start other ts (arc.2 ▸ car mat arc.1) arc

private lemma cpool
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (hit : ∀ x y, y ≠ x → ((∃ i, R i x y) ↔ y ≠ f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (ss : s ∈ S) (ts : t ∈ S)
    (short : g (g (g s)) = t)
    (first : c s (g s) ≠ k) (last : c (f t) t ≠ k)
    (same : c s (g s) = c t (g t)) (diff : c s (g s) ≠ c (f t) t)
    (arc : T (g s) t ∧ c (g s) t = k) :
    ∃ m, m ∉ S ∧ R a s m ∧ R b s m ∧ (R a m s ∨ R b m s) := by
  have ban : ¬ R (c (f t) t) t (g s) := by
    intro e
    apply miss (c (f t) t) (f t)
    rw [show f (f t) = g s by rw [← short,fg,fg]]
    exact cjoin mat (car mat (adj t)) e
  rcases ctwo ab ak bk first with e|e
  · have l : c (f t) t = b := by omega
    obtain ⟨m,h,u,v,w⟩ := cfull mat tour nr fg gf adj miss hit ab ak bk both unk
      ss ts (l ▸ ban) e (same.symm.trans e) arc
    exact ⟨m,h,u,v,.inr w⟩
  · have l : c (f t) t = a := by omega
    obtain ⟨m,h,u,v,w⟩ := cfull mat tour nr fg gf adj miss hit ab.symm bk ak
      (fun _ hx _ hy => (both _ hx _ hy).symm) unk ss ts (l ▸ ban) e
      (same.symm.trans e) arc
    exact ⟨m,h,v,u,.inl w⟩

/-- The successor of a vertex reached in both colours cannot return
    to the intersection in either of those colours. -/
private lemma cneighbour
    (inside : ∀ x ∈ S, R a (f x) x ∨ R b (f x) x)
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (fg : ∀ x, f (g x) = x)
    (miss : ∀ i x, ¬ R i x (f x))
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (ss : s ∈ S) (hm : m ∉ S) (am : R a s m) (bm : R b s m)
    (ms : R a m s ∨ R b m s) :
    (m ∉ S ∧ f m ∉ S ∧ g m ∉ S) ∧
    (g m ∉ S ∧ f (g m) ∉ S ∧ g (g m) ∉ S) ∧
    ¬ (∃ x ∈ S, R a (g m) x ∨ R b (g m) x) := by
  have no : ¬ (∃ x ∈ S, R a (g m) x ∨ R b (g m) x) := by
    rintro ⟨x,hx,u|v⟩
    · exact cbackmiss fg miss a m (cjoin mat u (cjoin mat (both _ hx _ ss).1 am))
    · exact cbackmiss fg miss b m (cjoin mat v (cjoin mat (both _ hx _ ss).2 bm))
  have gm : g m ∉ S := fun h => no ⟨s,ss,.inl (both _ h _ ss).1⟩
  have fm : f m ∉ S := by
    intro h
    rcases ms with u|v
    · exact miss a m (cjoin mat u (both _ ss _ h).1)
    · exact miss b m (cjoin mat v (both _ ss _ h).2)
  refine ⟨⟨hm,fm,gm⟩,⟨gm,by rw [fg]; exact hm,?_⟩,no⟩
  intro h
  have e := inside _ h
  rw [fg] at e
  exact no ⟨_,h,e⟩

/-- Long gaps are assigned their second vertex. At a short gap we
    assign an exterior position not two steps after any member of S.
    The availability of a return distinguishes the two assignments. -/
private lemma cassign
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (hit : ∀ x y, y ≠ x → ((∃ i, R i x y) ↔ y ≠ f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (not3 : ∀ x ∈ S, g (g (g x)) ≠ x)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c (f x) x = c y (g y) ∨ c (f y) y = c x (g x))
    (gap : ∀ x ∈ S, ∀ y ∈ S, g (g (g x)) = y → c x (g x) ≠ c (f y) y)
    (direct : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (T (g x) y ∧ c (g x) y = k) ∧ (T x (f y) ∧ c x (f y) = k))
    (xs : x ∈ S) :
    ∃ w, (w ∉ S ∧ f w ∉ S ∧ g w ∉ S) ∧
      (g (g (g x)) ∉ S → w = g (g x)) ∧
      (g (g (g x)) ∈ S → f (f w) ∉ S ∧
        ((∃ u ∈ S, R a w u ∨ R b w u) ↔ c (f x) x ≠ c x (g x))) := by
  by_cases e : g (g (g x)) ∈ S
  case neg =>
    exact ⟨_,⟨(outside _ xs).2.2,by rw [fg]; exact (outside _ xs).2.1,e⟩,
      fun _ => rfl,fun h => (e h).elim⟩
  let y := g (g (g x))
  have xy : x ≠ y := (not3 _ xs).symm
  have diff := gap _ xs _ e rfl
  have align := cshort not3 side pal gap xs e rfl
  by_cases h : c (f x) x = c x (g x)
  · obtain ⟨m,hm,u,v,w⟩ := cpool mat tour nr fg gf adj miss hit ab ak bk both unk
      xs e rfl (side _ xs).2 (side _ e).1 (h.symm.trans align.1) diff
      (direct _ xs _ e xy).1
    have into (r) (rs : r ∈ S) : R a (f r) r ∨ R b (f r) r := by
      have a' := car mat (adj r)
      rcases ctwo ab ak bk (side _ rs).1 with d|d
      · exact .inl (d ▸ a')
      · exact .inr (d ▸ a')
    obtain ⟨mh,gh,nh⟩ := cneighbour into mat fg miss both xs hm u v w
    exact ⟨g m,gh,fun d => (d e).elim,fun _ =>
      ⟨by rw [fg]; exact mh.2.1,⟨fun z => (nh z).elim,fun z => (z h).elim⟩⟩⟩
  · have flat := align.2.resolve_left h
    have rev (u v) (n : u ≠ v) : T v u ↔ ¬ T u v := tour _ _ n.symm
    have back : f (f (f y)) = x := by simp only [y,fg]
    have other : c (f y) y = c (f x) x := flat.trans align.1.symm
    have pair : ∀ u ∈ S, ∀ v ∈ S, R a v u ∧ R b v u :=
      fun _ hu _ hv => both _ hv _ hu
    obtain ⟨m,hm,u,v,w⟩ := cpool (cback mat) rev (cbacknr nr) gf fg (cstepr fg adj)
      (cbackmiss fg miss) (cbackhit fg gf hit) ab ak bk pair
      (fun _ hu _ hv ne => unk _ hv _ hu ne.symm)
      e xs back (side _ e).1 (side _ xs).2 other diff.symm (direct _ xs _ e xy).2
    have out (r) (rs : r ∈ S) : R a r (g r) ∨ R b r (g r) := by
      have a' := car mat (cstepr fg adj r)
      rcases ctwo ab ak bk (side _ rs).2 with d|d
      · exact .inl (d ▸ a')
      · exact .inr (d ▸ a')
    obtain ⟨mh,gh,_⟩ := cneighbour out (cback mat) gf (cbackmiss fg miss)
      pair e hm u v w
    exact ⟨m,⟨mh.1,mh.2.2,mh.2.1⟩,fun d => (d e).elim,fun _ =>
      ⟨gh.2.2,⟨fun _ => h,fun _ => ⟨y,e,.inl u⟩⟩⟩⟩

private lemma cfour [Fintype V] [Nonempty V]
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (not3 : ∀ x ∈ S, g (g (g x)) ≠ x)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c (f x) x = c y (g y) ∨ c (f y) y = c x (g x))
    (gap : ∀ x ∈ S, ∀ y ∈ S, g (g (g x)) = y → c x (g x) ≠ c (f y) y)
    (pick : ∀ x ∈ S, ∃ w, (w ∉ S ∧ f w ∉ S ∧ g w ∉ S) ∧
      (g (g (g x)) ∉ S → w = g (g x)) ∧
      (g (g (g x)) ∈ S → f (f w) ∉ S ∧
        ((∃ u ∈ S, R a w u ∨ R b w u) ↔ c (f x) x ≠ c x (g x)))) : 4 * S.ncard ≤ Fintype.card V := by
  classical
  choose! h prop using pick
  have good (x) (xs : x ∈ S) : f (f (h x)) ∈ S ↔ g (g (g x)) ∉ S := by
    refine ⟨fun l e => ((prop x xs).2.2 e).1 l,fun e => ?_⟩
    rw [(prop x xs).2.1 e,fg,fg]
    exact xs
  have inj : Set.InjOn h S := by
    intro x xs y ys eq
    have match' : g (g (g x)) ∉ S ↔ g (g (g y)) ∉ S := by
      rw [← good _ xs, ← good _ ys, eq]
    by_cases l : g (g (g x)) ∉ S
    · have r := match'.mp l
      have ig : Function.Injective g := Function.LeftInverse.injective fg
      exact ig (ig (((prop _ xs).2.1 l).symm.trans (eq.trans ((prop _ ys).2.1 r))))
    have l' : g (g (g x)) ∈ S := not_not.mp l
    have r' : g (g (g y)) ∈ S := not_not.mp (fun d => l (match'.mpr d))
    have u := ((prop x xs).2.2 l').2
    have v := ((prop y ys).2.2 r').2
    rw [eq] at u
    by_cases z : c (f x) x = c x (g x)
    · have z' : c (f y) y = c y (g y) :=
        Classical.byContradiction (fun d => u.mp (v.mpr d) z)
      exact cstart_unique fg not3 side pal gap xs ys l' r' z z'
    have z' := v.mp (u.mpr z)
    exact cend_unique not3 side pal gap xs ys l' r'
      ((cshort not3 side pal gap xs l' rfl).2.resolve_left z)
      ((cshort not3 side pal gap ys r' rfl).2.resolve_left z')
  have n : S.ncard ≤ {v | v ∉ S ∧ f v ∉ S ∧ g v ∉ S}.ncard :=
    Set.ncard_le_ncard_of_injOn h (fun x xs => (prop x xs).1) inj
  have p := ccount fg gf outside
  omega

/-- With no exterior intermediate there are just two possibilities
    at a member of S. The exceptional triangle forces exactly two members. -/
private lemma cexception
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (irr : ∀ x, ¬ T x x)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (miss : ∀ i x, ¬ R i x (f x))
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (force : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      R k (g x) y ∧ (∀ i, R i (g x) y → i = k) ∧
      R k x (f y) ∧ ∀ i, R i x (f y) → i = k)
    (nod : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ v, v ∉ S → f v ∉ S → g v ∉ S →
      (R k (g x) v → R k v y → False) ∧ (R k y v → R k v (f x) → False))
    (ss : s ∈ S) (ts : t ∈ S) (st : s ≠ t) :
    ((T (g s) t ∧ c (g s) t = k) ∧ (T t (f s) ∧ c t (f s) = k)) ∨
      ((T (g s) (f s) ∧ c (g s) (f s) = k) ∧
        (T (f s) t ∧ c (f s) t = k) ∧ (T t (g s) ∧ c t (g s) = k) ∧ S = {s,t}) := by
  have one := cnone mat fg gf miss unk force irr
    (fun _ m n l => (nod _ ss _ ts st _ m n l).1) ss ts st
  have rev : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      R k y (f x) ∧ (∀ i, R i y (f x) → i = k) ∧
      R k (g y) x ∧ ∀ i, R i (g y) x → i = k := by
    intro x xs y ys xy
    obtain ⟨u,v,w,r⟩ := force _ ys _ xs xy.symm
    exact ⟨w,r,u,v⟩
  have other := cnone (cback mat) gf fg (cbackmiss fg miss)
    (fun _ xs _ ys n => unk _ ys _ xs n.symm) rev irr
    (fun _ m n l p q => (nod _ ss _ ts st _ m l n).2 q p) ss ts st
  have qt : g s ≠ t := fun d => (outside _ ss).2.1 (d.symm ▸ ts)
  have tp : t ≠ f s := fun d => (outside _ ss).1 (d ▸ ts)
  by_cases h : T (g s) t ∧ c (g s) t = k
  · by_cases l : T t (f s) ∧ c t (f s) = k
    · exact .inl ⟨h,l⟩
    exact ((tour _ _ qt).mp h.1 (other l).2.1.1).elim
  obtain ⟨base,pt,card⟩ := one h
  have l : ¬ (T t (f s) ∧ c t (f s) = k) :=
    fun e => (tour _ _ tp).mp e.1 pt.1
  exact .inr ⟨base,pt,(other l).2.1,card⟩

private lemma ctri_eq
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (fg : ∀ x, f (g x) = x)
    (adj : ∀ x, T (f x) x)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (tri : (T (g s) (f s) ∧ c (g s) (f s) = k) ∧
      (T (f s) t ∧ c (f s) t = k) ∧ (T t (g s) ∧ c t (g s) = k)) (ss : s ∈ S) : c s (g s) = c (f s) s :=
  nr _ _ _ (cstepr fg adj s) tri.1.1 (adj s)
    (by rw [tri.1.2]; exact (side _ ss).2)
    (by rw [tri.1.2]; exact (side _ ss).1.symm)

/-- The two cross directions in the other colour are both indirect.
    The vertices two steps away give two further exclusive reaches. -/
private lemma cwing
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (hit : ∀ x y, y ≠ x → ((∃ i, R i x y) ↔ y ≠ f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (ss : s ∈ S) (ts : t ∈ S)
    (start : c s (g s) = a) (finish : c (f t) t ≠ k)
    (arc : T t (g s) ∧ c t (g s) = k) :
    c (f t) t = a ∧
    (R b (g s) (f t) ∧ (∀ i, R i (g s) (f t) → i = b) ∧ ¬ T (g s) (f t)) ∧
    (R b (g (g s)) t ∧ ∀ i, R i (g (g s)) t → i = b) := by
  have nq : t ≠ g s := fun d => (outside _ ss).2.1 (d ▸ ts)
  have tq := cjoin mat (both _ ts _ ss).1
    (show R a s (g s) from start ▸ car mat (cstepr fg adj s))
  obtain ⟨u,u',v,v'⟩ := cshift mat fg gf miss hit ak ab bk.symm nq tq
    (arc.2 ▸ car mat arc.1)
  have nb : c (f t) t ≠ b := fun h => cbackmiss fg miss b s
    (cjoin mat v (cjoin mat (h ▸ car mat (adj t)) (both _ ts _ ss).2))
  have e := cj ab.symm bk ak nb finish
  refine ⟨e,⟨v,v',?_⟩,u,u'⟩
  intro ed
  have h := v' _ (car mat ed)
  have bad := nr _ _ _ arc.1 ed (adj t)
    (by rw [arc.2,h]; exact bk.symm) (by rw [h,e]; exact ab.symm)
  exact ak (e.symm.trans (bad.symm.trans arc.2))

private lemma cboundary
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (fg : ∀ x, f (g x) = x)
    (miss : ∀ i x, ¬ R i x (f x))
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (ss : s ∈ S) (ts : t ∈ S)
    (back : R b (g t) (f s)) (front : R b (g s) (f t))
    (bothS : S = {s,t}) (anti : R b (g (g s)) t) :
    g (g s) ∉ S ∧ f (g (g s)) ∉ S ∧ g (g (g s)) ∉ S := by
  refine ⟨(outside _ ss).2.2,by rw [fg]; exact (outside _ ss).2.1,?_⟩
  intro h
  have e : g (g s) = f s ∨ g (g s) = f t := by
    have z : g (g (g s)) = s ∨ g (g (g s)) = t := by rw [bothS] at h; exact h
    rcases z with p|p
    · exact .inl ((fg _).symm.trans (congrArg f p))
    · exact .inr ((fg _).symm.trans (congrArg f p))
  rcases e with p|p
  · exact cbackmiss fg miss b t (cjoin mat back (p ▸ anti))
  · exact cbackmiss fg miss b s (cjoin mat front (cjoin mat (p ▸ anti) (both _ ts _ ss).2))

private lemma cfive [Fintype V] {U : Set V}
    {u v w y z : V} (hu : u ∈ U) (hv : v ∈ U) (hw : w ∈ U)
    (hy : y ∈ U) (hz : z ∈ U)
    (uv : u ≠ v) (uw : u ≠ w) (uy : u ≠ y) (uz : u ≠ z)
    (vw : v ≠ w) (vy : v ≠ y) (vz : v ≠ z) (wy : w ≠ y) (wz : w ≠ z) (yz : y ≠ z) :
    5 ≤ U.ncard := by
  have sub : ({u,v,w,y,z} : Set V) ⊆ U := by
    intro p h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> assumption
  have bound := Set.ncard_mono sub
  rw [Set.ncard_insert_of_notMem (by simp [uv,uw,uy,uz]),
      Set.ncard_insert_of_notMem (by simp [vw,vy,vz]),
      Set.ncard_insert_of_notMem (by simp [wy,wz]),
      Set.ncard_insert_of_notMem (by simp [yz]),Set.ncard_singleton] at bound
  exact bound

private lemma cmiddle
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (irr : ∀ x, ¬ T x x) (p : R a x y) (e : ¬ T x y) :
    ∃ z, z ≠ x ∧ z ≠ y ∧ R a x z ∧ R a z y := by
  obtain ⟨z,h,t⟩ := TransGen.head'_iff.mp ((mat _ _ _).mp p)
  have zx : z ≠ x := fun d => irr x (d ▸ h.1)
  have zy : z ≠ y := fun d => e (d ▸ h.1)
  exact ⟨z,zx,zy,(mat _ _ _).mpr (.single h),
    (mat _ _ _).mpr ((reflTransGen_iff_eq_or_transGen.mp t).resolve_left zy.symm)⟩

/-- Either direction without a direct arc supplies a third component member. -/
private lemma cthird
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (irr : ∀ x, ¬ T x x)
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (fg : ∀ x, f (g x) = x)
    (miss : ∀ i x, ¬ R i x (f x))
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (ss : s ∈ S) (ts : t ∈ S) (st : s ≠ t)
    (card : S = {s,t}) :
    ∃ z, R a s z ∧ R a z s ∧ (z ∉ S ∧ f z ∉ S ∧ g z ∉ S) := by
  have h : ∃ z, R a s z ∧ R a z s ∧ z ≠ s ∧ z ≠ t := by
    by_cases e : T s t
    · obtain ⟨z,h,l,u,v⟩ := cmiddle mat irr (both _ ts _ ss).1 ((tour _ _ st).mp e)
      exact ⟨z,cjoin mat (both _ ss _ ts).1 u,v,l,h⟩
    · obtain ⟨z,h,l,u,v⟩ := cmiddle mat irr (both _ ss _ ts).1 e
      exact ⟨z,u,cjoin mat v (both _ ts _ ss).1,h,l⟩
  obtain ⟨z,u,v,h,l⟩ := h
  exact ⟨z,u,v,by simp [card,h,l],fun r => miss a z (cjoin mat v (both _ ss _ r).1),
    fun r => cbackmiss fg miss a z (cjoin mat (both _ r _ ss).1 u)⟩

private lemma cempty
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (gf : ∀ x, g (f x) = x)
    (hit : ∀ x y, y ≠ x → ((∃ i, R i x y) ↔ y ≠ f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (ss : s ∈ S) (ts : t ∈ S) (st : s ≠ t)
    (h : x ∉ S ∧ f x ∉ S ∧ g x ∉ S)
    (p : ¬ (∃ u ∈ S, R a u x ∨ R b u x))
    (q : ¬ (∃ u ∈ S, R a x u ∨ R b x u)) : False := by
  have ns : x ≠ s := fun e => h.1 (e.symm ▸ ss)
  have nt : t ≠ x := fun e => h.1 (e ▸ ts)
  obtain ⟨i,v⟩ := (hit _ _ ns).mpr
    (show x ≠ f s from fun e => h.2.2 (by rw [e,gf]; exact ss))
  obtain ⟨j,w⟩ := (hit _ _ nt).mpr
    (show t ≠ f x from fun e => h.2.1 (e ▸ ts))
  have ik : i = k := cj ak ab bk.symm
    (fun e => p ⟨_,ss,.inl (e ▸ v)⟩) (fun e => p ⟨_,ss,.inr (e ▸ v)⟩)
  have jk : j = k := cj ak ab bk.symm
    (fun e => q ⟨_,ts,.inl (e ▸ w)⟩) (fun e => q ⟨_,ts,.inr (e ▸ w)⟩)
  exact unk _ ss _ ts st (cjoin mat (ik ▸ v) (jk ▸ w))

/-- If the contacts at the other member are direct, two further
    exits of the b-component account for four distinct positions. -/
private lemma cother [Fintype V]
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (hit : ∀ x y, y ≠ x → ((∃ i, R i x y) ↔ y ≠ f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (joint : ∀ x ∈ S, ∀ y, (y ∈ S ↔ R a x y ∧ R a y x ∧ R b x y ∧ R b y x))
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (ss : s ∈ S) (ts : t ∈ S) (st : s ≠ t)
    (sp : c s (g s) = a) (ps : c (f s) s = a)
    (tp : c t (g t) = a) (pt : c (f t) t = a)
    (ws : R b (g s) (f t)) (wt : R b (g t) (f s))
    (ac : R a s z) (ca : R a z s) (zj : z ∉ S ∧ f z ∉ S ∧ g z ∉ S)
    (dir : (T (g t) s ∧ c (g t) s = k) ∧ (T s (f t) ∧ c s (f t) = k)) :
    5 ≤ {v | v ∉ S ∧ f v ∉ S ∧ g v ∉ S}.ncard := by
  have ban : ¬ R b s (g t) := fun l => miss b s (cjoin mat l wt)
  have ban' : ¬ R b (f t) s := fun l => cbackmiss fg miss b s (cjoin mat ws l)
  have pair : ∀ u ∈ S, ∀ v ∈ S, R a v u ∧ R b v u := fun _ hu _ hv => both _ hv _ hu
  have rev (u v) (n : u ≠ v) : T v u ↔ ¬ T u v := tour _ _ n.symm
  obtain ⟨y,hy,ay,by',yb⟩ :=
    cfull mat tour nr fg gf adj miss hit ab ak bk both unk ts ss ban tp sp dir.1
  obtain ⟨x,hx,xa,xb,bx⟩ :=
    cfull (cback mat) rev (cbacknr nr) gf fg (cstepr fg adj) (cbackmiss fg miss)
      (cbackhit fg gf hit) ab ak bk pair (fun _ h _ u e => unk _ u _ h e.symm)
      ts ss ban' pt ps dir.2
  have into (r) (rs : r ∈ S) : R a (f r) r ∨ R b (f r) r := by
    have a' := car mat (adj r)
    rcases ctwo ab ak bk (side _ rs).1 with d|d
    · exact .inl (d ▸ a')
    · exact .inr (d ▸ a')
  have out (r) (rs : r ∈ S) : R a r (g r) ∨ R b r (g r) := by
    have a' := car mat (cstepr fg adj r)
    rcases ctwo ab ak bk (side _ rs).2 with d|d
    · exact .inl (d ▸ a')
    · exact .inr (d ▸ a')
  obtain ⟨yj,gj,no⟩ := cneighbour into mat fg miss both ts hy ay by' (.inr yb)
  obtain ⟨xj,fj,ni⟩ := cneighbour out (cback mat) gf (cbackmiss fg miss)
    pair ts hx xa xb (.inr bx)
  have noA : ¬ R a y t := fun e => hy ((joint _ ts y).mpr ⟨ay,e,by',yb⟩)
  have notA : ¬ R a t x := fun e => hx ((joint _ ts x).mpr ⟨e,xa,bx,xb⟩)
  have tx := cjoin mat (both _ ts _ ss).1 ac
  have yt := cjoin mat ca (both _ ss _ ts).1
  change 5 ≤ (Set.ncard {v | v ∉ S ∧ f v ∉ S ∧ g v ∉ S})
  refine cfive (U := {v | v ∉ S ∧ f v ∉ S ∧ g v ∉ S}) (u := g y) (w := y) (z := z) gj
    (v := f x) ⟨fj.1,fj.2.2,fj.2.1⟩ yj
    (y := x) ⟨xj.1,xj.2.2,xj.2.1⟩ zj ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro e
    refine cempty mat gf hit ab ak bk unk ss ts st gj ?_ no
    rw [e]
    exact ni
  · exact fun e => no ⟨t,ts,.inr (e.symm ▸ yb)⟩
  · exact fun e => no ⟨t,ts,.inl (e.symm ▸ xa)⟩
  · exact fun e => no ⟨s,ss,.inl (e.symm ▸ ca)⟩
  · exact fun e => ni ⟨t,ts,.inl (e.symm ▸ ay)⟩
  · exact fun e => ni ⟨t,ts,.inr (e.symm ▸ bx)⟩
  · exact fun e => ni ⟨s,ss,.inl (e.symm ▸ ac)⟩
  · exact fun e => noA (e.symm ▸ xa)
  · exact fun e => noA (e.symm ▸ yt)
  · exact fun e => notA (e.symm ▸ tx)

/-- Two such triangles also exclude a gap of length four. -/
private lemma csep4
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (fg : ∀ x, f (g x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (ss : s ∈ S) (ts : t ∈ S)
    (start : c s (g s) = a) (last : c (f t) t = a)
    (arc : T t (g s) ∧ c t (g s) = k)
    (u : R b (g (g s)) t ∧ ∀ i, R i (g (g s)) t → i = b)
    (v : R b s (f (f t)) ∧ ∀ i, R i s (f (f t)) → i = b) :
    g (g s) ≠ f (f t) := by
  intro e
  rw [← e] at v
  have r := car mat (cstepr fg adj (g s))
  have l : c (g s) (g (g s)) ≠ a :=
    fun d => ab (v.2 _ (cjoin mat
      (show R a s (g s) from start ▸ car mat (cstepr fg adj s)) (d ▸ r)))
  have h : c (g s) (g (g s)) ≠ b := fun d => cbackmiss fg miss b s
    (cjoin mat (d ▸ r) (cjoin mat u.1 (both _ ts _ ss).2))
  have i : R k (g s) (g (g s)) := (cj ak ab bk.symm l h) ▸ r
  have p := car mat (adj (f t))
  rw [← e] at p
  have l' : c (g (g s)) (f t) ≠ a := fun d => ab (u.2 _
    (cjoin mat (d ▸ p) (show R a (f t) t from last ▸ car mat (adj t))))
  have h' : c (g (g s)) (f t) ≠ b := fun d =>
    miss b t (cjoin mat (both _ ts _ ss).2 (cjoin mat v.1 (d ▸ p)))
  have j : R k (g (g s)) (f t) := (cj ak ab bk.symm l' h') ▸ p
  exact miss k t (cjoin mat (arc.2 ▸ car mat arc.1) (cjoin mat i j))

private lemma cno4
    (fg : ∀ x, f (g x) = x)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (orb : ∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ)
    (ss : s ∈ S) (ts : t ∈ S) (st : s ≠ t) : g (g s) ≠ f (f s) := by
  intro e
  let U := {u | u = s ∨ u = g s ∨ u = g (g s) ∨ u = f s}
  have all : U = Set.univ := by
    apply orb _ ⟨s,.inl rfl⟩
    rintro u (rfl|rfl|rfl|rfl)
    · exact .inr (.inr (.inr rfl))
    · exact .inl (fg _)
    · exact .inr (.inl (fg _))
    · exact .inr (.inr (.inl e.symm))
  have mem : t ∈ U := all.symm ▸ Set.mem_univ t
  rcases mem with h|h|h|h
  · exact st h.symm
  · exact (outside _ ss).2.1 (h ▸ ts)
  · exact (outside _ ss).2.2 (h ▸ ts)
  · exact (outside _ ss).1 (h ▸ ts)

private lemma crevsep
    (gf : ∀ x, g (f x) = x)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S) :
    ∀ x ∈ S, g x ∉ S ∧ f x ∉ S ∧ f (f x) ∉ S := by
  intro x xs
  obtain ⟨u,v,_⟩ := outside _ xs
  refine ⟨v,u,fun h => ?_⟩
  have p := (outside _ h).2.2
  rw [gf,gf] at p
  exact p xs

private lemma ccouple [Fintype V]
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (orb : ∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (ss : s ∈ S) (ts : t ∈ S) (st : s ≠ t)
    (card : S = {s,t})
    (sp : c s (g s) = a) (ps : c (f s) s = a)
    (tp : c t (g t) = a) (pt : c (f t) t = a)
    (tri : (T (g s) (f s) ∧ c (g s) (f s) = k) ∧
      (T (f s) t ∧ c (f s) t = k) ∧ (T t (g s) ∧ c t (g s) = k))
    (tri2 : (T (g t) (f t) ∧ c (g t) (f t) = k) ∧
      (T (f t) s ∧ c (f t) s = k) ∧ (T s (g t) ∧ c s (g t) = k))
    (ws : R b (g s) (f t)) (wt : R b (g t) (f s))
    (w1 : R b (g (g s)) t ∧ ∀ i, R i (g (g s)) t → i = b)
    (w2 : R b t (f (f s)) ∧ ∀ i, R i t (f (f s)) → i = b)
    (w3 : R b (g (g t)) s ∧ ∀ i, R i (g (g t)) s → i = b)
    (w4 : R b s (f (f t)) ∧ ∀ i, R i s (f (f t)) → i = b)
    (ac : R a s z) (ca : R a z s) (zj : z ∉ S ∧ f z ∉ S ∧ g z ∉ S) :
    5 ≤ {v | v ∉ S ∧ f v ∉ S ∧ g v ∉ S}.ncard := by
  let J := {v | v ∉ S ∧ f v ∉ S ∧ g v ∉ S}
  have flip : S = {t,s} := by rw [card,Set.pair_comm]
  have sep := crevsep gf outside
  have pair : ∀ u ∈ S, ∀ v ∈ S, R a v u ∧ R b v u := fun _ hu _ hv => both _ hv _ hu
  have h1 : g (g s) ∈ J := cboundary mat fg miss both outside ss ts wt ws card w1.1
  have h3 : g (g t) ∈ J := cboundary mat fg miss both outside ts ss ws wt flip w3.1
  have h2 : f (f s) ∈ J := by
    obtain ⟨u,v,w⟩ := cboundary (cback mat) gf (cbackmiss fg miss) pair sep ss ts
      ws wt card w2.1
    exact ⟨u,w,v⟩
  have h4 : f (f t) ∈ J := by
    obtain ⟨u,v,w⟩ := cboundary (cback mat) gf (cbackmiss fg miss) pair sep ts ss
      wt ws flip w4.1
    exact ⟨u,w,v⟩
  have ig : Function.Injective g := Function.LeftInverse.injective fg
  have ip : Function.Injective f := Function.LeftInverse.injective gf
  refine cfive h1 h2 h3 h4 (z := z) zj (cno4 fg outside orb ss ts st)
    (fun e => st (ig (ig e)))
    (csep4 mat fg adj miss ab ak bk both ss ts sp pt tri.2.2 w1 w4) ?_
    (csep4 mat fg adj miss ab ak bk both ts ss tp ps tri2.2.2 w3 w2).symm
    (fun e => st (ip (ip e))) ?_ (cno4 fg outside orb ts ss st.symm) ?_ ?_
  · intro e
    exact ab (w1.2 _ (by rw [e]; exact cjoin mat ca (both _ ss _ ts).1))
  · intro e
    exact ab (w2.2 _ (by rw [e]; exact cjoin mat (both _ ts _ ss).1 ac))
  · exact fun e => ab (w3.2 _ (e.symm ▸ ca))
  · exact fun e => ab (w4.2 _ (e.symm ▸ ac))

/-- The exception either has a direct contact at the second member
    or has two triangles. Both alternatives give eleven vertices. -/
private lemma celeven [Fintype V]
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (irr : ∀ x, ¬ T x x)
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (hit : ∀ x y, y ≠ x → ((∃ i, R i x y) ↔ y ≠ f x))
    (orb : ∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (joint : ∀ x ∈ S, ∀ y, (y ∈ S ↔ R a x y ∧ R a y x ∧ R b x y ∧ R b y x))
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (safe : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ((T (g x) y ∧ c (g x) y = k) ∧ (T y (f x) ∧ c y (f x) = k)) ∨
      ((T (g x) (f x) ∧ c (g x) (f x) = k) ∧
        (T (f x) y ∧ c (f x) y = k) ∧ (T y (g x) ∧ c y (g x) = k) ∧ S = {x,y}))
    (ss : s ∈ S) (ts : t ∈ S) (st : s ≠ t)
    (card : S = {s,t})
    (tri : (T (g s) (f s) ∧ c (g s) (f s) = k) ∧
      (T (f s) t ∧ c (f s) t = k) ∧ (T t (g s) ∧ c t (g s) = k))
    (sp : c s (g s) = a) :
    11 ≤ Fintype.card V ∧
    (c (f s) s = a ∧ c t (g t) = a ∧ c (f t) t = a) ∧
    (R b (g s) (f t) ∧ (∀ i, R i (g s) (f t) → i = b) ∧ ¬ T (g s) (f t)) ∧
    (R b (g t) (f s) ∧ (∀ i, R i (g t) (f s) → i = b) ∧ ¬ T (g t) (f s)) ∧
    (R b (g (g s)) t ∧ ∀ i, R i (g (g s)) t → i = b) ∧
    (R b t (f (f s)) ∧ ∀ i, R i t (f (f s)) → i = b) := by
  have ps := (ctri_eq nr fg adj side tri ss).symm.trans sp
  have rev : ∀ x ∈ S, ∀ y ∈ S, R a y x ∧ R b y x :=
    fun _ hx _ hy => both _ hy _ hx
  obtain ⟨pt,u,w1⟩ := cwing mat nr fg gf adj miss hit ab ak bk both outside
    ss ts sp (side _ ts).1 tri.2.2
  obtain ⟨tp,v,w2⟩ := cwing (cback mat) (cbacknr nr) gf fg (cstepr fg adj)
    (cbackmiss fg miss) (cbackhit fg gf hit) ab ak bk rev (crevsep gf outside)
    ss ts ps (side _ ts).2 tri.2.1
  refine ⟨?_,⟨ps,tp,pt⟩,u,v,w1,w2⟩
  obtain ⟨z,ac,ca,zj⟩ := cthird mat irr tour fg miss both ss ts st card
  have five : 5 ≤ {v | v ∉ S ∧ f v ∉ S ∧ g v ∉ S}.ncard := by
    rcases safe _ ts _ ss st.symm with dir|⟨x,y,l,_⟩
    · exact cother mat tour nr fg gf adj miss hit ab ak bk both unk joint side
        ss ts st sp ps tp pt u.1 v.1 ac ca zj dir
    obtain ⟨_,_,w3⟩ := cwing mat nr fg gf adj miss hit ab ak bk both outside
      ts ss tp (side _ ss).1 l
    obtain ⟨_,_,w4⟩ := cwing (cback mat) (cbacknr nr) gf fg (cstepr fg adj)
      (cbackmiss fg miss) (cbackhit fg gf hit) ab ak bk rev (crevsep gf outside)
      ts ss pt (side _ ss).2 y
    exact ccouple mat fg gf adj miss orb ab ak bk both outside ss ts st card
      sp ps tp pt tri ⟨x,y,l⟩ u.1 v.1 w1 w2 w3 w4 ac ca zj
  have cnt := ccount fg gf outside
  have d := Set.ncard_eq_two.mpr ⟨s,t,st,card⟩
  omega

private lemma cneighbours
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (both : ∀ u ∈ S, ∀ v ∈ S, R a u v)
    (ss : s ∈ S) (ts : t ∈ S) :
    ∃ x y, (T s x ∧ c s x = a) ∧ (T y s ∧ c y s = a) ∧
      (R a s x ∧ R a x s) ∧ (R a s y ∧ R a y s) := by
  obtain ⟨x,h,p⟩ := TransGen.head'_iff.mp ((mat _ _ _).mp (both _ ss _ ts))
  obtain ⟨y,q,l⟩ := TransGen.tail'_iff.mp ((mat _ _ _).mp (both _ ts _ ss))
  exact ⟨x,y,h,l,⟨(mat _ _ _).mpr (.single h),
    (mat _ _ _).mpr (TransGen.trans_right p ((mat _ _ _).mp (both _ ts _ ss)))⟩,
    (mat _ _ _).mpr (TransGen.trans_left ((mat _ _ _).mp (both _ ss _ ts)) q),
    (mat _ _ _).mpr (.single l)⟩

private lemma croom [Fintype V]
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (irr : ∀ x, ¬ T x x)
    (fg : ∀ x, f (g x) = x)
    (miss : ∀ i x, ¬ R i x (f x))
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y) (ss : s ∈ S) (ab : a ≠ b) :
    5 ≤ S.ncard + {v | v ∉ S ∧ f v ∉ S ∧ g v ∉ S}.ncard := by
  let J := {v | v ∉ S ∧ f v ∉ S ∧ g v ∉ S}
  have sep : Disjoint S J := Set.disjoint_left.mpr fun _ h u => u.1 h
  change 5 ≤ S.ncard + J.ncard
  rw [← Set.ncard_union_eq sep]
  have mem (i) (all : ∀ u ∈ S, ∀ v ∈ S, R i u v)
      (v) (p : R i s v ∧ R i v s) : v ∈ S ∪ J := by
    by_cases h : v ∈ S
    · exact .inl h
    exact .inr ⟨h,fun e => miss i v (cjoin mat p.2 (all _ ss _ e)),
      fun e => cbackmiss fg miss i v (cjoin mat (all _ e _ ss) p.1)⟩
  have ma (u) (hu : u ∈ S) (v) (hv : v ∈ S) := (both _ hu _ hv).1
  have mb (u) (hu : u ∈ S) (v) (hv : v ∈ S) := (both _ hu _ hv).2
  obtain ⟨x,y,e,h,p,q⟩ := cneighbours mat ma ss ss
  obtain ⟨w,z,l,r,m,n⟩ := cneighbours mat mb ss ss
  have out {v} (a' : T s v) : s ≠ v := fun d => irr s (d.symm ▸ a')
  have into {v} (a' : T v s) : s ≠ v := fun d => irr s (d.symm ▸ a')
  have away {v u} (a' : T s v) (b' : T u s) : v ≠ u :=
    fun d => (tour _ _ (out a')).mp a' (d.symm ▸ b')
  refine cfive (Set.mem_union_left J ss) (mem a ma _ p) (mem a ma _ q)
    (mem b mb _ m) (mem b mb _ n) (out e.1) (into h.1) (out l.1) (into r.1)
    (away e.1 h.1) ?_ (away e.1 r.1) (away l.1 h.1).symm ?_ (away l.1 r.1)
  · exact fun d => ab (e.2.symm.trans (d.symm ▸ l.2))
  · exact fun d => ab (h.2.symm.trans (d.symm ▸ r.2))

/-- A counting lemma for nested sets. U x is the set at a short gap.
    If a position changes colour from one short gap to the next, it
    makes strict progress in the rank constructed below. We sum along
    a permutation so that the long gaps pay for all decreases. -/
private lemma crows [Fintype V] {D : V → V} {H W C : Set V}
    {U F : V → Set V} {col : V → Fin 3}
    (bij : Function.Bijective D)
    (sub : H ⊆ S) (next : ∀ x ∈ H, D x ∈ S)
    (here : ∀ x ∈ H, x ∈ U x) (skip : ∀ x ∈ H, D x ∉ U x)
    (nest : ∀ x ∈ H, ∀ y ∈ H, col x ≠ col y → U x ⊆ U y ∨ U y ⊆ U x)
    (label : ∀ x ∈ H, F x ⊆ W)
    (sep : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → F x = F y → y ∉ U x)
    (same : ∀ x ∈ H, D x ∈ H → col x = col (D x) → D x ∈ C) :
    S.ncard ≤ C.ncard + (S \ H).ncard * (1 + 2 ^ W.ncard) := by
  classical
  let Z (x : V) := {p : Set V | ∃ y ∈ H, ∃ v ∈ H,
    p = F y ∧ U y ⊆ U v ∧ U v ⊂ U x ∧ col v ≠ col x}
  have grow (x) (hx : x ∈ H) (dx : D x ∈ H) :
      Z x ⊆ Z (D x) ∧ (col x ≠ col (D x) → F x ∈ Z (D x)) := by
    by_cases e : col x = col (D x)
    · refine ⟨?_,fun h => (h e).elim⟩
      rintro p ⟨y,hy,v,hv,pf,yv,vx,ne⟩
      have d := ne.trans_eq e
      have rev : ¬ U (D x) ⊆ U v := fun h => skip _ hx (vx.1 (h (here _ dx)))
      exact ⟨y,hy,v,hv,pf,yv,⟨(nest _ hv _ dx d).resolve_right rev,rev⟩,d⟩
    have rev : ¬ U (D x) ⊆ U x := fun h => skip _ hx (h (here _ dx))
    have lt : U x ⊂ U (D x) := ⟨(nest _ hx _ dx e).resolve_right rev,rev⟩
    refine ⟨?_,fun _ => ⟨x,hx,x,hx,rfl,Set.Subset.rfl,lt,e⟩⟩
    rintro p ⟨y,hy,v,_,pf,yv,vx,_⟩
    exact ⟨y,hy,x,hx,pf,Set.Subset.trans yv vx.1,lt,e⟩
  have self (x) (hx : x ∈ H) : F x ∉ Z x := by
    rintro ⟨y,hy,v,_,pf,yv,vx,_⟩
    have ne : x ≠ y := fun e => vx.2 (e.symm ▸ yv)
    exact sep _ hx _ hy ne pf (vx.1 (yv (here _ hy)))
  have bound (x) (hx : x ∈ H) : (Z x).ncard < 2 ^ W.ncard := by
    rw [← Set.ncard_powerset W]
    refine Set.ncard_lt_ncard ?_
    refine ⟨?_,fun h => self _ hx (h (label _ hx))⟩
    rintro p ⟨y,hy,_,_,rfl,_⟩
    exact label _ hy
  let m (x) := if x ∈ H then (Z x).ncard else 0
  let count (A : Set V) (x : V) : ℕ := if x ∈ A then 1 else 0
  have sum (A : Set V) : (∑ x, count A x) = A.ncard := by
    have e : Finset.univ.filter (fun x => x ∈ A) = (Set.toFinite A).toFinset := by
      ext x
      simp
    simp only [count,Finset.sum_boole,e,Nat.cast_id]
    exact (Set.ncard_eq_toFinset_card A).symm
  let cost (y) := m y + count C y + count (S \ H) y * 2 ^ W.ncard
  have point (x) : m x + count H x ≤ cost (D x) := by
    by_cases h : x ∈ H
    case neg =>
      simp only [m,count,if_neg h,add_zero]
      exact Nat.zero_le _
    have le : m x + count H x = (Z x).ncard + 1 := by simp [m,count,h]
    rw [le]
    by_cases dx : D x ∈ H
    · obtain ⟨ss,hg⟩ := grow _ h dx
      have eq : m (D x) = (Z (D x)).ncard := if_pos dx
      unfold cost
      rw [eq]
      by_cases e : col x = col (D x)
      · have ct : count C (D x) = 1 := if_pos (same _ h dx e)
        have q := Set.ncard_mono ss
        omega
      · have q : (Z x).ncard < (Z (D x)).ncard :=
          Set.ncard_lt_ncard ⟨ss,fun l => self _ h (l (hg e))⟩
        omega
    · have ct : count (S \ H) (D x) = 1 := if_pos ⟨next _ h,dx⟩
      have q := bound _ h
      unfold cost
      rw [ct,one_mul]
      omega
  have p := Finset.sum_le_sum (s := Finset.univ) (fun x _ => point x)
  have perm : (∑ x, cost (D x)) = ∑ x, cost x := (Equiv.ofBijective D bij).sum_comp cost
  rw [perm,Finset.sum_add_distrib,sum] at p
  unfold cost at p
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sum,← Finset.sum_mul,sum] at p
  have dec : (S \ H).ncard + H.ncard = S.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset sub
  rw [Nat.mul_add,Nat.mul_one]
  omega

private lemma cbig [Fintype V]
    (h : 2 < S.ncard) (x y : V) :
    ∃ z ∈ S, z ≠ x ∧ z ≠ y := by
  by_contra bad
  have l : S ⊆ {x,y} := by
    intro z hz
    by_cases d : z = x
    · exact .inl d
    · exact .inr (show z = y from Classical.byContradiction fun e => bad ⟨z,hz,d,e⟩)
  have n := Set.ncard_mono l
  by_cases e : x = y
  · rw [e,show ({y,y} : Set V) = {y} by ext; simp,Set.ncard_singleton] at n
    omega
  · rw [Set.ncard_pair e] at n
    omega

private lemma cunique {H : Set V}
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (fg : ∀ x, f (g x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (force : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      R k (g x) y ∧ (∀ i, R i (g x) y → i = k) ∧
      R k x (f y) ∧ ∀ i, R i x (f y) → i = k)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (gap : ∀ x ∈ S, ∀ y ∈ S, g (g (g x)) = y → c x (g x) ≠ c (f y) y)
    (big : ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, z ≠ x ∧ z ≠ y)
    (sh : ∀ x, x ∈ H ↔ x ∈ S ∧ g (g (g x)) ∈ S)
    (hx : x ∈ H) (ys : y ∈ S) (p : R i y (g x)) : i = c x (g x) := by
  obtain ⟨xs,ts⟩ := (sh _).mp hx
  let t := g (g (g x))
  obtain ⟨z,zs,zx,zy⟩ := big _ xs _ ys
  have ik : i ≠ k := fun e =>
    unk _ ys _ zs zy.symm (cjoin mat (e ▸ p) (force _ xs _ zs zx.symm).1)
  have ne := gap _ xs _ ts rfl
  have u := (side _ xs).2
  have v := (side _ ts).1
  have it : i ≠ c (f t) t := by
    intro e
    have l : R i t y := by
      rcases ctwo ab ak bk ik with d|d
      · exact d.symm ▸ (both _ ts _ ys).1
      · exact d.symm ▸ (both _ ts _ ys).2
    apply miss i (f t)
    rw [show f (f t) = g x by simp only [t,fg]]
    exact cjoin mat (e.symm ▸ car mat (adj t)) (cjoin mat l p)
  unfold t at it
  omega

private lemma cnest_one {H : Set V}
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (fg : ∀ x, f (g x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (force : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      R k (g x) y ∧ (∀ i, R i (g x) y → i = k) ∧
      R k x (f y) ∧ ∀ i, R i x (f y) → i = k)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (sh : ∀ x, x ∈ H ↔ x ∈ S ∧ g (g (g x)) ∈ S)
    (uniq : ∀ x ∈ H, ∀ y ∈ S, ∀ i, R i y (g x) → i = c x (g x))
    (hx : x ∈ H) (hy : y ∈ H) (diff : c x (g x) ≠ c y (g y))
    (e : T (g x) (g y)) (r) (rs : r ∈ S) (u : T r (g x)) (v : T (g y) r) : False := by
  have xs := ((sh x).mp hx).1
  have ys := ((sh y).mp hy).1
  have xy : x ≠ y := fun d => diff (by rw [d])
  have nk : c (g x) (g y) ≠ k := fun d => cbackmiss fg miss k x
    (cjoin mat (d ▸ car mat e) (force _ ys _ xs xy.symm).1)
  have ne : c (g x) (g y) ≠ c x (g x) := by
    intro h
    have g := cjoin mat (car mat (cstepr fg adj x)) (h ▸ car mat e)
    exact diff (uniq _ hy _ xs _ g)
  have ry : y ≠ r := by
    intro d
    subst r
    exact cbackmiss fg miss _ y (car mat v)
  have col := (force _ ys _ rs ry).2.1 _ (car mat v)
  have i := uniq _ hx _ rs _ (car mat u)
  have bad := nr _ _ _ u e v (i.trans_ne ne.symm) (by rw [col]; exact nk)
  exact (side _ xs).2 (i.symm.trans (bad.trans col))

private lemma cnest {H : Set V}
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (fg : ∀ x, f (g x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (force : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      R k (g x) y ∧ (∀ i, R i (g x) y → i = k) ∧
      R k x (f y) ∧ ∀ i, R i x (f y) → i = k)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (sh : ∀ x, x ∈ H ↔ x ∈ S ∧ g (g (g x)) ∈ S)
    (uniq : ∀ x ∈ H, ∀ y ∈ S, ∀ i, R i y (g x) → i = c x (g x))
    (hx : x ∈ H) (hy : y ∈ H) (diff : c x (g x) ≠ c y (g y)) :
    {r | r ∈ S ∧ T r (g x)} ⊆ {r | r ∈ S ∧ T r (g y)} ∨
      {r | r ∈ S ∧ T r (g y)} ⊆ {r | r ∈ S ∧ T r (g x)} := by
  have incl (x y) (a' : x ∈ H) (b' : y ∈ H)
      (n : c x (g x) ≠ c y (g y)) (e : T (g x) (g y)) :
      {r | r ∈ S ∧ T r (g x)} ⊆ {r | r ∈ S ∧ T r (g y)} := by
    rintro r ⟨rs,u⟩
    refine ⟨rs,(tour _ _ ?_).mpr
      (cnest_one mat nr fg adj miss force side sh uniq a' b' n e _ rs u)⟩
    exact fun e' => (outside _ ((sh _).mp b').1).2.1 (e' ▸ rs)
  have xy : g x ≠ g y := fun d => diff (by rw [Function.LeftInverse.injective fg d])
  by_cases e : T (g x) (g y)
  · exact .inl (incl _ _ hx hy diff e)
  · exact .inr (incl _ _ hy hx diff.symm ((tour _ _ xy.symm).mpr e))

private lemma cjump {H : Set V}
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (fg : ∀ x, f (g x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (not3 : ∀ x ∈ S, g (g (g x)) ≠ x)
    (force : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      R k (g x) y ∧ (∀ i, R i (g x) y → i = k) ∧
      R k x (f y) ∧ ∀ i, R i x (f y) → i = k)
    (gap : ∀ x ∈ S, ∀ y ∈ S, g (g (g x)) = y → c x (g x) ≠ c (f y) y)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (sh : ∀ x, x ∈ H ↔ x ∈ S ∧ g (g (g x)) ∈ S)
    (uniq : ∀ x ∈ H, ∀ y ∈ S, ∀ i, R i y (g x) → i = c x (g x))
    (hx : x ∈ H) :
    T (g x) (g (g (g x))) ∧ c (g x) (g (g (g x))) = k := by
  obtain ⟨xs,ys⟩ := (sh _).mp hx
  let y := g (g (g x))
  have eq : f y = g (g x) := fg _
  have xy : x ≠ y := (not3 _ xs).symm
  have ne : g x ≠ y := fun h => (outside _ xs).2.1 (h.symm ▸ ys)
  have u : T (g x) (f y) := by rw [eq]; exact cstepr fg adj _
  have v : T (g x) y := by
    apply (tour _ _ ne).mpr
    intro h
    have hy := uniq _ hx _ ys _ (car mat h)
    have diff := gap _ xs _ ys rfl
    have d : c y (g x) ≠ c (f y) y := hy.trans_ne diff
    have first : c y (g x) ≠ c (g x) (f y) := fun e =>
      miss _ y (cjoin mat (car mat h) (e.symm ▸ car mat u))
    have last : c (g x) (f y) ≠ c (f y) y := by
      intro e
      have p : R (c (f y) y) y x := by
        rcases ctwo ab ak bk (side _ ys).1 with d'|d'
        · rw [d']; exact (both _ ys _ xs).1
        · rw [d']; exact (both _ ys _ xs).2
      exact cbackmiss fg miss _ x (cjoin mat (e ▸ car mat u) (cjoin mat (car mat (adj y)) p))
    exact d (nr _ _ _ h u (adj y) first last)
  exact ⟨v,(force _ xs _ ys xy).2.1 _ (car mat v)⟩

private lemma cstars {M L : Set V}
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (irr : ∀ x, ¬ T x x)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (ms : ∀ v, v ∈ M ↔
      (v ∉ S ∧ f v ∉ S ∧ g v ∉ S) ∧
      (∃ u ∈ S, R a v u ∨ R b v u) ∧ (∃ u ∈ S, R a u v ∨ R b u v) ∧
      ∃ u ∈ S, T v u ∧ c v u = k)
    (ls : ∀ v, v ∈ L ↔
      (v ∉ S ∧ f v ∉ S ∧ g v ∉ S) ∧
      (∃ u ∈ S, R a v u ∨ R b v u) ∧ (∃ u ∈ S, R a u v ∨ R b u v) ∧
      ∃ u ∈ S, T u v ∧ c u v = k) : Disjoint M L := by
  rw [Set.disjoint_left]
  intro u hu hv
  obtain ⟨x,xs,ux,ki⟩ := ((ms _).mp hu).2.2.2
  obtain ⟨y,ys,yu,kj⟩ := ((ls _).mp hv).2.2.2
  by_cases d : x = y
  · have xu : x ≠ u := fun e => irr u (e ▸ ux)
    exact (tour _ _ xu).mp (d.symm ▸ yu) ux
  exact unk _ ys _ xs (Ne.symm d) (cjoin mat (kj ▸ car mat yu) (ki ▸ car mat ux))

/-- The last arc of an indirect contact distinguishes two subsets. -/
private lemma csupport {M : Set V}
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (irr : ∀ x, ¬ T x x)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (miss : ∀ i x, ¬ R i x (f x))
    (hit : ∀ x y, y ≠ x → ((∃ i, R i x y) ↔ y ≠ f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (force : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      R k (g x) y ∧ (∀ i, R i (g x) y → i = k) ∧
      R k x (f y) ∧ ∀ i, R i x (f y) → i = k)
    (big : ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, z ≠ x ∧ z ≠ y)
    (ms : ∀ v, v ∈ M ↔
      (v ∉ S ∧ f v ∉ S ∧ g v ∉ S) ∧
      (∃ u ∈ S, R a v u ∨ R b v u) ∧ (∃ u ∈ S, R a u v ∨ R b u v) ∧
      ∃ u ∈ S, T v u ∧ c v u = k)
    (xs : x ∈ S) (ys : y ∈ S) (xy : x ≠ y)
    (bad : ¬ (T (g x) y ∧ c (g x) y = k)) :
    ∃ v ∈ M, (T v y ∧ c v y = k) ∧ ¬ (T v x ∧ c v x = k) := by
  obtain ⟨v,p,e⟩ := TransGen.tail'_iff.mp ((mat _ _ _).mp (force _ xs _ ys xy).1)
  have vy : v ≠ y := fun d => irr y (d ▸ e.1)
  have mv : v ≠ g x := fun d => bad (d ▸ e)
  have ky : R k v y := (mat _ _ _).mpr (.single e)
  have vx : R k (g x) v :=
    (mat _ _ _).mpr ((reflTransGen_iff_eq_or_transGen.mp p).resolve_left mv)
  have out : ¬ R k v x := fun h => cbackmiss fg miss k x (cjoin mat vx h)
  have away : ¬ R k x v := fun h => unk _ xs _ ys xy (cjoin mat h ky)
  have h : v ∉ S := fun l => unk _ l _ ys vy ky
  have f0 : f v ∉ S := by
    intro l
    have fx : f v ≠ x := fun d => mv ((gf v).symm.trans (congrArg g d))
    exact out (by simpa only [gf] using (force _ l _ xs fx).1)
  have g0 : g v ∉ S := by
    intro l
    obtain ⟨z,zs,zg,zy⟩ := big _ l _ ys
    have kz := (force _ zs _ l zg).2.2.1
    rw [fg] at kz
    exact unk _ zs _ ys zy (cjoin mat kz ky)
  have va := cchoose mat fg miss hit ab ak bk xs h f0 vx
  obtain ⟨i,a'⟩ := (hit _ _ (show v ≠ x from fun d => h (d.symm ▸ xs))).mpr
    (fun d => g0 (by rw [d,gf]; exact xs))
  have av : R a x v ∨ R b x v := by
    rcases ctwo ab ak bk (show i ≠ k from fun d => away (d ▸ a')) with d|d
    · exact .inl (d ▸ a')
    · exact .inr (d ▸ a')
  exact ⟨v,(ms _).mpr ⟨⟨h,f0,g0⟩,⟨x,xs,va⟩,⟨x,xs,av⟩,y,ys,e⟩,
    e,fun l => out ((mat _ _ _).mpr (.single l))⟩

private lemma ccommon {M : Set V}
    (support : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (¬ (T (g x) y ∧ c (g x) y = k)) →
      ∃ v ∈ M, (T v y ∧ c v y = k) ∧ ¬ (T v x ∧ c v x = k)) (xs : x ∈ S) (ys : y ∈ S) (xy : x ≠ y)
    (same : {v | v ∈ M ∧ T v x ∧ c v x = k} = {v | v ∈ M ∧ T v y ∧ c v y = k}) :
    T (g x) y ∧ c (g x) y = k := by
  by_contra h
  obtain ⟨v,vm,vy,vx⟩ := support _ xs _ ys xy h
  have e : v ∈ {v | v ∈ M ∧ T v x ∧ c v x = k} := by rw [same]; exact ⟨vm,vy⟩
  exact vx e.2

private lemma ccommon_not {M : Set V}
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (support : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (¬ (T (g x) y ∧ c (g x) y = k)) →
      ∃ v ∈ M, (T v y ∧ c v y = k) ∧ ¬ (T v x ∧ c v x = k))
    (xs : x ∈ S) (ys : y ∈ S) (xy : x ≠ y)
    (same : {v | v ∈ M ∧ T v x ∧ c v x = k} = {v | v ∈ M ∧ T v y ∧ c v y = k}) :
    y ∉ {r | r ∈ S ∧ T r (g x)} :=
  fun e => (tour _ _ (show g x ≠ y from fun d => (outside _ xs).2.1 (d.symm ▸ ys))).mp
    (ccommon support xs ys xy same).1 e.2

private lemma cchanged {M L : Set V}
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (fg : ∀ x, f (g x) = x)
    (adj : ∀ x, T (f x) x)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (support : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (¬ (T (g x) y ∧ c (g x) y = k)) →
      ∃ v ∈ M, (T v y ∧ c v y = k) ∧ ¬ (T v x ∧ c v x = k))
    (later : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (¬ (T y (f x) ∧ c y (f x) = k)) →
      ∃ v ∈ L, (T y v ∧ c y v = k) ∧ ¬ (T x v ∧ c x v = k))
    (xs : x ∈ S) (ys : y ∈ S) (xy : x ≠ y) (e : T x y)
    (diff : c (f x) x ≠ c x (g x)) (col : c x (g x) = c y (g y))
    (h : {v | v ∈ M ∧ T v x ∧ c v x = k} = {v | v ∈ M ∧ T v y ∧ c v y = k})
    (l : {v | v ∈ L ∧ T x v ∧ c x v = k} = {v | v ∈ L ∧ T y v ∧ c y v = k}) :
    False := by
  obtain ⟨gy,he⟩ := ccommon support ys xs xy.symm h.symm
  obtain ⟨p,le⟩ : T y (f x) ∧ c y (f x) = k := by
    by_contra n
    obtain ⟨v,m,u,w⟩ := later _ xs _ ys xy n
    have z : v ∈ {v | v ∈ L ∧ T x v ∧ c x v = k} := by rw [l]; exact ⟨m,u⟩
    exact w z.2
  have nk : c x y ≠ k := fun d => unk _ xs _ ys xy (d ▸ car mat e)
  have s := nr _ _ _ e p (adj _) (by rw [le]; exact nk)
    (by rw [le]; exact (side _ xs).1.symm)
  have t := nr _ _ _ (cstepr fg adj y) gy e (by rw [he]; exact (side _ ys).2)
    (by rw [he]; exact nk.symm)
  exact diff (s.symm.trans (t.symm.trans col.symm))

private lemma csignatures [Fintype V] {H M L : Set V}
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (fg : ∀ x, f (g x) = x)
    (adj : ∀ x, T (f x) x)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (support : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (¬ (T (g x) y ∧ c (g x) y = k)) →
      ∃ v ∈ M, (T v y ∧ c v y = k) ∧ ¬ (T v x ∧ c v x = k))
    (later : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (¬ (T y (f x) ∧ c y (f x) = k)) →
      ∃ v ∈ L, (T y v ∧ c y v = k) ∧ ¬ (T x v ∧ c x v = k))
    (sh : ∀ x, x ∈ H ↔ x ∈ S ∧ g (g (g x)) ∈ S)
    (nest : ∀ x ∈ H, ∀ y ∈ H, c x (g x) ≠ c y (g y) →
      {r | r ∈ S ∧ T r (g x)} ⊆ {r | r ∈ S ∧ T r (g y)} ∨
        {r | r ∈ S ∧ T r (g y)} ⊆ {r | r ∈ S ∧ T r (g x)}) :
    {x | x ∈ H ∧ c (f x) x ≠ c x (g x)}.ncard ≤ 2 ^ (M.ncard + L.ncard) := by
  classical
  let B (x : V) := ({v | v ∈ M ∧ T v x ∧ c v x = k},{v | v ∈ L ∧ T x v ∧ c x v = k})
  rw [Nat.pow_add,← Set.ncard_powerset M,← Set.ncard_powerset L,← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn B (fun _ _ => ⟨fun _ h => h.1,fun _ h => h.1⟩) ?_
  rintro x ⟨hx,u⟩ y ⟨hy,v⟩ h
  by_contra xy
  have xs := ((sh _).mp hx).1
  have ys := ((sh _).mp hy).1
  obtain ⟨r,l⟩ := Prod.mk.inj h
  have same : c x (g x) = c y (g y) := by
    by_contra diff
    rcases nest _ hx _ hy diff with m|m
    · exact ccommon_not tour outside support ys xs (Ne.symm xy) r.symm
        (m ⟨xs,cstepr fg adj _⟩)
    · exact ccommon_not tour outside support xs ys xy r
        (m ⟨ys,cstepr fg adj _⟩)
  by_cases e : T x y
  · exact cchanged mat nr fg adj unk side support later xs ys xy e u same r l
  · exact cchanged mat nr fg adj unk side support later ys xs (Ne.symm xy)
      ((tour _ _ (Ne.symm xy)).mpr e) v same.symm r.symm l.symm

private lemma cany {H : Set V}
    (fg : ∀ x, f (g x) = x)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (sh : ∀ x, x ∈ H ↔ x ∈ S ∧ g (g (g x)) ∈ S) [Fintype V] :
    (S \ H).ncard ≤ {v | v ∉ S ∧ f v ∉ S ∧ g v ∉ S}.ncard := by
  refine Set.ncard_le_ncard_of_injOn (fun x => g (g x)) ?_ ?_
  · rintro x ⟨xs,h⟩
    exact ⟨(outside _ xs).2.2,by rw [fg]; exact (outside _ xs).2.1,
      fun e => h ((sh _).mpr ⟨xs,e⟩)⟩
  · have ig : Function.Injective g := Function.LeftInverse.injective fg
    exact fun _ _ _ _ e => ig (ig e)

private lemma cquota [Fintype V] {H M L : Set V}
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (not3 : ∀ x ∈ S, g (g (g x)) ≠ x)
    (force : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      R k (g x) y ∧ (∀ i, R i (g x) y → i = k) ∧
      R k x (f y) ∧ ∀ i, R i x (f y) → i = k)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (gap : ∀ x ∈ S, ∀ y ∈ S, g (g (g x)) = y → c x (g x) ≠ c (f y) y)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (sh : ∀ x, x ∈ H ↔ x ∈ S ∧ g (g (g x)) ∈ S)
    (uniq : ∀ x ∈ H, ∀ y ∈ S, ∀ i, R i y (g x) → i = c x (g x))
    (support : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (¬ (T (g x) y ∧ c (g x) y = k)) →
      ∃ v ∈ M, (T v y ∧ c v y = k) ∧ ¬ (T v x ∧ c v x = k))
    (later : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (¬ (T y (f x) ∧ c y (f x) = k)) →
      ∃ v ∈ L, (T y v ∧ c y v = k) ∧ ¬ (T x v ∧ c x v = k)) :
    S.ncard ≤ 2 ^ (M.ncard + L.ncard) +
      {v | v ∉ S ∧ f v ∉ S ∧ g v ∉ S}.ncard * (1 + 2 ^ M.ncard) := by
  have nest (x) (hx : x ∈ H) (y) (hy : y ∈ H) (e : c x (g x) ≠ c y (g y)) :=
    cnest outside mat tour nr fg adj miss force side sh uniq hx hy e
  have count := csignatures mat tour nr fg adj outside unk side support later sh nest
  have gbij : Function.Bijective g :=
    ⟨Function.LeftInverse.injective fg,fun x => ⟨f x,gf x⟩⟩
  refine le_trans ?_ (Nat.add_le_add count (Nat.mul_le_mul_right _ (cany fg outside sh)))
  refine crows (D := fun x => g (g (g x))) (col := fun x => c x (g x))
    (F := fun x => {v | v ∈ M ∧ T v x ∧ c v x = k})
    (U := fun x => {r | r ∈ S ∧ T r (g x)}) (gbij.comp (gbij.comp gbij))
    (fun x h => ((sh _).mp h).1) (fun x h => ((sh _).mp h).2)
    (fun x h => ⟨((sh _).mp h).1,cstepr fg adj x⟩) ?_ nest
    (fun _ _ _ h => h.1) ?_ ?_
  · intro x hx h
    obtain ⟨xs,ys⟩ := (sh _).mp hx
    have ne : g x ≠ g (g (g x)) := fun e => (outside _ xs).2.1 (e.symm ▸ ys)
    exact (tour _ _ ne).mp (cjump mat tour nr fg adj miss ab ak bk both outside
      not3 force gap side sh uniq hx).1 h.2
  · intro x hx y hy
    exact ccommon_not tour outside support ((sh _).mp hx).1 ((sh _).mp hy).1
  · intro x hx hy e
    obtain ⟨xs,ys⟩ := (sh _).mp hx
    exact ⟨hy,fun h => gap _ xs _ ys rfl (e.trans h.symm)⟩

private lemma cfullquota [Fintype V] {M L : Set V}
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (irr : ∀ x, ¬ T x x)
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (hit : ∀ x y, y ≠ x → ((∃ i, R i x y) ↔ y ≠ f x))
    (not3 : ∀ x ∈ S, g (g (g x)) ≠ x)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (force : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      R k (g x) y ∧ (∀ i, R i (g x) y → i = k) ∧
      R k x (f y) ∧ ∀ i, R i x (f y) → i = k)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (big : ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, z ≠ x ∧ z ≠ y)
    (ms : ∀ v, v ∈ M ↔
      (v ∉ S ∧ f v ∉ S ∧ g v ∉ S) ∧
      (∃ u ∈ S, R a v u ∨ R b v u) ∧ (∃ u ∈ S, R a u v ∨ R b u v) ∧
      ∃ u ∈ S, T v u ∧ c v u = k)
    (ls : ∀ v, v ∈ L ↔
      (v ∉ S ∧ f v ∉ S ∧ g v ∉ S) ∧
      (∃ u ∈ S, R a v u ∨ R b v u) ∧ (∃ u ∈ S, R a u v ∨ R b u v) ∧
      ∃ u ∈ S, T u v ∧ c u v = k) :
    S.ncard ≤ 2 ^ (M.ncard + L.ncard) +
      {v | v ∉ S ∧ f v ∉ S ∧ g v ∉ S}.ncard * (1 + 2 ^ M.ncard) := by
  let H := {v | v ∈ S ∧ g (g (g v)) ∈ S}
  have sh (x) : x ∈ H ↔ x ∈ S ∧ g (g (g x)) ∈ S := Iff.rfl
  have gap (x) (xs : x ∈ S) (y) (ys : y ∈ S) := cgap mat fg adj miss ab ak bk both side xs ys
  have uq (x) (hx : x ∈ H) (y) (ys : y ∈ S) (i) (p : R i y (g x)) :=
    cunique mat fg adj miss ab ak bk both unk force side gap big sh hx ys p
  have rs : ∀ v, v ∈ L ↔ (v ∉ S ∧ g v ∉ S ∧ f v ∉ S) ∧
      (∃ u ∈ S, R a u v ∨ R b u v) ∧ (∃ u ∈ S, R a v u ∨ R b v u) ∧
      ∃ u ∈ S, T u v ∧ c u v = k := by
    intro v
    rw [ls]
    exact ⟨fun ⟨⟨x,y,z⟩,p,q,l⟩ => ⟨⟨x,z,y⟩,q,p,l⟩,
      fun ⟨⟨x,z,y⟩,q,p,l⟩ => ⟨⟨x,y,z⟩,p,q,l⟩⟩
  have rev : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      R k y (f x) ∧ (∀ i, R i y (f x) → i = k) ∧
      R k (g y) x ∧ ∀ i, R i (g y) x → i = k := by
    intro x xs y ys xy
    obtain ⟨u,v,w,r⟩ := force _ ys _ xs xy.symm
    exact ⟨w,r,u,v⟩
  exact cquota mat tour nr fg gf adj miss ab ak bk both outside
    not3 force side gap unk sh uq
    (fun _ hx _ hy => csupport mat irr fg gf miss hit ab ak bk unk force big ms hx hy)
    (fun _ hx _ hy => csupport (cback mat) irr gf fg (cbackmiss fg miss)
      (cbackhit fg gf hit) ab ak bk (fun _ u _ v n => unk _ v _ u n.symm) rev
      big rs hx hy)

private lemma cminquota [Fintype V] {M L : Set V}
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (irr : ∀ x, ¬ T x x)
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (hit : ∀ x y, y ≠ x → ((∃ i, R i x y) ↔ y ≠ f x))
    (not3 : ∀ x ∈ S, g (g (g x)) ≠ x)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (force : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      R k (g x) y ∧ (∀ i, R i (g x) y → i = k) ∧
      R k x (f y) ∧ ∀ i, R i x (f y) → i = k)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (big : ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, z ≠ x ∧ z ≠ y)
    (ms : ∀ v, v ∈ M ↔
      (v ∉ S ∧ f v ∉ S ∧ g v ∉ S) ∧
      (∃ u ∈ S, R a v u ∨ R b v u) ∧ (∃ u ∈ S, R a u v ∨ R b u v) ∧
      ∃ u ∈ S, T v u ∧ c v u = k)
    (ls : ∀ v, v ∈ L ↔
      (v ∉ S ∧ f v ∉ S ∧ g v ∉ S) ∧
      (∃ u ∈ S, R a v u ∨ R b v u) ∧ (∃ u ∈ S, R a u v ∨ R b u v) ∧
      ∃ u ∈ S, T u v ∧ c u v = k) :
    S.ncard ≤ 2 ^ (M.ncard + L.ncard) +
      {v | v ∉ S ∧ f v ∉ S ∧ g v ∉ S}.ncard * (1 + 2 ^ min M.ncard L.ncard) := by
  rcases le_total M.ncard L.ncard with e|e
  · rw [min_eq_left e]
    exact cfullquota mat tour irr nr fg gf adj miss hit not3 ab ak bk both unk outside force
      side big ms ls
  have rev : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      R k y (f x) ∧ (∀ i, R i y (f x) → i = k) ∧
      R k (g y) x ∧ ∀ i, R i (g y) x → i = k := by
    intro x xs y ys xy
    obtain ⟨u,v,w,r⟩ := force _ ys _ xs xy.symm
    exact ⟨w,r,u,v⟩
  have n3 : ∀ x ∈ S, f (f (f x)) ≠ x := by
    intro x xs h
    exact not3 _ xs (by simpa only [gf] using
      (congrArg (fun y => g (g (g y))) h.symm))
  have trs : {v | v ∉ S ∧ f v ∉ S ∧ g v ∉ S} = {v | v ∉ S ∧ g v ∉ S ∧ f v ∉ S} := by
    ext v
    exact and_congr_right fun _ => and_comm
  rw [min_eq_right e, Nat.add_comm M.ncard,trs]
  refine cfullquota (cback mat) (fun _ _ n => tour _ _ n.symm) irr (cbacknr nr)
    gf fg (cstepr fg adj) (cbackmiss fg miss) (cbackhit fg gf hit) n3 ab ak bk
    (fun _ h _ u => both _ u _ h) (fun _ h _ u n => unk _ u _ h n.symm)
    (crevsep gf outside) rev (fun _ h => (side _ h).symm) big ?_ ?_
  · intro v
    rw [ls]
    exact ⟨fun ⟨⟨x,y,z⟩,p,q,l⟩ => ⟨⟨x,z,y⟩,q,p,l⟩,
      fun ⟨⟨x,z,y⟩,q,p,l⟩ => ⟨⟨x,y,z⟩,p,q,l⟩⟩
  · intro v
    rw [ms]
    exact ⟨fun ⟨⟨x,y,z⟩,p,q,l⟩ => ⟨⟨x,z,y⟩,q,p,l⟩,
      fun ⟨⟨x,z,y⟩,q,p,l⟩ => ⟨⟨x,y,z⟩,p,q,l⟩⟩

private lemma cflanks
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (fg : ∀ x, f (g x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (not3 : ∀ x ∈ S, g (g (g x)) ≠ x)
    (force : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      R k (g x) y ∧ (∀ i, R i (g x) y → i = k) ∧
      R k x (f y) ∧ ∀ i, R i x (f y) → i = k)
    (big : ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, z ≠ x ∧ z ≠ y)
    (ss : s ∈ S) (ts : t ∈ S)
    (short : g (g (g s)) = t) (start : c s (g s) = a) (last : c (f t) t = b) :
    (T (g s) t ∧ c (g s) t = k) ∧ (T s (f t) ∧ c s (f t) = k) ∧
    ¬ R b t (g s) ∧ ¬ R a (f t) s := by
  have st : s ≠ t := fun d => not3 _ ss (short.trans d.symm)
  have h : f t = g (g s) := by rw [← short,fg]
  have e : f (f t) = g s := by rw [h,fg]
  have p : R a s (g s) := start ▸ car mat (cstepr fg adj s)
  have q : R b (f t) t := last ▸ car mat (adj t)
  have ban : ¬ R b t (g s) := fun j => miss b (f t)
    (by rw [e]; exact cjoin mat q j)
  have bad : ¬ R a (f t) s := fun j => miss a (f t)
    (by rw [e]; exact cjoin mat j p)
  have m : T (g s) (f t) := by rw [h]; exact cstepr fg adj _
  have da : c (g s) (f t) ≠ a := fun d =>
    miss a t (cjoin mat (both _ ts _ ss).1 (cjoin mat p (d ▸ car mat m)))
  have db : c (g s) (f t) ≠ b := fun d =>
    cbackmiss fg miss b s (cjoin mat (d ▸ car mat m) (cjoin mat q (both _ ts _ ss).2))
  have col := cj ak ab bk.symm da db
  obtain ⟨r,rs,rx,ry⟩ := big _ ss _ ts
  have l : T (g s) t := by
    apply (tour _ _ (show g s ≠ t from fun d => (outside _ ss).2.1 (d.symm ▸ ts))).mpr
    intro u
    have nk : c t (g s) ≠ k := fun d => unk _ ts _ rs ry.symm
      (cjoin mat (d ▸ car mat u) (force _ ss _ rs rx.symm).1)
    have nb : c t (g s) ≠ b := fun d => ban (d ▸ car mat u)
    exact nk ((nr _ _ _ m (adj t) u (by rw [last]; exact db)
      (by rw [last]; exact nb.symm)).symm.trans col)
  have n : T s (f t) := by
    apply (tour _ _ (show s ≠ f t from fun d => (outside _ ts).1 (d ▸ ss))).mpr
    intro u
    have nk : c (f t) s ≠ k := fun d => unk _ rs _ ss rx
      (cjoin mat (force _ rs _ ts ry).2.2.1 (d ▸ car mat u))
    have na : c (f t) s ≠ a := fun d => bad (d ▸ car mat u)
    exact nk ((nr _ _ _ u (cstepr fg adj s) m (by rw [start]; exact na)
      (by rw [start]; exact da.symm)).trans col)
  have f' := force _ ss _ ts st
  exact ⟨⟨l,f'.2.1 _ (car mat l)⟩,⟨n,f'.2.2.2 _ (car mat n)⟩,ban,bad⟩

/-- Two short gaps of the same type force exits on both sides. In
    particular two exterior positions lie outside both arc sets. -/
private lemma crepeat [Fintype V] {M L : Set V}
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (irr : ∀ x, ¬ T x x)
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (hit : ∀ x y, y ≠ x → ((∃ i, R i x y) ↔ y ≠ f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (not3 : ∀ x ∈ S, g (g (g x)) ≠ x)
    (force : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      R k (g x) y ∧ (∀ i, R i (g x) y → i = k) ∧
      R k x (f y) ∧ ∀ i, R i x (f y) → i = k)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (big : ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, z ≠ x ∧ z ≠ y)
    (ms : ∀ v, v ∈ M ↔
      (v ∉ S ∧ f v ∉ S ∧ g v ∉ S) ∧
      (∃ u ∈ S, R a v u ∨ R b v u) ∧ (∃ u ∈ S, R a u v ∨ R b u v) ∧
      ∃ u ∈ S, T v u ∧ c v u = k)
    (ls : ∀ v, v ∈ L ↔
      (v ∉ S ∧ f v ∉ S ∧ g v ∉ S) ∧
      (∃ u ∈ S, R a v u ∨ R b v u) ∧ (∃ u ∈ S, R a u v ∨ R b u v) ∧
      ∃ u ∈ S, T u v ∧ c u v = k)
    (ss : s ∈ S) (ts : t ∈ S) (xs : x ∈ S) (ys : y ∈ S) (sx : s ≠ x)
    (st : g (g (g s)) = t) (xy : g (g (g x)) = y)
    (cs : c s (g s) = a) (cx : c x (g x) = a) :
    let J := {v | v ∉ S ∧ f v ∉ S ∧ g v ∉ S}
    3 ≤ J.ncard ∧ M.ncard + L.ncard + 2 ≤ J.ncard := by
  intro J
  have pt : c (f t) t = b :=
    cj ab ak bk (fun e => cgap mat fg adj miss ab ak bk both side ss ts st (cs.trans e.symm))
      (side _ ts).1
  have py : c (f y) y = b :=
    cj ab ak bk (fun e => cgap mat fg adj miss ab ak bk both side xs ys xy (cx.trans e.symm))
      (side _ ys).1
  have ig : Function.Injective g := Function.LeftInverse.injective fg
  have ty : t ≠ y := fun e => sx (ig (ig (ig (st.trans (e.trans xy.symm)))))
  obtain ⟨l,r,nb,na⟩ := cflanks mat tour nr fg adj miss ab ak bk both unk outside
    not3 force big ss ts st cs pt
  obtain ⟨u,hu,au,bu,ub⟩ := cfull_rep mat tour nr fg gf adj miss hit ab ak bk both unk
    ss ts nb cs cx xs (force _ ss _ xs sx).1 l
  have rev (u v) (n : u ≠ v) : T v u ↔ ¬ T u v := tour _ _ n.symm
  have pair : ∀ u ∈ S, ∀ v ∈ S, R b v u ∧ R a v u :=
    fun _ hx _ hy => (both _ hy _ hx).symm
  obtain ⟨v,hv,vb,va,av⟩ := cfull_rep (cback mat) rev (cbacknr nr) gf fg
    (cstepr fg adj) (cbackmiss fg miss) (cbackhit fg gf hit) ab.symm bk ak pair
    (fun _ h _ w n => unk _ w _ h n.symm) ts ss na pt py ys (force _ ys _ ts ty.symm).2.2.1 r
  have into (z) (zs : z ∈ S) : R a (f z) z ∨ R b (f z) z := by
    rcases ctwo ab ak bk (side _ zs).1 with d|d
    · exact .inl (d ▸ car mat (adj _))
    · exact .inr (d ▸ car mat (adj _))
  have out (z) (zs : z ∈ S) : R b z (g z) ∨ R a z (g z) := by
    rcases ctwo ab ak bk (side _ zs).2 with d|d
    · exact .inr (d ▸ car mat (cstepr fg adj _))
    · exact .inl (d ▸ car mat (cstepr fg adj _))
  obtain ⟨uj,gj,no⟩ := cneighbour into mat fg miss both ss hu au bu (.inr ub)
  obtain ⟨_,fj,ni⟩ := cneighbour out (cback mat) gf (cbackmiss fg miss)
    pair ts hv vb va (.inr av)
  have np : ¬ (∃ z ∈ S, R a z (f v) ∨ R b z (f v)) := by
    rintro ⟨z,h,p⟩
    exact ni ⟨z,h,p.symm⟩
  have ne : g u ≠ f v := by
    intro e
    have n : s ≠ t := fun d => not3 _ ss (st.trans d.symm)
    refine cempty mat gf hit ab ak bk unk ss ts n gj ?_ no
    rw [e]
    exact np
  have e1 : g u ≠ u := fun e => no ⟨s,ss,.inr (e.symm ▸ ub)⟩
  have e2 : f v ≠ u := fun e => np ⟨s,ss,.inl (e.symm ▸ au)⟩
  have p1 : g u ∈ J := gj
  have p2 : f v ∈ J := ⟨fj.1,fj.2.2,fj.2.1⟩
  have n1 : g u ∉ M ∪ L := by
    rintro (m | m)
    · exact no ((ms _).mp m).2.1
    · exact no ((ls _).mp m).2.1
  have n2 : f v ∉ M ∪ L := by
    rintro (m | m)
    · exact np ((ms _).mp m).2.2.1
    · exact np ((ls _).mp m).2.2.1
  refine ⟨(Set.two_lt_ncard_iff (Set.toFinite J)).mpr
    ⟨_,_,u,p1,p2,uj,ne,e1,e2⟩,?_⟩
  have incl : insert (g u) (insert (f v) (M ∪ L)) ⊆ J := by
    rintro z (rfl|rfl|m|m)
    · exact p1
    · exact p2
    · exact ((ms _).mp m).1
    · exact ((ls _).mp m).1
  have h := Set.ncard_mono incl
  have n : g u ∉ insert (f v) (M ∪ L) := fun h => h.elim ne n1
  rw [Set.ncard_insert_of_notMem n,Set.ncard_insert_of_notMem n2,
    Set.ncard_union_eq (cstars mat tour irr unk ms ls)] at h
  exact h

private lemma csum_est (h : ℕ) (lo : 3 ≤ h) :
    2 ^ (h-2) + h * (1 + 2 ^ ((h-2)/2)) ≤ 2 ^ h := by
  induction h using Nat.strong_induction_on with
  | h h step =>
    by_cases small : h ≤ 4
    · interval_cases h <;> norm_num
    have ih := step (h-2) (by omega) (by omega)
    have e : 2 ^ h = 4 * 2 ^ (h-2) := by
      conv_lhs => rw [show h = 2+(h-2) by omega, pow_add]
      norm_num
    have d : 2 ^ (h-2) = 4 * 2 ^ (h-2-2) := by
      conv_lhs => rw [show h-2 = 2+(h-2-2) by omega, pow_add]
      norm_num
    have f : 2 ^ ((h-2)/2) = 2 * 2 ^ ((h-2-2)/2) := by
      conv_lhs => rw [show (h-2)/2 = 1+(h-2-2)/2 by omega,pow_add,pow_one]
    have m : h * (1 + 2 * 2 ^ ((h-2-2)/2)) ≤
        4 * ((h-2) * (1 + 2 ^ ((h-2-2)/2))) := by
      calc
        _ ≤ h * (2 * (1 + 2 ^ ((h-2-2)/2))) := Nat.mul_le_mul_left _ (by omega)
        _ = (h * 2) * (1 + 2 ^ ((h-2-2)/2)) := (Nat.mul_assoc _ _ _).symm
        _ ≤ (4 * (h-2)) * (1 + 2 ^ ((h-2-2)/2)) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := Nat.mul_assoc _ _ _
    rw [e,f]
    omega

private lemma ctotal_est (h r l d : ℕ)
    (star : d ≤ 2 ^ (r+l) + h*(1+2 ^ min r l))
    (lo : 3 ≤ h) (extra : r+l+2 ≤ h) : d ≤ 2 ^ h := by
  refine le_trans star (le_trans ?_ (csum_est h lo))
  have a : r+l ≤ h-2 := by omega
  have b : min r l ≤ (h-2)/2 := by omega
  exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) a)
    (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_refl 1) (Nat.pow_le_pow_right (by decide) b)))

private lemma cnorep_est (h : ℕ) (lo : 2 ≤ h) : h+2 ≤ 2^h := by
  induction h,lo using Nat.le_induction with
  | base => norm_num
  | succ t ht ih => rw [pow_succ]; omega

/-- The signatures give an exponential bound in the number of extra
    positions. This estimate is uniform in the size of S. -/
private lemma cest [Fintype V]
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (irr : ∀ x, ¬ T x x)
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (hit : ∀ x y, y ≠ x → ((∃ i, R i x y) ↔ y ≠ f x))
    (not3 : ∀ x ∈ S, g (g (g x)) ≠ x)
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (force : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      R k (g x) y ∧ (∀ i, R i (g x) y → i = k) ∧
      R k x (f y) ∧ ∀ i, R i x (f y) → i = k)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (ss : s ∈ S) :
    let h := {v | v ∉ S ∧ f v ∉ S ∧ g v ∉ S}.ncard
    2 ≤ h ∧ S.ncard ≤ 2^h := by
  classical
  intro h
  have room : 5 ≤ S.ncard + h := croom mat tour irr fg miss both ss ab
  by_cases d : 2 < S.ncard
  case neg =>
    have lo : 2 ≤ h := by omega
    have p := cnorep_est h lo
    exact ⟨lo,by omega⟩
  have big (x) (_ : x ∈ S) (y) (_ : y ∈ S) := cbig d x y
  let H := {v | v ∈ S ∧ g (g (g v)) ∈ S}
  have sh (x) : x ∈ H ↔ x ∈ S ∧ g (g (g x)) ∈ S := Iff.rfl
  let M := {v | (v ∉ S ∧ f v ∉ S ∧ g v ∉ S) ∧
    (∃ u ∈ S, R a v u ∨ R b v u) ∧ (∃ u ∈ S, R a u v ∨ R b u v) ∧
    ∃ u ∈ S, T v u ∧ c v u = k}
  let L := {v | (v ∉ S ∧ f v ∉ S ∧ g v ∉ S) ∧
    (∃ u ∈ S, R a v u ∨ R b v u) ∧ (∃ u ∈ S, R a u v ∨ R b u v) ∧
    ∃ u ∈ S, T u v ∧ c u v = k}
  by_cases rep : ∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ c x (g x) = c y (g y)
  case neg =>
    have nH : H.ncard ≤ 2 := by
      have n (x) (hx : x ∈ H) : c x (g x) ∈ ({a,b} : Set (Fin 3)) :=
        ctwo ab ak bk (side _ hx.1).2
      rw [← Set.ncard_pair ab]
      refine Set.ncard_le_ncard_of_injOn (fun x => c x (g x)) n ?_
      exact fun x hx y hy e => Classical.byContradiction fun ne => rep ⟨x,hx,y,hy,ne,e⟩
    have hi : H ⊆ S := fun _ hx => hx.1
    have p := Set.ncard_sdiff_add_ncard_of_subset hi
    have q : (S \ H).ncard ≤ h := cany fg outside sh
    have lo : 2 ≤ h := by omega
    have r := cnorep_est h lo
    exact ⟨lo,by omega⟩
  have quota : S.ncard ≤ 2 ^ (M.ncard + L.ncard) + h * (1 + 2 ^ min M.ncard L.ncard) :=
    cminquota (M := M) (L := L) mat tour irr nr fg gf adj miss hit not3 ab ak bk both
      unk outside force side big (fun _ => .rfl) (fun _ => .rfl)
  have left : 3 ≤ h ∧ M.ncard + L.ncard + 2 ≤ h := by
    obtain ⟨x,⟨xs,xt⟩,y,⟨ys,yt⟩,xy,same⟩ := rep
    rcases ctwo ab ak bk (side _ xs).2 with e|e
    · exact crepeat (M := M) (L := L) mat tour irr nr fg gf adj miss hit ab ak bk
        both unk outside not3 force side big (fun _ => .rfl) (fun _ => .rfl)
        xs xt ys yt xy rfl rfl e (same.symm.trans e)
    · refine crepeat (M := M) (L := L) mat tour irr nr fg gf adj miss hit ab.symm bk ak
        (fun _ u _ v => (both _ u _ v).symm) unk outside not3 force side big ?_ ?_
        xs xt ys yt xy rfl rfl e (same.symm.trans e)
      all_goals
        intro v
        exact ⟨fun ⟨u,⟨t,h,p⟩,⟨r,j,q⟩,w⟩ => ⟨u,⟨t,h,p.symm⟩,⟨r,j,q.symm⟩,w⟩,
          fun ⟨u,⟨t,h,p⟩,⟨r,j,q⟩,w⟩ => ⟨u,⟨t,h,p.symm⟩,⟨r,j,q.symm⟩,w⟩⟩
  exact ⟨by omega,ctotal_est _ _ _ _ quota left.1 left.2⟩

private lemma cneighborhood [Fintype V]
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (fg : ∀ x, f (g x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (force : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      R k (g x) y ∧ (∀ i, R i (g x) y → i = k) ∧
      R k x (f y) ∧ ∀ i, R i x (f y) → i = k)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (d : 2 < S.ncard) (u) (us : u ∈ S) (v) (vs : v ∈ S)
    (p : g (g (g u)) ∈ S) (q : g (g (g v)) ∈ S)
    (n : c u (g u) ≠ c v (g v)) :
    (∀ r ∈ S, T r (g u) → T r (g v)) ∨ (∀ r ∈ S, T r (g v) → T r (g u)) := by
  let H := {r | r ∈ S ∧ g (g (g r)) ∈ S}
  have sh (x) : x ∈ H ↔ x ∈ S ∧ g (g (g x)) ∈ S := Iff.rfl
  have gap (x) (xs : x ∈ S) (y) (ys : y ∈ S) := cgap mat fg adj miss ab ak bk both side xs ys
  have uq (x) (hx : x ∈ H) (y) (ys : y ∈ S) (i) (w : R i y (g x)) :=
    cunique mat fg adj miss ab ak bk both unk force side gap
      (fun r _ t _ => cbig d r t) sh hx ys w
  rcases cnest (x := u) (y := v) outside mat tour nr fg adj miss force side sh uq
    ⟨us,p⟩ ⟨vs,q⟩ n with h|h
  · exact .inl fun _ rs e => (h ⟨rs,e⟩).2
  · exact .inr fun _ rs e => (h ⟨rs,e⟩).2

private lemma csplit
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (miss : ∀ i x, ¬ R i x (f x))
    (hit : ∀ x y, y ≠ x → ((∃ i, R i x y) ↔ y ≠ f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (ss : s ∈ S) (ts : t ∈ S) (st : s ≠ t)
    (hm : m ∉ S) (fm : f m ∉ S) (gm : g m ∉ S)
    (mode : (R k (g s) m ∧ R k m t ∧ R a m s) ∨ (R k t m ∧ R k m (f s) ∧ R a s m)) :
    let F := fun d u v => R d u v ∧ ∀ h, R h u v → h = d
    (R k (g s) m ∧ R k m t ∧ F b (g t) m ∧ F b t (f m) ∧
      ∀ r ∈ S, (R a r m ∨ R b r m) ∧ R a m r ∧ ¬ R b m r ∧
        R b r (f m) ∧ ¬ R a r (f m)) ∨
    (R k t m ∧ R k m (f s) ∧ F b m (f t) ∧ F b (g m) t ∧
      ∀ r ∈ S, (R a m r ∨ R b m r) ∧ R a r m ∧ ¬ R b r m ∧
        R b (g m) r ∧ ¬ R a (g m) r) := by
  intro F
  rcases mode with ⟨u,v,h⟩|⟨u,v,h⟩
  · obtain ⟨q,j,l⟩ := cdetour mat fg gf miss hit ab ak bk both unk ss ts st hm gm v h
    exact .inl ⟨u,v,j,l,q⟩
  · obtain ⟨q,j,l⟩ := cdetour (cback mat) gf fg (cbackmiss fg miss)
      (cbackhit fg gf hit) ab ak bk (fun _ x _ y => both _ y _ x)
      (fun _ x _ y ne => unk _ y _ x ne.symm) ss ts st hm fm u h
    exact .inr ⟨u,v,j,l,q⟩

private lemma cswitch
    (joint : ∀ x ∈ S, ∀ y, (y ∈ S ↔ R a x y ∧ R a y x ∧ R b x y ∧ R b y x)) :
    ∀ x ∈ S, ∀ y, y ∈ S ↔ R b x y ∧ R b y x ∧ R a x y ∧ R a y x := by
  intro x hx y
  rw [joint _ hx]
  exact ⟨fun ⟨u,v,w,r⟩ => ⟨w,r,u,v⟩,fun ⟨u,v,w,r⟩ => ⟨w,r,u,v⟩⟩

private lemma cpublic [Fintype V] [Nonempty V]
    (mat : ∀ i x y, R i x y ↔ TransGen (fun u v => T u v ∧ c u v = i) x y)
    (tour : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (irr : ∀ x, ¬ T x x)
    (nr : ∀ x y z, T x y → T y z → T z x →
      c x y ≠ c y z → c y z ≠ c z x → c x y = c z x)
    (fg : ∀ x, f (g x) = x)
    (gf : ∀ x, g (f x) = x)
    (adj : ∀ x, T (f x) x)
    (miss : ∀ i x, ¬ R i x (f x))
    (hit : ∀ x y, y ≠ x → ((∃ i, R i x y) ↔ y ≠ f x))
    (ab : a ≠ b) (ak : a ≠ k) (bk : b ≠ k)
    (both : ∀ x ∈ S, ∀ y ∈ S, R a x y ∧ R b x y)
    (unk : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R k x y)
    (outside : ∀ x ∈ S, f x ∉ S ∧ g x ∉ S ∧ g (g x) ∉ S)
    (not3 : ∀ x ∈ S, g (g (g x)) ≠ x)
    (side : ∀ x ∈ S, c (f x) x ≠ k ∧ c x (g x) ≠ k)
    (direct : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (T (g x) y ∧ c (g x) y = k) ∧ (T x (f y) ∧ c x (f y) = k)) :
    4 * S.ncard ≤ Fintype.card V ∧
    (∀ x ∈ S, ∀ y ∈ S, T x y → c x y = c (f x) x ∧ c x y = c y (g y)) ∧
    (∀ x ∈ S, ∀ y ∈ S, g (g (g x)) = y → c x (g x) ≠ c (f y) y) ∧
    (∃ i : Fin 3, i ≠ k ∧
      (∀ x ∈ S, c (f x) x = i ∨ c x (g x) = i) ∧
      (∀ x ∈ S, ∀ y ∈ S, c (f x) x ≠ i → c (f y) y ≠ i → x = y) ∧
      (∀ x ∈ S, ∀ y ∈ S, c x (g x) ≠ i → c y (g y) ≠ i → x = y)) := by
  have dir (x) (xs : x ∈ S) (y) (ys : y ∈ S) := cdir mat fg adj irr nr unk side direct xs ys
  have pal (x) (xs : x ∈ S) (y) (ys : y ∈ S) := cpal tour dir xs ys
  have gap (x) (xs : x ∈ S) (y) (ys : y ∈ S) := cgap mat fg adj miss ab ak bk both side xs ys
  exact ⟨cfour fg gf outside not3 side pal gap
    (fun _ xs => cassign mat tour nr fg gf adj miss hit ab ak bk both unk outside
      not3 side pal gap direct xs),dir,gap,cmajority side pal⟩

/-- A shifted K-reach factors through a vertex outside the three
    copies of the intersection. The two clauses allow both directions. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → Fin 3)
    (f : V → V), let R := fun i => TransGen (fun u v => G.Adj u v ∧ c u v = i)
    IsTournament G →
    (∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a) →
    (∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ) →
    (∀ v, G.Adj (f v) v) →
    (∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v)) →
    ∀ z, let y := f z; let x := f y; let a := c x y; let b := c y z
      a ≠ b → G.Adj x z → ∀ k, k ≠ a → k ≠ b →
      ∀ w, G.Adj z w → c z w = k → G.Adj w x → c w x = k →
      (G.Adj y w ∧ c y w = a) ∨ (G.Adj w y ∧ c w y = b) →
      ∀ g : V → V, (∀ r, f (g r) = r) → (∀ r, g (f r) = r) →
      ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ∀ S : Set V,
      (∀ u ∈ S, ∀ v, v ∈ S ↔ R i u v ∧ R i v u ∧ R j u v ∧ R j v u) →
      ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      let J := {v | v ∉ S ∧ f v ∉ S ∧ g v ∉ S}
      let F := fun d u v => R d u v ∧ ∀ h, R h u v → h = d
      3 * S.ncard + J.ncard = Fintype.card V → 2 ≤ J.ncard →
      5 ≤ S.ncard + J.ncard → S.ncard ≤ 2 ^ J.ncard →
      (2 < S.ncard → ∀ u ∈ S, ∀ v ∈ S, g (g (g u)) ∈ S → g (g (g v)) ∈ S →
        c u (g u) ≠ c v (g v) →
          (∀ r ∈ S, G.Adj r (g u) → G.Adj r (g v)) ∨
          (∀ r ∈ S, G.Adj r (g v) → G.Adj r (g u))) →
      (∀ u ∈ S, f u ∉ S ∧ g u ∉ S ∧ g (g u) ∉ S) →
      (∀ u ∈ S, c (f u) u ≠ l ∧ c u (g u) ≠ l) →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ R l u v ∧ F l (g u) v ∧ F l u (f v)) →
      ∀ m ∈ J,
      (R l (g s) m ∧ R l m t ∧ F j (g t) m ∧ F j t (f m) ∧
        ∀ r ∈ S, (R i r m ∨ R j r m) ∧ R i m r ∧ ¬ R j m r ∧
          R j r (f m) ∧ ¬ R i r (f m)) ∨
      (R l t m ∧ R l m (f s) ∧ F j m (f t) ∧ F j (g m) t ∧
        ∀ r ∈ S, (R i m r ∨ R j m r) ∧ R i r m ∧ ¬ R j r m ∧
          R j (g m) r ∧ ¬ R i (g m) r) → False

/-- The exceptional triangle on one member and the two cycle neighbours
    of the other. Both cross reaches in colour j are indirect. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → Fin 3)
    (f : V → V), let R := fun i => TransGen (fun u v => G.Adj u v ∧ c u v = i)
    IsTournament G →
    (∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a) →
    (∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ) →
    (∀ v, G.Adj (f v) v) →
    (∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v)) →
    ∀ z, let y := f z; let x := f y; let a := c x y; let b := c y z
      a ≠ b → G.Adj x z → ∀ k, k ≠ a → k ≠ b →
      ∀ w, G.Adj z w → c z w = k → G.Adj w x → c w x = k →
      (G.Adj y w ∧ c y w = a) ∨ (G.Adj w y ∧ c w y = b) →
      ∀ g : V → V, (∀ r, f (g r) = r) → (∀ r, g (f r) = r) →
      ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ∀ S : Set V,
      (∀ u ∈ S, ∀ v, v ∈ S ↔ R i u v ∧ R i v u ∧ R j u v ∧ R j v u) →
      ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ m, m ∉ S → f m ∉ S → g m ∉ S →
        (R l (g u) m → R l m v → False) ∧ (R l v m → R l m (f u) → False)) →
      let E := fun u v => G.Adj u v ∧ c u v = l
      let F := fun u v => R j u v ∧ ∀ h, R h u v → h = j
      (∀ u ∈ S, f u ∉ S ∧ g u ∉ S ∧ g (g u) ∉ S) →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ R l u v ∧ R l (g u) v ∧ R l u (f v)) →
      S = {s,t} → 11 ≤ Fintype.card V →
      E (g s) (f s) → E (f s) t → E t (g s) →
      c s (g s) = i → c (f s) s = i → c t (g t) = i → c (f t) t = i →
      F (g s) (f t) → ¬ G.Adj (g s) (f t) → F (g t) (f s) → ¬ G.Adj (g t) (f s) →
      F (g (g s)) t → F t (f (f s)) →
      ((E (g t) s ∧ E s (f t)) ∨ (E (g t) (f t) ∧ E (f t) s ∧ E s (g t))) → False

/-- Direct contacts throughout the intersection. The two lists of
    adjacent step colours are constant apart from at most one entry each. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → Fin 3)
    (f : V → V), let R := fun i => TransGen (fun u v => G.Adj u v ∧ c u v = i)
    IsTournament G →
    (∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a) →
    (∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ) →
    (∀ v, G.Adj (f v) v) →
    (∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v)) →
    ∀ z, let y := f z; let x := f y; let a := c x y; let b := c y z
      a ≠ b → G.Adj x z → ∀ k, k ≠ a → k ≠ b →
      ∀ w, G.Adj z w → c z w = k → G.Adj w x → c w x = k →
      (G.Adj y w ∧ c y w = a) ∨ (G.Adj w y ∧ c w y = b) →
      ∀ g : V → V, (∀ r, f (g r) = r) → (∀ r, g (f r) = r) →
      ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ∀ S : Set V,
      (∀ u ∈ S, ∀ v, v ∈ S ↔ R i u v ∧ R i v u ∧ R j u v ∧ R j v u) →
      ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ m, m ∉ S → f m ∉ S → g m ∉ S →
        (R l (g u) m → R l m v → False) ∧ (R l v m → R l m (f u) → False)) →
      4 * S.ncard ≤ Fintype.card V → 5 ≤ S.ncard + (Fintype.card V - 3 * S.ncard) →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ R l u v) →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v →
        (G.Adj (g u) v ∧ c (g u) v = l) ∧ (G.Adj u (f v) ∧ c u (f v) = l)) →
      (∀ u ∈ S, f u ∉ S ∧ g u ∉ S ∧ g (g u) ∉ S) →
      (∀ u ∈ S, c (f u) u ≠ l ∧ c u (g u) ≠ l) →
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u v = c (f u) u ∧ c u v = c v (g v)) →
      (∀ u ∈ S, ∀ v ∈ S, g (g (g u)) = v → c u (g u) ≠ c (f v) v) →
      (∃ d, d ≠ l ∧ (∀ u ∈ S, c (f u) u = d ∨ c u (g u) = d) ∧
        (∀ u ∈ S, ∀ v ∈ S, c (f u) u ≠ d → c (f v) v ≠ d → u = v) ∧
        (∀ u ∈ S, ∀ v ∈ S, c u (g u) ≠ d → c v (g v) ≠ d → u = v)) → False

theorem main : H1 → H2 → H3 →
    OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2.H1 := by
  intro h1 h2 h3 V inst ne G c f R tour nr orb adj hit
    z y x A B change xz h ha hb w zw ck wx cl spoke
    u v a b k uv ab ak bk au av bu bv _ _
  have mat (i p q) : R i p q ↔ TransGen (fun r l => G.Adj r l ∧ c r l = i) p q := Iff.rfl
  have miss (i p) : ¬ R i p (f p) :=
    fun r => (hit p _ (fun e => tour.1 p (by simpa only [e] using adj p))).mp ⟨i,r⟩ rfl
  let g := Function.invFun f
  have fg : ∀ p, f (g p) = p := Function.rightInverse_invFun (csurj orb)
  have gf : ∀ p, g (f p) = p :=
    Function.leftInverse_invFun (Finite.injective_iff_surjective.mpr (csurj orb))
  let S := {r | R a u r ∧ R a r u ∧ R b u r ∧ R b r u}
  have us : u ∈ S := ⟨cjoin mat au av,cjoin mat au av,cjoin mat bu bv,cjoin mat bu bv⟩
  have vs : v ∈ S := ⟨au,av,bu,bv⟩
  have joint := cjoint (S := S) (s := u) (a := a) (b := b) mat (fun _ => .rfl)
  have both := cmut joint
  have two (p) (hp : p ∈ S) : ∃ q ∈ S, p ≠ q := by
    by_cases e : p = u
    · exact ⟨v,vs,e.trans_ne uv⟩
    · exact ⟨u,us,e⟩
  have unk (p) (ps : p ∈ S) (q) (qs : q ∈ S) (e : p ≠ q) :=
    cnothree mat fg gf miss hit ab ak bk e (both _ ps _ qs).1 (both _ ps _ qs).2
  have force (p) (ps : p ∈ S) (q) (qs : q ∈ S) :=
    cforced mat fg gf miss hit ab ak bk both ps qs
  have side (p) (ps : p ∈ S) := cside mat fg adj unk force two ps
  have outside (p) (ps : p ∈ S) := csep mat fg adj miss ab ak bk both side ps
  have not3 (p) (ps : p ∈ S) := cno3 fg two outside orb ps
  have count := ccount fg gf outside
  have room := croom mat tour.2 tour.1 fg miss both us ab
  have nest := cneighborhood mat tour.2 nr fg adj miss ab ak bk both unk outside force side
  obtain ⟨lo,hi⟩ := cest mat tour.2 tour.1 nr fg gf adj miss hit not3 ab ak bk both unk
    outside force side us
  have nod : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ m, m ∉ S → f m ∉ S → g m ∉ S →
      (R k (g s) m → R k m t → False) ∧ (R k t m → R k m (f s) → False) := by
    intro s ss t ts st m hm fm gm
    have send (i j : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
        (center : ∀ p ∈ S, ∀ q, q ∈ S ↔ R i p q ∧ R i q p ∧ R j p q ∧ R j q p)
        (mode : (R k (g s) m ∧ R k m t ∧ R i m s) ∨
          (R k t m ∧ R k m (f s) ∧ R i s m)) : False := by
      refine h1 V G c f tour nr orb adj hit z change xz h ha hb w zw ck wx cl spoke
        g fg gf i j k ij ik jk S center s ss t ts st count lo room hi nest outside side ?_
        m ⟨hm,fm,gm⟩ (csplit mat fg gf miss hit ij ik jk (cmut center) unk ss ts st hm fm gm mode)
      intro p ps q qs d
      obtain ⟨i1,i2,i3,i4⟩ := force _ ps _ qs d
      exact ⟨unk _ ps _ qs d,⟨i1,i2⟩,i3,i4⟩
    constructor
    · intro r l
      rcases cchoose mat fg miss hit ab ak bk ss hm fm r with e|e
      · exact send a b ab ak bk joint (.inl ⟨r,l,e⟩)
      · exact send b a ab.symm bk ak (cswitch joint) (.inl ⟨r,l,e⟩)
    · intro r l
      rcases cchoose (cback mat) gf (cbackmiss fg miss) (cbackhit fg gf hit)
        ab ak bk ss hm gm l with e|e
      · exact send a b ab ak bk joint (.inr ⟨r,l,e⟩)
      · exact send b a ab.symm bk ak (cswitch joint) (.inr ⟨r,l,e⟩)
  have safe (p) (ps : p ∈ S) (q) (qs : q ∈ S) :=
    cexception mat tour.2 tour.1 fg gf miss unk outside force nod ps qs
  have atBoth (s) (ss : s ∈ S) (t) (ts : t ∈ S) (st : s ≠ t) :
      (G.Adj (g s) t ∧ c (g s) t = k) ∧ (G.Adj t (f s) ∧ c t (f s) = k) := by
    rcases safe _ ss _ ts st with d|⟨p,q,r,card⟩
    · exact d
    exfalso
    have send (i j : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
        (center : ∀ p ∈ S, ∀ q, q ∈ S ↔ R i p q ∧ R i q p ∧ R j p q ∧ R j q p)
        (sp : c s (g s) = i) : False := by
      obtain ⟨n,⟨ps,tp,pt⟩,⟨u1,u2,u3⟩,⟨v1,v2,v3⟩,b1,b2⟩ :=
        celeven mat tour.2 tour.1 nr fg gf adj miss hit orb ij ik jk (cmut center)
          unk center side outside safe ss ts st card ⟨p,q,r⟩ sp
      refine h2 V G c f tour nr orb adj hit z change xz h ha hb w zw ck wx cl spoke
        g fg gf i j k ij ik jk S center s ss t ts st nod outside ?_ card n p q r
        sp ps tp pt ⟨u1,u2⟩ u3 ⟨v1,v2⟩ v3 b1 b2 ?_
      · exact fun _ a' _ b' e =>
          ⟨unk _ a' _ b' e,(force _ a' _ b' e).1,(force _ a' _ b' e).2.2.1⟩
      · rcases safe _ ts _ ss st.symm with d|⟨u',v',w',_⟩
        · exact .inl d
        · exact .inr ⟨u',v',w'⟩
    rcases ctwo ab ak bk (side _ ss).2 with l|l
    · exact send a b ab ak bk joint l
    · exact send b a ab.symm bk ak (cswitch joint) l
  have direct (p) (ps : p ∈ S) (q) (qs : q ∈ S) (d : p ≠ q) :=
    And.intro (atBoth _ ps _ qs d).1 (atBoth _ qs _ ps d.symm).2
  obtain ⟨four,color,gap,majority⟩ := cpublic mat tour.2 tour.1 nr fg gf adj miss hit
    ab ak bk both unk outside not3 side direct
  exact h3 V G c f tour nr orb adj hit z change xz h ha hb w zw ck wx cl spoke
    g fg gf a b k ab ak bk S joint u us v vs uv nod four (by omega) unk direct
      outside side color gap majority

end OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2_H1_R1
