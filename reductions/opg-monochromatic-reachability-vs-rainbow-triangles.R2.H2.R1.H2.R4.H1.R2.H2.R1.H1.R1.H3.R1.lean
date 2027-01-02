import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2_H2_R1_H1_R1
import Mathlib

-- Credit: @Qwert-ly
-- SPDX-License-Identifier: Apache-2.0

/-!
# Forced orders of mutually exclusive pairs

For a fixed colour h write L for the exclusive reaches with the mutual
pairs removed. Inside an h-component every L edge carries a reverse
reach in one of the two other colours. H1 isolates the shortest-path
argument for detecting a change of these colours.

Order a mutual pair by a decreasing rank X for L. If its order is
forced, the change yields another mutual pair two steps apart inside
the same rank interval. The middle vertex is a strict extremum of H,
and each of its two spanning steps excludes a specified colour.
Otherwise an order with just this pair tied still decreases on L.

H2 asks for the remaining contradiction with this dichotomy, the
marked return path and the component size bound.
-/

namespace OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2_H2_R1_H1_R1_H3_R1

open Relation
open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles

/-- In a shortest D path neither transitive relation covers the whole
path if it misses the endpoints. A change occurs on two edges with
no shortcut. The prefix and suffix may be empty. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (D A B : V → V → Prop),
    (∀ ⦃p q r⦄, A p q → A q r → A p r) →
    (∀ ⦃p q r⦄, B p q → B q r → B p r) →
    (∀ ⦃p q⦄, D p q → A p q ∨ B p q) →
    ∀ u v, TransGen D u v → ¬ A u v → ¬ B u v →
    ∃ p q r, (u = p ∨ TransGen D u p) ∧ (r = v ∨ TransGen D r v) ∧
      D p q ∧ D q r ∧ ¬ D p r ∧
      ((A p q ∧ B q r) ∨ (B p q ∧ A q r))

variable {V : Type} {R : Fin 3 → V → V → Prop} {f : V → V}
variable {i j h : Fin 3} {u v p q r : V} {D : V → V → Prop}

private lemma remaining {d : Fin 3} (ij : i ≠ j) (ih : i ≠ h) (jh : j ≠ h)
    (di : d ≠ i) (dj : d ≠ j) : d = h := by omega

private lemma decrease {X : V → ℕ} (down : ∀ ⦃s t⦄, D s t → X t < X s)
    (path : TransGen D u v) : X v < X u := by
  induction path with
  | single e => exact down e
  | tail _ e ih => exact lt_trans (down e) ih

/-- Put the strict ancestors of either endpoint above the tied pair.
All other vertices keep their old order below it. -/
private lemma tie [Fintype V] (X : V → ℕ) (inj : Function.Injective X)
    (down : ∀ ⦃s t⦄, D s t → X t < X s)
    (uv : ¬ TransGen D u v) (vu : ¬ TransGen D v u) :
    ∃ Y : V → ℕ, Y u = Y v ∧ (∀ ⦃s t⦄, D s t → Y t < Y s) ∧
      ∀ s t, Y s = Y t → s = t ∨ (s = u ∧ t = v) ∨ (s = v ∧ t = u) := by
  classical
  let above := fun s => TransGen D s u ∨ TransGen D s v
  let mid := fun s => s = u ∨ s = v
  have au : ¬ above u := fun e => lt_irrefl _ (decrease down (e.resolve_right uv))
  have av : ¬ above v := fun e => lt_irrefl _ (decrease down (e.resolve_left vu))
  have sep {s} (a : above s) : ¬ mid s := by
    rintro (rfl | rfl)
    · exact au a
    exact av a
  obtain ⟨m, _, high⟩ := Set.exists_max_image Set.univ X (Set.toFinite _)
    (show (Set.univ : Set V).Nonempty from ⟨u, Set.mem_univ _⟩)
  have bound (s) := high s (Set.mem_univ s)
  let Y := fun s => if above s then X m + 2 + X s else if mid s then X m + 1 else X s
  refine ⟨Y, ?_, ?_, ?_⟩
  · simp only [Y, if_neg au, if_neg av, if_pos (show mid u from Or.inl rfl),
      if_pos (show mid v from Or.inr rfl)]
  · intro s t e
    have lt := down e
    have up : above t → above s := fun a => a.imp (fun l => l.head e) (fun l => l.head e)
    have step : mid t → above s := by
      rintro (rfl | rfl)
      · exact Or.inl (.single e)
      exact Or.inr (.single e)
    have bt := bound t
    unfold Y
    by_cases a : above s
    · rw [if_pos a]
      split_ifs <;> omega
    have b : ¬ above t := fun l => a (up l)
    have c : ¬ mid t := fun l => a (step l)
    rw [if_neg b, if_neg c, if_neg a]
    split <;> omega
  intro s t eq
  have bs := bound s
  have bt := bound t
  by_cases sm : mid s
  · have sn : ¬ above s := fun a => sep a sm
    have tm : mid t := by
      by_contra no
      unfold Y at eq
      rw [if_neg sn, if_pos sm, if_neg no] at eq
      split at eq <;> omega
    rcases sm with e | e <;> rcases tm with d | d <;> simp [e, d]
  have same : X s = X t := by
    unfold Y at eq
    rw [if_neg sm] at eq
    split_ifs at eq <;> omega
  exact Or.inl (inj same)

/-- Every monochromatic component containing a mutual pair has at
least three vertices. Its image under f is disjoint from it. -/
private lemma size [Fintype V] {E : Fin 3 → V → V → Prop}
    (opp : ∀ ⦃d s t⦄, E d s t → E d t s → False)
    (inj : Function.Injective f) (miss : ∀ s d, ¬ TransGen (E d) s (f s))
    (ne : u ≠ v) (uv : TransGen (E h) u v) (vu : TransGen (E h) v u) :
    6 ≤ Fintype.card V := by
  have middle {s t} (l : TransGen (E h) s t) (n : ¬ E h s t) :
      ∃ b, b ≠ s ∧ b ≠ t ∧ TransGen (E h) s b ∧ TransGen (E h) b t := by
    obtain ⟨b, e, a⟩ := TransGen.head'_iff.mp l
    have bs : b ≠ s := fun eq => opp e (by subst b; exact e)
    have bt : b ≠ t := fun eq => n (eq ▸ e)
    exact ⟨b, bs, bt, .single e, (reflTransGen_iff_eq_or_transGen.mp a).resolve_left bt.symm⟩
  obtain ⟨b, bu, bv, ub, bU⟩ : ∃ b, b ≠ u ∧ b ≠ v ∧
      TransGen (E h) u b ∧ TransGen (E h) b u := by
    by_cases a : E h u v
    · obtain ⟨b, bv, bu, vb, bU⟩ := middle vu (opp a)
      exact ⟨b, bu, bv, uv.trans vb, bU⟩
    obtain ⟨b, bu, bv, ub, bv'⟩ := middle uv a
    exact ⟨b, bu, bv, ub, bv'.trans vu⟩
  let S := {s | TransGen (E h) u s ∧ TransGen (E h) s u}
  have sub : ({b, u, v} : Set V) ⊆ S :=
    Set.insert_subset ⟨ub, bU⟩ (Set.insert_subset ⟨uv.trans vu, uv.trans vu⟩
      (Set.singleton_subset_iff.mpr ⟨uv, vu⟩))
  have low := Set.ncard_mono sub
  rw [Set.ncard_insert_of_notMem (by simp [bu, bv]),
      Set.ncard_insert_of_notMem (by simp [ne]), Set.ncard_singleton] at low
  have dj : Disjoint (f '' S) S := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, a, rfl⟩ d
    exact miss s h (a.2.trans d.1)
  have high := Set.ncard_mono (Set.subset_univ (f '' S ∪ S))
  rw [Set.ncard_union_eq dj, Set.ncard_image_of_injective _ inj,
      Set.ncard_univ, Nat.card_eq_fintype_card] at high
  omega

/-- A path with a return in h stays in one h-component. -/
private lemma internalPath
    (tr : ∀ ⦃d s t b⦄, R d s t → R d t b → R d s b)
    (link : ∀ ⦃s t⦄, D s t → R h s t)
    (l : TransGen D u v) (back : R h v u) :
    TransGen (fun s t => D s t ∧ R h t s) u v := by
  have reach {s t} (a : TransGen D s t) : R h s t := by
    induction a with
    | single e => exact link e
    | tail _ e ih => exact tr ih (link e)
  revert back
  induction l with
  | single e => exact fun back => .single ⟨e, back⟩
  | tail a e ih =>
    intro back
    exact (ih (tr (link e) back)).tail ⟨e, tr back (reach a)⟩

/-- If s reaches t in two colours and t has just the h return,
the remaining colour cannot enter s on its spanning step, or leave t
on its spanning step. -/
private lemma excluded
    (tr : ∀ ⦃d s t b⦄, R d s t → R d t b → R d s b)
    (inj : Function.Injective f) (miss : ∀ s d, ¬ R d s (f s))
    (hit : ∀ s t, t ≠ s → ((∃ d, R d s t) ↔ t ≠ f s))
    (ij : i ≠ j) (ih : i ≠ h) (jh : j ≠ h)
    (ne : u ≠ v) (a : R i u v) (b : R h u v)
    (only : ∀ ⦃d⦄, R d v u → d = h) :
    ¬ R j (f u) u ∧ ∀ s, f s = v → ¬ R j v s := by
  have lock {d} (ni : d ≠ i) (nh : d ≠ h) : d = j := remaining ih ij jh.symm ni nh
  constructor
  · have nv : f u ≠ v := fun e => miss u i (e.symm ▸ a)
    obtain ⟨d, l⟩ := (hit v (f u) nv).mpr (fun e => ne (inj e))
    have eq : d = j := lock (fun e => miss u i (tr a (e ▸ l)))
      (fun e => miss u h (tr b (e ▸ l)))
    exact fun t => jh (only (tr (eq ▸ l) t))
  intro s fs t
  have us : u ≠ s := by
    intro e
    subst s
    exact miss u i (fs.symm ▸ a)
  obtain ⟨d, l⟩ := (hit s u us).mpr (fun e => ne (e.trans fs))
  have no (m) (c : R m s v) : False := miss s m (fs.symm ▸ c)
  have eq : d = j := lock (fun e => no i (tr (e ▸ l) a)) (fun e => no h (tr (e ▸ l) b))
  exact jh (only (tr t (eq ▸ l)))

private lemma bend
    (tr : ∀ ⦃d s t b⦄, R d s t → R d t b → R d s b)
    (inj : Function.Injective f) (miss : ∀ s d, ¬ R d s (f s))
    (hit : ∀ s t, t ≠ s → ((∃ d, R d s t) ↔ t ≠ f s))
    (ij : i ≠ j) (ih : i ≠ h) (jh : j ≠ h) :
    let F := fun d s t => s ≠ t ∧ R d s t ∧ ∀ ⦃m⦄, R m s t → m = d
    let C := fun s t => (F h s t ∧ ¬ F h t s) ∧ R h t s
    p ≠ r → C p q → C q r → ¬ C p r → R i q p → R j r q →
      F h p r ∧ F h r p ∧ ¬ R j (f q) q ∧ ∀ s, f s = q → ¬ R i q s := by
  intro F C pr a b skip l m
  have forward : F h p r := by
    refine ⟨pr, tr a.1.1.2.1 b.1.1.2.1, ?_⟩
    intro d e
    have di : d ≠ i := fun eq => ih (b.1.1.2.2 (tr l (eq ▸ e)))
    have dj : d ≠ j := fun eq => jh (a.1.1.2.2 (tr (eq ▸ e) m))
    exact remaining ij ih jh di dj
  have reverse : F h r p := Classical.byContradiction fun n =>
    skip ⟨⟨forward, n⟩, tr b.2 a.2⟩
  have left := excluded tr inj miss hit ij ih jh a.1.1.1.symm l a.2 a.1.1.2.2
  have right := excluded tr inj miss hit ij.symm jh ih b.1.1.1.symm m b.2 b.1.1.2.2
  exact ⟨forward, reverse, left.1, right.2⟩

private lemma dichotomy [Fintype V] (short : H1)
    (tr : ∀ ⦃d s t b⦄, R d s t → R d t b → R d s b)
    (inj : Function.Injective f) (miss : ∀ s d, ¬ R d s (f s))
    (hit : ∀ s t, t ≠ s → ((∃ d, R d s t) ↔ t ≠ f s))
    (ij : i ≠ j) (ih : i ≠ h) (jh : j ≠ h)
    (H X : V → ℕ) (mono : ∀ ⦃s t⦄, s ≠ t ∧ R h s t ∧
      (R h t s → R i s t ∨ R j t s) → H s < H t)
    (xi : Function.Injective X) :
    let F := fun d s t => s ≠ t ∧ R d s t ∧ ∀ ⦃m⦄, R m s t → m = d
    let L := fun d s t => F d s t ∧ ¬ F d t s
    (∀ ⦃s t⦄, L h s t → X t < X s) →
    F h u v → F h v u → X v < X u →
      (∃ Y : V → ℕ, Y u = Y v ∧ (∀ ⦃s t⦄, L h s t → Y t < Y s) ∧
        ∀ s t, Y s = Y t → s = t ∨ (s = u ∧ t = v) ∨ (s = v ∧ t = u)) ∨
      ∃ p q r, X p ≤ X u ∧ X q < X p ∧ X r < X q ∧ X v ≤ X r ∧
        (u = p ∨ TransGen (L h) u p) ∧ (r = v ∨ TransGen (L h) r v) ∧
        L h p q ∧ L h q r ∧ F h p r ∧ F h r p ∧
        ((R i q p ∧ R j r q ∧ H q < H p ∧ H q < H r ∧
          ¬ R j (f q) q ∧ ∀ s, f s = q → ¬ R i q s) ∨
         (R j q p ∧ R i r q ∧ H p < H q ∧ H r < H q ∧
          ¬ R i (f q) q ∧ ∀ s, f s = q → ¬ R j q s)) := by
  intro F L down uv vu lt
  by_cases path : TransGen (L h) u v
  · right
    let C := fun s t => L h s t ∧ R h t s
    have cover : ∀ ⦃s t⦄, C s t → R i t s ∨ R j t s := by
      intro s t e
      by_contra no
      refine e.1.2 ⟨e.1.1.1.symm, e.2, ?_⟩
      intro d a
      have di : d ≠ i := fun b => no (.inl (b ▸ a))
      have dj : d ≠ j := fun b => no (.inr (b ▸ a))
      exact remaining ij ih jh di dj
    have walk : TransGen C u v :=
      internalPath (h := h) (D := L h) tr (fun {_ _} e => e.1.2.1) path vu.2.1
    obtain ⟨p, q, r, front, last, a, b, skip, colors⟩ :=
      short V C (fun s t => R i t s) (fun s t => R j t s)
        (fun {_ _ _} e d => tr d e) (fun {_ _ _} e d => tr d e) cover u v walk
        (fun e => ih (vu.2.2 e)) (fun e => jh (vu.2.2 e))
    have fall : ∀ ⦃s t⦄, C s t → X t < X s := fun {_ _} e => down e.1
    have pu : X p ≤ X u := front.elim (fun eq => le_of_eq (congrArg X eq.symm))
      (fun d => (decrease fall d).le)
    have vr : X v ≤ X r := last.elim (fun eq => le_of_eq (congrArg X eq.symm))
      (fun d => (decrease fall d).le)
    have pr : p ≠ r := fun e => (ne_of_lt (lt_trans (fall b) (fall a))) (congrArg X e.symm)
    have forget {s t} (d : TransGen C s t) : TransGen (L h) s t := by
      induction d with
      | single e => exact .single e.1
      | tail _ e prev => exact prev.tail e.1
    refine ⟨p, q, r, pu, fall a, fall b, vr, front.imp id (fun d => forget d),
      last.imp id (fun d => forget d), a.1, b.1, ?_⟩
    rcases colors with ⟨l, m⟩ | ⟨l, m⟩
    · obtain ⟨d, e, sides⟩ := bend (q := q) tr inj miss hit ij ih jh pr a b skip l m
      exact ⟨d, e, .inl ⟨l, m, mono ⟨a.1.1.1.symm, a.2, fun _ => .inl l⟩,
        mono ⟨b.1.1.1, b.1.1.2.1, fun _ => .inr m⟩, sides⟩⟩
    obtain ⟨d, e, sides⟩ := bend (q := q) tr inj miss hit ij.symm jh ih pr a b skip l m
    exact ⟨d, e, .inr ⟨l, m, mono ⟨a.1.1.1, a.1.1.2.1, fun _ => .inr l⟩,
      mono ⟨b.1.1.1.symm, b.2, fun _ => .inl m⟩, sides⟩⟩
  exact .inl (tie X xi down path (fun back => lt.asymm (decrease down back)))

private def rankConditions (E R F L : Fin 3 → V → V → Prop)
    (f : V → V) (c : V → V → Fin 3) (x y z w : V) (a b k : Fin 3) : Prop :=
  ∀ t, ∃ Z : Fin 3 → V → ℕ,
    (∀ d, Function.Injective (Z d)) ∧
    (∀ d s r, L d s r → Z d r < Z d s) ∧
    (∀ d s, Z d t < Z d s ↔ TransGen (L d) s t) ∧
    ∀ i j h, i ≠ j → i ≠ h → j ≠ h →
    let X := Z h
    ∃ H : V → ℕ, Function.Injective H ∧
      (∀ ⦃s r⦄, s ≠ r ∧ R h s r ∧ (R h r s → R i s r ∨ R j r s) → H s < H r) ∧
      (i = a → j = b → h = k →
        (¬ R k x z → H z < H x) ∧
        ((E a y w ∧ (H x < H w ↔ R k x w)) ∨ (E b w y ∧ H z < H w)) ∧
        (R k x z → (H x < H w ∨ H z < H w) ∧
          ((F k x z ∧ c x z = k ∧ F a x y ∧ F b y z) ∨
           (X x < X z ∧ ((R a x z ∧ ¬ R b x z ∧ H x < H z) ∨
             (R b x z ∧ ¬ R a x z ∧ H z < H x)))))) ∧
      ∀ u v, F h u v → F h v u → X v < X u →
        (∃ Y : V → ℕ, Y u = Y v ∧ (∀ ⦃s t⦄, L h s t → Y t < Y s) ∧
          ∀ s t, Y s = Y t → s = t ∨ (s = u ∧ t = v) ∨ (s = v ∧ t = u)) ∨
        ∃ p q r, X p ≤ X u ∧ X q < X p ∧ X r < X q ∧ X v ≤ X r ∧
          (u = p ∨ TransGen (L h) u p) ∧ (r = v ∨ TransGen (L h) r v) ∧
          L h p q ∧ L h q r ∧ F h p r ∧ F h r p ∧
          ((R i q p ∧ R j r q ∧ H q < H p ∧ H q < H r ∧
            ¬ R j (f q) q ∧ ∀ s, f s = q → ¬ R i q s) ∨
           (R j q p ∧ R i r q ∧ H p < H q ∧ H r < H q ∧
            ¬ R i (f q) q ∧ ∀ s, f s = q → ¬ R j q s))

/-- Exclude a cyclic system of misses with the indicated marked
comparisons and the order dichotomy in every colour. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (c : V → V → Fin 3)
    (f : V → V), let E := fun i u v => G.Adj u v ∧ c u v = i
    let R := fun i => TransGen (E i)
    IsTournament G →
    (∀ a b d, G.Adj a b → G.Adj b d → G.Adj d a →
      c a b ≠ c b d → c b d ≠ c d a → c a b = c d a) →
    (∀ S : Set V, S.Nonempty → (∀ v ∈ S, f v ∈ S) → S = Set.univ) →
    6 ≤ Fintype.card V →
    (∀ v, G.Adj (f v) v) →
    (∀ v w, w ≠ v → ((∃ i, R i v w) ↔ w ≠ f v)) →
    ∀ z, let y := f z; let x := f y; let a := c x y; let b := c y z
    a ≠ b → G.Adj x z → ∀ k, k ≠ a → k ≠ b →
    ∀ w, E k z w → E k w x → E a y w ∨ E b w y →
    (∀ r i, ∃ s, E i r s ∨ E i s r) →
    (∀ u v i j, u ≠ v → i ≠ j → R i u v → R i v u → R j u v → R j v u → False) →
    let F := fun d s t => s ≠ t ∧ R d s t ∧ ∀ ⦃m⦄, R m s t → m = d
    let L := fun d s t => F d s t ∧ ¬ F d t s
    (∃ i j u v, u ≠ v ∧ i ≠ j ∧ R i u v ∧ R j u v) →
    (∃ i u v, F i u v ∧ F i v u) →
    F k z x → ¬ R k x y → ¬ R k y z →
    rankConditions E R F L f c x y z w a b k → False

theorem main : H1 → H2 →
    OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2_H2_R1_H1_R1.H3 := by
  classical
  intro short residual V inst nv G c f
  dsimp only
  intro ht nr orb adj hit z ab xz k ka kb w zw wx spoke incident dc multi mates ord ranks
  let E := fun d s t => G.Adj s t ∧ c s t = d
  let R := fun d => TransGen (E d)
  let F := fun d s t => s ≠ t ∧ R d s t ∧ ∀ ⦃m⦄, R m s t → m = d
  let L := fun d s t => F d s t ∧ ¬ F d t s
  let y := f z
  let x := f y
  let a := c x y
  let b := c y z
  have tr : ∀ ⦃d s t r⦄, R d s t → R d t r → R d s r :=
    fun {_ _ _ _} l m => l.trans m
  have onto : Function.Surjective f := by
    intro s
    have all := orb (Set.range f) ⟨f s, s, rfl⟩ (fun r _ => ⟨r, rfl⟩)
    exact (show s ∈ Set.range f from all.symm ▸ Set.mem_univ s)
  have bij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr onto, onto⟩
  have different {s t} (e : G.Adj s t) : s ≠ t := by
    intro eq
    subst t
    exact ht.1 _ e
  have ne (s) : f s ≠ s := different (adj s)
  have miss (s d) : ¬ R d s (f s) := fun l => ((hit _ _ (ne s)).mp ⟨d, l⟩) rfl
  have opp : ∀ ⦃d s t⦄, E d s t → E d t s → False :=
    fun {_ _ _} e l => (ht.2 _ _ (different e.1)).mp e.1 l.1
  have six : 6 ≤ Fintype.card V := by
    obtain ⟨d, s, t, l, m⟩ := mates
    exact size (E := E) (h := d) (u := s) (v := t) opp bij.1 miss l.1 l.2.1 m.2.1
  have xy : x ≠ y := ne y
  have yz : y ≠ z := ne z
  have dxz : x ≠ z := different xz
  have dwx : w ≠ x := different wx.1
  have dwz : w ≠ z := (different zw.1).symm
  have ax : R a x y := .single ⟨adj y, rfl⟩
  have byz : R b y z := .single ⟨adj z, rfl⟩
  have kz : R k z w := .single zw
  have kw : R k w x := .single wx
  have back : F k z x := by
    refine ⟨dxz.symm, tr kz kw, ?_⟩
    intro d e
    have da : d ≠ a := fun l => miss z a (tr (l ▸ e) ax)
    have db : d ≠ b := fun l => miss y b (tr byz (l ▸ e))
    exact remaining ab ka.symm kb.symm da db
  have nxy : ¬ R k x y := fun e => miss z k (tr back.2.1 e)
  have nyz : ¬ R k y z := fun e => miss y k (tr e back.2.1)
  refine residual V G c f ht nr orb six adj hit z ab xz k ka kb w zw wx spoke
    incident dc multi mates back nxy nyz ?_
  unfold rankConditions
  intro t
  obtain ⟨Z, zi, _, _, _, down, _, _, view, _⟩ := ranks t
  refine ⟨Z, zi, down, view, ?_⟩
  intro i j h ij ih jh
  obtain ⟨H, hi, mono⟩ := ord i j h ij ih jh
  refine ⟨H, hi, mono, ?_, ?_⟩
  · intro ia jb hk
    change i = a at ia
    change j = b at jb
    subst i
    subst j
    subst h
    have cmp : ∀ ⦃s r⦄, s ≠ r ∧ R k s r ∧
        (R k r s → R a s r ∨ R b r s) → H s < H r := mono
    have marked : (E a y w ∧ (H x < H w ↔ R k x w)) ∨ (E b w y ∧ H z < H w) := by
      rcases spoke with e | e
      · have aw : R a x w := tr ax (.single e)
        refine .inl ⟨e, ?_, fun l => cmp ⟨dwx.symm, l, fun _ => .inl aw⟩⟩
        intro lt
        by_contra no
        exact lt.asymm (cmp ⟨dwx, kw, fun l => (no l).elim⟩)
      have bw : R b w z := tr (.single e) byz
      exact .inr ⟨e, cmp ⟨dwz.symm, kz, fun _ => .inr bw⟩⟩
    refine ⟨fun no => cmp ⟨dxz.symm, back.2.1, fun l => (no l).elim⟩, marked, ?_⟩
    intro fwd
    refine ⟨marked.elim (fun e => .inl (e.2.mpr (tr fwd kz))) (fun e => .inr e.2), ?_⟩
    by_cases only : F k x z
    · have col : c x z = k := only.2.2 (.single ⟨xz, rfl⟩)
      refine .inl ⟨only, col, ⟨xy, ax, ?_⟩, yz, byz, ?_⟩
      · intro d e
        have dk : d ≠ k := fun eq => nxy (eq ▸ e)
        have db : d ≠ b := fun eq => kb (only.2.2 (tr (eq ▸ e) byz)).symm
        exact remaining kb ka ab.symm dk db
      intro d e
      have dk : d ≠ k := fun eq => nyz (eq ▸ e)
      have da : d ≠ a := fun eq => ka (only.2.2 (tr ax (eq ▸ e))).symm
      exact remaining ka kb ab dk da
    have step : L k z x := ⟨back, only⟩
    have ca (e : R a x z) : H x < H z := cmp ⟨dxz, fwd, fun _ => .inl e⟩
    have cb (e : R b x z) : H z < H x := cmp ⟨dxz.symm, back.2.1, fun _ => .inr e⟩
    refine .inr ⟨down k z x step, ?_⟩
    by_cases ra : R a x z
    · exact .inl ⟨ra, fun e => (ca ra).asymm (cb e), ca ra⟩
    have rb : R b x z := by
      by_contra no
      refine only ⟨dxz, fwd, ?_⟩
      intro d e
      have da : d ≠ a := fun eq => ra (eq ▸ e)
      have db : d ≠ b := fun eq => no (eq ▸ e)
      exact remaining ab ka.symm kb.symm da db
    exact .inr ⟨rb, ra, cb rb⟩
  intro s r l m lt
  exact dichotomy (u := s) (v := r) short tr bij.1 miss hit ij ih jh H (Z h) mono (zi h)
    (fun {_ _} e => down h _ _ e) l m lt

end OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2_H2_R1_H1_R1_H3_R1
