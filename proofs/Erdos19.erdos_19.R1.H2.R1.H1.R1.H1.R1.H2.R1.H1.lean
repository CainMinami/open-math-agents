import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos19.erdos_19.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos19.erdos_19.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @vcheckk, @DarkWingMcQuack, Juan Pablo Traverso Gianini (Apache-2.0)
-- Proof overview: Dyadic medium-edge linear hypergraph coloring (Faber-Harris 2019).
-- Split at R0 = 50000:
--   * For 3 <= r < 50000: pad each edge with private dummy vertices to uniform size 2r - 1
--     and apply Pseudorandom.chromatic_index_polynomial (from Erdos21, Apache-2.0) to get
--     m <= D + D^(1 - gamma) <= n colors for n >= N(r).
--   * For r >= 50000 and 10^9 * r^2 <= n: the line graph L(K) has max degree <= 2.1*n and
--     max local neighborhood degree <= n/10000; formalize Hurley-Pirot (2021) first-moment
--     counting induction directly on Finset proper colorings to prove L(K) is n-colorable.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55f2b0004962688030e0ff0ba1423e88744c7f55/proofs/Erdos21.erdos_21.variants.three_n.lean (via LTS Wiki)
-- Credit: @DarkWingMcQuack (adapted from https://github.com/jtraverso/pippenger-spencer, copyright 2026 Juan Pablo Traverso Gianini, Apache-2.0)

/- PseudorandomLib.Defs -/
section FlattenedPS00
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Hypergraphs, matchings and weights

Basic vocabulary for the formalization of Ehard–Glock–Joos, *Pseudorandom hypergraph
matchings* (arXiv:1907.09946).

A hypergraph on a finite vertex type `V` is a finite set `H : Finset (Finset V)` of edges.
It is `r`-uniform if every edge has exactly `r` vertices. A weight function is a function
`ω : Finset V → ℝ`; only its values on the edges of `H` matter.
-/

namespace Pseudorandom

open Finset

variable {V : Type*} [DecidableEq V]

/-- `H` is `r`-uniform: every edge has exactly `r` vertices. -/
def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

/-- The degree `deg_H(v)`: the number of edges containing `v`. -/
def degree (H : Finset (Finset V)) (v : V) : ℕ := (H.filter (fun e => v ∈ e)).card

/-- The codegree `deg_H(uv)`: the number of edges containing both `u` and `v`. -/
def codegree (H : Finset (Finset V)) (u v : V) : ℕ :=
  (H.filter (fun e => u ∈ e ∧ v ∈ e)).card

/-- A matching: a set of pairwise disjoint edges. -/
def IsMatching (M : Finset (Finset V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

/-- The weight `ω(X) = ∑_{e ∈ X} ω(e)` of a set of edges. -/
def weight (ω : Finset V → ℝ) (X : Finset (Finset V)) : ℝ := ∑ e ∈ X, ω e

end Pseudorandom

end FlattenedPS00

/- PseudorandomLib.PippengerSpencer.Basic -/
section FlattenedPS01
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Proper edge colourings

Basic facts about proper edge colourings of hypergraphs:
* the definition `IsProperEdgeColouring`;
* the greedy bound: an `r`-uniform hypergraph of maximum degree `≤ Δ` has a proper edge
  colouring with `r Δ + 1` colours;
* gluing colourings of two edge sets with disjoint palettes.
-/

namespace Pseudorandom

open Finset

variable {V : Type*} [DecidableEq V]

/-- A proper edge colouring of `H` with `m` colours: edges of the same colour are disjoint. -/
def IsProperEdgeColouring (H : Finset (Finset V)) (m : ℕ) (c : Finset V → Fin m) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, e ≠ f → c e = c f → Disjoint e f

omit [DecidableEq V] in
theorem IsProperEdgeColouring.mono {H H' : Finset (Finset V)} {m : ℕ} {c : Finset V → Fin m}
    (h : IsProperEdgeColouring H m c) (hH : H' ⊆ H) : IsProperEdgeColouring H' m c :=
  fun e he f hf hef hc => h e (hH he) f (hH hf) hef hc

theorem degree_mono' {A B : Finset (Finset V)} (h : A ⊆ B) (v : V) :
    degree A v ≤ degree B v :=
  card_le_card (filter_subset_filter _ h)

/-- The edges of `H` meeting a set `e` number at most `∑_{v ∈ e} deg_H(v)`. -/
theorem card_filter_not_disjoint_le (H : Finset (Finset V)) (e : Finset V) :
    (H.filter (fun f => ¬ Disjoint e f)).card ≤ ∑ v ∈ e, degree H v := by
  have hsub : H.filter (fun f => ¬ Disjoint e f) ⊆
      e.biUnion (fun v => H.filter (fun f => v ∈ f)) := by
    intro f hf
    rw [mem_filter, Finset.not_disjoint_iff] at hf
    obtain ⟨hfH, v, hve, hvf⟩ := hf
    rw [mem_biUnion]
    exact ⟨v, hve, mem_filter.mpr ⟨hfH, hvf⟩⟩
  exact (card_le_card hsub).trans card_biUnion_le

/-- **Greedy colouring.** An `r`-uniform hypergraph with all degrees `≤ Δ` has a proper edge
colouring with `r Δ + 1` colours. -/
theorem exists_greedy_colouring (r Δ : ℕ) :
    ∀ (H : Finset (Finset V)), IsUniform H r → (∀ v, degree H v ≤ Δ) →
      ∃ c : Finset V → Fin (r * Δ + 1), IsProperEdgeColouring H (r * Δ + 1) c := by
  intro H
  induction H using Finset.induction_on with
  | empty => exact fun _ _ => ⟨fun _ => 0, fun e he => by simp at he⟩
  | @insert e H heH ih =>
    intro huni hdeg
    obtain ⟨c, hc⟩ := ih (fun f hf => huni f (mem_insert_of_mem hf))
      (fun v => (degree_mono' (subset_insert e H) v).trans (hdeg v))
    set used : Finset (Fin (r * Δ + 1)) := (H.filter (fun f => ¬ Disjoint e f)).image c
    have hused : used.card < r * Δ + 1 := by
      have h1 : used.card ≤ (H.filter (fun f => ¬ Disjoint e f)).card := card_image_le
      have h2 := card_filter_not_disjoint_le H e
      have h3 : ∑ v ∈ e, degree H v ≤ ∑ v ∈ e, Δ :=
        sum_le_sum fun v _ => (degree_mono' (subset_insert e H) v).trans (hdeg v)
      rw [sum_const, huni e (mem_insert_self e H), smul_eq_mul] at h3
      omega
    obtain ⟨k, hk⟩ : ∃ k : Fin (r * Δ + 1), k ∉ used := by
      by_contra h
      push Not at h
      have : (univ : Finset (Fin (r * Δ + 1))) ⊆ used := fun k _ => h k
      have := card_le_card this
      rw [card_univ, Fintype.card_fin] at this
      omega
    refine ⟨fun f => if f = e then k else c f, ?_⟩
    intro f hf g hg hfg hcol
    rw [mem_insert] at hf hg
    by_cases hfe : f = e
    · subst hfe
      have hge : g ≠ f := fun h => hfg h.symm
      have hgH : g ∈ H := hg.resolve_left hge
      simp only [hge, ite_true, ite_false] at hcol
      by_contra hd
      exact hk (hcol ▸ mem_image_of_mem c (mem_filter.mpr ⟨hgH, hd⟩))
    · have hfH : f ∈ H := hf.resolve_left hfe
      by_cases hge : g = e
      · subst hge
        simp only [hfe, ite_true, ite_false] at hcol
        by_contra hd
        exact hk (hcol.symm ▸ mem_image_of_mem c (mem_filter.mpr ⟨hfH, fun h => hd h.symm⟩))
      · have hgH : g ∈ H := hg.resolve_left hge
        simp only [hfe, hge, ite_false] at hcol
        exact hc f hfH g hgH hfg hcol

/-- Gluing two proper colourings with disjoint palettes. -/
theorem IsProperEdgeColouring.glue {H₁ H₂ : Finset (Finset V)} {m₁ m₂ : ℕ}
    {c₁ : Finset V → Fin m₁} {c₂ : Finset V → Fin m₂}
    (h₁ : IsProperEdgeColouring H₁ m₁ c₁) (h₂ : IsProperEdgeColouring H₂ m₂ c₂) :
    IsProperEdgeColouring (H₁ ∪ H₂) (m₁ + m₂)
      (fun e => if e ∈ H₁ then Fin.castAdd m₂ (c₁ e) else Fin.natAdd m₁ (c₂ e)) := by
  intro e he f hf hef hc
  rw [mem_union] at he hf
  by_cases he1 : e ∈ H₁ <;> by_cases hf1 : f ∈ H₁ <;>
    simp only [he1, hf1, ite_true, ite_false] at hc
  · exact h₁ e he1 f hf1 hef (Fin.castAdd_inj.mp hc)
  · exfalso
    have := congrArg Fin.val hc
    simp at this
    omega
  · exfalso
    have := congrArg Fin.val hc
    simp at this
    omega
  · exact h₂ e (he.resolve_left he1) f (hf.resolve_left hf1) hef (by
      have := congrArg Fin.val hc
      simp at this
      exact Fin.ext this)

omit [DecidableEq V] in
/-- Enlarging the palette. -/
theorem IsProperEdgeColouring.castLE {H : Finset (Finset V)} {m m' : ℕ} {c : Finset V → Fin m}
    (h : IsProperEdgeColouring H m c) (hm : m ≤ m') :
    IsProperEdgeColouring H m' (fun e => Fin.castLE hm (c e)) :=
  fun e he f hf hef hc => h e he f hf hef (Fin.castLE_inj.mp hc)

end Pseudorandom

end FlattenedPS01

/- PseudorandomLib.PippengerSpencer.ColourHypergraph -/
section FlattenedPS02
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # The colour hypergraph

For a hypergraph `H` on `V` and a number `C` of colours, the *colour hypergraph* lives on
`Finset V ⊕ (V × Fin C)`; its edges are `{e} ∪ {(v, c) : v ∈ e}` for `e ∈ H` and `c < C`.
A matching of the colour hypergraph is the same as a partial proper edge colouring of `H`
with `C` colours.
-/

namespace Pseudorandom.PS

open Finset

variable {V : Type*} [DecidableEq V] {C : ℕ}

/-- The edge `{e} ∪ {(v,c) : v ∈ e}` of the colour hypergraph. -/
def cedge (C : ℕ) (e : Finset V) (c : Fin C) : Finset (Finset V ⊕ (V × Fin C)) :=
  insert (Sum.inl e) (e.map ⟨fun v => Sum.inr (v, c), fun a b h => by simpa using h⟩)

theorem mem_cedge_inl {e e' : Finset V} {c : Fin C} :
    (Sum.inl e' : Finset V ⊕ (V × Fin C)) ∈ cedge C e c ↔ e' = e := by
  simp [cedge]

theorem mem_cedge_inr {e : Finset V} {c c' : Fin C} {v : V} :
    (Sum.inr (v, c') : Finset V ⊕ (V × Fin C)) ∈ cedge C e c ↔ v ∈ e ∧ c' = c := by
  simp only [cedge, mem_insert, reduceCtorEq, false_or, mem_map]
  constructor
  · rintro ⟨u, hu, h⟩
    have h' : Sum.inr (u, c) = (Sum.inr (v, c') : Finset V ⊕ (V × Fin C)) := h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨hu, rfl⟩
  · rintro ⟨hv, rfl⟩; exact ⟨v, hv, rfl⟩

theorem card_cedge (e : Finset V) (c : Fin C) : (cedge C e c).card = e.card + 1 := by
  unfold cedge
  rw [card_insert_of_notMem (by simp), card_map]

theorem cedge_inj {e e' : Finset V} {c c' : Fin C} (he : e.Nonempty)
    (h : cedge C e c = cedge C e' c') : e = e' ∧ c = c' := by
  have h1 : e = e' := by
    have : (Sum.inl e : Finset V ⊕ (V × Fin C)) ∈ cedge C e' c' := by
      rw [← h]; exact mem_cedge_inl.mpr rfl
    exact mem_cedge_inl.mp this
  subst h1
  obtain ⟨v, hv⟩ := he
  have : (Sum.inr (v, c) : Finset V ⊕ (V × Fin C)) ∈ cedge C e c' := by
    rw [← h]; exact mem_cedge_inr.mpr ⟨hv, rfl⟩
  exact ⟨rfl, (mem_cedge_inr.mp this).2⟩

/-- The colour hypergraph. -/
def colourHyp (H : Finset (Finset V)) (C : ℕ) : Finset (Finset (Finset V ⊕ (V × Fin C))) :=
  (H ×ˢ (univ : Finset (Fin C))).image (fun p => cedge C p.1 p.2)

theorem colourHyp_uniform {H : Finset (Finset V)} {r : ℕ} (huni : IsUniform H r) :
    IsUniform (colourHyp H C) (r + 1) := by
  intro x hx
  simp only [colourHyp, mem_image, mem_product] at hx
  obtain ⟨⟨e, c⟩, ⟨he, -⟩, rfl⟩ := hx
  rw [card_cedge, huni e he]

theorem card_colourHyp_le (H : Finset (Finset V)) : (colourHyp H C).card ≤ H.card * C := by
  unfold colourHyp
  refine card_image_le.trans ?_
  simp

/-- Degrees and codegrees of the colour hypergraph are bounded by counting the pairs `(e,c)`. -/
theorem card_filter_colourHyp_le (H : Finset (Finset V)) (q : Finset (Finset V ⊕ (V × Fin C)) → Prop)
    [DecidablePred q] :
    ((colourHyp H C).filter q).card ≤
      ((H ×ˢ (univ : Finset (Fin C))).filter (fun p => q (cedge C p.1 p.2))).card := by
  unfold colourHyp
  rw [filter_image]
  exact card_image_le

theorem degree_colourHyp_inl (H : Finset (Finset V)) (e : Finset V) :
    degree (colourHyp H C) (Sum.inl e) ≤ C := by
  unfold degree
  refine (card_filter_colourHyp_le H _).trans ?_
  calc _ ≤ (({e} : Finset (Finset V)) ×ˢ (univ : Finset (Fin C))).card := by
        apply card_le_card
        intro p hp
        simp only [mem_filter, mem_product] at hp
        have := mem_cedge_inl.mp hp.2
        exact mem_product.mpr ⟨mem_singleton.mpr this.symm, mem_univ _⟩
    _ = C := by simp

theorem degree_colourHyp_inr (H : Finset (Finset V)) (v : V) (c : Fin C) :
    degree (colourHyp H C) (Sum.inr (v, c)) ≤ degree H v := by
  unfold degree
  refine (card_filter_colourHyp_le H _).trans ?_
  calc _ ≤ ((H.filter (fun e => v ∈ e)) ×ˢ ({c} : Finset (Fin C))).card := by
        apply card_le_card
        intro p hp
        simp only [mem_filter, mem_product] at hp
        have := mem_cedge_inr.mp hp.2
        exact mem_product.mpr ⟨mem_filter.mpr ⟨hp.1.1, this.1⟩, mem_singleton.mpr this.2.symm⟩
    _ = _ := by simp

theorem codegree_colourHyp_le (H : Finset (Finset V)) (y z : Finset V ⊕ (V × Fin C))
    (hyz : y ≠ z) :
    codegree (colourHyp H C) y z ≤ 1 ∨
      ∃ u v, u ≠ v ∧ codegree (colourHyp H C) y z ≤ codegree H u v := by
  unfold codegree
  have key := card_filter_colourHyp_le (C := C) H (fun x => y ∈ x ∧ z ∈ x)
  rcases y with e | ⟨u, c⟩ <;> rcases z with e' | ⟨v, c'⟩
  · left
    refine key.trans (le_of_eq_of_le ?_ zero_le_one)
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro p - ⟨h1, h2⟩
    exact hyz (by rw [mem_cedge_inl.mp h1, mem_cedge_inl.mp h2])
  · left
    refine key.trans ((card_le_card (s := _) (t := {(e, c')}) ?_).trans (by simp))
    intro p hp
    simp only [mem_filter] at hp
    have h1 := mem_cedge_inl.mp hp.2.1
    have h2 := mem_cedge_inr.mp hp.2.2
    exact mem_singleton.mpr (Prod.ext h1.symm h2.2.symm)
  · left
    refine key.trans ((card_le_card (s := _) (t := {(e', c)}) ?_).trans (by simp))
    intro p hp
    simp only [mem_filter] at hp
    have h1 := mem_cedge_inl.mp hp.2.2
    have h2 := mem_cedge_inr.mp hp.2.1
    exact mem_singleton.mpr (Prod.ext h1.symm h2.2.symm)
  · by_cases huv : u = v
    · subst huv
      left
      refine key.trans (le_of_eq_of_le ?_ zero_le_one)
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro p - ⟨h1, h2⟩
      have := (mem_cedge_inr.mp h1).2
      have := (mem_cedge_inr.mp h2).2
      exact hyz (by subst_vars; rfl)
    · right
      refine ⟨u, v, huv, key.trans ?_⟩
      calc _ ≤ ((H.filter (fun e => u ∈ e ∧ v ∈ e)) ×ˢ ({c} : Finset (Fin C))).card := by
            apply card_le_card
            intro p hp
            simp only [mem_filter, mem_product] at hp
            have h1 := mem_cedge_inr.mp hp.2.1
            have h2 := mem_cedge_inr.mp hp.2.2
            exact mem_product.mpr ⟨mem_filter.mpr ⟨hp.1.1, h1.1, h2.1⟩,
              mem_singleton.mpr h1.2.symm⟩
        _ = _ := by simp

/- ## Matchings of the colour hypergraph are partial colourings -/

/-- The weight function counting the colour-vertices `(v, ·)` of an edge. -/
def wv (v : V) (x : Finset (Finset V ⊕ (V × Fin C))) : ℝ :=
  ((x.filter (fun y => ∃ c, y = Sum.inr (v, c))).card : ℝ)

theorem wv_nonneg (v : V) (x : Finset (Finset V ⊕ (V × Fin C))) : 0 ≤ wv v x :=
  Nat.cast_nonneg _

theorem wv_cedge (v : V) (e : Finset V) (c : Fin C) :
    wv v (cedge C e c) = if v ∈ e then 1 else 0 := by
  unfold wv
  have : (cedge C e c).filter (fun y => ∃ c', y = Sum.inr (v, c')) =
      if v ∈ e then {Sum.inr (v, c)} else ∅ := by
    ext y
    rcases y with e' | ⟨u, c'⟩
    · simp only [mem_filter, reduceCtorEq, exists_false, and_false, false_iff]
      split_ifs <;> simp
    · simp only [mem_filter, mem_cedge_inr, Sum.inr.injEq, Prod.mk.injEq, exists_and_left,
        exists_eq', and_true]
      split_ifs with hv
      · simp only [mem_singleton, Sum.inr.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨-, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨⟨hv, rfl⟩, rfl⟩
      · simp only [notMem_empty, iff_false, not_and]
        rintro ⟨hu, -⟩ rfl
        exact hv hu
  rw [this]
  split_ifs <;> simp

theorem wv_le_one {H : Finset (Finset V)} {x : Finset (Finset V ⊕ (V × Fin C))}
    (hx : x ∈ colourHyp H C) (v : V) : wv v x ≤ 1 := by
  simp only [colourHyp, mem_image] at hx
  obtain ⟨p, -, rfl⟩ := hx
  rw [wv_cedge]; split_ifs <;> norm_num

theorem weight_image {H : Finset (Finset V)} (hne : ∀ e ∈ H, e.Nonempty)
    (S : Finset (Finset V × Fin C)) (hS : S ⊆ H ×ˢ univ) (v : V) :
    weight (wv v) (S.image (fun p => cedge C p.1 p.2)) =
      ((S.filter (fun p => v ∈ p.1)).card : ℝ) := by
  unfold weight
  rw [sum_image]
  · simp_rw [wv_cedge]
    rw [sum_boole]
  · intro p hp q _ hpq
    have hpH : p.1 ∈ H := (mem_product.mp (hS hp)).1
    obtain ⟨h1, h2⟩ := cedge_inj (hne _ hpH) hpq
    exact Prod.ext h1 h2

theorem weight_colourHyp {H : Finset (Finset V)} (hne : ∀ e ∈ H, e.Nonempty) (v : V) :
    weight (wv v) (colourHyp H C) = (degree H v : ℝ) * C := by
  unfold colourHyp
  rw [weight_image hne _ (subset_refl _)]
  have : (H ×ˢ (univ : Finset (Fin C))).filter (fun p => v ∈ p.1) =
      (H.filter (fun e => v ∈ e)) ×ˢ univ := by
    ext p; simp [and_assoc]
  rw [this, card_product, card_univ, Fintype.card_fin]
  unfold degree
  push_cast; ring

/-- The edges of `H` coloured by a matching `M` of the colour hypergraph. -/
def col (H : Finset (Finset V)) (M : Finset (Finset (Finset V ⊕ (V × Fin C)))) :
    Finset (Finset V) :=
  H.filter (fun e => ∃ c, cedge C e c ∈ M)

theorem col_subset (H : Finset (Finset V)) (M : Finset (Finset (Finset V ⊕ (V × Fin C)))) :
    col H M ⊆ H := filter_subset _ _

theorem weight_matching {H : Finset (Finset V)} (hne : ∀ e ∈ H, e.Nonempty)
    {M : Finset (Finset (Finset V ⊕ (V × Fin C)))} (hMH : M ⊆ colourHyp H C)
    (hM : IsMatching M) (v : V) :
    weight (wv v) M = (((col H M).filter (fun e => v ∈ e)).card : ℝ) := by
  set S := (H ×ˢ (univ : Finset (Fin C))).filter (fun p => cedge C p.1 p.2 ∈ M) with hSdef
  have hMS : M = S.image (fun p => cedge C p.1 p.2) := by
    ext x
    constructor
    · intro hx
      have := hMH hx
      simp only [colourHyp, mem_image] at this
      obtain ⟨p, hp, rfl⟩ := this
      exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, hx⟩, rfl⟩
    · intro hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hp).2
  have hw := weight_image (C := C) hne S (filter_subset _ _) v
  rw [← hMS] at hw
  rw [hw]
  congr 1
  have himg : (S.filter (fun p => v ∈ p.1)).image Prod.fst = (col H M).filter (fun e => v ∈ e) := by
    ext e
    simp only [mem_image, mem_filter, hSdef, mem_product, mem_univ, and_true, col]
    constructor
    · rintro ⟨p, ⟨⟨hp1, hp2⟩, hv⟩, rfl⟩
      exact ⟨⟨hp1, p.2, hp2⟩, hv⟩
    · rintro ⟨⟨he, c, hc⟩, hv⟩
      exact ⟨(e, c), ⟨⟨he, hc⟩, hv⟩, rfl⟩
  rw [← himg, card_image_of_injOn]
  intro p hp q hq hpq
  simp only [coe_filter, Set.mem_ofPred_eq, hSdef, mem_filter, mem_product] at hp hq
  have hpq' : p.1 = q.1 := hpq
  by_contra hne'
  have hc : p.2 ≠ q.2 := fun h => hne' (Prod.ext hpq' h)
  have hdiff : cedge C p.1 p.2 ≠ cedge C q.1 q.2 := by
    intro h
    exact hc (cedge_inj (hne _ hp.1.1.1) h).2
  have hd := hM _ hp.1.2 _ hq.1.2 hdiff
  have h1 : (Sum.inl p.1 : Finset V ⊕ (V × Fin C)) ∈ cedge C p.1 p.2 := mem_cedge_inl.mpr rfl
  have h2 : (Sum.inl p.1 : Finset V ⊕ (V × Fin C)) ∈ cedge C q.1 q.2 :=
    mem_cedge_inl.mpr hpq'
  exact Finset.disjoint_left.mp hd h1 h2

/-- The leftover degree: `deg_{H \ col}(v) = deg_H(v) - #(coloured edges at v)`. -/
theorem degree_sdiff_col (H : Finset (Finset V)) (M : Finset (Finset (Finset V ⊕ (V × Fin C))))
    (v : V) :
    degree (H \ col H M) v + ((col H M).filter (fun e => v ∈ e)).card = degree H v := by
  unfold degree
  have : (H \ col H M).filter (fun e => v ∈ e) =
      H.filter (fun e => v ∈ e) \ (col H M).filter (fun e => v ∈ e) := by
    ext e; simp only [mem_filter, mem_sdiff]; tauto
  rw [this, card_sdiff_add_card_eq_card]
  exact filter_subset_filter _ (col_subset H M)

open Classical in
/-- The colouring of the coloured edges given by a matching of the colour hypergraph. -/
noncomputable def colOf (M : Finset (Finset (Finset V ⊕ (V × Fin C)))) (hC : 0 < C) :
    Finset V → Fin C :=
  fun e => if h : ∃ c, cedge C e c ∈ M then h.choose else ⟨0, hC⟩

theorem colOf_proper (H : Finset (Finset V)) {M : Finset (Finset (Finset V ⊕ (V × Fin C)))}
    (hM : IsMatching M) (hC : 0 < C) : IsProperEdgeColouring (col H M) C (colOf M hC) := by
  intro e he f hf hef hcol
  have he' := (mem_filter.mp he).2
  have hf' := (mem_filter.mp hf).2
  have hce : cedge C e (colOf M hC e) ∈ M := by
    have := he'.choose_spec; simpa [colOf, he'] using this
  have hcf : cedge C f (colOf M hC e) ∈ M := by
    rw [hcol]; have := hf'.choose_spec; simpa [colOf, hf'] using this
  have hdiff : cedge C e (colOf M hC e) ≠ cedge C f (colOf M hC e) := by
    intro h
    have : (Sum.inl e : Finset V ⊕ (V × Fin C)) ∈ cedge C f (colOf M hC e) := by
      rw [← h]; exact mem_cedge_inl.mpr rfl
    exact hef (mem_cedge_inl.mp this)
  have hd := hM _ hce _ hcf hdiff
  rw [Finset.disjoint_left]
  intro v hve hvf
  exact Finset.disjoint_left.mp hd (mem_cedge_inr.mpr ⟨hve, rfl⟩) (mem_cedge_inr.mpr ⟨hvf, rfl⟩)

end Pseudorandom.PS

end FlattenedPS02

/- PseudorandomLib.FiniteProb -/
section FlattenedPS03
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Finite product probability spaces

A product probability space over a finite index type `ι` with a finite coordinate type `α`
is given by a family `P : ι → α → ℝ` of probability mass functions (`IsPMF P`). An outcome is
a function `ω : ι → α`, with weight `pw P ω = ∏ i, P i (ω i)`. Expectations `pE` and
probabilities `pProb` are explicit finite sums, so nothing measure-theoretic is needed.
-/

namespace Pseudorandom

open Finset

section Basic

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- `P` is a family of probability mass functions on `α`, one for each coordinate. -/
def IsPMF (P : ι → α → ℝ) : Prop := (∀ i a, 0 ≤ P i a) ∧ ∀ i, ∑ a, P i a = 1

/-- The product weight of an outcome. -/
def pw (P : ι → α → ℝ) (ω : ι → α) : ℝ := ∏ i, P i (ω i)

/-- Expectation in the product space. -/
def pE (P : ι → α → ℝ) (f : (ι → α) → ℝ) : ℝ := ∑ ω, pw P ω * f ω

open Classical in
/-- Probability of an event in the product space. -/
noncomputable def pProb (P : ι → α → ℝ) (S : (ι → α) → Prop) : ℝ :=
  pE P (fun ω => if S ω then 1 else 0)

variable {P : ι → α → ℝ}

omit [DecidableEq ι] in
theorem pw_nonneg (hP : IsPMF P) (ω : ι → α) : 0 ≤ pw P ω :=
  prod_nonneg fun i _ => hP.1 i (ω i)

theorem sum_pw (hP : IsPMF P) : ∑ ω, pw P ω = 1 := by
  unfold pw
  rw [← Fintype.prod_sum (fun i a => P i a)]
  simp [hP.2]

theorem pE_const (hP : IsPMF P) (c : ℝ) : pE P (fun _ => c) = c := by
  unfold pE
  rw [← sum_mul, sum_pw hP, one_mul]

theorem pE_add (f g : (ι → α) → ℝ) : pE P (fun ω => f ω + g ω) = pE P f + pE P g := by
  unfold pE
  rw [← sum_add_distrib]
  congr 1; funext ω; ring

theorem pE_sub (f g : (ι → α) → ℝ) : pE P (fun ω => f ω - g ω) = pE P f - pE P g := by
  unfold pE
  rw [← sum_sub_distrib]
  congr 1; funext ω; ring

theorem pE_const_mul (c : ℝ) (f : (ι → α) → ℝ) : pE P (fun ω => c * f ω) = c * pE P f := by
  unfold pE
  rw [mul_sum]
  congr 1; funext ω; ring

theorem pE_neg (f : (ι → α) → ℝ) : pE P (fun ω => -f ω) = -pE P f := by
  have := pE_const_mul (P := P) (-1) f
  simpa using this

theorem pE_sum {κ : Type*} (s : Finset κ) (f : κ → (ι → α) → ℝ) :
    pE P (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, pE P (f k) := by
  unfold pE
  simp_rw [mul_sum]
  rw [sum_comm]

theorem pE_mono (hP : IsPMF P) {f g : (ι → α) → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    pE P f ≤ pE P g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (pw_nonneg hP ω)

/-- Monotonicity only needs the inequality on outcomes of positive weight. -/
theorem pE_mono_supp (hP : IsPMF P) {f g : (ι → α) → ℝ} (h : ∀ ω, 0 < pw P ω → f ω ≤ g ω) :
    pE P f ≤ pE P g := by
  refine sum_le_sum fun ω _ => ?_
  rcases (pw_nonneg hP ω).lt_or_eq with hpos | hzero
  · exact mul_le_mul_of_nonneg_left (h ω hpos) hpos.le
  · rw [← hzero]; simp

theorem pE_nonneg (hP : IsPMF P) {f : (ι → α) → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ pE P f := by
  have := pE_mono hP (f := fun _ => (0 : ℝ)) h
  rwa [pE_const hP] at this

/-- Expectation of a product of functions of distinct coordinates (independence). -/
theorem pE_prod (g : ι → α → ℝ) :
    pE P (fun ω => ∏ i, g i (ω i)) = ∏ i, ∑ a, P i a * g i a := by
  unfold pE pw
  rw [Fintype.prod_sum (fun i a => P i a * g i a)]
  congr 1; funext ω
  rw [prod_mul_distrib]

/-- Expectation of a function of a single coordinate. -/
theorem pE_coord (hP : IsPMF P) (i : ι) (g : α → ℝ) :
    pE P (fun ω => g (ω i)) = ∑ a, P i a * g a := by
  have h := pE_prod (P := P) (fun j a => if j = i then g a else 1)
  have hl : (fun ω : ι → α => ∏ j, (if j = i then g (ω j) else 1)) = fun ω => g (ω i) := by
    funext ω
    rw [prod_ite_eq' univ i (fun j => g (ω j))]
    simp
  simp only [hl] at h
  rw [h, prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, hP.2 j]
  · simp

theorem pProb_nonneg (hP : IsPMF P) (S : (ι → α) → Prop) : 0 ≤ pProb P S := by
  classical
  unfold pProb
  exact pE_nonneg hP fun ω => by split_ifs <;> norm_num

theorem pProb_le_one (hP : IsPMF P) (S : (ι → α) → Prop) : pProb P S ≤ 1 := by
  classical
  unfold pProb
  calc _ ≤ pE P (fun _ => (1 : ℝ)) := pE_mono hP fun ω => by split_ifs <;> norm_num
    _ = 1 := pE_const hP 1

theorem pProb_mono (hP : IsPMF P) {S T : (ι → α) → Prop} (h : ∀ ω, S ω → T ω) :
    pProb P S ≤ pProb P T := by
  classical
  unfold pProb
  refine pE_mono hP fun ω => ?_
  by_cases hs : S ω
  · simp [hs, h ω hs]
  · simp only [hs, if_false]; split_ifs <;> norm_num

/-- Union bound. -/
theorem pProb_exists_le {κ : Type*} (hP : IsPMF P) (s : Finset κ) (S : κ → (ι → α) → Prop) :
    pProb P (fun ω => ∃ k ∈ s, S k ω) ≤ ∑ k ∈ s, pProb P (S k) := by
  classical
  unfold pProb
  rw [← pE_sum]
  refine pE_mono hP fun ω => ?_
  split_ifs with h
  · obtain ⟨k, hk, hS⟩ := h
    calc (1 : ℝ) = if S k ω then 1 else 0 := by simp [hS]
      _ ≤ ∑ k ∈ s, if S k ω then (1 : ℝ) else 0 :=
          single_le_sum (f := fun k => if S k ω then (1 : ℝ) else 0)
            (fun k _ => by show (0:ℝ) ≤ if S k ω then 1 else 0; split_ifs <;> norm_num) hk
  · exact sum_nonneg fun k _ => by split_ifs <;> norm_num

theorem pProb_or_le (hP : IsPMF P) (S T : (ι → α) → Prop) :
    pProb P (fun ω => S ω ∨ T ω) ≤ pProb P S + pProb P T := by
  classical
  unfold pProb
  rw [← pE_add]
  refine pE_mono hP fun ω => ?_
  by_cases hs : S ω <;> by_cases ht : T ω <;> simp [hs, ht]

theorem pProb_not (hP : IsPMF P) (S : (ι → α) → Prop) :
    pProb P (fun ω => ¬ S ω) = 1 - pProb P S := by
  classical
  unfold pProb
  have h := pE_sub (P := P) (fun _ => (1 : ℝ)) (fun ω => if S ω then 1 else 0)
  rw [pE_const hP] at h
  rw [← h]
  congr 1; funext ω
  by_cases hs : S ω <;> simp [hs]

/-- If an event has probability `< 1`, some outcome of positive weight avoids it. -/
theorem exists_of_pProb_lt_one (hP : IsPMF P) {S : (ι → α) → Prop} (h : pProb P S < 1) :
    ∃ ω, 0 < pw P ω ∧ ¬ S ω := by
  classical
  by_contra hcon
  push_neg at hcon
  have : pProb P S = 1 := by
    unfold pProb pE
    have : ∑ ω, pw P ω * (if S ω then (1 : ℝ) else 0) = ∑ ω, pw P ω := by
      refine sum_congr rfl fun ω _ => ?_
      rcases (pw_nonneg hP ω).lt_or_eq with hpos | hzero
      · simp [hcon ω hpos]
      · rw [← hzero]; simp
    rw [this, sum_pw hP]
  linarith

/-- Probability of the event that a function is at least `t` is at most `E f / t`
(Markov's inequality, for nonnegative `f`). -/
theorem pProb_ge_le_markov (hP : IsPMF P) {f : (ι → α) → ℝ} (hf : ∀ ω, 0 ≤ f ω) {t : ℝ}
    (ht : 0 < t) : pProb P (fun ω => t ≤ f ω) ≤ pE P f / t := by
  classical
  rw [le_div_iff₀ ht]
  unfold pProb
  rw [mul_comm, ← pE_const_mul]
  refine pE_mono hP fun ω => ?_
  split_ifs with h
  · linarith
  · linarith [hf ω]


/-- A probability is the expectation of any indicator function of the event. -/
theorem pProb_eq_pE (S : (ι → α) → Prop) (g : (ι → α) → ℝ) (h1 : ∀ ω, S ω → g ω = 1)
    (h0 : ∀ ω, ¬ S ω → g ω = 0) : pProb P S = pE P g := by
  classical
  unfold pProb
  congr 1; funext ω
  by_cases hs : S ω
  · rw [if_pos hs, h1 ω hs]
  · rw [if_neg hs, h0 ω hs]

/-- Probability of a cylinder event: prescribed values on a finite set of coordinates. -/
theorem pProb_cylinder (hP : IsPMF P) (S : Finset ι) (x : ι → α) :
    pProb P (fun ω => ∀ i ∈ S, ω i = x i) = ∏ i ∈ S, P i (x i) := by
  classical
  rw [pProb_eq_pE _ (fun ω => ∏ i, (if i ∈ S then (if ω i = x i then (1 : ℝ) else 0) else 1))]
  · rw [pE_prod (fun i a => if i ∈ S then (if a = x i then (1 : ℝ) else 0) else 1)]
    have : ∀ i, ∑ a, P i a * (if i ∈ S then (if a = x i then (1 : ℝ) else 0) else 1) =
        if i ∈ S then P i (x i) else 1 := by
      intro i
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, hP.2 i]
    simp_rw [this]
    rw [prod_ite_mem univ S, univ_inter]
  · intro ω h
    refine prod_eq_one fun i _ => ?_
    split_ifs with h1 h2 <;> simp_all
  · intro ω h
    push_neg at h
    obtain ⟨i, hi, hne⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [hi, hne])

/-- Probability of the complement of a cylinder event. -/
theorem pProb_not_cylinder (hP : IsPMF P) (S : Finset ι) (x : ι → α) :
    pProb P (fun ω => ¬ ∀ i ∈ S, ω i = x i) = 1 - ∏ i ∈ S, P i (x i) := by
  rw [pProb_not hP, pProb_cylinder hP]

theorem pProb_congr {S T : (ι → α) → Prop} (h : ∀ ω, S ω ↔ T ω) : pProb P S = pProb P T := by
  have : S = T := funext fun ω => propext (h ω)
  rw [this]

end Basic

/- ## Transport along an equivalence of index types -/

section Transport

variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype α]

theorem pE_equiv (e : ι ≃ κ) (P : ι → α → ℝ) (f : (ι → α) → ℝ) :
    pE P f = pE (fun j => P (e.symm j)) (fun ω' => f (ω' ∘ e)) := by
  unfold pE pw
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl α)) _ _ fun ω => ?_
  have h1 : (Equiv.arrowCongr e (Equiv.refl α) ω) ∘ e = ω := by
    funext i; simp [Equiv.arrowCongr_apply]
  dsimp only
  rw [h1]
  congr 1
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [Equiv.arrowCongr_apply]

theorem pProb_equiv (e : ι ≃ κ) (P : ι → α → ℝ) (S : (ι → α) → Prop) :
    pProb P S = pProb (fun j => P (e.symm j)) (fun ω' => S (ω' ∘ e)) := by
  classical
  unfold pProb
  rw [pE_equiv e]

end Transport

end Pseudorandom

end FlattenedPS03

/- PseudorandomLib.Bernstein -/
section FlattenedPS04
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # A Bernstein-type bounded-differences inequality on finite product spaces

Let `f` be a function of independent coordinates. Suppose that changing coordinate `i`
changes `f` by at most `c i ≤ L`, and that coordinate `i` only matters through a set `R i`
of 'rare' values: changing coordinate `i` between two values outside `R i` does not change
`f`. If `R i` has probability at most `q i`, then with `V = ∑ i, q i * c i ^ 2`

  `P(f - E f ≥ t) ≤ exp(-t² / (2 (V + L t)))`.

Taking `R i = univ`, `q i = 1` gives a McDiarmid-type inequality; taking two-point
coordinates gives a Chernoff-type inequality. Everything is proved from scratch: the
one-coordinate exponential bound comes from the exponential series, and it is iterated along
the coordinates (an exposure martingale written as a recursion).
-/

namespace Pseudorandom

open Finset

open Nat in
/-- `e^x ≤ 1 + x + x²/(2(1-r))` whenever `|x| ≤ r < 1`. -/
theorem exp_le_one_add_add_sq_div (x r : ℝ) (hx : |x| ≤ r) (hr : r < 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / (2 * (1 - r)) := by
  have hE : HasSum (fun n : ℕ => x ^ n / (n ! : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  set a := |x| with ha
  have ha0 : 0 ≤ a := abs_nonneg x
  have ha1 : a < 1 := lt_of_le_of_lt hx hr
  have hG : HasSum (fun n : ℕ => a ^ n) (1 - a)⁻¹ := hasSum_geometric_of_lt_one ha0 ha1
  have hG2 : HasSum (fun n : ℕ => a ^ (n + 2) / 2) (a ^ 2 * (1 - a)⁻¹ / 2) := by
    have := (hG.mul_left (a ^ 2)).div_const 2
    simpa [pow_add, mul_comm] using this
  have hE2 : HasSum (fun n : ℕ => x ^ (n + 2) / ((n + 2) ! : ℝ))
      (Real.exp x - ∑ i ∈ Finset.range 2, x ^ i / (i ! : ℝ)) :=
    (hasSum_nat_add_iff' 2).mpr hE
  have hle := hasSum_le (fun n => ?_) hE2 hG2
  · simp [Finset.sum_range_succ] at hle
    have h1 : a ^ 2 = x ^ 2 := by rw [ha, sq_abs]
    have h2 : a ^ 2 * (1 - a)⁻¹ / 2 ≤ x ^ 2 / (2 * (1 - r)) := by
      rw [h1, div_le_div_iff₀ (by norm_num) (by linarith), ← div_eq_mul_inv]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg x]
    linarith
  · have hf : (2 : ℝ) ≤ ((n + 2) ! : ℝ) := by
      have : 2 ≤ (n + 2) ! := by
        calc 2 = (2 : ℕ) ! := rfl
          _ ≤ (n + 2) ! := Nat.factorial_le (by omega)
      exact_mod_cast this
    have hxa : x ^ (n + 2) ≤ a ^ (n + 2) := by
      rw [ha, ← abs_pow]; exact le_abs_self _
    calc x ^ (n + 2) / ((n + 2) ! : ℝ) ≤ a ^ (n + 2) / ((n + 2) ! : ℝ) := by
          gcongr
      _ ≤ a ^ (n + 2) / 2 := by
          apply div_le_div_of_nonneg_left (by positivity) (by norm_num) hf

/-- One-coordinate exponential bound. -/
theorem coord_exp_bound {α : Type*} [Fintype α] (p : α → ℝ) (hp0 : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (M : α → ℝ) (c L lam q : ℝ) (R : Finset α)
    (hgap : ∀ a b, |M a - M b| ≤ c) (hR : ∀ a b, a ∉ R → b ∉ R → M a = M b)
    (hq : ∑ a ∈ R, p a ≤ q) (hcL : c ≤ L) (hlam : 0 ≤ lam) (hlamL : lam * L < 1) :
    ∑ a, p a * Real.exp (lam * (M a - ∑ b, p b * M b)) ≤
      Real.exp (lam ^ 2 * (q * c ^ 2) / (2 * (1 - lam * L))) := by
  classical
  set m := ∑ b, p b * M b with hm
  have hne : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hgap (Classical.arbitrary _) (Classical.arbitrary _))
  have hY : ∀ a, |M a - m| ≤ c := by
    intro a
    have : M a - m = ∑ b, p b * (M a - M b) := by
      rw [hm]; simp_rw [mul_sub]; rw [sum_sub_distrib, ← sum_mul, hp1, one_mul]
    rw [this]
    calc |∑ b, p b * (M a - M b)| ≤ ∑ b, |p b * (M a - M b)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, p b * c := sum_le_sum fun b _ => by
          rw [abs_mul, abs_of_nonneg (hp0 b)]
          exact mul_le_mul_of_nonneg_left (hgap a b) (hp0 b)
      _ = c := by rw [← sum_mul, hp1, one_mul]
  have hK : 0 < 1 - lam * L := by linarith
  -- variance bound
  have hvar : ∑ a, p a * (M a - m) ^ 2 ≤ q * c ^ 2 := by
    have hdecomp : ∀ x : ℝ, ∑ a, p a * (M a - x) ^ 2 =
        ∑ a, p a * (M a - m) ^ 2 + (m - x) ^ 2 := by
      intro x
      have h0 : ∑ a, p a * (M a - m) = 0 := by
        simp_rw [mul_sub]; rw [sum_sub_distrib, ← sum_mul, hp1, one_mul, hm]; ring
      have : ∀ a, p a * (M a - x) ^ 2 =
          p a * (M a - m) ^ 2 + 2 * (m - x) * (p a * (M a - m)) + (m - x) ^ 2 * p a := by
        intro a; ring
      simp_rw [this]
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, h0, ← mul_sum, hp1]; ring
    by_cases hex : ∃ b0, b0 ∉ R
    · obtain ⟨b0, hb0⟩ := hex
      have := hdecomp (M b0)
      calc ∑ a, p a * (M a - m) ^ 2 ≤ ∑ a, p a * (M a - M b0) ^ 2 := by
            rw [this]; nlinarith [sq_nonneg (m - M b0)]
        _ ≤ ∑ a, if a ∈ R then p a * c ^ 2 else 0 := by
            refine sum_le_sum fun a _ => ?_
            split_ifs with ha
            · apply mul_le_mul_of_nonneg_left _ (hp0 a)
              have := hgap a b0
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
            · rw [hR a b0 ha hb0]; simp
        _ = (∑ a ∈ R, p a) * c ^ 2 := by
            rw [← sum_filter, sum_mul]; simp
        _ ≤ q * c ^ 2 := mul_le_mul_of_nonneg_right hq (sq_nonneg c)
    · push_neg at hex
      have hR1 : ∑ a ∈ R, p a = 1 := by
        rw [← hp1]; congr 1; ext a; simp [hex a]
      calc ∑ a, p a * (M a - m) ^ 2 ≤ ∑ a, p a * c ^ 2 := sum_le_sum fun a _ => by
            apply mul_le_mul_of_nonneg_left _ (hp0 a)
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hY a) 2
        _ = c ^ 2 := by rw [← sum_mul, hp1, one_mul]
        _ ≤ q * c ^ 2 := by
            have : 1 ≤ q := hR1 ▸ hq
            nlinarith [sq_nonneg c]
  have hpt : ∀ a, Real.exp (lam * (M a - m)) ≤
      1 + lam * (M a - m) + (lam * (M a - m)) ^ 2 / (2 * (1 - lam * L)) := by
    intro a
    apply exp_le_one_add_add_sq_div _ _ _ hlamL
    rw [abs_mul, abs_of_nonneg hlam]
    exact mul_le_mul_of_nonneg_left ((hY a).trans hcL) hlam
  calc ∑ a, p a * Real.exp (lam * (M a - m))
      ≤ ∑ a, p a * (1 + lam * (M a - m) + (lam * (M a - m)) ^ 2 / (2 * (1 - lam * L))) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hp0 a)
    _ = 1 + lam * ∑ a, p a * (M a - m) +
          lam ^ 2 / (2 * (1 - lam * L)) * ∑ a, p a * (M a - m) ^ 2 := by
        have : ∀ a, p a * (1 + lam * (M a - m) + (lam * (M a - m)) ^ 2 / (2 * (1 - lam * L)))
            = p a + lam * (p a * (M a - m)) +
              lam ^ 2 / (2 * (1 - lam * L)) * (p a * (M a - m) ^ 2) := by
          intro a; ring
        simp_rw [this]
        rw [sum_add_distrib, sum_add_distrib, hp1, ← mul_sum, ← mul_sum]
    _ = 1 + lam ^ 2 / (2 * (1 - lam * L)) * ∑ a, p a * (M a - m) ^ 2 := by
        have h0 : ∑ a, p a * (M a - m) = 0 := by
          simp_rw [mul_sub]; rw [sum_sub_distrib, ← sum_mul, hp1, one_mul, hm]; ring
        rw [h0]; ring
    _ ≤ 1 + lam ^ 2 / (2 * (1 - lam * L)) * (q * c ^ 2) := by
        gcongr
    _ ≤ Real.exp (lam ^ 2 * (q * c ^ 2) / (2 * (1 - lam * L))) := by
        have := Real.add_one_le_exp (lam ^ 2 * (q * c ^ 2) / (2 * (1 - lam * L)))
        rw [div_mul_eq_mul_div] at *
        linarith

section Coord

variable {α : Type*}

/-- Bounded differences on coordinate `i`. -/
def CoordGap {ι : Type*} [DecidableEq ι] (f : (ι → α) → ℝ) (c : ι → ℝ) : Prop :=
  ∀ i ω a b, |f (Function.update ω i a) - f (Function.update ω i b)| ≤ c i

/-- Coordinate `i` only matters through the values in `R i`. -/
def CoordRare {ι : Type*} [DecidableEq ι] (f : (ι → α) → ℝ) (R : ι → Finset α) : Prop :=
  ∀ i ω a b, a ∉ R i → b ∉ R i → f (Function.update ω i a) = f (Function.update ω i b)

theorem CoordGap.tail {n : ℕ} {f : (Fin (n + 1) → α) → ℝ} {c : Fin (n + 1) → ℝ}
    (h : CoordGap f c) (b : α) :
    CoordGap (fun ω => f (Fin.cons b ω)) (fun i => c i.succ) := by
  intro i ω a a'
  have := h i.succ (Fin.cons b ω) a a'
  simpa [← Fin.cons_update] using this

theorem CoordRare.tail {n : ℕ} {f : (Fin (n + 1) → α) → ℝ} {R : Fin (n + 1) → Finset α}
    (h : CoordRare f R) (b : α) :
    CoordRare (fun ω => f (Fin.cons b ω)) (fun i => R i.succ) := by
  intro i ω a a' ha ha'
  have := h i.succ (Fin.cons b ω) a a' ha ha'
  simpa [← Fin.cons_update] using this

theorem CoordGap.neg {ι : Type*} [DecidableEq ι] {f : (ι → α) → ℝ} {c : ι → ℝ}
    (h : CoordGap f c) : CoordGap (fun ω => -f ω) c := by
  intro i ω a b
  have := h i ω a b
  rw [← abs_neg]; convert this using 2; ring

theorem CoordRare.neg {ι : Type*} [DecidableEq ι] {f : (ι → α) → ℝ} {R : ι → Finset α}
    (h : CoordRare f R) : CoordRare (fun ω => -f ω) R := by
  intro i ω a b ha hb
  simp [h i ω a b ha hb]

end Coord

/- ## The recursive (exposure) form of the product expectation -/

section Rec

variable {α : Type*} [Fintype α]

/-- The product expectation computed coordinate by coordinate. -/
def rmean : {n : ℕ} → (Fin n → α → ℝ) → ((Fin n → α) → ℝ) → ℝ
  | 0, _, f => f Fin.elim0
  | _ + 1, P, f => ∑ a, P 0 a * rmean (fun i => P i.succ) (fun ω => f (Fin.cons a ω))

theorem rmean_eq_pE : ∀ {n : ℕ} (P : Fin n → α → ℝ) (f : (Fin n → α) → ℝ),
    rmean P f = pE P f
  | 0, P, f => by
    simp only [rmean, pE, pw, univ_eq_empty, prod_empty, one_mul]
    rw [Fintype.sum_unique]
    congr 1
  | n + 1, P, f => by
    simp only [rmean]
    simp_rw [rmean_eq_pE]
    unfold pE
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => α) (fun x => pw P (Fin.cons x.1 x.2) *
      f (Fin.cons x.1 x.2)) _ (fun x => rfl)]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    simp only [pw, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring

theorem IsPMF.tail {n : ℕ} {P : Fin (n + 1) → α → ℝ} (hP : IsPMF P) :
    IsPMF (fun i : Fin n => P i.succ) :=
  ⟨fun _ a => hP.1 _ a, fun _ => hP.2 _⟩

/-- Exponential moment bound for the centered function. -/
theorem rmean_mgf_le : ∀ {n : ℕ} (P : Fin n → α → ℝ) (_hP : IsPMF P)
    (f : (Fin n → α) → ℝ) (c q : Fin n → ℝ) (R : Fin n → Finset α) (L lam : ℝ)
    (_hcL : ∀ i, c i ≤ L) (_hf : CoordGap f c) (_hfR : CoordRare f R)
    (_hq : ∀ i, ∑ a ∈ R i, P i a ≤ q i) (_hlam : 0 ≤ lam) (_hlamL : lam * L < 1),
    rmean P (fun ω => Real.exp (lam * (f ω - rmean P f))) ≤
      Real.exp (lam ^ 2 * (∑ i, q i * c i ^ 2) / (2 * (1 - lam * L)))
  | 0, P, _, f, c, q, R, L, lam, _, _, _, _, _, _ => by
    simp [rmean]
  | n + 1, P, hP, f, c, q, R, L, lam, hcL, hf, hfR, hq, hlam, hlamL => by
    set P' : Fin n → α → ℝ := fun i => P i.succ
    set M : α → ℝ := fun b => rmean P' (fun ω => f (Fin.cons b ω)) with hM
    have hmean : rmean P f = ∑ a, P 0 a * M a := rfl
    set K := 2 * (1 - lam * L)
    set V' := ∑ i : Fin n, q i.succ * (c i.succ) ^ 2
    have hstep : ∀ b, rmean P' (fun ω => Real.exp (lam * (f (Fin.cons b ω) -
        rmean P f))) ≤ Real.exp (lam * (M b - rmean P f)) *
          Real.exp (lam ^ 2 * V' / K) := by
      intro b
      have hsplit : (fun ω => Real.exp (lam * (f (Fin.cons b ω) - rmean P f))) =
          fun ω => Real.exp (lam * (M b - rmean P f)) *
            Real.exp (lam * (f (Fin.cons b ω) - M b)) := by
        funext ω
        rw [← Real.exp_add]
        ring_nf
      rw [hsplit, rmean_eq_pE, pE_const_mul, ← rmean_eq_pE]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact rmean_mgf_le P' hP.tail _ (fun i => c i.succ) (fun i => q i.succ)
        (fun i => R i.succ) L lam (fun i => hcL i.succ) (hf.tail b) (hfR.tail b)
        (fun i => hq i.succ) hlam hlamL
    have hgap : ∀ a b, |M a - M b| ≤ c 0 := by
      intro a b
      simp only [hM]
      rw [rmean_eq_pE, rmean_eq_pE, ← pE_sub]
      have hb : ∀ ω, |f (Fin.cons a ω) - f (Fin.cons b ω)| ≤ c 0 := by
        intro ω
        have := hf 0 (Fin.cons a ω) a b
        simpa [Fin.update_cons_zero] using this
      rw [abs_le]
      constructor
      · have := pE_mono hP.tail (f := fun _ => -c 0)
          (g := fun ω => f (Fin.cons a ω) - f (Fin.cons b ω))
          (fun ω => (abs_le.mp (hb ω)).1)
        rwa [pE_const hP.tail] at this
      · have := pE_mono hP.tail (g := fun _ => c 0)
          (f := fun ω => f (Fin.cons a ω) - f (Fin.cons b ω))
          (fun ω => (abs_le.mp (hb ω)).2)
        rwa [pE_const hP.tail] at this
    have hRM : ∀ a b, a ∉ R 0 → b ∉ R 0 → M a = M b := by
      intro a b ha hb
      simp only [hM]
      congr 1; funext ω
      have := hfR 0 (Fin.cons a ω) a b ha hb
      simpa [Fin.update_cons_zero] using this
    calc rmean P (fun ω => Real.exp (lam * (f ω - rmean P f)))
        = ∑ a, P 0 a * rmean P' (fun ω => Real.exp (lam *
            (f (Fin.cons a ω) - rmean P f))) := rfl
      _ ≤ ∑ a, P 0 a * (Real.exp (lam * (M a - rmean P f)) *
            Real.exp (lam ^ 2 * V' / K)) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hstep a) (hP.1 0 a)
      _ = (∑ a, P 0 a * Real.exp (lam * (M a - ∑ b, P 0 b * M b))) *
            Real.exp (lam ^ 2 * V' / K) := by
          rw [sum_mul, hmean]; congr 1; funext a; ring
      _ ≤ Real.exp (lam ^ 2 * (q 0 * c 0 ^ 2) / K) * Real.exp (lam ^ 2 * V' / K) := by
          gcongr
          exact coord_exp_bound (P 0) (hP.1 0) (hP.2 0) M (c 0) L lam (q 0) (R 0) hgap hRM
            (hq 0) (hcL 0) hlam hlamL
      _ = _ := by
          rw [← Real.exp_add, Fin.sum_univ_succ]
          congr 1
          simp only [K, V']
          ring

end Rec

/- ## The tail bounds -/

section Tail

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

theorem pE_tail_le_of_lam_fin {n : ℕ} (P : Fin n → α → ℝ) (hP : IsPMF P)
    (f : (Fin n → α) → ℝ) (c q : Fin n → ℝ) (R : Fin n → Finset α) (L lam t : ℝ)
    (hcL : ∀ i, c i ≤ L) (hf : CoordGap f c) (hfR : CoordRare f R)
    (hq : ∀ i, ∑ a ∈ R i, P i a ≤ q i) (hlam : 0 ≤ lam) (hlamL : lam * L < 1) :
    pProb P (fun ω => t ≤ f ω - pE P f) ≤
      Real.exp (-(lam * t) + lam ^ 2 * (∑ i, q i * c i ^ 2) / (2 * (1 - lam * L))) := by
  classical
  have hind : ∀ ω, (if t ≤ f ω - pE P f then (1 : ℝ) else 0) ≤
      Real.exp (-(lam * t)) * Real.exp (lam * (f ω - pE P f)) := by
    intro ω
    rw [← Real.exp_add]
    split_ifs with h
    · apply Real.one_le_exp
      nlinarith
    · exact (Real.exp_pos _).le
  unfold pProb
  calc _ ≤ pE P (fun ω => Real.exp (-(lam * t)) *
        Real.exp (lam * (f ω - pE P f))) := pE_mono hP hind
    _ = Real.exp (-(lam * t)) * pE P (fun ω => Real.exp (lam * (f ω - pE P f))) :=
        pE_const_mul _ _
    _ ≤ Real.exp (-(lam * t)) *
          Real.exp (lam ^ 2 * (∑ i, q i * c i ^ 2) / (2 * (1 - lam * L))) := by
        gcongr
        have := rmean_mgf_le P hP f c q R L lam hcL hf hfR hq hlam hlamL
        simp only [rmean_eq_pE] at this
        exact this
    _ = _ := (Real.exp_add _ _).symm

theorem pE_upper_tail_fin {n : ℕ} (P : Fin n → α → ℝ) (hP : IsPMF P)
    (f : (Fin n → α) → ℝ) (c q : Fin n → ℝ) (R : Fin n → Finset α) (L : ℝ) (hL : 0 < L)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ L) (hf : CoordGap f c) (hfR : CoordRare f R)
    (hq : ∀ i, ∑ a ∈ R i, P i a ≤ q i) (t : ℝ) (ht : 0 < t) :
    pProb P (fun ω => t ≤ f ω - pE P f) ≤
      Real.exp (-(t ^ 2 / (2 * ((∑ i, q i * c i ^ 2) + L * t)))) := by
  set V := ∑ i, q i * c i ^ 2 with hVdef
  have hq0 : ∀ i, 0 ≤ q i := fun i => (sum_nonneg fun a _ => hP.1 i a).trans (hq i)
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg (hq0 i) (sq_nonneg _)
  have hcL : ∀ i, c i ≤ L := fun i => (hc i).2
  rcases hV0.lt_or_eq with hV | hV
  · have hD : 0 < V + L * t := by positivity
    set lam := t / (V + L * t)
    have hlam : 0 ≤ lam := by positivity
    have hlamL : lam * L < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hD]; nlinarith
    refine (pE_tail_le_of_lam_fin P hP f c q R L lam t hcL hf hfR hq hlam hlamL).trans
      (le_of_eq (congrArg Real.exp ?_))
    have h1 : 1 - lam * L = V / (V + L * t) := by
      simp only [lam]; field_simp; ring
    rw [h1]
    simp only [lam]
    field_simp
    ring
  · have hlamL : 1 / (2 * L) * L < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
    refine (pE_tail_le_of_lam_fin P hP f c q R L (1 / (2 * L)) t hcL hf hfR hq
      (by positivity) hlamL).trans (le_of_eq (congrArg Real.exp ?_))
    rw [← hVdef, ← hV]
    field_simp
    ring

/-- **Bernstein-type bounded differences, upper tail**, on a product space over any
finite index type. -/
theorem pE_upper_tail (P : ι → α → ℝ) (hP : IsPMF P)
    (f : (ι → α) → ℝ) (c q : ι → ℝ) (R : ι → Finset α) (L : ℝ) (hL : 0 < L)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ L) (hf : CoordGap f c) (hfR : CoordRare f R)
    (hq : ∀ i, ∑ a ∈ R i, P i a ≤ q i) (t : ℝ) (ht : 0 < t) :
    pProb P (fun ω => t ≤ f ω - pE P f) ≤
      Real.exp (-(t ^ 2 / (2 * ((∑ i, q i * c i ^ 2) + L * t)))) := by
  set e := Fintype.equivFin ι
  rw [pProb_equiv e, pE_equiv e]
  have hP' : IsPMF (fun j => P (e.symm j)) := ⟨fun j a => hP.1 _ a, fun j => hP.2 _⟩
  have hV : ∑ i, q i * c i ^ 2 = ∑ j, q (e.symm j) * c (e.symm j) ^ 2 :=
    (Fintype.sum_equiv e.symm _ _ (fun j => rfl)).symm
  rw [hV]
  apply pE_upper_tail_fin _ hP' (fun ω' => f (ω' ∘ e)) (fun j => c (e.symm j))
    (fun j => q (e.symm j)) (fun j => R (e.symm j)) L hL (fun j => hc _) _ _
    (fun j => hq _) t ht
  · intro j ω' a b
    have := hf (e.symm j) (ω' ∘ e) a b
    simpa [Function.update_comp_equiv] using this
  · intro j ω' a b ha hb
    have := hfR (e.symm j) (ω' ∘ e) a b ha hb
    simpa [Function.update_comp_equiv] using this

/-- **Bernstein-type bounded differences, lower tail.** -/
theorem pE_lower_tail (P : ι → α → ℝ) (hP : IsPMF P)
    (f : (ι → α) → ℝ) (c q : ι → ℝ) (R : ι → Finset α) (L : ℝ) (hL : 0 < L)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ L) (hf : CoordGap f c) (hfR : CoordRare f R)
    (hq : ∀ i, ∑ a ∈ R i, P i a ≤ q i) (t : ℝ) (ht : 0 < t) :
    pProb P (fun ω => t ≤ pE P f - f ω) ≤
      Real.exp (-(t ^ 2 / (2 * ((∑ i, q i * c i ^ 2) + L * t)))) := by
  have h := pE_upper_tail P hP (fun ω => -f ω) c q R L hL hc hf.neg hfR.neg hq t ht
  rw [pE_neg] at h
  convert h using 3
  constructor <;> intro h' <;> linarith

end Tail

end Pseudorandom

end FlattenedPS04

/- PseudorandomLib.Counting -/
section FlattenedPS05
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Counting lemmas for hypergraphs

* `meet A T`: the edges of `A` meeting a vertex set `T`;
* `|meet A T| ≤ ∑_{u ∈ T} deg u` and the Bonferroni lower bound
  `∑_{u ∈ T} deg u ≤ |meet A T| + ∑_{u ≠ w ∈ T} codeg(u, w)`;
* `∑_{w ≠ v} codeg(v, w) = (r - 1) deg v` for `r`-uniform hypergraphs;
* an elementary bound for the difference of two filtered cardinalities.
-/

namespace Pseudorandom

open Finset

variable {V : Type*} [DecidableEq V]

/-- The edges of `A` meeting the vertex set `T`. -/
def meet (A : Finset (Finset V)) (T : Finset V) : Finset (Finset V) :=
  A.filter (fun f => ¬ Disjoint f T)

theorem mem_meet {A : Finset (Finset V)} {T : Finset V} {f : Finset V} :
    f ∈ meet A T ↔ f ∈ A ∧ ∃ u ∈ T, u ∈ f := by
  unfold meet
  rw [mem_filter, Finset.not_disjoint_iff]
  constructor
  · rintro ⟨h1, u, h2, h3⟩; exact ⟨h1, u, h3, h2⟩
  · rintro ⟨h1, u, h2, h3⟩; exact ⟨h1, u, h3, h2⟩

theorem degree_eq_sum (A : Finset (Finset V)) (u : V) :
    degree A u = ∑ f ∈ A, if u ∈ f then 1 else 0 := by
  unfold degree; rw [card_filter]

theorem codegree_eq_sum (A : Finset (Finset V)) (u w : V) :
    codegree A u w = ∑ f ∈ A, if u ∈ f ∧ w ∈ f then 1 else 0 := by
  unfold codegree; rw [card_filter]

theorem sum_degree_eq (A : Finset (Finset V)) (T : Finset V) :
    ∑ u ∈ T, degree A u = ∑ f ∈ A, (T.filter (· ∈ f)).card := by
  simp_rw [degree_eq_sum, card_filter]
  rw [sum_comm]

theorem card_meet_eq (A : Finset (Finset V)) (T : Finset V) :
    (meet A T).card = ∑ f ∈ A, if 0 < (T.filter (· ∈ f)).card then 1 else 0 := by
  unfold meet
  rw [card_filter]
  refine sum_congr rfl fun f _ => ?_
  congr 1
  apply propext
  rw [Finset.not_disjoint_iff, card_pos, filter_nonempty_iff]
  constructor
  · rintro ⟨u, h1, h2⟩; exact ⟨u, h2, h1⟩
  · rintro ⟨u, h1, h2⟩; exact ⟨u, h2, h1⟩

/-- `|meet A T| ≤ ∑_{u ∈ T} deg u`. -/
theorem card_meet_le (A : Finset (Finset V)) (T : Finset V) :
    (meet A T).card ≤ ∑ u ∈ T, degree A u := by
  rw [card_meet_eq, sum_degree_eq]
  refine sum_le_sum fun f _ => ?_
  split_ifs with h
  · exact h
  · exact Nat.zero_le _

theorem sum_codegree_eq (A : Finset (Finset V)) (T : Finset V) :
    ∑ u ∈ T, ∑ w ∈ T.erase u, codegree A u w =
      ∑ f ∈ A, (T.filter (· ∈ f)).card * ((T.filter (· ∈ f)).card - 1) := by
  simp_rw [codegree_eq_sum]
  have h1 : ∀ u ∈ T, ∑ w ∈ T.erase u, ∑ f ∈ A, (if u ∈ f ∧ w ∈ f then 1 else 0) =
      ∑ f ∈ A, ∑ w ∈ T.erase u, (if u ∈ f ∧ w ∈ f then 1 else 0) := fun u _ => sum_comm
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun f _ => ?_
  set S := T.filter (· ∈ f)
  have h2 : ∀ u ∈ T, ∑ w ∈ T.erase u, (if u ∈ f ∧ w ∈ f then 1 else 0) =
      if u ∈ S then (S.erase u).card else 0 := by
    intro u hu
    by_cases huf : u ∈ f
    · have : u ∈ S := mem_filter.mpr ⟨hu, huf⟩
      rw [if_pos this]
      simp only [huf, true_and]
      rw [← card_filter]
      congr 1
      ext w
      simp [S, mem_filter, mem_erase]
      tauto
    · have : u ∉ S := fun h => huf (mem_filter.mp h).2
      rw [if_neg this]
      simp [huf]
  rw [sum_congr rfl h2, ← sum_filter]
  have h3 : T.filter (· ∈ S) = S := by
    ext u; simp only [mem_filter, S]; tauto
  rw [h3]
  have h4 : ∀ u ∈ S, (S.erase u).card = S.card - 1 := fun u hu => card_erase_of_mem hu
  rw [sum_congr rfl h4, sum_const, smul_eq_mul]

/-- Bonferroni: `∑_{u ∈ T} deg u ≤ |meet A T| + ∑_{u ∈ T} ∑_{w ∈ T, w ≠ u} codeg(u, w)`. -/
theorem sum_degree_le (A : Finset (Finset V)) (T : Finset V) :
    ∑ u ∈ T, degree A u ≤ (meet A T).card + ∑ u ∈ T, ∑ w ∈ T.erase u, codegree A u w := by
  rw [sum_codegree_eq, card_meet_eq, sum_degree_eq, ← sum_add_distrib]
  refine sum_le_sum fun f _ => ?_
  set k := (T.filter (· ∈ f)).card
  split_ifs with h
  · rcases k with _ | k
    · omega
    · simp only [Nat.add_sub_cancel]
      nlinarith
  · omega

/-- Two filters of the same finset that agree outside `B` differ in size by at most `|B|`. -/
theorem abs_card_filter_sub_le {β : Type*} [DecidableEq β] (s : Finset β) (p q : β → Prop)
    [DecidablePred p] [DecidablePred q] (B : Finset β)
    (hB : ∀ x ∈ s, x ∉ B → (p x ↔ q x)) :
    |((s.filter p).card : ℝ) - (s.filter q).card| ≤ B.card := by
  have hp := card_filter_add_card_filter_not (s := s.filter p) (fun x => x ∈ B)
  have hq := card_filter_add_card_filter_not (s := s.filter q) (fun x => x ∈ B)
  have heq : (s.filter p).filter (fun x => ¬ x ∈ B) = (s.filter q).filter (fun x => ¬ x ∈ B) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, (hB x h1 h3).mp h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, (hB x h1 h3).mpr h2⟩, h3⟩
  have hpB : ((s.filter p).filter (fun x => x ∈ B)).card ≤ B.card :=
    card_le_card fun x hx => (mem_filter.mp hx).2
  have hqB : ((s.filter q).filter (fun x => x ∈ B)).card ≤ B.card :=
    card_le_card fun x hx => (mem_filter.mp hx).2
  rw [heq] at hp
  rw [abs_le]
  constructor
  · have : ((s.filter q).card : ℝ) ≤ (s.filter p).card + B.card := by
      have : (s.filter q).card ≤ (s.filter p).card + B.card := by omega
      exact_mod_cast this
    linarith
  · have : ((s.filter p).card : ℝ) ≤ (s.filter q).card + B.card := by
      have : (s.filter p).card ≤ (s.filter q).card + B.card := by omega
      exact_mod_cast this
    linarith

theorem codegree_le_degree (A : Finset (Finset V)) (u w : V) : codegree A u w ≤ degree A u :=
  card_le_card fun f hf => by
    simp only [mem_filter] at hf ⊢; exact ⟨hf.1, hf.2.1⟩

theorem degree_mono {A B : Finset (Finset V)} (h : A ⊆ B) (v : V) : degree A v ≤ degree B v :=
  card_le_card (filter_subset_filter _ h)

theorem codegree_mono {A B : Finset (Finset V)} (h : A ⊆ B) (u w : V) :
    codegree A u w ≤ codegree B u w :=
  card_le_card (filter_subset_filter _ h)

/-- In an `r`-uniform hypergraph, `∑_{w ≠ v} codeg(v, w) = (r - 1) deg v`. -/
theorem sum_codegree_erase [Fintype V] (A : Finset (Finset V)) (r : ℕ) (hA : IsUniform A r)
    (v : V) : ∑ w ∈ univ.erase v, codegree A v w = (r - 1) * degree A v := by
  simp_rw [codegree_eq_sum]
  rw [sum_comm, degree_eq_sum, mul_sum]
  refine sum_congr rfl fun f hf => ?_
  by_cases hv : v ∈ f
  · simp only [hv, true_and, if_true, mul_one]
    rw [← card_filter]
    have : (univ.erase v).filter (· ∈ f) = f.erase v := by
      ext w; simp [mem_erase]
    rw [this, card_erase_of_mem hv, hA f hf]
  · simp [hv]

end Pseudorandom

end FlattenedPS05

/- PseudorandomLib.NibbleRound -/
section FlattenedPS06
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # One round of the (wasteful) Rödl nibble

The state is a set `A` of alive edges. In one round every alive edge `e` is *selected*
independently with probability `1 - e^{-a}`, and every vertex `v` gets an extra independent
*killing coin* with probability `1 - e^{-a (D - deg_A v)}` (this equalises the survival
probabilities of the vertices). A vertex *dies* if it lies in a selected edge or its killing
coin comes up. An edge is *accepted* if it is selected and no other selected alive edge meets
it. The accepted edges form a matching, and the new alive edges are the alive edges all of
whose vertices survive.

All coins are coordinates of one finite product space indexed by `Finset V ⊕ V`.
-/

namespace Pseudorandom.Nibble

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Coin indices: one coin per (potential) edge and one per vertex. -/
abbrev Coin (V : Type*) := Finset V ⊕ V

/-- The probability that a coin comes up `true`. -/
noncomputable def qTrue (A : Finset (Finset V)) (a D : ℝ) : Coin V → ℝ
  | Sum.inl e => if e ∈ A then 1 - Real.exp (-a) else 0
  | Sum.inr v => 1 - Real.exp (-(a * max 0 (D - degree A v)))

/-- The coin distributions of one round. -/
noncomputable def roundP (A : Finset (Finset V)) (a D : ℝ) : Coin V → Bool → ℝ :=
  fun i b => if b then qTrue A a D i else 1 - qTrue A a D i

omit [Fintype V] in
theorem qTrue_mem (A : Finset (Finset V)) {a : ℝ} (ha : 0 ≤ a) (D : ℝ) (i : Coin V) :
    0 ≤ qTrue A a D i ∧ qTrue A a D i ≤ 1 := by
  cases i with
  | inl e =>
    simp only [qTrue]
    split_ifs
    · constructor
      · have : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      · linarith [Real.exp_pos (-a)]
    · norm_num
  | inr v =>
    simp only [qTrue]
    constructor
    · have : Real.exp (-(a * max 0 (D - degree A v))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [le_max_left 0 (D - degree A v)])
      linarith
    · linarith [Real.exp_pos (-(a * max 0 (D - degree A v)))]

omit [Fintype V] in
theorem roundP_isPMF (A : Finset (Finset V)) {a : ℝ} (ha : 0 ≤ a) (D : ℝ) :
    IsPMF (roundP A a D) := by
  refine ⟨fun i b => ?_, fun i => ?_⟩
  · have := qTrue_mem A ha D i
    cases b <;> simp [roundP] <;> linarith
  · simp [roundP]

/- ## The deterministic part of a round -/

/-- A vertex dies if it lies in a selected alive edge or its killing coin comes up. -/
def Dead (A : Finset (Finset V)) (ω : Coin V → Bool) (v : V) : Prop :=
  (∃ f ∈ A, v ∈ f ∧ ω (Sum.inl f) = true) ∨ ω (Sum.inr v) = true

instance (A : Finset (Finset V)) (ω : Coin V → Bool) : DecidablePred (Dead A ω) :=
  fun v => inferInstanceAs (Decidable ((∃ f ∈ A, v ∈ f ∧ ω (Sum.inl f) = true) ∨
    ω (Sum.inr v) = true))

/-- The new alive edges: alive edges all of whose vertices survive. -/
def alive (A : Finset (Finset V)) (ω : Coin V → Bool) : Finset (Finset V) :=
  A.filter (fun e => ∀ v ∈ e, ¬ Dead A ω v)

/-- The accepted edges: selected alive edges meeting no other selected alive edge. -/
def acc (A : Finset (Finset V)) (ω : Coin V → Bool) : Finset (Finset V) :=
  A.filter (fun e => ω (Sum.inl e) = true ∧
    ∀ f ∈ A, f ≠ e → ¬ Disjoint f e → ω (Sum.inl f) = false)

/-- The number of alive edges at `v` whose other vertices survive. -/
def degP (A : Finset (Finset V)) (ω : Coin V → Bool) (v : V) : ℕ :=
  (A.filter (fun e => v ∈ e ∧ ∀ u ∈ e, u ≠ v → ¬ Dead A ω u)).card

theorem alive_subset (A : Finset (Finset V)) (ω : Coin V → Bool) : alive A ω ⊆ A :=
  filter_subset _ _

theorem acc_subset (A : Finset (Finset V)) (ω : Coin V → Bool) : acc A ω ⊆ A :=
  filter_subset _ _

theorem acc_isMatching (A : Finset (Finset V)) (ω : Coin V → Bool) :
    IsMatching (acc A ω) := by
  intro e he f hf hef
  simp only [acc, mem_filter] at he hf
  by_contra hd
  have := he.2.2 f hf.1 (Ne.symm hef) (fun h => hd h.symm)
  rw [hf.2.1] at this
  exact Bool.noConfusion this

theorem disjoint_alive_acc (A : Finset (Finset V)) (ω : Coin V → Bool) :
    ∀ f ∈ alive A ω, ∀ g ∈ acc A ω, Disjoint f g := by
  intro f hf g hg
  simp only [alive, acc, mem_filter] at hf hg
  rw [Finset.disjoint_left]
  intro v hvf hvg
  exact hf.2 v hvf (Or.inl ⟨g, hg.1, hvg, hg.2.1⟩)

theorem degree_alive_le_degP (A : Finset (Finset V)) (ω : Coin V → Bool) (v : V) :
    degree (alive A ω) v ≤ degP A ω v := by
  unfold degree degP alive
  apply card_le_card
  intro e he
  simp only [mem_filter] at he ⊢
  exact ⟨he.1.1, he.2, fun u hu _ => he.1.2 u hu⟩

/- ## Exact probabilities -/

section Prob

variable (A : Finset (Finset V)) {a : ℝ} (D : ℝ)

omit [Fintype V] in
theorem roundP_inl_true {f : Finset V} (hf : f ∈ A) :
    roundP A a D (Sum.inl f) true = 1 - Real.exp (-a) := by
  simp [roundP, qTrue, hf]

omit [Fintype V] in
theorem roundP_inl_false {f : Finset V} (hf : f ∈ A) :
    roundP A a D (Sum.inl f) false = Real.exp (-a) := by
  simp [roundP, qTrue, hf]

omit [Fintype V] in
theorem roundP_inr_false (v : V) :
    roundP A a D (Sum.inr v) false = Real.exp (-(a * max 0 (D - degree A v))) := by
  simp [roundP, qTrue]

omit [Fintype V] in
theorem notDead_iff (T : Finset V) (ω : Coin V → Bool) :
    (∀ u ∈ T, ¬ Dead A ω u) ↔ ∀ i ∈ (meet A T).disjSum T, ω i = (fun _ => false) i := by
  constructor
  · intro h i hi
    cases i with
    | inl f =>
      rw [inl_mem_disjSum, mem_meet] at hi
      obtain ⟨hfA, u, huT, huf⟩ := hi
      by_contra hc
      exact h u huT (Or.inl ⟨f, hfA, huf, by simpa using hc⟩)
    | inr u =>
      rw [inr_mem_disjSum] at hi
      by_contra hc
      exact h u hi (Or.inr (by simpa using hc))
  · intro h u huT hd
    rcases hd with ⟨f, hfA, huf, hω⟩ | hω
    · have := h (Sum.inl f) (inl_mem_disjSum.mpr (mem_meet.mpr ⟨hfA, u, huT, huf⟩))
      rw [hω] at this; exact Bool.noConfusion this
    · have := h (Sum.inr u) (inr_mem_disjSum.mpr huT)
      rw [hω] at this; exact Bool.noConfusion this

/-- The exact probability that every vertex of `T` survives. -/
theorem prob_notDead (ha : 0 ≤ a) (T : Finset V) :
    pProb (roundP A a D) (fun ω => ∀ u ∈ T, ¬ Dead A ω u) =
      Real.exp (-a) ^ (meet A T).card *
        ∏ u ∈ T, Real.exp (-(a * max 0 (D - degree A u))) := by
  rw [pProb_congr (notDead_iff A T), pProb_cylinder (roundP_isPMF A ha D), prod_disjSum]
  congr 1
  · rw [prod_congr rfl (fun f hf => roundP_inl_false A D (mem_meet.mp hf).1), prod_const]
  · exact prod_congr rfl (fun u _ => roundP_inr_false A D u)

/-- The survival probability as a single exponential. -/
theorem prob_notDead_eq_exp (ha : 0 ≤ a) (T : Finset V) (hdeg : ∀ u ∈ T, (degree A u : ℝ) ≤ D) :
    pProb (roundP A a D) (fun ω => ∀ u ∈ T, ¬ Dead A ω u) =
      Real.exp (-(a * ((meet A T).card + ∑ u ∈ T, (D - degree A u)))) := by
  rw [prob_notDead A D ha, ← Real.exp_nat_mul, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  have : ∀ u ∈ T, max 0 (D - degree A u) = D - degree A u := fun u hu =>
    max_eq_right (by linarith [hdeg u hu])
  rw [sum_congr rfl (fun u hu => by rw [this u hu])]
  rw [mul_add, mul_sum, sum_neg_distrib]
  ring

/-- Lower bound for the survival probability: `≥ e^{-a |T| D}`. -/
theorem prob_notDead_ge (ha : 0 ≤ a) (T : Finset V) (hdeg : ∀ u ∈ T, (degree A u : ℝ) ≤ D) :
    Real.exp (-(a * (T.card * D))) ≤ pProb (roundP A a D) (fun ω => ∀ u ∈ T, ¬ Dead A ω u) := by
  rw [prob_notDead_eq_exp A D ha T hdeg]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_left _ ha
  have h1 : ((meet A T).card : ℝ) ≤ ∑ u ∈ T, (degree A u : ℝ) := by
    exact_mod_cast card_meet_le A T
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith

/-- Upper bound for the survival probability, using codegrees: `≤ e^{-a (|T| D - |T|² K)}`. -/
theorem prob_notDead_le (ha : 0 ≤ a) (T : Finset V) (hdeg : ∀ u ∈ T, (degree A u : ℝ) ≤ D)
    (K : ℝ) (hK : 0 ≤ K) (hcod : ∀ u ∈ T, ∀ w ∈ T, u ≠ w → (codegree A u w : ℝ) ≤ K) :
    pProb (roundP A a D) (fun ω => ∀ u ∈ T, ¬ Dead A ω u) ≤
      Real.exp (-(a * (T.card * D - T.card ^ 2 * K))) := by
  rw [prob_notDead_eq_exp A D ha T hdeg]
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_left _ ha
  have h1 : (∑ u ∈ T, (degree A u : ℝ)) ≤ (meet A T).card +
      ∑ u ∈ T, ∑ w ∈ T.erase u, (codegree A u w : ℝ) := by
    exact_mod_cast sum_degree_le A T
  have h2 : ∑ u ∈ T, ∑ w ∈ T.erase u, (codegree A u w : ℝ) ≤ T.card ^ 2 * K := by
    calc ∑ u ∈ T, ∑ w ∈ T.erase u, (codegree A u w : ℝ)
        ≤ ∑ u ∈ T, ∑ w ∈ T.erase u, K := sum_le_sum fun u hu => sum_le_sum fun w hw =>
          hcod u hu w (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm
      _ = T.card * ((T.card - 1 : ℕ) : ℝ) * K := by
          rw [sum_congr rfl (fun u hu => by rw [sum_const, card_erase_of_mem hu]), sum_const]
          simp only [nsmul_eq_mul]; ring
      _ ≤ T.card ^ 2 * K := by
          have : ((T.card - 1 : ℕ) : ℝ) ≤ T.card := by exact_mod_cast Nat.sub_le _ _
          rw [sq]; gcongr
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith

theorem alive_iff (ω : Coin V → Bool) {e : Finset V} (he : e ∈ A) :
    e ∈ alive A ω ↔ ∀ u ∈ e, ¬ Dead A ω u := by
  simp [alive, he]

/-- Lower bound on the probability that an alive edge stays alive. -/
theorem prob_alive_ge (ha : 0 ≤ a) {e : Finset V} (he : e ∈ A) (r : ℕ) (her : e.card = r)
    (hdeg : ∀ u ∈ e, (degree A u : ℝ) ≤ D) :
    Real.exp (-(a * (r * D))) ≤ pProb (roundP A a D) (fun ω => e ∈ alive A ω) := by
  rw [pProb_congr (fun ω => alive_iff A ω he), ← her]
  exact prob_notDead_ge A D ha e hdeg

theorem acc_iff (ω : Coin V → Bool) {e : Finset V} (he : e ∈ A) (hne : e.Nonempty) :
    e ∈ acc A ω ↔ ∀ i ∈ (meet A e).disjSum (∅ : Finset V),
      ω i = (fun j => decide (j = Sum.inl e)) i := by
  have hem : e ∈ meet A e := mem_meet.mpr ⟨he, hne.choose, hne.choose_spec, hne.choose_spec⟩
  simp only [acc, mem_filter, he, true_and]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    cases i with
    | inl f =>
      rw [inl_mem_disjSum] at hi
      by_cases hfe : f = e
      · subst hfe; simpa using h1
      · have hfA := (mem_meet.mp hi).1
        have hnd : ¬ Disjoint f e := by
          obtain ⟨_, u, hu1, hu2⟩ := mem_meet.mp hi
          rw [Finset.not_disjoint_iff]; exact ⟨u, hu2, hu1⟩
        simp [h2 f hfA hfe hnd, hfe]
    | inr u => simp at hi
  · intro h
    refine ⟨by simpa using h (Sum.inl e) (inl_mem_disjSum.mpr hem), fun f hfA hfe hnd => ?_⟩
    have hfm : f ∈ meet A e := by
      obtain ⟨u, hu1, hu2⟩ := Finset.not_disjoint_iff.mp hnd
      exact mem_meet.mpr ⟨hfA, u, hu2, hu1⟩
    simpa [hfe] using h (Sum.inl f) (inl_mem_disjSum.mpr hfm)

/-- The exact acceptance probability. -/
theorem prob_acc (ha : 0 ≤ a) {e : Finset V} (he : e ∈ A) (hne : e.Nonempty) :
    pProb (roundP A a D) (fun ω => e ∈ acc A ω) =
      (1 - Real.exp (-a)) * Real.exp (-a) ^ ((meet A e).card - 1) := by
  have hem : e ∈ meet A e := mem_meet.mpr ⟨he, hne.choose, hne.choose_spec, hne.choose_spec⟩
  rw [pProb_congr (fun ω => acc_iff A ω he hne), pProb_cylinder (roundP_isPMF A ha D),
    prod_disjSum]
  simp only [prod_empty, mul_one]
  rw [← mul_prod_erase _ _ hem]
  simp only [decide_true]
  rw [roundP_inl_true A D he]
  congr 1
  rw [prod_congr rfl (g := fun _ => Real.exp (-a)) (fun f hf => by
      have h1 : decide (Sum.inl f = (Sum.inl e : Coin V)) = false := by
        simpa using ne_of_mem_erase hf
      rw [h1]; exact roundP_inl_false A D (mem_meet.mp (mem_of_mem_erase hf)).1),
    prod_const, card_erase_of_mem hem]

/-- Lower bound on the acceptance probability: `≥ (1 - e^{-a}) e^{-a r D}`. -/
theorem prob_acc_ge (ha : 0 ≤ a) {e : Finset V} (he : e ∈ A) (hne : e.Nonempty) (r : ℕ)
    (her : e.card = r) (hdeg : ∀ u ∈ e, (degree A u : ℝ) ≤ D) :
    (1 - Real.exp (-a)) * Real.exp (-(a * (r * D))) ≤
      pProb (roundP A a D) (fun ω => e ∈ acc A ω) := by
  rw [prob_acc A D ha he hne]
  apply mul_le_mul_of_nonneg_left _ (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)])
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h1 : (((meet A e).card - 1 : ℕ) : ℝ) ≤ r * D := by
    have h2 : (((meet A e).card - 1 : ℕ) : ℝ) ≤ (meet A e).card := by
      exact_mod_cast Nat.sub_le _ _
    have h3 : ((meet A e).card : ℝ) ≤ ∑ u ∈ e, (degree A u : ℝ) := by
      exact_mod_cast card_meet_le A e
    have h4 : ∑ u ∈ e, (degree A u : ℝ) ≤ ∑ u ∈ e, D := sum_le_sum hdeg
    rw [sum_const, her, nsmul_eq_mul] at h4
    linarith
  nlinarith

end Prob

end Pseudorandom.Nibble

end FlattenedPS06

/- PseudorandomLib.NibbleDegree -/
section FlattenedPS07
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Degrees after one nibble round

`degP A ω v` counts the alive edges at `v` whose other vertices survive the round; it
dominates the new degree of `v`. We compute its expectation, bound it using codegrees, and
prove a Bernstein-type upper tail for it.
-/

namespace Pseudorandom.Nibble

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

section Expectation

variable (A : Finset (Finset V)) {a : ℝ} (D : ℝ)

theorem degP_eq_sum (ω : Coin V → Bool) (v : V) :
    (degP A ω v : ℝ) = ∑ e ∈ A.filter (v ∈ ·),
      (if ∀ u ∈ e.erase v, ¬ Dead A ω u then (1 : ℝ) else 0) := by
  unfold degP
  have : A.filter (fun e => v ∈ e ∧ ∀ u ∈ e, u ≠ v → ¬ Dead A ω u) =
      (A.filter (v ∈ ·)).filter (fun e => ∀ u ∈ e.erase v, ¬ Dead A ω u) := by
    rw [filter_filter]
    congr 1
    ext e
    simp only [mem_erase]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun u ⟨hu1, hu2⟩ => h2 u hu2 hu1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun u hu1 hu2 => h2 u ⟨hu2, hu1⟩⟩
  rw [this, card_filter]
  push_cast
  rfl

theorem pE_degP (v : V) :
    pE (roundP A a D) (fun ω => (degP A ω v : ℝ)) =
      ∑ e ∈ A.filter (v ∈ ·), pProb (roundP A a D) (fun ω => ∀ u ∈ e.erase v, ¬ Dead A ω u) := by
  simp_rw [degP_eq_sum]
  rw [pE_sum]
  refine sum_congr rfl fun e _ => ?_
  exact (pProb_eq_pE _ _ (fun ω h => if_pos h) (fun ω h => if_neg h)).symm

/-- `E[degP v] ≤ D e^{-a((r-1) D - (r-1)² K)}`. -/
theorem pE_degP_le (ha : 0 ≤ a) (r : ℕ) (huni : IsUniform A r)
    (hdeg : ∀ u, (degree A u : ℝ) ≤ D) (K : ℝ) (hK : 0 ≤ K)
    (hcod : ∀ u w, u ≠ w → (codegree A u w : ℝ) ≤ K) (v : V) :
    pE (roundP A a D) (fun ω => (degP A ω v : ℝ)) ≤
      D * Real.exp (-(a * (((r - 1 : ℕ) : ℝ) * D - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) := by
  rw [pE_degP]
  have hterm : ∀ e ∈ A.filter (v ∈ ·),
      pProb (roundP A a D) (fun ω => ∀ u ∈ e.erase v, ¬ Dead A ω u) ≤
        Real.exp (-(a * (((r - 1 : ℕ) : ℝ) * D - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) := by
    intro e he
    rw [mem_filter] at he
    have hc : (e.erase v).card = r - 1 := by rw [card_erase_of_mem he.2, huni e he.1]
    have := prob_notDead_le A D ha (e.erase v) (fun u _ => hdeg u) K hK
      (fun u _ w _ huw => hcod u w huw)
    rwa [hc] at this
  calc _ ≤ ∑ e ∈ A.filter (v ∈ ·),
        Real.exp (-(a * (((r - 1 : ℕ) : ℝ) * D - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) :=
        sum_le_sum hterm
    _ = (degree A v : ℝ) *
        Real.exp (-(a * (((r - 1 : ℕ) : ℝ) * D - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) := by
        rw [sum_const, nsmul_eq_mul]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (hdeg v) (Real.exp_pos _).le

end Expectation

/- ## Bounded differences for `degP` -/

section Gap

omit [Fintype V] in
theorem dead_update_inl (A : Finset (Finset V)) (ω : Coin V → Bool) (g : Finset V) (b : Bool)
    (u : V) (h : g ∉ A ∨ u ∉ g) :
    Dead A (Function.update ω (Sum.inl g) b) u ↔ Dead A ω u := by
  unfold Dead
  have h2 : Function.update ω (Sum.inl g) b (Sum.inr u) = ω (Sum.inr u) :=
    Function.update_of_ne (by simp) _ _
  rw [h2]
  constructor
  · rintro (⟨f, hf, huf, hω⟩ | h3)
    · have hfg : f ≠ g := by rintro rfl; rcases h with h | h <;> contradiction
      rw [Function.update_of_ne (by simpa using hfg)] at hω
      exact Or.inl ⟨f, hf, huf, hω⟩
    · exact Or.inr h3
  · rintro (⟨f, hf, huf, hω⟩ | h3)
    · have hfg : f ≠ g := by rintro rfl; rcases h with h | h <;> contradiction
      refine Or.inl ⟨f, hf, huf, ?_⟩
      rw [Function.update_of_ne (by simpa using hfg)]; exact hω
    · exact Or.inr h3

omit [Fintype V] in
theorem dead_update_inr (A : Finset (Finset V)) (ω : Coin V → Bool) (w : V) (b : Bool)
    (u : V) (h : u ≠ w) :
    Dead A (Function.update ω (Sum.inr w) b) u ↔ Dead A ω u := by
  unfold Dead
  have h2 : Function.update ω (Sum.inr w) b (Sum.inr u) = ω (Sum.inr u) :=
    Function.update_of_ne (by simpa using h) _ _
  have h3 : ∀ f : Finset V, Function.update ω (Sum.inr w) b (Sum.inl f) = ω (Sum.inl f) :=
    fun f => Function.update_of_ne (by simp) _ _
  simp only [h2, h3]

omit [Fintype V] [DecidableEq V] in
theorem degP_pred_congr (A : Finset (Finset V)) (ω₁ ω₂ : Coin V → Bool) (v : V) (e : Finset V)
    (h : v ∈ e → ∀ u ∈ e, u ≠ v → (Dead A ω₁ u ↔ Dead A ω₂ u)) :
    (v ∈ e ∧ ∀ u ∈ e, u ≠ v → ¬ Dead A ω₁ u) ↔ (v ∈ e ∧ ∀ u ∈ e, u ≠ v → ¬ Dead A ω₂ u) := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun u hu huv hd => h2 u hu huv ((h h1 u hu huv).mpr hd)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun u hu huv hd => h2 u hu huv ((h h1 u hu huv).mp hd)⟩

/-- The sensitivity of `degP v` to each coin. -/
noncomputable def cDeg (A : Finset (Finset V)) (v : V) : Coin V → ℝ
  | Sum.inl g => if g ∈ A then
      ((A.filter (fun e => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) else 0
  | Sum.inr w => if w = v then 0 else (codegree A v w : ℝ)

theorem degP_coordGap (A : Finset (Finset V)) (v : V) :
    CoordGap (fun ω => (degP A ω v : ℝ)) (cDeg A v) := by
  intro i ω b b'
  unfold degP
  cases i with
  | inl g =>
    by_cases hg : g ∈ A
    · simp only [cDeg, hg, if_true]
      apply abs_card_filter_sub_le
      intro e heA heB
      apply degP_pred_congr
      intro hve u hu huv
      have hug : u ∉ g := fun hug => heB (mem_filter.mpr ⟨heA, hve, u, hu, huv, hug⟩)
      rw [dead_update_inl A ω g b u (Or.inr hug), dead_update_inl A ω g b' u (Or.inr hug)]
    · simp only [cDeg, hg, if_false]
      have := abs_card_filter_sub_le A _ _ (∅ : Finset (Finset V))
        (fun e _ _ => degP_pred_congr A (Function.update ω (Sum.inl g) b)
          (Function.update ω (Sum.inl g) b') v e (fun _ u _ _ => by
            rw [dead_update_inl A ω g b u (Or.inl hg), dead_update_inl A ω g b' u (Or.inl hg)]))
      simpa using this
  | inr w =>
    by_cases hw : w = v
    · subst hw
      simp only [cDeg, if_true]
      have := abs_card_filter_sub_le A _ _ (∅ : Finset (Finset V))
        (fun e _ _ => degP_pred_congr A (Function.update ω (Sum.inr w) b)
          (Function.update ω (Sum.inr w) b') w e (fun _ u _ huv => by
            rw [dead_update_inr A ω w b u huv, dead_update_inr A ω w b' u huv]))
      simpa using this
    · simp only [cDeg, hw, if_false]
      unfold codegree
      apply abs_card_filter_sub_le
      intro e heA heB
      apply degP_pred_congr
      intro hve u hu huv
      have huw : u ≠ w := by
        rintro rfl
        exact heB (mem_filter.mpr ⟨heA, hve, hu⟩)
      rw [dead_update_inr A ω w b u huw, dead_update_inr A ω w b' u huw]

end Gap

/- ## The upper tail of `degP` -/

section Tail

variable (A : Finset (Finset V)) {a : ℝ} (D : ℝ)

omit [Fintype V] in
theorem cDeg_nonneg (v : V) (i : Coin V) : 0 ≤ cDeg A v i := by
  cases i <;> simp only [cDeg] <;> split_ifs <;> positivity

omit [Fintype V] in
theorem cDeg_le (r : ℕ) (huni : IsUniform A r) (hr : 1 ≤ r) (K : ℝ) (hK : 0 ≤ K)
    (hcod : ∀ u w, u ≠ w → (codegree A u w : ℝ) ≤ K) (v : V) (i : Coin V) :
    cDeg A v i ≤ r * K := by
  cases i with
  | inl g =>
    simp only [cDeg]
    split_ifs with hg
    · have hsub : A.filter (fun e => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g) ⊆
          (g.erase v).biUnion (fun u => A.filter (fun e => v ∈ e ∧ u ∈ e)) := by
        intro e he
        simp only [mem_filter] at he
        obtain ⟨heA, hve, u, hue, huv, hug⟩ := he
        exact mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨huv, hug⟩, mem_filter.mpr ⟨heA, hve, hue⟩⟩
      have h1 := (card_le_card hsub).trans card_biUnion_le
      have h2 : ((A.filter (fun e => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) ≤
          ∑ u ∈ g.erase v, (codegree A v u : ℝ) := by
        unfold codegree; exact_mod_cast h1
      have h3 : ∑ u ∈ g.erase v, (codegree A v u : ℝ) ≤ ∑ u ∈ g.erase v, K :=
        sum_le_sum fun u hu => hcod v u (ne_of_mem_erase hu).symm
      have h4 : ((g.erase v).card : ℝ) ≤ r := by
        have := card_erase_le (s := g) (a := v)
        rw [huni g hg] at this
        exact_mod_cast this
      rw [sum_const, nsmul_eq_mul] at h3
      nlinarith
    · have : (0 : ℝ) ≤ r := by positivity
      positivity
  | inr w =>
    simp only [cDeg]
    split_ifs with hw
    · positivity
    · have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have := hcod v w (Ne.symm hw)
      nlinarith

omit [Fintype V] in
theorem sum_card_filter_meet_le (r : ℕ) (huni : IsUniform A r)
    (hdeg : ∀ u, (degree A u : ℝ) ≤ D) (v : V) :
    ∑ g ∈ A, ((A.filter (fun e => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) ≤ r * D * D := by
  have hswap : ∑ g ∈ A, ((A.filter (fun e => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) =
      ∑ e ∈ A, ((A.filter (fun g => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) := by
    simp_rw [card_filter]
    push_cast
    exact sum_comm
  rw [hswap]
  have hterm : ∀ e ∈ A, ((A.filter (fun g => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) ≤
      if v ∈ e then r * D else 0 := by
    intro e he
    split_ifs with hve
    · have hsub : A.filter (fun g => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g) ⊆ meet A (e.erase v) := by
        intro g hg
        simp only [mem_filter] at hg
        obtain ⟨hgA, _, u, hue, huv, hug⟩ := hg
        exact mem_meet.mpr ⟨hgA, u, mem_erase.mpr ⟨huv, hue⟩, hug⟩
      have h1 : ((A.filter (fun g => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) ≤
          ∑ u ∈ e.erase v, (degree A u : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (card_meet_le A _)
      have h2 : ∑ u ∈ e.erase v, (degree A u : ℝ) ≤ ∑ u ∈ e.erase v, D :=
        sum_le_sum fun u _ => hdeg u
      have h3 : ((e.erase v).card : ℝ) ≤ r := by
        have := card_erase_le (s := e) (a := v)
        rw [huni e he] at this
        exact_mod_cast this
      have hD : 0 ≤ D := (Nat.cast_nonneg _).trans (hdeg v)
      rw [sum_const, nsmul_eq_mul] at h2
      nlinarith
    · have : A.filter (fun g => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g) = ∅ := by
        ext g; simp [hve]
      simp [this]
  calc _ ≤ ∑ e ∈ A, (if v ∈ e then r * D else 0) := sum_le_sum hterm
    _ = (degree A v : ℝ) * (r * D) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
    _ ≤ D * (r * D) := by
        have hD : 0 ≤ D := (Nat.cast_nonneg _).trans (hdeg v)
        exact mul_le_mul_of_nonneg_right (hdeg v) (by positivity)
    _ = r * D * D := by ring

theorem sum_q_cDeg_sq_le (ha : 0 ≤ a) (hD : 0 ≤ D) (r : ℕ) (huni : IsUniform A r) (hr : 1 ≤ r)
    (hdeg : ∀ u, (degree A u : ℝ) ≤ D) (K : ℝ) (hK : 0 ≤ K)
    (hcod : ∀ u w, u ≠ w → (codegree A u w : ℝ) ≤ K) (v : V) :
    ∑ i, qTrue A a D i * cDeg A v i ^ 2 ≤ 2 * a * r ^ 2 * K * D ^ 2 := by
  have hcle := cDeg_le A r huni hr K hK hcod v
  have hc0 := cDeg_nonneg A v
  rw [Fintype.sum_sum_type]
  -- edge coins
  have h1 : ∑ g : Finset V, qTrue A a D (Sum.inl g) * cDeg A v (Sum.inl g) ^ 2 ≤
      a * (r * K) * (r * D * D) := by
    have hpt : ∀ g : Finset V, qTrue A a D (Sum.inl g) * cDeg A v (Sum.inl g) ^ 2 ≤
        a * (r * K) * cDeg A v (Sum.inl g) := by
      intro g
      have hq : qTrue A a D (Sum.inl g) ≤ a ∨ cDeg A v (Sum.inl g) = 0 := by
        by_cases hg : g ∈ A
        · left; simp only [qTrue, hg, if_true]; linarith [Real.one_sub_le_exp_neg a]
        · right; simp [cDeg, hg]
      have hq0 := (qTrue_mem A ha D (Sum.inl g)).1
      rcases hq with hq | hq
      · have := hcle (Sum.inl g)
        have := hc0 (Sum.inl g)
        calc _ = qTrue A a D (Sum.inl g) * cDeg A v (Sum.inl g) * cDeg A v (Sum.inl g) := by
              ring
          _ ≤ a * cDeg A v (Sum.inl g) * (r * K) := by gcongr
          _ = _ := by ring
      · rw [hq]; simp
    have hsum : ∑ g : Finset V, cDeg A v (Sum.inl g) ≤ r * D * D := by
      have : ∑ g : Finset V, cDeg A v (Sum.inl g) =
          ∑ g ∈ A, ((A.filter (fun e => v ∈ e ∧ ∃ u ∈ e, u ≠ v ∧ u ∈ g)).card : ℝ) := by
        simp only [cDeg]
        rw [← sum_filter]
        simp
      rw [this]
      exact sum_card_filter_meet_le A D r huni hdeg v
    calc _ ≤ ∑ g : Finset V, a * (r * K) * cDeg A v (Sum.inl g) := sum_le_sum fun g _ => hpt g
      _ = a * (r * K) * ∑ g : Finset V, cDeg A v (Sum.inl g) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  -- vertex coins
  have h2 : ∑ w : V, qTrue A a D (Sum.inr w) * cDeg A v (Sum.inr w) ^ 2 ≤
      (a * D) * (r * K) * (r * D) := by
    have hpt : ∀ w : V, qTrue A a D (Sum.inr w) * cDeg A v (Sum.inr w) ^ 2 ≤
        (a * D) * (r * K) * cDeg A v (Sum.inr w) := by
      intro w
      have hq : qTrue A a D (Sum.inr w) ≤ a * D := by
        simp only [qTrue]
        have h3 := Real.one_sub_le_exp_neg (a * max 0 (D - degree A w))
        have h4 : max 0 (D - degree A w) ≤ D := max_le hD (by linarith [Nat.cast_nonneg (α := ℝ) (degree A w)])
        have h5 : a * max 0 (D - degree A w) ≤ a * D := mul_le_mul_of_nonneg_left h4 ha
        linarith
      have hq0 := (qTrue_mem A ha D (Sum.inr w)).1
      have := hcle (Sum.inr w)
      have := hc0 (Sum.inr w)
      calc _ = qTrue A a D (Sum.inr w) * cDeg A v (Sum.inr w) * cDeg A v (Sum.inr w) := by ring
        _ ≤ (a * D) * cDeg A v (Sum.inr w) * (r * K) := by gcongr
        _ = _ := by ring
    have hsum : ∑ w : V, cDeg A v (Sum.inr w) ≤ r * D := by
      have : ∑ w : V, cDeg A v (Sum.inr w) = ∑ w ∈ univ.erase v, (codegree A v w : ℝ) := by
        rw [← add_sum_erase _ _ (mem_univ v)]
        simp only [cDeg, if_true, zero_add]
        refine sum_congr rfl fun w hw => ?_
        rw [if_neg (ne_of_mem_erase hw)]
      rw [this]
      have h3 := sum_codegree_erase A r huni v
      have h4 : ∑ w ∈ univ.erase v, (codegree A v w : ℝ) = ((r - 1 : ℕ) : ℝ) * degree A v := by
        exact_mod_cast h3
      rw [h4]
      have h5 : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 1
      have := hdeg v
      have : (0 : ℝ) ≤ degree A v := Nat.cast_nonneg _
      nlinarith
    calc _ ≤ ∑ w : V, (a * D) * (r * K) * cDeg A v (Sum.inr w) := sum_le_sum fun w _ => hpt w
      _ = (a * D) * (r * K) * ∑ w : V, cDeg A v (Sum.inr w) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  calc _ ≤ a * (r * K) * (r * D * D) + (a * D) * (r * K) * (r * D) := add_le_add h1 h2
    _ = 2 * a * r ^ 2 * K * D ^ 2 := by ring

/-- **Upper tail of `degP`**:
`P(degP v ≥ E[degP v] + λ) ≤ exp(-λ² / (2 (2 a r² K D² + r K λ)))`. -/
theorem degP_tail (ha : 0 ≤ a) (hD : 0 ≤ D) (r : ℕ) (hr : 1 ≤ r) (huni : IsUniform A r)
    (hdeg : ∀ u, (degree A u : ℝ) ≤ D) (K : ℝ) (hK : 0 < K)
    (hcod : ∀ u w, u ≠ w → (codegree A u w : ℝ) ≤ K) (v : V) (lam : ℝ) (hlam : 0 < lam) :
    pProb (roundP A a D) (fun ω => lam ≤ (degP A ω v : ℝ) -
        pE (roundP A a D) (fun ω => (degP A ω v : ℝ))) ≤
      Real.exp (-(lam ^ 2 / (2 * (2 * a * r ^ 2 * K * D ^ 2 + r * K * lam)))) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have h := pE_upper_tail (roundP A a D) (roundP_isPMF A ha D) (fun ω => (degP A ω v : ℝ))
    (cDeg A v) (qTrue A a D) (fun _ => {true}) (r * K) (by positivity)
    (fun i => ⟨cDeg_nonneg A v i, cDeg_le A r huni hr K hK.le hcod v i⟩) (degP_coordGap A v)
    (by
      intro i ω b b' hb hb'
      simp only [mem_singleton] at hb hb'
      rw [Bool.eq_false_iff.mpr hb, Bool.eq_false_iff.mpr hb'])
    (fun i => by simp [roundP]) lam hlam
  refine h.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have hV := sum_q_cDeg_sq_le A D ha hD r huni hr hdeg K hK.le hcod v
  have hV0 : 0 ≤ ∑ i, qTrue A a D i * cDeg A v i ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (qTrue_mem A ha D i).1 (sq_nonneg _)
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  nlinarith

end Tail

end Pseudorandom.Nibble

end FlattenedPS07

/- PseudorandomLib.NibbleIterate -/
section FlattenedPS08
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Iterating the nibble

We first summarise one round on a *good* state (all degrees at most `D`): an alive edge is
accepted with probability at least `(1 - e^{-a}) e^{-a r D}`, and it stays alive while all new
degrees stay below `D'` with probability at least `e^{-a r D} - β`.

Then we run the rounds one after the other. The state of the process is a pair `(A, M)` of
alive edges and the matching built so far, and the law of the state after `t` rounds is a
probability mass function `proc H a D t` on the finite type of states. If a state is not good,
the process simply stops there.
-/

namespace Pseudorandom.Nibble

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/- ## One round on a good state -/

section Round

variable (A : Finset (Finset V)) {a D : ℝ}

/-- Union bound for the new degrees. -/
theorem round_bad_le (ha : 0 ≤ a) (hD : 0 ≤ D) (r : ℕ) (hr : 1 ≤ r) (huni : IsUniform A r)
    (hdeg : ∀ u, (degree A u : ℝ) ≤ D) (K : ℝ) (hK : 0 < K)
    (hcod : ∀ u w, u ≠ w → (codegree A u w : ℝ) ≤ K) (lam D' : ℝ) (hlam : 0 < lam)
    (hD' : D * Real.exp (-(a * (((r - 1 : ℕ) : ℝ) * D - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) + lam ≤ D')
    (U : Finset V) (hU : ∀ e ∈ A, e ⊆ U) :
    pProb (roundP A a D) (fun ω => ∃ v, D' < degree (alive A ω) v) ≤
      U.card * Real.exp (-(lam ^ 2 / (2 * (2 * a * r ^ 2 * K * D ^ 2 + r * K * lam)))) := by
  have hP := roundP_isPMF A ha D
  have hsub : ∀ ω, (∃ v, D' < degree (alive A ω) v) →
      ∃ v ∈ U, lam ≤ (degP A ω v : ℝ) - pE (roundP A a D) (fun ω => (degP A ω v : ℝ)) := by
    rintro ω ⟨v, hv⟩
    have hEle := pE_degP_le A D ha r huni hdeg K hK.le hcod v
    have h1 : (degree (alive A ω) v : ℝ) ≤ degP A ω v := by
      exact_mod_cast degree_alive_le_degP A ω v
    have hD'pos : 0 < D' := by
      have : 0 ≤ D * Real.exp (-(a * (((r - 1 : ℕ) : ℝ) * D - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) :=
        mul_nonneg hD (Real.exp_pos _).le
      linarith
    have hvU : v ∈ U := by
      have hpos : 0 < degree (alive A ω) v := by
        have : (0 : ℝ) < degree (alive A ω) v := lt_trans hD'pos hv
        exact_mod_cast this
      unfold degree at hpos
      obtain ⟨e, he⟩ := card_pos.mp hpos
      rw [mem_filter] at he
      exact hU e (alive_subset A ω he.1) he.2
    exact ⟨v, hvU, by linarith⟩
  calc _ ≤ pProb (roundP A a D) (fun ω => ∃ v ∈ U,
        lam ≤ (degP A ω v : ℝ) - pE (roundP A a D) (fun ω => (degP A ω v : ℝ))) :=
        pProb_mono hP hsub
    _ ≤ ∑ v ∈ U, pProb (roundP A a D) (fun ω =>
        lam ≤ (degP A ω v : ℝ) - pE (roundP A a D) (fun ω => (degP A ω v : ℝ))) :=
        pProb_exists_le hP U _
    _ ≤ ∑ v ∈ U, Real.exp (-(lam ^ 2 / (2 * (2 * a * r ^ 2 * K * D ^ 2 + r * K * lam)))) :=
        sum_le_sum fun v _ => degP_tail A D ha hD r hr huni hdeg K hK hcod v lam hlam
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- An alive edge stays alive and the state stays good with probability `≥ e^{-a r D} - β`. -/
theorem round_alive_good_ge (ha : 0 ≤ a) (hD : 0 ≤ D) (r : ℕ) (hr : 1 ≤ r)
    (huni : IsUniform A r) (hdeg : ∀ u, (degree A u : ℝ) ≤ D) (K : ℝ) (hK : 0 < K)
    (hcod : ∀ u w, u ≠ w → (codegree A u w : ℝ) ≤ K) (lam D' : ℝ) (hlam : 0 < lam)
    (hD' : D * Real.exp (-(a * (((r - 1 : ℕ) : ℝ) * D - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) + lam ≤ D')
    (U : Finset V) (hU : ∀ e ∈ A, e ⊆ U) {e : Finset V} (he : e ∈ A) :
    Real.exp (-(a * (r * D))) -
        U.card * Real.exp (-(lam ^ 2 / (2 * (2 * a * r ^ 2 * K * D ^ 2 + r * K * lam)))) ≤
      pProb (roundP A a D) (fun ω => e ∈ alive A ω ∧ ∀ v, (degree (alive A ω) v : ℝ) ≤ D') := by
  have hP := roundP_isPMF A ha D
  have h1 := prob_alive_ge A D ha he r (huni e he) (fun u _ => hdeg u)
  have h2 := round_bad_le A ha hD r hr huni hdeg K hK hcod lam D' hlam hD' U hU
  have h3 : pProb (roundP A a D) (fun ω => e ∈ alive A ω) ≤
      pProb (roundP A a D) (fun ω => e ∈ alive A ω ∧ ∀ v, (degree (alive A ω) v : ℝ) ≤ D') +
      pProb (roundP A a D) (fun ω => ∃ v, D' < degree (alive A ω) v) := by
    refine (pProb_mono hP (T := fun ω => (e ∈ alive A ω ∧ ∀ v, (degree (alive A ω) v : ℝ) ≤ D') ∨
      ∃ v, D' < degree (alive A ω) v) ?_).trans (pProb_or_le hP _ _)
    intro ω h
    by_cases hg : ∀ v, (degree (alive A ω) v : ℝ) ≤ D'
    · exact Or.inl ⟨h, hg⟩
    · push_neg at hg; exact Or.inr hg
  linarith

end Round

/- ## The process -/

/-- States: alive edges and the matching built so far. -/
abbrev State (V : Type*) := Finset (Finset V) × Finset (Finset V)

/-- A state is good if all degrees are at most `D`. -/
def Good (D : ℝ) (A : Finset (Finset V)) : Prop := ∀ v, (degree A v : ℝ) ≤ D

/-- The state after a round with coins `ω`. -/
def next (S : State V) (ω : Coin V → Bool) : State V := (alive S.1 ω, S.2 ∪ acc S.1 ω)

/-- The invariant of the process. -/
def Inv (H : Finset (Finset V)) (S : State V) : Prop :=
  S.1 ⊆ H ∧ S.2 ⊆ H ∧ IsMatching S.2 ∧ ∀ f ∈ S.1, ∀ g ∈ S.2, Disjoint f g

open Classical in
/-- One step of the process, as a transformation of probability mass functions on states. -/
noncomputable def step (a D : ℝ) (μ : State V → ℝ) : State V → ℝ := fun S' =>
  ∑ S, μ S * (if Good D S.1 then
    pE (roundP S.1 a D) (fun ω => if next S ω = S' then 1 else 0)
    else if S = S' then 1 else 0)

open Classical in
/-- The law of the state after `t` rounds. -/
noncomputable def proc (H : Finset (Finset V)) (a D : ℕ → ℝ) : ℕ → State V → ℝ
  | 0 => fun S => if S = (H, ∅) then 1 else 0
  | t + 1 => step (a t) (D t) (proc H a D t)

open Classical in
theorem step_sum (a D : ℝ) (μ : State V → ℝ) (g : State V → ℝ) :
    ∑ S', step a D μ S' * g S' =
      ∑ S, μ S * (if Good D S.1 then pE (roundP S.1 a D) (fun ω => g (next S ω)) else g S) := by
  unfold step
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  simp_rw [mul_assoc]
  rw [← mul_sum]
  congr 1
  split_ifs with hg
  · have : ∀ S', pE (roundP S.1 a D) (fun ω => if next S ω = S' then (1 : ℝ) else 0) * g S' =
        pE (roundP S.1 a D) (fun ω => (if next S ω = S' then (1 : ℝ) else 0) * g S') := by
      intro S'
      rw [mul_comm, ← pE_const_mul]
      congr 1; funext ω; ring
    simp_rw [this]
    rw [← pE_sum]
    congr 1; funext ω
    simp
  · simp

theorem step_nonneg (a D : ℝ) (ha : 0 ≤ a) {μ : State V → ℝ} (hμ : ∀ S, 0 ≤ μ S) (S' : State V) :
    0 ≤ step a D μ S' := by
  classical
  unfold step
  refine sum_nonneg fun S _ => mul_nonneg (hμ S) ?_
  split_ifs
  · exact pE_nonneg (roundP_isPMF S.1 ha D) fun ω => by split_ifs <;> norm_num
  · norm_num
  · norm_num

theorem inv_next {H : Finset (Finset V)} {S : State V} (hS : Inv H S) (ω : Coin V → Bool) :
    Inv H (next S ω) := by
  obtain ⟨h1, h2, h3, h4⟩ := hS
  refine ⟨(alive_subset _ ω).trans h1, union_subset h2 ((acc_subset _ ω).trans h1), ?_, ?_⟩
  · intro e he f hf hef
    simp only [next] at he hf
    rw [mem_union] at he hf
    rcases he with he | he <;> rcases hf with hf | hf
    · exact h3 e he f hf hef
    · exact (h4 f (acc_subset _ ω hf) e he).symm
    · exact h4 e (acc_subset _ ω he) f hf
    · exact acc_isMatching _ ω e he f hf hef
  · intro f hf g hg
    simp only [next] at hf hg
    rw [mem_union] at hg
    rcases hg with hg | hg
    · exact h4 f (alive_subset _ ω hf) g hg
    · exact disjoint_alive_acc _ ω f hf g hg

/- ## Properties of the process -/

/-- The hypotheses under which the process is analysed. -/
structure Params (H : Finset (Finset V)) (r : ℕ) (K : ℝ) (U : Finset V) (a D lam : ℕ → ℝ) :
    Prop where
  hr : 1 ≤ r
  huni : IsUniform H r
  hK : 0 < K
  hcod : ∀ u w, u ≠ w → (codegree H u w : ℝ) ≤ K
  hU : ∀ e ∈ H, e ⊆ U
  ha : ∀ t, 0 ≤ a t
  hD : ∀ t, 0 ≤ D t
  hlam : ∀ t, 0 < lam t
  hstep : ∀ t, D t * Real.exp (-(a t * (((r - 1 : ℕ) : ℝ) * D t - ((r - 1 : ℕ) : ℝ) ^ 2 * K)))
    + lam t ≤ D (t + 1)
  hdeg0 : ∀ v, (degree H v : ℝ) ≤ D 0

/-- The failure probability of a round. -/
noncomputable def beta (r : ℕ) (K : ℝ) (U : Finset V) (a D lam : ℕ → ℝ) (t : ℕ) : ℝ :=
  U.card * Real.exp (-(lam t ^ 2 / (2 * (2 * a t * r ^ 2 * K * D t ^ 2 + r * K * lam t))))

/-- Lower bound for the probability that a fixed edge is alive (and the state good). -/
noncomputable def Lseq (r : ℕ) (K : ℝ) (U : Finset V) (a D lam : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => Lseq r K U a D lam t * Real.exp (-(a t * (r * D t))) - beta r K U a D lam t

variable {H : Finset (Finset V)} {r : ℕ} {K : ℝ} {U : Finset V} {a D lam : ℕ → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem beta_nonneg (t : ℕ) : 0 ≤ beta r K U a D lam t := by
  unfold beta; positivity

theorem proc_nonneg (P : Params H r K U a D lam) : ∀ t S, 0 ≤ proc H a D t S
  | 0, S => by simp only [proc]; split_ifs <;> norm_num
  | t + 1, S => step_nonneg _ _ (P.ha t) (proc_nonneg P t) S

theorem proc_sum (P : Params H r K U a D lam) : ∀ t, ∑ S, proc H a D t S = 1
  | 0 => by simp [proc]
  | t + 1 => by
    classical
    have h := step_sum (a t) (D t) (proc H a D t) (fun _ => 1)
    simp only [mul_one] at h
    simp only [proc]
    rw [h]
    calc _ = ∑ S, proc H a D t S := by
          refine sum_congr rfl fun S _ => ?_
          split_ifs
          · rw [pE_const (roundP_isPMF _ (P.ha t) _), mul_one]
          · rw [mul_one]
      _ = 1 := proc_sum P t

theorem proc_inv (P : Params H r K U a D lam) : ∀ t S, proc H a D t S ≠ 0 → Inv H S
  | 0, S => by
    intro h
    simp only [proc] at h
    split_ifs at h with hS
    · subst hS
      refine ⟨subset_refl _, empty_subset _, ?_, ?_⟩
      · intro e he; simp at he
      · intro f _ g hg; simp at hg
    · exact absurd rfl h
  | t + 1, S' => by
    classical
    intro h
    by_contra hinv
    apply h
    simp only [proc, step]
    refine sum_eq_zero fun S _ => ?_
    by_cases hμ : proc H a D t S = 0
    · rw [hμ, zero_mul]
    · have hS := proc_inv P t S hμ
      split_ifs with hg hSS
      · have : (fun ω => if next S ω = S' then (1 : ℝ) else 0) = fun _ => 0 := by
          funext ω
          rw [if_neg]
          intro heq
          exact hinv (heq ▸ inv_next hS ω)
        rw [this, pE_const (roundP_isPMF _ (P.ha t) _), mul_zero]
      · exact absurd (hSS ▸ hS) hinv
      · rw [mul_zero]

omit [Fintype V] in
theorem Params.uni_of_sub (P : Params H r K U a D lam) {A : Finset (Finset V)} (h : A ⊆ H) :
    IsUniform A r := fun e he => P.huni e (h he)

omit [Fintype V] in
theorem Params.cod_of_sub (P : Params H r K U a D lam) {A : Finset (Finset V)} (h : A ⊆ H) :
    ∀ u w, u ≠ w → (codegree A u w : ℝ) ≤ K := fun u w huw =>
  le_trans (by exact_mod_cast codegree_mono h u w) (P.hcod u w huw)

open Classical in
/-- The probability that a fixed edge is alive in a good state after `t` rounds. -/
theorem alive_ge (P : Params H r K U a D lam) {e : Finset V} (he : e ∈ H) : ∀ t,
    Lseq r K U a D lam t ≤
      ∑ S, proc H a D t S * (if e ∈ S.1 ∧ Good (D t) S.1 then 1 else 0)
  | 0 => by
    simp only [proc, Lseq]
    rw [sum_eq_single (H, ∅)]
    · simp only [if_true, one_mul]
      rw [if_pos ⟨he, P.hdeg0⟩]
    · intro S _ hS; rw [if_neg hS, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  | t + 1 => by
    have ih := alive_ge P he t
    simp only [proc]
    rw [step_sum]
    have hper : ∀ S, proc H a D t S *
        (if e ∈ S.1 ∧ Good (D t) S.1 then 1 else 0) * Real.exp (-(a t * (r * D t))) -
          proc H a D t S * beta r K U a D lam t ≤
        proc H a D t S * (if Good (D t) S.1 then pE (roundP S.1 (a t) (D t))
          (fun ω => if e ∈ (next S ω).1 ∧ Good (D (t + 1)) (next S ω).1 then 1 else 0)
          else if e ∈ S.1 ∧ Good (D (t + 1)) S.1 then 1 else 0) := by
      intro S
      have hμ0 := proc_nonneg P t S
      have hb := beta_nonneg (r := r) (K := K) (U := U) (a := a) (D := D) (lam := lam) t
      by_cases hμ : proc H a D t S = 0
      · simp [hμ]
      have hS := proc_inv P t S hμ
      rw [mul_assoc, ← mul_sub]
      apply mul_le_mul_of_nonneg_left _ hμ0
      by_cases hg : Good (D t) S.1
      · rw [if_pos hg]
        by_cases heS : e ∈ S.1
        · rw [if_pos ⟨heS, hg⟩, one_mul]
          have hround := round_alive_good_ge S.1 (P.ha t) (P.hD t) r P.hr (P.uni_of_sub hS.1)
            hg K P.hK (P.cod_of_sub hS.1) (lam t) (D (t + 1)) (P.hlam t) (P.hstep t) U
            (fun f hf => P.hU f (hS.1 hf)) heS
          rw [← pProb_eq_pE _ _ (fun ω h => if_pos h) (fun ω h => if_neg h)]
          exact hround
        · rw [if_neg (fun h => heS h.1), zero_mul, zero_sub]
          have := pE_nonneg (roundP_isPMF S.1 (P.ha t) (D t))
            (f := fun ω => if e ∈ (next S ω).1 ∧ Good (D (t + 1)) (next S ω).1 then (1 : ℝ) else 0)
            (fun ω => by dsimp (config := { failIfUnchanged := false }) only; split_ifs <;> norm_num)
          linarith
      · rw [if_neg hg, if_neg (show ¬(e ∈ S.1 ∧ Good (D t) S.1) from fun h => hg h.2), zero_mul,
          zero_sub]
        have : (0 : ℝ) ≤ if e ∈ S.1 ∧ Good (D (t + 1)) S.1 then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
    calc Lseq r K U a D lam (t + 1)
        = Lseq r K U a D lam t * Real.exp (-(a t * (r * D t))) - beta r K U a D lam t := rfl
      _ ≤ (∑ S, proc H a D t S * (if e ∈ S.1 ∧ Good (D t) S.1 then 1 else 0)) *
            Real.exp (-(a t * (r * D t))) - beta r K U a D lam t := by
          gcongr
      _ = ∑ S, (proc H a D t S * (if e ∈ S.1 ∧ Good (D t) S.1 then 1 else 0) *
            Real.exp (-(a t * (r * D t))) - proc H a D t S * beta r K U a D lam t) := by
          rw [sum_sub_distrib, ← sum_mul, ← sum_mul, proc_sum P t, one_mul]
      _ ≤ _ := sum_le_sum fun S _ => hper S

open Classical in
/-- The probability that a fixed edge is in the matching after `T` rounds. -/
theorem inM_ge (P : Params H r K U a D lam) {e : Finset V} (he : e ∈ H) : ∀ T,
    ∑ t ∈ range T, Lseq r K U a D lam t * ((1 - Real.exp (-a t)) * Real.exp (-(a t * (r * D t))))
      ≤ ∑ S, proc H a D T S * (if e ∈ S.2 then 1 else 0)
  | 0 => by
    simp only [range_zero, sum_empty, proc]
    exact sum_nonneg fun S _ => by split_ifs <;> norm_num
  | T + 1 => by
    have ih := inM_ge P he T
    have hal := alive_ge P he T
    have hne : e.Nonempty := by
      rw [← card_pos, P.huni e he]; exact P.hr
    set acc0 := (1 - Real.exp (-a T)) * Real.exp (-(a T * (r * D T))) with hacc0
    have hacc_nonneg : 0 ≤ acc0 := by
      have : Real.exp (-a T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [P.ha T])
      have : 0 ≤ 1 - Real.exp (-a T) := by linarith
      positivity
    simp only [proc]
    rw [step_sum, sum_range_succ]
    have hper : ∀ S, proc H a D T S * (if e ∈ S.2 then 1 else 0) +
        proc H a D T S * (if e ∈ S.1 ∧ Good (D T) S.1 then 1 else 0) * acc0 ≤
        proc H a D T S * (if Good (D T) S.1 then pE (roundP S.1 (a T) (D T))
          (fun ω => if e ∈ (next S ω).2 then 1 else 0)
          else if e ∈ S.2 then 1 else 0) := by
      intro S
      have hμ0 := proc_nonneg P T S
      by_cases hμ : proc H a D T S = 0
      · simp [hμ]
      have hS := proc_inv P T S hμ
      rw [mul_assoc, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ hμ0
      by_cases hg : Good (D T) S.1
      · rw [if_pos hg]
        by_cases heM : e ∈ S.2
        · have heA : e ∉ S.1 := by
            intro heA
            have := hS.2.2.2 e heA e heM
            rw [disjoint_self_iff_empty] at this
            exact hne.ne_empty this
          rw [if_pos heM, if_neg (fun h => heA h.1), zero_mul, add_zero]
          have : (fun ω => if e ∈ (next S ω).2 then (1 : ℝ) else 0) = fun _ => 1 := by
            funext ω; rw [if_pos]; simp [next, heM]
          rw [this, pE_const (roundP_isPMF _ (P.ha T) _)]
        · rw [if_neg heM, zero_add]
          have heq : (fun ω => if e ∈ (next S ω).2 then (1 : ℝ) else 0) =
              fun ω => if e ∈ acc S.1 ω then 1 else 0 := by
            funext ω
            simp [next, heM]
          rw [heq, ← pProb_eq_pE _ _ (fun ω h => if_pos h) (fun ω h => if_neg h)]
          by_cases heA : e ∈ S.1
          · rw [if_pos ⟨heA, hg⟩, one_mul]
            exact prob_acc_ge S.1 (D T) (P.ha T) heA hne r (P.huni e he) (fun u _ => hg u)
          · rw [if_neg (fun h => heA h.1), zero_mul]
            exact pProb_nonneg (roundP_isPMF _ (P.ha T) _) _
      · rw [if_neg hg, if_neg (show ¬(e ∈ S.1 ∧ Good (D T) S.1) from fun h => hg h.2), zero_mul,
          add_zero]
    calc _ ≤ (∑ S, proc H a D T S * (if e ∈ S.2 then 1 else 0)) +
          (∑ S, proc H a D T S * (if e ∈ S.1 ∧ Good (D T) S.1 then 1 else 0)) * acc0 := by
          gcongr
      _ = ∑ S, (proc H a D T S * (if e ∈ S.2 then 1 else 0) +
          proc H a D T S * (if e ∈ S.1 ∧ Good (D T) S.1 then 1 else 0) * acc0) := by
          rw [sum_add_distrib, sum_mul]
      _ ≤ _ := sum_le_sum fun S _ => hper S

/- ## The output: a random matching -/

/-- The law of the matching after `T` rounds. -/
noncomputable def outM (H : Finset (Finset V)) (a D : ℕ → ℝ) (T : ℕ) :
    Finset (Finset V) → ℝ :=
  fun M => ∑ A : Finset (Finset V), proc H a D T (A, M)

theorem outM_nonneg (P : Params H r K U a D lam) (T : ℕ) (M : Finset (Finset V)) :
    0 ≤ outM H a D T M :=
  sum_nonneg fun _ _ => proc_nonneg P T _

theorem outM_sum (P : Params H r K U a D lam) (T : ℕ) : ∑ M, outM H a D T M = 1 := by
  unfold outM
  rw [sum_comm, ← proc_sum P T, ← Fintype.sum_prod_type']

theorem outM_support (P : Params H r K U a D lam) (T : ℕ) (M : Finset (Finset V))
    (h : outM H a D T M ≠ 0) : IsMatching M ∧ M ⊆ H := by
  unfold outM at h
  obtain ⟨_, _, hA⟩ := exists_ne_zero_of_sum_ne_zero h
  have := proc_inv P T _ hA
  exact ⟨this.2.2.1, this.2.1⟩

open Classical in
theorem outM_marginal (P : Params H r K U a D lam) (T : ℕ) {e : Finset V} (he : e ∈ H) :
    ∑ t ∈ range T, Lseq r K U a D lam t * ((1 - Real.exp (-a t)) * Real.exp (-(a t * (r * D t))))
      ≤ ∑ M, outM H a D T M * (if e ∈ M then 1 else 0) := by
  refine (inM_ge P he T).trans (le_of_eq ?_)
  unfold outM
  simp_rw [sum_mul]
  rw [sum_comm, ← Fintype.sum_prod_type']

end Pseudorandom.Nibble

end FlattenedPS08

/- PseudorandomLib.Asymptotics -/
section FlattenedPS09
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Elementary asymptotic facts used to choose `Δ₀`

All statements are of the form 'eventually (as `D → ∞`) some explicit inequality holds'.
-/

namespace Pseudorandom

open Filter Asymptotics

/-- `C ≤ D^c` eventually, for `c > 0`. -/
theorem eventually_const_le_rpow {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ D : ℝ in atTop, C ≤ D ^ c :=
  (tendsto_rpow_atTop hc).eventually_ge_atTop C

/-- `C log D ≤ D^c` eventually, for `c > 0`. -/
theorem eventually_mul_log_le_rpow {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ D : ℝ in atTop, C * Real.log D ≤ D ^ c := by
  have h := (isLittleO_log_rpow_atTop hc).bound (c := 1 / (|C| + 1)) (by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with D hD hD1
  have hlog : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hpow : 0 ≤ D ^ c := Real.rpow_nonneg (by linarith) c
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_nonneg hpow] at hD
  calc C * Real.log D ≤ |C| * Real.log D :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hlog
    _ ≤ |C| * (1 / (|C| + 1) * D ^ c) := mul_le_mul_of_nonneg_left hD (abs_nonneg C)
    _ = (|C| / (|C| + 1)) * D ^ c := by ring
    _ ≤ 1 * D ^ c := by
        apply mul_le_mul_of_nonneg_right _ hpow
        rw [div_le_one (by positivity)]; linarith
    _ = D ^ c := one_mul _

/-- `D^σ ≤ c D^γ` eventually, for `σ < γ` and `c > 0`. -/
theorem eventually_rpow_le_mul_rpow {σ γ c : ℝ} (hσγ : σ < γ) (hc : 0 < c) :
    ∀ᶠ D : ℝ in atTop, D ^ σ ≤ c * D ^ γ := by
  filter_upwards [eventually_const_le_rpow (sub_pos.mpr hσγ) (1 / c),
    eventually_gt_atTop (0 : ℝ)] with D hD hD0
  have h1 : D ^ γ = D ^ σ * D ^ (γ - σ) := by
    rw [← Real.rpow_add hD0]; ring_nf
  rw [h1]
  have h2 : 0 < D ^ σ := Real.rpow_pos_of_pos hD0 σ
  calc D ^ σ = c * (D ^ σ * (1 / c)) := by field_simp
    _ ≤ c * (D ^ σ * D ^ (γ - σ)) := by gcongr

end Pseudorandom

end FlattenedPS09

/- PseudorandomLib.NibbleMarginal -/
section FlattenedPS10
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # The nibble produces a random matching with almost uniform marginals

**Theorem (nibble marginals).** Let `r ≥ 2` and `ρ > 0`, `κ, σ ≥ 0` with
`(2r + 4) ρ + κ + σ < 1`. For all large `D`, every `r`-uniform hypergraph `H` with maximum
degree `≤ D`, codegrees `≤ D^κ` and at most `exp(D^σ)` edges carries a probability
distribution on its matchings in which every edge is used with probability at least
`(1 - D^{-ρ}) / D`.

The proof runs the nibble of `NibbleIterate.lean` with `θ = D^{-2ρ}`, `η = θ²`,
`⌈2ρ log D / θ⌉` rounds and degree bounds `D_t = D (e^{-(r-1)θ} (1 + 2η))^t`.
-/

namespace Pseudorandom.Nibble

open Finset Filter

/- ## The numerical conditions on `D` -/

/-- The numerical conditions on `D` used by the nibble. -/
structure NibbleFacts (r : ℕ) (ρ κ σ D : ℝ) : Prop where
  h1 : 1 ≤ D
  h2 : 4 * r ≤ D ^ (2 * ρ)
  h4 : 4 * r ^ 2 * Real.exp r ≤ D ^ (1 - κ - 2 * r * ρ)
  h5 : Real.exp r ≤ D ^ (1 - 2 * (r - 1) * ρ)
  h6 : Real.log r + (3 + 2 * ρ) * Real.log D + D ^ σ ≤
    D ^ (1 - (2 * r + 4) * ρ - κ) / (24 * r ^ 2 * Real.exp r)
  h7 : r + 5 ≤ D ^ ρ
  h8 : 2 * ρ * Real.log D * D ^ (2 * ρ) + 1 ≤ D

theorem eventually_nibbleFacts (r : ℕ) (hr : 1 ≤ r) {ρ κ σ : ℝ} (hρ : 0 < ρ) (hκ : 0 ≤ κ)
    (hσ : 0 ≤ σ) (hsum : (2 * r + 4) * ρ + κ + σ < 1) :
    ∀ᶠ D : ℝ in atTop, NibbleFacts r ρ κ σ D := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set C := 24 * (r : ℝ) ^ 2 * Real.exp r with hC
  have hCpos : 0 < C := by positivity
  set γ := 1 - (2 * r + 4) * ρ - κ with hγ
  have hγσ : σ < γ := by rw [hγ]; linarith
  have hγ0 : 0 < γ := by linarith
  have e4 : 0 < 1 - κ - 2 * r * ρ := by nlinarith
  have e5 : 0 < 1 - 2 * (r - 1) * ρ := by nlinarith
  have e8 : 0 < 1 - 2 * ρ := by nlinarith
  have hA := eventually_const_le_rpow (c := γ) hγ0 (4 * C * Real.log r)
  have hB := eventually_mul_log_le_rpow (c := γ) hγ0 (4 * C * (3 + 2 * ρ))
  have hS := eventually_rpow_le_mul_rpow (σ := σ) (γ := γ) (c := 1 / (2 * C)) hγσ (by positivity)
  have hL := eventually_mul_log_le_rpow (c := 1 - 2 * ρ) e8 (4 * ρ)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    eventually_const_le_rpow (by positivity : (0 : ℝ) < 2 * ρ) (4 * r),
    eventually_const_le_rpow e4 (4 * r ^ 2 * Real.exp r),
    eventually_const_le_rpow e5 (Real.exp r),
    eventually_const_le_rpow hρ (r + 5), hA, hB, hS, hL] with D hD2 h2 h4 h5 h7 hA hB hS hL
  have hD0 : 0 < D := by linarith
  refine ⟨by linarith, h2, h4, h5, ?_, h7, ?_⟩
  · have hlog : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
    have h1 : Real.log r ≤ D ^ γ / (4 * C) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2' : (3 + 2 * ρ) * Real.log D ≤ D ^ γ / (4 * C) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h3 : D ^ σ ≤ D ^ γ / (2 * C) := by
      rw [div_eq_mul_inv, mul_comm]; simpa [one_div] using hS
    have : D ^ γ / (4 * C) + D ^ γ / (4 * C) + D ^ γ / (2 * C) = D ^ γ / C := by
      field_simp; ring
    linarith
  · have hpow : D ^ (1 - 2 * ρ) * D ^ (2 * ρ) = D := by
      rw [← Real.rpow_add hD0]; simp
    have hpos : 0 < D ^ (2 * ρ) := Real.rpow_pos_of_pos hD0 _
    have : 4 * ρ * Real.log D * D ^ (2 * ρ) ≤ D := by
      calc 4 * ρ * Real.log D * D ^ (2 * ρ) ≤ D ^ (1 - 2 * ρ) * D ^ (2 * ρ) :=
            mul_le_mul_of_nonneg_right hL hpos.le
        _ = D := hpow
    have hlog : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
    nlinarith

/- ## Elementary inequalities -/

theorem exp_le_one_add_two_mul {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    Real.exp y ≤ 1 + 2 * y := by
  have h := exp_le_one_add_add_sq_div y (1 / 2) (by rw [abs_of_nonneg hy0]; exact hy1)
    (by norm_num)
  have : y ^ 2 / (2 * (1 - 1 / 2)) = y ^ 2 := by ring
  rw [this] at h
  nlinarith

theorem one_sub_exp_neg_le {a : ℝ} : 1 - Real.exp (-a) ≤ a := by
  linarith [Real.one_sub_le_exp_neg a]

theorem one_sub_exp_neg_ge {a : ℝ} (ha : 0 ≤ a) : a - a ^ 2 / 2 ≤ 1 - Real.exp (-a) := by
  have h1 := Real.quadratic_le_exp_of_nonneg ha
  have hpos : 0 < 1 + a + a ^ 2 / 2 := by positivity
  have h2 : Real.exp (-a) ≤ 1 / (1 + a + a ^ 2 / 2) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hpos h1
  have h3 : 1 / (1 + a + a ^ 2 / 2) ≤ 1 - a + a ^ 2 / 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg (a ^ 2)]
  linarith

/-- `q^t - t β ≤ Lseq t` when every round has survival factor `q` and failure `≤ β`. -/
theorem Lseq_ge {V : Type*} [DecidableEq V] {r : ℕ} {K : ℝ} {U : Finset V} {a D lam : ℕ → ℝ}
    (q bb : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hbb : 0 ≤ bb)
    (hq : ∀ t, Real.exp (-(a t * (r * D t))) = q) (hb : ∀ t, beta r K U a D lam t ≤ bb) :
    ∀ t : ℕ, q ^ t - t * bb ≤ Lseq r K U a D lam t
  | 0 => by simp [Lseq]
  | t + 1 => by
    have ih := Lseq_ge q bb hq0 hq1 hbb hq hb t
    simp only [Lseq, hq t]
    have h1 : (q ^ t - t * bb) * q ≤ Lseq r K U a D lam t * q :=
      mul_le_mul_of_nonneg_right ih hq0
    have h2 : t * bb * q ≤ t * bb := by
      have : (0 : ℝ) ≤ t * bb := by positivity
      nlinarith
    have h3 := hb t
    have h4 : (q ^ t - t * bb) * q = q ^ (t + 1) - t * bb * q := by ring
    push_cast
    linarith

/-- The final numerical estimate for the marginals. -/
theorem marginal_sum_bound (T : ℕ) (r θ q y bb D : ℝ) (as L : ℕ → ℝ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 8) (hD : 1 ≤ D) (hTD : (T : ℝ) ≤ D) (hbb : 0 ≤ bb)
    (hDbb : D ^ 3 * bb ≤ θ) (hy1 : y < 1) (h1y : 1 - y ≤ θ * (1 + 2 * θ))
    (hyT : y ^ T ≤ θ) (hr0 : 0 ≤ r) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hqr : 1 - r * θ ≤ q) (has0 : ∀ t, 0 ≤ as t) (has1 : ∀ t, as t ≤ θ)
    (hmain : ∀ t < T, q ^ (t + 1) * as t = θ * q * y ^ t / D)
    (hL : ∀ t, q ^ t - t * bb ≤ L t) :
    1 - (r + 5) * θ ≤ D * ∑ t ∈ range T, L t * ((1 - Real.exp (-as t)) * q) := by
  have hD0 : 0 < D := by linarith
  have hterm : ∀ t ∈ range T, θ * q * y ^ t / D * (1 - θ / 2) - t * bb * θ ≤
      L t * ((1 - Real.exp (-as t)) * q) := by
    intro t ht
    have htT := mem_range.mp ht
    have ha0 := has0 t
    have ha1 := has1 t
    have hF0 : 0 ≤ (1 - Real.exp (-as t)) * q := by
      have : Real.exp (-as t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact mul_nonneg (by linarith) hq0
    have hFle : (1 - Real.exp (-as t)) * q ≤ as t * q :=
      mul_le_mul_of_nonneg_right one_sub_exp_neg_le hq0
    have hFge : (as t - as t ^ 2 / 2) * q ≤ (1 - Real.exp (-as t)) * q :=
      mul_le_mul_of_nonneg_right (one_sub_exp_neg_ge ha0) hq0
    have hqt0 : 0 ≤ q ^ t := pow_nonneg hq0 t
    have h1 : (q ^ t - t * bb) * ((1 - Real.exp (-as t)) * q) ≤
        L t * ((1 - Real.exp (-as t)) * q) := mul_le_mul_of_nonneg_right (hL t) hF0
    have h2 : q ^ t * ((as t - as t ^ 2 / 2) * q) ≤ q ^ t * ((1 - Real.exp (-as t)) * q) :=
      mul_le_mul_of_nonneg_left hFge hqt0
    have htb : (0 : ℝ) ≤ t * bb := by positivity
    have h3 : t * bb * ((1 - Real.exp (-as t)) * q) ≤ t * bb * θ := by
      apply mul_le_mul_of_nonneg_left _ htb
      calc _ ≤ as t * q := hFle
        _ ≤ θ * 1 := mul_le_mul ha1 hq1 hq0 hθ0.le
        _ = θ := mul_one θ
    have h4 : q ^ t * ((as t - as t ^ 2 / 2) * q) =
        q ^ (t + 1) * as t * (1 - as t / 2) := by ring
    have h5 : θ * q * y ^ t / D * (1 - θ / 2) ≤ q ^ (t + 1) * as t * (1 - as t / 2) := by
      rw [← hmain t htT]
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul] at hsum
  have hs1 : ∑ i ∈ range T, θ * q * y ^ i / D = θ * q / D * ∑ i ∈ range T, y ^ i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [hs1] at hsum
  have hgeom : ∑ t ∈ range T, y ^ t = (1 - y ^ T) / (1 - y) := by
    rw [geom_sum_eq hy1.ne, div_eq_div_iff (by linarith) (by linarith)]; ring
  have hgeom2 : (1 - θ) / (1 + 2 * θ) ≤ θ * ∑ t ∈ range T, y ^ t := by
    rw [hgeom, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by linarith)]
    have : 0 ≤ 1 - θ := by linarith
    nlinarith
  have hcnt : ∑ t ∈ range T, (t : ℝ) ≤ D ^ 2 := by
    calc ∑ t ∈ range T, (t : ℝ) ≤ ∑ t ∈ range T, (T : ℝ) :=
          sum_le_sum fun t ht => by exact_mod_cast (mem_range.mp ht).le
      _ = (T : ℝ) ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ D ^ 2 := by gcongr
  have hA : 1 - 7 / 2 * θ ≤ (1 - θ / 2) * ((1 - θ) / (1 + 2 * θ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg θ, mul_pos hθ0 hθ0, mul_pos (mul_pos hθ0 hθ0) hθ0]
  have hstep1 : D * (θ * q / D * (∑ t ∈ range T, y ^ t) * (1 - θ / 2)) =
      q * (1 - θ / 2) * (θ * ∑ t ∈ range T, y ^ t) := by
    field_simp
  have hstep2 : D * ((∑ t ∈ range T, (t : ℝ)) * bb * θ) ≤ θ ^ 2 := by
    have : D * ((∑ t ∈ range T, (t : ℝ)) * bb * θ) ≤ D * (D ^ 2 * bb * θ) := by
      gcongr
    calc _ ≤ D * (D ^ 2 * bb * θ) := this
      _ = (D ^ 3 * bb) * θ := by ring
      _ ≤ θ * θ := by gcongr
      _ = θ ^ 2 := by ring
  have hmul := mul_le_mul_of_nonneg_left hsum hD0.le
  rw [mul_sub, hstep1] at hmul
  have hB : q * (1 - θ / 2) * ((1 - θ) / (1 + 2 * θ)) ≤
      q * (1 - θ / 2) * (θ * ∑ t ∈ range T, y ^ t) :=
    mul_le_mul_of_nonneg_left hgeom2 (by nlinarith)
  have hC : (1 - r * θ) * (1 - 7 / 2 * θ) ≤ q * ((1 - θ / 2) * ((1 - θ) / (1 + 2 * θ))) := by
    apply mul_le_mul hqr hA (by linarith) hq0
  rw [← sum_mul] at hmul
  have hθθ : θ ^ 2 ≤ θ / 8 := by nlinarith
  have hrθθ : 0 ≤ r * θ ^ 2 := by positivity
  nlinarith

/- ## The main statement -/

set_option maxHeartbeats 4000000 in
/-- **Nibble marginals.** -/
theorem nibble_marginal (r : ℕ) (hr : 2 ≤ r) {ρ κ σ : ℝ} (hρ : 0 < ρ) (hκ : 0 ≤ κ)
    (hσ : 0 ≤ σ) (hsum : (2 * r + 4) * ρ + κ + σ < 1) :
    ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∀ (V : Type) [Fintype V] [DecidableEq V]
      (H : Finset (Finset V)), IsUniform H r → (∀ v, (degree H v : ℝ) ≤ D) →
      (∀ u w, u ≠ w → (codegree H u w : ℝ) ≤ D ^ κ) → (H.card : ℝ) ≤ Real.exp (D ^ σ) →
      ∃ μ : Finset (Finset V) → ℝ, (∀ M, 0 ≤ μ M) ∧ ∑ M, μ M = 1 ∧
        (∀ M, μ M ≠ 0 → IsMatching M ∧ M ⊆ H) ∧
        ∀ e ∈ H, (1 - D ^ (-ρ)) / D ≤ ∑ M, μ M * (if e ∈ M then 1 else 0) := by
  obtain ⟨D₀, hD₀⟩ := Filter.eventually_atTop.mp
    (eventually_nibbleFacts r (by omega) hρ hκ hσ hsum)
  refine ⟨D₀, fun D hD V _ _ H huni hdeg hcod hcard => ?_⟩
  have F := hD₀ D hD
  have hD1 : 1 ≤ D := F.h1
  have hD0 : 0 < D := by linarith
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  -- the parameters
  set θ : ℝ := D ^ (-(2 * ρ)) with hθdef
  have hθpos : 0 < θ := Real.rpow_pos_of_pos hD0 _
  have hθinv : θ * D ^ (2 * ρ) = 1 := by
    rw [hθdef, ← Real.rpow_add hD0]; simp
  have hθsmall : θ ≤ 1 / (4 * r) := by
    have h := F.h2
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hθ1 : θ ≤ 1 / 8 := by
    have : 1 / (4 * (r : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  set η : ℝ := θ ^ 2 with hηdef
  set K : ℝ := D ^ κ with hKdef
  have hKpos : 0 < K := Real.rpow_pos_of_pos hD0 _
  set c : ℝ := Real.exp (-(((r - 1 : ℕ) : ℝ) * θ)) with hcdef
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c ≤ 1 := Real.exp_le_one_iff.mpr (by rw [hr1]; nlinarith)
  have hc34 : 3 / 4 ≤ c := by
    have h0 := Real.add_one_le_exp (-(((r - 1 : ℕ) : ℝ) * θ))
    rw [hr1] at h0
    rw [hcdef, hr1]
    have : (r - 1 : ℝ) * θ ≤ 1 / 4 := by
      have : (r : ℝ) * θ ≤ 1 / 4 := by
        rw [le_div_iff₀ (by positivity)] at hθsmall
        nlinarith
      nlinarith
    linarith
  set x : ℝ := c * (1 + 2 * η) with hxdef
  have hx0 : 0 < x := by positivity
  have hcx : c ≤ x := by nlinarith [sq_nonneg θ]
  have hx1 : x ≤ 1 := by
    have h1 : 1 + 2 * η ≤ Real.exp (((r - 1 : ℕ) : ℝ) * θ) := by
      have := Real.add_one_le_exp (((r - 1 : ℕ) : ℝ) * θ)
      rw [hr1] at this ⊢
      have : 2 * η ≤ (r - 1) * θ := by
        rw [hηdef]; nlinarith
      linarith
    calc x = c * (1 + 2 * η) := rfl
      _ ≤ c * Real.exp (((r - 1 : ℕ) : ℝ) * θ) := mul_le_mul_of_nonneg_left h1 hc0.le
      _ = 1 := by rw [hcdef, ← Real.exp_add]; simp
  set T : ℕ := ⌈2 * ρ * Real.log D / θ⌉₊ with hTdef
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hθT1 : 2 * ρ * Real.log D ≤ θ * T := by
    have := Nat.le_ceil (2 * ρ * Real.log D / θ)
    rw [← hTdef, div_le_iff₀ hθpos] at this
    linarith
  have hθT2 : θ * T ≤ 2 * ρ * Real.log D + θ := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * ρ * Real.log D / θ by positivity)
    rw [← hTdef] at this
    have h2 : θ * T ≤ θ * (2 * ρ * Real.log D / θ + 1) :=
      mul_le_mul_of_nonneg_left this.le hθpos.le
    rw [mul_add, mul_div_cancel₀ _ hθpos.ne', mul_one] at h2
    exact h2
  have hTD : (T : ℝ) ≤ D := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * ρ * Real.log D / θ by positivity)
    rw [← hTdef] at this
    have h8 := F.h8
    have : 2 * ρ * Real.log D / θ = 2 * ρ * Real.log D * D ^ (2 * ρ) := by
      rw [div_eq_iff hθpos.ne']
      linear_combination (2 * ρ * Real.log D) * hθinv.symm
    linarith
  -- degree bounds
  obtain ⟨Ds, hDs_eq⟩ : ∃ Ds : ℕ → ℝ, ∀ t, Ds t = D * x ^ (min t T) := ⟨_, fun t => rfl⟩
  obtain ⟨as, has_eq⟩ : ∃ as : ℕ → ℝ, ∀ t, as t = θ / Ds t := ⟨_, fun t => rfl⟩
  obtain ⟨ls, hls_eq⟩ : ∃ ls : ℕ → ℝ, ∀ t, ls t = η * Ds t * c := ⟨_, fun t => rfl⟩
  set Dmin : ℝ := D ^ (1 - 2 * (r - 1) * ρ) / Real.exp r with hDmin
  have hDmin1 : 1 ≤ Dmin := by
    rw [hDmin, le_div_iff₀ (Real.exp_pos _), one_mul]; exact F.h5
  have hDT : Dmin ≤ D * c ^ T := by
    have hcT : c ^ T = Real.exp (-((r - 1 : ℝ) * θ * T)) := by
      rw [hcdef, ← Real.exp_nat_mul, hr1]; ring_nf
    have h2 : Dmin = D * Real.exp (-((r - 1 : ℝ) * (2 * ρ * Real.log D)) - r) := by
      rw [hDmin, Real.rpow_def_of_pos hD0, ← Real.exp_sub,
        show Real.log D * (1 - 2 * (r - 1) * ρ) - r =
          Real.log D + (-((r - 1 : ℝ) * (2 * ρ * Real.log D)) - r) by ring,
        Real.exp_add, Real.exp_log hD0]
    have hr0 : (0 : ℝ) ≤ r - 1 := by linarith
    have h1 : -((r - 1 : ℝ) * (2 * ρ * Real.log D)) - r ≤ -((r - 1 : ℝ) * θ * T) := by
      have := mul_le_mul_of_nonneg_left hθT2 hr0
      nlinarith
    rw [hcT, h2]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hD0.le
  have hDs : ∀ t, Dmin ≤ Ds t := by
    intro t
    rw [hDs_eq]
    refine hDT.trans (mul_le_mul_of_nonneg_left ?_ hD0.le)
    exact (pow_le_pow_left₀ hc0.le hcx T).trans
      (pow_le_pow_of_le_one hx0.le hx1 (min_le_right _ _))
  have hDs1 : ∀ t, 1 ≤ Ds t := fun t => hDmin1.trans (hDs t)
  have hDspos : ∀ t, 0 < Ds t := fun t => lt_of_lt_of_le one_pos (hDs1 t)
  -- two identities between the parameters
  have hθDmin : 4 * (r : ℝ) ^ 2 * K ≤ θ * Dmin := by
    have h4 := F.h4
    have e1 : θ * Dmin = D ^ (1 - 2 * r * ρ) / Real.exp r := by
      rw [hDmin, hθdef, mul_div_assoc', ← Real.rpow_add hD0]; congr 2; ring
    have e2 : D ^ (1 - κ - 2 * r * ρ) * K = D ^ (1 - 2 * r * ρ) := by
      rw [hKdef, ← Real.rpow_add hD0]; congr 1; ring
    rw [e1, le_div_iff₀ (Real.exp_pos _)]
    calc 4 * (r : ℝ) ^ 2 * K * Real.exp r = (4 * r ^ 2 * Real.exp r) * K := by ring
      _ ≤ D ^ (1 - κ - 2 * r * ρ) * K := mul_le_mul_of_nonneg_right h4 hKpos.le
      _ = _ := e2
  set γ : ℝ := 1 - (2 * r + 4) * ρ - κ with hγ
  have hθ3 : θ ^ 3 * Dmin = D ^ γ * K / Real.exp r := by
    rw [hDmin, hθdef, hKdef, hγ, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le, mul_div_assoc',
      ← Real.rpow_add hD0, ← Real.rpow_add hD0]
    congr 2; push_cast; ring
  -- the degree recursion
  have hxs : ∀ t, Ds t * x ≤ Ds (t + 1) := by
    intro t
    rw [hDs_eq, hDs_eq, mul_assoc, ← pow_succ]
    apply mul_le_mul_of_nonneg_left _ hD0.le
    apply pow_le_pow_of_le_one hx0.le hx1
    omega
  have hη1 : η ≤ θ := by
    rw [hηdef]; exact pow_le_of_le_one hθpos.le (by linarith) two_ne_zero
  have hstep : ∀ t, Ds t * Real.exp (-(as t * (((r - 1 : ℕ) : ℝ) * Ds t -
      ((r - 1 : ℕ) : ℝ) ^ 2 * K))) + ls t ≤ Ds (t + 1) := by
    intro t
    have hp := hDspos t
    set y := θ * (((r - 1 : ℕ) : ℝ)) ^ 2 * K / Ds t with hydef
    have hy0 : 0 ≤ y := by positivity
    have hyη : y ≤ η / 2 := by
      rw [hydef, div_le_iff₀ hp, hηdef]
      have hr1' : (((r - 1 : ℕ) : ℝ)) ^ 2 ≤ r ^ 2 := by rw [hr1]; nlinarith
      have h1 : θ * (((r - 1 : ℕ) : ℝ)) ^ 2 * K ≤ θ * (r ^ 2 * K) := by
        rw [mul_assoc]; gcongr
      have h2 : θ * (r ^ 2 * K) ≤ θ * (θ * Dmin / 4) := by
        gcongr; linarith
      have h3 : θ * (θ * Dmin / 4) ≤ θ ^ 2 / 2 * Ds t := by
        have := hDs t
        have : θ * θ * Dmin ≤ θ * θ * Ds t := by gcongr
        nlinarith
      linarith
    have hey : Real.exp y ≤ 1 + η := by
      have := exp_le_one_add_two_mul hy0 (by linarith); linarith
    have heq : Real.exp (-(as t * (((r - 1 : ℕ) : ℝ) * Ds t - ((r - 1 : ℕ) : ℝ) ^ 2 * K))) =
        c * Real.exp y := by
      rw [hcdef, ← Real.exp_add, has_eq, hydef]; congr 1; field_simp; ring
    rw [heq, hls_eq]
    calc Ds t * (c * Real.exp y) + η * Ds t * c ≤ Ds t * (c * (1 + η)) + η * Ds t * c := by
          gcongr
      _ = Ds t * x := by rw [hxdef]; ring
      _ ≤ _ := hxs t
  set U : Finset V := H.biUnion id with hUdef
  have P : Params H r K U as Ds ls :=
    { hr := by omega
      huni := huni
      hK := hKpos
      hcod := hcod
      hU := fun e he => subset_biUnion_of_mem id he
      ha := fun t => by rw [has_eq]; exact div_nonneg hθpos.le (hDspos t).le
      hD := fun t => (hDspos t).le
      hlam := fun t => by rw [hls_eq]; have := hDspos t; positivity
      hstep := hstep
      hdeg0 := fun v => by rw [hDs_eq]; simpa using hdeg v }
  -- the survival factor and the failure probabilities
  set q : ℝ := Real.exp (-(r * θ)) with hqdef
  have hq : ∀ t, Real.exp (-(as t * (r * Ds t))) = q := by
    intro t
    rw [hqdef, has_eq]; congr 2; field_simp [(hDspos t).ne']
  set E : ℝ := D ^ γ / (24 * r ^ 2 * Real.exp r) with hEdef
  set bb : ℝ := r * Real.exp (D ^ σ) * Real.exp (-E) with hbbdef
  have hbb0 : 0 ≤ bb := by positivity
  have hUcard : (U.card : ℝ) ≤ r * Real.exp (D ^ σ) := by
    have h1 : U.card ≤ ∑ e ∈ H, (id e).card := card_biUnion_le
    have h2 : ∑ e ∈ H, (id e).card = H.card * r := by
      exact sum_const_nat (fun e he => huni e he)
    have h3 : (U.card : ℝ) ≤ H.card * r := by exact_mod_cast h2 ▸ h1
    nlinarith
  have hb : ∀ t, beta r K U as Ds ls t ≤ bb := by
    intro t
    have hp := hDspos t
    unfold beta
    rw [hbbdef]
    apply mul_le_mul hUcard _ (Real.exp_pos _).le (by positivity)
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have hden : 0 < 2 * (2 * as t * r ^ 2 * K * Ds t ^ 2 + r * K * ls t) := by
      have := P.hlam t; have := P.ha t; positivity
    rw [le_div_iff₀ hden]
    have hZ : 6 * E * r ^ 2 * K = D ^ γ * K / Real.exp r / 4 := by
      rw [hEdef]; field_simp; ring
    have hden2 : 2 * (2 * as t * r ^ 2 * K * Ds t ^ 2 + r * K * ls t) ≤
        6 * θ * r ^ 2 * K * Ds t := by
      rw [has_eq, hls_eq]
      have hrr : (r : ℝ) ≤ r ^ 2 := by nlinarith
      have h1 : r * K * (η * Ds t * c) ≤ r ^ 2 * K * (θ * Ds t * 1) := by
        gcongr
      have h2 : 2 * (θ / Ds t) * r ^ 2 * K * Ds t ^ 2 = 2 * θ * r ^ 2 * K * Ds t := by
        field_simp
      nlinarith
    have hZle : D ^ γ * K / Real.exp r * (9 / 16) ≤ θ ^ 3 * Ds t * c ^ 2 := by
      rw [← hθ3]
      have : θ ^ 3 * Dmin ≤ θ ^ 3 * Ds t := by gcongr; exact hDs t
      have hc2 : 9 / 16 ≤ c ^ 2 := by nlinarith
      have : 0 ≤ θ ^ 3 * Dmin := by positivity
      nlinarith
    have hE0 : 0 ≤ E := by positivity
    calc E * (2 * (2 * as t * r ^ 2 * K * Ds t ^ 2 + r * K * ls t))
        ≤ E * (6 * θ * r ^ 2 * K * Ds t) := mul_le_mul_of_nonneg_left hden2 hE0
      _ = θ * Ds t * (6 * E * r ^ 2 * K) := by ring
      _ ≤ θ * Ds t * (θ ^ 3 * Ds t * c ^ 2) := by
          rw [hZ]; gcongr
          have hZ0 : 0 ≤ D ^ γ * K / Real.exp r := by positivity
          linarith
      _ = ls t ^ 2 := by rw [hls_eq, hηdef]; ring
  have hDbb : D ^ 3 * bb ≤ θ := by
    have h6 := F.h6
    have hrpos : (0 : ℝ) < r := by linarith
    have e1 : D ^ 3 * bb = Real.exp (3 * Real.log D + Real.log r + D ^ σ - E) := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hrpos,
        show 3 * Real.log D = ((3 : ℕ) : ℝ) * Real.log D by norm_num, Real.exp_nat_mul,
        Real.exp_log hD0, hbbdef, Real.exp_neg]
      field_simp
    have e2 : θ = Real.exp (-(2 * ρ) * Real.log D) := by
      rw [hθdef, Real.rpow_def_of_pos hD0, mul_comm]
    rw [e1, e2, Real.exp_le_exp]
    have : E = D ^ (1 - (2 * r + 4) * ρ - κ) / (24 * r ^ 2 * Real.exp r) := by rw [hEdef, hγ]
    linarith
  -- the auxiliary ratio y
  have hqc : q = c * Real.exp (-θ) := by
    rw [hqdef, hcdef, ← Real.exp_add, hr1]; congr 1; ring
  set y : ℝ := q / x with hydef
  have hy_eq : y = Real.exp (-θ) / (1 + 2 * η) := by
    rw [hydef, hqc, hxdef]; field_simp
  have hyle : y ≤ Real.exp (-θ) := by
    rw [hy_eq]; exact div_le_self (Real.exp_pos _).le (by nlinarith)
  have hy0 : 0 ≤ y := by rw [hy_eq]; positivity
  have hy1 : y < 1 := hyle.trans_lt (Real.exp_lt_one_iff.mpr (by linarith))
  have h1y : 1 - y ≤ θ * (1 + 2 * θ) := by
    have he := Real.add_one_le_exp (-θ)
    have hpos : 0 < 1 + 2 * η := by positivity
    have : (1 - θ - 2 * θ ^ 2) * (1 + 2 * η) ≤ Real.exp (-θ) := by
      rw [hηdef]; nlinarith [pow_pos hθpos 3, pow_pos hθpos 4]
    have : 1 - θ * (1 + 2 * θ) ≤ y := by
      rw [hy_eq, le_div_iff₀ hpos]; linarith
    linarith
  have hyT : y ^ T ≤ θ := by
    calc y ^ T ≤ Real.exp (-θ) ^ T := pow_le_pow_left₀ hy0 hyle T
      _ = Real.exp (-(θ * T)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(2 * ρ) * Real.log D) := Real.exp_le_exp.mpr (by nlinarith)
      _ = θ := by rw [hθdef, Real.rpow_def_of_pos hD0, mul_comm]
  have hrθ : (r : ℝ) * θ ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hθsmall; nlinarith
  have hqr : 1 - r * θ ≤ q := by
    have := Real.add_one_le_exp (-(r * θ)); rw [hqdef]; linarith
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have has1 : ∀ t, as t ≤ θ := fun t => by rw [has_eq]; exact div_le_self hθpos.le (hDs1 t)
  have hmain : ∀ t < T, q ^ (t + 1) * as t = θ * q * y ^ t / D := by
    intro t ht
    rw [has_eq, hDs_eq, min_eq_left ht.le, hydef, div_pow]
    field_simp
    ring
  have hL := Lseq_ge (r := r) (K := K) (U := U) (a := as) (D := Ds) (lam := ls) q bb
    (Real.exp_pos _).le hq1 hbb0 hq hb
  have hfinal := marginal_sum_bound T r θ q y bb D as (Lseq r K U as Ds ls) hθpos hθ1 hD1 hTD
    hbb0 hDbb hy1 h1y hyT (by linarith) (Real.exp_pos _).le hq1 hqr P.ha has1 hmain hL
  have hrho : ((r : ℝ) + 5) * θ ≤ D ^ (-ρ) := by
    have e1 : θ = D ^ (-ρ) * D ^ (-ρ) := by rw [hθdef, ← Real.rpow_add hD0]; congr 1; ring
    have e2 : D ^ (-ρ) * D ^ ρ = 1 := by rw [← Real.rpow_add hD0]; simp
    have hpos : 0 < D ^ (-ρ) := Real.rpow_pos_of_pos hD0 _
    rw [e1]
    calc (r + 5) * (D ^ (-ρ) * D ^ (-ρ)) = D ^ (-ρ) * ((r + 5) * D ^ (-ρ)) := by ring
      _ ≤ D ^ (-ρ) * (D ^ ρ * D ^ (-ρ)) := by gcongr; exact F.h7
      _ = D ^ (-ρ) := by rw [mul_comm (D ^ ρ), e2, mul_one]
  refine ⟨outM H as Ds T, outM_nonneg P T, outM_sum P T,
    fun M hM => outM_support P T M hM, fun e he => ?_⟩
  have hm := outM_marginal P T he
  simp_rw [hq] at hm
  rw [div_le_iff₀ hD0]
  have := mul_le_mul_of_nonneg_left hm hD0.le
  rw [mul_comm]
  linarith

end Pseudorandom.Nibble

end FlattenedPS10

/- PseudorandomLib.Cylinder -/
section FlattenedPS11
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Concentration of weighted counts of monochromatic sets

Colour every coordinate `v ∈ ι` independently and uniformly with one of `m` colours. For a
family of sets `B s ⊆ ι` with weights `w s ≥ 0`, consider the weighted number of sets that are
entirely coloured with the fixed colour `a`:

  `cyl S w B a ω = ∑_{s ∈ S} w s · [ω ≡ a on B s]`.

Its expectation is `∑ w s m^{-|B s|}`, and it is concentrated by the Bernstein-type
bounded-differences inequality of `Bernstein.lean`: coordinate `v` changes it by at most
`c v = ∑_{s : v ∈ B s} w s`, and only if one of the two colours is `a`.
-/

namespace Pseudorandom

open Finset

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι]

/-- The uniform distribution on `m` colours at every coordinate. -/
noncomputable def unif (ι : Type*) (m : ℕ) : ι → Fin m → ℝ := fun _ _ => 1 / m

omit [Fintype ι] [DecidableEq ι] in
theorem unif_isPMF (m : ℕ) (hm : 0 < m) : IsPMF (unif ι m) := by
  refine ⟨fun _ _ => by unfold unif; positivity, fun _ => ?_⟩
  simp only [unif, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

open Classical in
/-- The weighted count of sets coloured entirely with colour `a`. -/
noncomputable def cyl {m : ℕ} (S : Finset σ) (w : σ → ℝ) (B : σ → Finset ι) (a : Fin m)
    (ω : ι → Fin m) : ℝ :=
  ∑ s ∈ S, w s * (if ∀ v ∈ B s, ω v = a then 1 else 0)

/-- The influence of a coordinate. -/
noncomputable def cylGap (S : Finset σ) (w : σ → ℝ) (B : σ → Finset ι) (v : ι) : ℝ :=
  ∑ s ∈ S.filter (fun s => v ∈ B s), w s

theorem cyl_pE {m : ℕ} (hm : 0 < m) (S : Finset σ) (w : σ → ℝ) (B : σ → Finset ι)
    (a : Fin m) : pE (unif ι m) (cyl S w B a) = ∑ s ∈ S, w s * (1 / m) ^ (B s).card := by
  classical
  unfold cyl
  rw [pE_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [pE_const_mul]
  congr 1
  have h := pProb_cylinder (unif_isPMF (ι := ι) m hm) (B s) (fun _ => a)
  simp only [unif, prod_const] at h
  rw [← h]; unfold pProb; congr 1; funext ω; split_ifs <;> rfl

theorem cyl_gap {m : ℕ} (S : Finset σ) (w : σ → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (B : σ → Finset ι) (a : Fin m) : CoordGap (cyl S w B a) (cylGap S w B) := by
  classical
  intro v ω b b'
  unfold cyl cylGap
  rw [← sum_sub_distrib, sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw s hs)]
  by_cases hv : v ∈ B s
  · rw [if_pos hv]
    have : |(if ∀ u ∈ B s, Function.update ω v b u = a then (1 : ℝ) else 0) -
        (if ∀ u ∈ B s, Function.update ω v b' u = a then 1 else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    exact mul_le_of_le_one_right (hw s hs) this
  · rw [if_neg hv]
    have : (∀ u ∈ B s, Function.update ω v b u = a) ↔
        (∀ u ∈ B s, Function.update ω v b' u = a) := by
      constructor <;> intro h u hu <;> have := h u hu <;>
        rwa [Function.update_of_ne (show u ≠ v from fun h => hv (h ▸ hu))] at this ⊢
    simp [this]

theorem cyl_rare {m : ℕ} (S : Finset σ) (w : σ → ℝ) (B : σ → Finset ι) (a : Fin m) :
    CoordRare (cyl S w B a) (fun _ => {a}) := by
  classical
  intro v ω b b' hb hb'
  rw [mem_singleton] at hb hb'
  unfold cyl
  refine sum_congr rfl fun s _ => ?_
  congr 1
  by_cases hv : v ∈ B s
  · have h1 : ¬ ∀ u ∈ B s, Function.update ω v b u = a := fun h => hb (by simpa using h v hv)
    have h2 : ¬ ∀ u ∈ B s, Function.update ω v b' u = a := fun h => hb' (by simpa using h v hv)
    rw [if_neg h1, if_neg h2]
  · have : (∀ u ∈ B s, Function.update ω v b u = a) ↔
        (∀ u ∈ B s, Function.update ω v b' u = a) := by
      constructor <;> intro h u hu <;> have := h u hu <;>
        rwa [Function.update_of_ne (show u ≠ v from fun h => hv (h ▸ hu))] at this ⊢
    simp [this]

theorem sum_cylGap (S : Finset σ) (w : σ → ℝ) (B : σ → Finset ι) :
    ∑ v, cylGap S w B v = ∑ s ∈ S, w s * (B s).card := by
  classical
  unfold cylGap
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  simp

omit [Fintype ι] in
theorem cylGap_nonneg (S : Finset σ) (w : σ → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (B : σ → Finset ι) (v : ι) : 0 ≤ cylGap S w B v :=
  sum_nonneg fun s hs => hw s (mem_filter.mp hs).1

/-- Variance proxy for `cyl`. -/
theorem cyl_var_le {m : ℕ} (S : Finset σ) (w : σ → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (B : σ → Finset ι) (L Wt : ℝ) (hL : ∀ v, cylGap S w B v ≤ L)
    (hWt : ∑ s ∈ S, w s * (B s).card ≤ Wt) (hL0 : 0 ≤ L) :
    ∑ v, (1 / (m : ℝ)) * cylGap S w B v ^ 2 ≤ L * Wt / m := by
  have h1 : ∀ v, (1 / (m : ℝ)) * cylGap S w B v ^ 2 ≤ (L / m) * cylGap S w B v := by
    intro v
    have h0 := cylGap_nonneg S w hw B v
    have : cylGap S w B v ^ 2 ≤ L * cylGap S w B v := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hL v) h0
    rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right this (Nat.cast_nonneg m)
  calc _ ≤ ∑ v, (L / m) * cylGap S w B v := sum_le_sum fun v _ => h1 v
    _ = (L / m) * ∑ s ∈ S, w s * (B s).card := by rw [← mul_sum, sum_cylGap]
    _ ≤ (L / m) * Wt := mul_le_mul_of_nonneg_left hWt (by positivity)
    _ = L * Wt / m := by ring

/-- **Upper tail** for weighted monochromatic counts. -/
theorem cyl_upper {m : ℕ} (hm : 0 < m) (S : Finset σ) (w : σ → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (B : σ → Finset ι) (a : Fin m) (L Wt : ℝ) (hL0 : 0 < L) (hL : ∀ v, cylGap S w B v ≤ L)
    (hWt : ∑ s ∈ S, w s * (B s).card ≤ Wt) (t : ℝ) (ht : 0 < t) :
    pProb (unif ι m) (fun ω => t ≤ cyl S w B a ω - pE (unif ι m) (cyl S w B a)) ≤
      Real.exp (-(t ^ 2 / (2 * (L * Wt / m + L * t)))) := by
  have h := pE_upper_tail (unif ι m) (unif_isPMF m hm) (cyl S w B a) (cylGap S w B)
    (fun _ => 1 / (m : ℝ)) (fun _ => {a}) L hL0 (fun v => ⟨cylGap_nonneg S w hw B v, hL v⟩)
    (cyl_gap S w hw B a) (cyl_rare S w B a) (fun v => by simp [unif]) t ht
  refine h.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have hv := cyl_var_le (m := m) S w hw B L Wt hL hWt hL0.le
  have hpos : 0 < 2 * ((∑ v, (1 / (m : ℝ)) * cylGap S w B v ^ 2) + L * t) := by
    have : 0 ≤ ∑ v, (1 / (m : ℝ)) * cylGap S w B v ^ 2 :=
      sum_nonneg fun v _ => by positivity
    positivity
  exact div_le_div_of_nonneg_left (by positivity) hpos (by linarith)

/-- **Lower tail** for weighted monochromatic counts. -/
theorem cyl_lower {m : ℕ} (hm : 0 < m) (S : Finset σ) (w : σ → ℝ) (hw : ∀ s ∈ S, 0 ≤ w s)
    (B : σ → Finset ι) (a : Fin m) (L Wt : ℝ) (hL0 : 0 < L) (hL : ∀ v, cylGap S w B v ≤ L)
    (hWt : ∑ s ∈ S, w s * (B s).card ≤ Wt) (t : ℝ) (ht : 0 < t) :
    pProb (unif ι m) (fun ω => t ≤ pE (unif ι m) (cyl S w B a) - cyl S w B a ω) ≤
      Real.exp (-(t ^ 2 / (2 * (L * Wt / m + L * t)))) := by
  have h := pE_lower_tail (unif ι m) (unif_isPMF m hm) (cyl S w B a) (cylGap S w B)
    (fun _ => 1 / (m : ℝ)) (fun _ => {a}) L hL0 (fun v => ⟨cylGap_nonneg S w hw B v, hL v⟩)
    (cyl_gap S w hw B a) (cyl_rare S w B a) (fun v => by simp [unif]) t ht
  refine h.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have hv := cyl_var_le (m := m) S w hw B L Wt hL hWt hL0.le
  have hpos : 0 < 2 * ((∑ v, (1 / (m : ℝ)) * cylGap S w B v ^ 2) + L * t) := by
    have : 0 ≤ ∑ v, (1 / (m : ℝ)) * cylGap S w B v ^ 2 :=
      sum_nonneg fun v _ => by positivity
    positivity
  exact div_le_div_of_nonneg_left (by positivity) hpos (by linarith)

end Pseudorandom

end FlattenedPS11

/- PseudorandomLib.VertexPartition -/
section FlattenedPS12
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Step 1: a random vertex partition

Colour every vertex uniformly at random with one of `p` colours and let `H_i` be the set of
edges all of whose vertices have colour `i`. With positive probability
* every vertex has degree at most `(1 + ξ) Δ / p^{r-1}` in every `H_i`, and
* every relevant weight function satisfies `ω(H_i) = (1 ± ξ) ω(H) / p^r` for every `i`.
-/

namespace Pseudorandom

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges of `H` all of whose vertices have colour `i`. -/
def part {p : ℕ} (H : Finset (Finset V)) (τ : V → Fin p) (i : Fin p) : Finset (Finset V) :=
  H.filter (fun e => ∀ v ∈ e, τ v = i)

theorem part_subset {p : ℕ} (H : Finset (Finset V)) (τ : V → Fin p) (i : Fin p) :
    part H τ i ⊆ H := filter_subset _ _

/- ## Degrees -/

/-- Number of edges at `x` whose other vertices all have colour `i`. -/
noncomputable def degCyl {p : ℕ} (H : Finset (Finset V)) (x : V) (i : Fin p) (τ : V → Fin p) :
    ℝ :=
  cyl (H.filter (fun e => x ∈ e)) (fun _ => 1) (fun e => e.erase x) i τ

theorem degree_part_le_degCyl {p : ℕ} (H : Finset (Finset V)) (x : V) (i : Fin p)
    (τ : V → Fin p) : (degree (part H τ i) x : ℝ) ≤ degCyl H x i τ := by
  classical
  unfold degree part degCyl cyl
  rw [filter_filter]
  have : ((H.filter (fun e => (∀ v ∈ e, τ v = i) ∧ x ∈ e)).card : ℝ) =
      ∑ e ∈ H.filter (fun e => x ∈ e), (if ∀ v ∈ e, τ v = i then (1 : ℝ) else 0) := by
    rw [← sum_boole, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases hx : x ∈ e <;> simp [hx]
  rw [this]
  refine sum_le_sum fun e _ => ?_
  rw [one_mul]
  split_ifs with h1 h2 h2 <;> try norm_num
  exact absurd (fun v hv => h1 v (mem_of_mem_erase hv)) h2

theorem pE_degCyl {p : ℕ} (hp : 0 < p) (H : Finset (Finset V)) (r : ℕ) (huni : IsUniform H r)
    (x : V) (i : Fin p) :
    pE (unif V p) (degCyl H x i) = degree H x * (1 / (p : ℝ)) ^ (r - 1) := by
  unfold degCyl
  rw [cyl_pE hp]
  have : ∀ e ∈ H.filter (fun e => x ∈ e), (1 : ℝ) * (1 / (p : ℝ)) ^ (e.erase x).card =
      (1 / (p : ℝ)) ^ (r - 1) := by
    intro e he
    rw [mem_filter] at he
    rw [card_erase_of_mem he.2, huni e he.1, one_mul]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  rfl

omit [Fintype V] in
theorem degCyl_gap_le (H : Finset (Finset V)) (x : V) (C : ℝ) (hC : 0 ≤ C)
    (hcod : ∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ C) (v : V) :
    cylGap (ι := V) (H.filter (fun e => x ∈ e)) (fun _ => (1 : ℝ)) (fun e => e.erase x) v ≤ C := by
  classical
  unfold cylGap
  rw [sum_const, nsmul_eq_mul, mul_one]
  by_cases hv : v = x
  · subst hv
    have : (H.filter (fun e => v ∈ e)).filter (fun e => v ∈ e.erase v) = ∅ := by
      ext e; simp
    rw [this]; simpa using hC
  · refine le_trans ?_ (hcod x v (Ne.symm hv))
    have hsub : (H.filter (fun e => x ∈ e)).filter (fun e => v ∈ e.erase x) ⊆
        H.filter (fun e => x ∈ e ∧ v ∈ e) := by
      intro e he
      simp only [mem_filter, mem_erase] at he ⊢
      exact ⟨he.1.1, he.1.2, he.2.2⟩
    unfold codegree
    exact_mod_cast card_le_card hsub

/-- Tail bound for the degrees. -/
theorem degCyl_tail {p : ℕ} (hp : 0 < p) (H : Finset (Finset V)) (r : ℕ) (hr : 1 ≤ r)
    (huni : IsUniform H r) (Δ C ξ : ℝ) (hΔ : 0 < Δ) (hC : 0 < C) (hξ : 0 < ξ)
    (hdeg : ∀ v, (degree H v : ℝ) ≤ Δ) (hcod : ∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ C)
    (x : V) (i : Fin p) :
    pProb (unif V p) (fun τ => ξ * Δ / (p : ℝ) ^ (r - 1) ≤
        degCyl H x i τ - pE (unif V p) (degCyl H x i)) ≤
      Real.exp (-(ξ ^ 2 * Δ / (2 * C * (r * ((p : ℝ) ^ (r - 1)) ^ 2 / p + ξ * (p : ℝ) ^ (r - 1))))) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hP : (0 : ℝ) < (p : ℝ) ^ (r - 1) := by positivity
  have hWt : ∑ e ∈ H.filter (fun e => x ∈ e), (1 : ℝ) * (e.erase x).card ≤ r * Δ := by
    have : ∀ e ∈ H.filter (fun e => x ∈ e), (1 : ℝ) * (e.erase x).card ≤ r := by
      intro e he
      rw [mem_filter] at he
      rw [card_erase_of_mem he.2, huni e he.1, one_mul]
      exact_mod_cast Nat.sub_le r 1
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
    have : ((H.filter (fun e => x ∈ e)).card : ℝ) ≤ Δ := hdeg x
    have : (0 : ℝ) ≤ r := by positivity
    nlinarith
  have h := cyl_upper (ι := V) hp (H.filter (fun e => x ∈ e)) (fun _ => (1 : ℝ))
    (fun _ _ => zero_le_one) (fun e => e.erase x) i C (r * Δ) hC
    (degCyl_gap_le H x C hC.le hcod) hWt (ξ * Δ / (p : ℝ) ^ (r - 1)) (by positivity)
  refine h.trans (le_of_eq ?_)
  congr 2
  field_simp

/- ## Weights -/

theorem weight_part_eq_cyl {p : ℕ} (H : Finset (Finset V)) (w : Finset V → ℝ) (i : Fin p)
    (τ : V → Fin p) : weight w (part H τ i) = cyl H w id i τ := by
  classical
  unfold weight part cyl
  rw [sum_filter]
  refine sum_congr rfl fun e _ => ?_
  simp only [id]
  split_ifs <;> simp

theorem pE_weight_cyl {p : ℕ} (hp : 0 < p) (H : Finset (Finset V)) (r : ℕ)
    (huni : IsUniform H r) (w : Finset V → ℝ) (i : Fin p) :
    pE (unif V p) (cyl H w id i) = weight w H * (1 / (p : ℝ)) ^ r := by
  rw [cyl_pE hp, weight, sum_mul]
  refine sum_congr rfl fun e he => ?_
  simp [huni e he]

omit [Fintype V] in
theorem weight_gap_le (H : Finset (Finset V)) (Δ : ℝ)
    (hdeg : ∀ v, (degree H v : ℝ) ≤ Δ) (w : Finset V → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (hw : ∀ e ∈ H, w e ≤ m) (v : V) : cylGap (ι := V) H w id v ≤ Δ * m := by
  unfold cylGap
  calc ∑ e ∈ H.filter (fun e => v ∈ id e), w e ≤ ∑ e ∈ H.filter (fun e => v ∈ id e), m :=
        sum_le_sum fun e he => hw e (mem_filter.mp he).1
    _ = (degree H v : ℝ) * m := by rw [sum_const, nsmul_eq_mul]; rfl
    _ ≤ Δ * m := mul_le_mul_of_nonneg_right (hdeg v) hm

/-- Tail bounds for the weights (both directions at once). -/
theorem weight_cyl_tail {p : ℕ} (hp : 0 < p) (H : Finset (Finset V)) (r : ℕ)
    (huni : IsUniform H r) (Δ η ξ : ℝ) (hΔ : 0 < Δ) (hη : 0 < η) (hξ : 0 < ξ)
    (hdeg : ∀ v, (degree H v : ℝ) ≤ Δ) (w : Finset V → ℝ) (hw0 : ∀ e ∈ H, 0 ≤ w e)
    (hwpos : 0 < weight w H) (hwmax : ∀ e ∈ H, w e ≤ η * weight w H) (i : Fin p) :
    pProb (unif V p) (fun τ => ξ * (weight w H / (p : ℝ) ^ r) ≤
        cyl H w id i τ - pE (unif V p) (cyl H w id i)) ≤
      Real.exp (-(ξ ^ 2 / (2 * Δ * η * (r * ((p : ℝ) ^ r) ^ 2 / p + ξ * (p : ℝ) ^ r)))) ∧
    pProb (unif V p) (fun τ => ξ * (weight w H / (p : ℝ) ^ r) ≤
        pE (unif V p) (cyl H w id i) - cyl H w id i τ) ≤
      Real.exp (-(ξ ^ 2 / (2 * Δ * η * (r * ((p : ℝ) ^ r) ^ 2 / p + ξ * (p : ℝ) ^ r)))) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  set ω := weight w H with hω
  have hL0 : 0 < Δ * (η * ω) := by positivity
  have hWt : ∑ e ∈ H, w e * (id e).card ≤ r * ω := by
    rw [hω, weight, mul_sum]
    exact le_of_eq (sum_congr rfl fun e he => by simp [huni e he, mul_comm])
  have hgap := weight_gap_le H Δ hdeg w (η * ω) (by positivity) hwmax
  have ht : 0 < ξ * (ω / (p : ℝ) ^ r) := by positivity
  have heq : (ξ * (ω / (p : ℝ) ^ r)) ^ 2 / (2 * (Δ * (η * ω) * (r * ω) / p +
      Δ * (η * ω) * (ξ * (ω / (p : ℝ) ^ r)))) =
      ξ ^ 2 / (2 * Δ * η * (r * ((p : ℝ) ^ r) ^ 2 / p + ξ * (p : ℝ) ^ r)) := by
    field_simp
  constructor
  · have h := cyl_upper (ι := V) hp H w hw0 id i (Δ * (η * ω)) (r * ω) hL0 hgap hWt _ ht
    rwa [heq] at h
  · have h := cyl_lower (ι := V) hp H w hw0 id i (Δ * (η * ω)) (r * ω) hL0 hgap hWt _ ht
    rwa [heq] at h

/- ## Existence of a good vertex partition -/

omit [Fintype V] in
theorem degree_eq_zero_of_not_mem_biUnion (A H : Finset (Finset V)) (hA : A ⊆ H) {x : V}
    (hx : x ∉ H.biUnion id) : degree A x = 0 := by
  unfold degree
  rw [card_eq_zero, filter_eq_empty_iff]
  intro e he hxe
  exact hx (mem_biUnion.mpr ⟨e, hA he, hxe⟩)

/-- **Step 1.** A random vertex partition is good with positive probability; an additional bad
event `Bad` of probability at most `πB` can be avoided at the same time. -/
theorem vertex_partition_ext {p : ℕ} (hp : 0 < p) (H : Finset (Finset V)) (r : ℕ) (hr : 1 ≤ r)
    (huni : IsUniform H r) (Δ C η ξ : ℝ) (hΔ : 0 < Δ) (hC : 0 < C) (hη : 0 < η) (hξ : 0 < ξ)
    (hdeg : ∀ v, (degree H v : ℝ) ≤ Δ) (hcod : ∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ C)
    {ι : Type*} (W : ι → Finset V → ℝ) (K : Finset ι)
    (hW0 : ∀ k ∈ K, ∀ e ∈ H, 0 ≤ W k e) (hWpos : ∀ k ∈ K, 0 < weight (W k) H)
    (hWmax : ∀ k ∈ K, ∀ e ∈ H, W k e ≤ η * weight (W k) H)
    (Bad : (V → Fin p) → Prop) (πB : ℝ) (hBad : pProb (unif V p) Bad ≤ πB)
    (hfail : ((H.biUnion id).card * p : ℝ) * Real.exp (-(ξ ^ 2 * Δ /
        (2 * C * (r * ((p : ℝ) ^ (r - 1)) ^ 2 / p + ξ * (p : ℝ) ^ (r - 1))))) +
      (2 * K.card * p : ℝ) * Real.exp (-(ξ ^ 2 /
        (2 * Δ * η * (r * ((p : ℝ) ^ r) ^ 2 / p + ξ * (p : ℝ) ^ r)))) + πB < 1) :
    ∃ τ : V → Fin p, (∀ x i, (degree (part H τ i) x : ℝ) ≤ (1 + ξ) * Δ / (p : ℝ) ^ (r - 1)) ∧
      (∀ k ∈ K, ∀ i, |weight (W k) (part H τ i) - weight (W k) H / (p : ℝ) ^ r| ≤
        ξ * (weight (W k) H / (p : ℝ) ^ r)) ∧ ¬ Bad τ := by
  classical
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hP := unif_isPMF (ι := V) p hp
  set U := H.biUnion id with hU
  set E2 := ξ ^ 2 * Δ / (2 * C * (r * ((p : ℝ) ^ (r - 1)) ^ 2 / p + ξ * (p : ℝ) ^ (r - 1)))
  set E1 := ξ ^ 2 / (2 * Δ * η * (r * ((p : ℝ) ^ r) ^ 2 / p + ξ * (p : ℝ) ^ r))
  set bad1 : (V → Fin p) → Prop := fun τ => ∃ xi ∈ U ×ˢ (univ : Finset (Fin p)),
    ξ * Δ / (p : ℝ) ^ (r - 1) ≤ degCyl H xi.1 xi.2 τ - pE (unif V p) (degCyl H xi.1 xi.2)
  set bad2 : (V → Fin p) → Prop := fun τ => ∃ ki ∈ K ×ˢ (univ : Finset (Fin p)),
    ξ * (weight (W ki.1) H / (p : ℝ) ^ r) ≤
      cyl H (W ki.1) id ki.2 τ - pE (unif V p) (cyl H (W ki.1) id ki.2)
  set bad3 : (V → Fin p) → Prop := fun τ => ∃ ki ∈ K ×ˢ (univ : Finset (Fin p)),
    ξ * (weight (W ki.1) H / (p : ℝ) ^ r) ≤
      pE (unif V p) (cyl H (W ki.1) id ki.2) - cyl H (W ki.1) id ki.2 τ
  have h1 : pProb (unif V p) bad1 ≤ (U.card * p : ℝ) * Real.exp (-E2) := by
    refine (pProb_exists_le hP _ _).trans ?_
    refine (sum_le_sum fun xi _ => degCyl_tail hp H r hr huni Δ C ξ hΔ hC hξ hdeg hcod
      xi.1 xi.2).trans (le_of_eq ?_)
    rw [sum_const, card_product, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h2 : pProb (unif V p) bad2 ≤ (K.card * p : ℝ) * Real.exp (-E1) := by
    refine (pProb_exists_le hP _ _).trans ?_
    refine (sum_le_sum fun ki hki => (weight_cyl_tail hp H r huni Δ η ξ hΔ hη hξ hdeg (W ki.1)
      (hW0 _ (mem_product.mp hki).1) (hWpos _ (mem_product.mp hki).1)
      (hWmax _ (mem_product.mp hki).1) ki.2).1).trans (le_of_eq ?_)
    rw [sum_const, card_product, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h3 : pProb (unif V p) bad3 ≤ (K.card * p : ℝ) * Real.exp (-E1) := by
    refine (pProb_exists_le hP _ _).trans ?_
    refine (sum_le_sum fun ki hki => (weight_cyl_tail hp H r huni Δ η ξ hΔ hη hξ hdeg (W ki.1)
      (hW0 _ (mem_product.mp hki).1) (hWpos _ (mem_product.mp hki).1)
      (hWmax _ (mem_product.mp hki).1) ki.2).2).trans (le_of_eq ?_)
    rw [sum_const, card_product, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hall : pProb (unif V p) (fun τ => bad1 τ ∨ bad2 τ ∨ bad3 τ ∨ Bad τ) < 1 := by
    have := pProb_or_le hP bad1 (fun τ => bad2 τ ∨ bad3 τ ∨ Bad τ)
    have := pProb_or_le hP bad2 (fun τ => bad3 τ ∨ Bad τ)
    have := pProb_or_le hP bad3 Bad
    linarith
  obtain ⟨τ, _, hτ⟩ := exists_of_pProb_lt_one hP hall
  simp only [not_or] at hτ
  obtain ⟨n1, n2, n3, n4⟩ := hτ
  refine ⟨τ, fun x i => ?_, fun k hk i => ?_, n4⟩
  · have hrhs : 0 ≤ (1 + ξ) * Δ / (p : ℝ) ^ (r - 1) := by positivity
    by_cases hx : x ∈ U
    · have hn : ¬ (ξ * Δ / (p : ℝ) ^ (r - 1) ≤
          degCyl H x i τ - pE (unif V p) (degCyl H x i)) :=
        fun h => n1 ⟨(x, i), mem_product.mpr ⟨hx, mem_univ _⟩, h⟩
      push_neg at hn
      rw [pE_degCyl hp H r huni x i, one_div_pow] at hn
      have hd := degree_part_le_degCyl H x i τ
      have : (degree H x : ℝ) * (1 / (p : ℝ) ^ (r - 1)) ≤ Δ * (1 / (p : ℝ) ^ (r - 1)) :=
        mul_le_mul_of_nonneg_right (hdeg x) (by positivity)
      have e : (1 + ξ) * Δ / (p : ℝ) ^ (r - 1) =
          Δ * (1 / (p : ℝ) ^ (r - 1)) + ξ * Δ / (p : ℝ) ^ (r - 1) := by ring
      rw [e]; linarith
    · rw [degree_eq_zero_of_not_mem_biUnion _ H (part_subset H τ i) hx]
      simpa using hrhs
  · have hn2 : ¬ (ξ * (weight (W k) H / (p : ℝ) ^ r) ≤
        cyl H (W k) id i τ - pE (unif V p) (cyl H (W k) id i)) :=
      fun h => n2 ⟨(k, i), mem_product.mpr ⟨hk, mem_univ _⟩, h⟩
    have hn3 : ¬ (ξ * (weight (W k) H / (p : ℝ) ^ r) ≤
        pE (unif V p) (cyl H (W k) id i) - cyl H (W k) id i τ) :=
      fun h => n3 ⟨(k, i), mem_product.mpr ⟨hk, mem_univ _⟩, h⟩
    push_neg at hn2 hn3
    rw [pE_weight_cyl hp H r huni, one_div_pow, ← div_eq_mul_one_div] at hn2 hn3
    rw [weight_part_eq_cyl, abs_le]
    constructor <;> linarith

/-- **Step 1.** A random vertex partition is good with positive probability. -/
theorem vertex_partition {p : ℕ} (hp : 0 < p) (H : Finset (Finset V)) (r : ℕ) (hr : 1 ≤ r)
    (huni : IsUniform H r) (Δ C η ξ : ℝ) (hΔ : 0 < Δ) (hC : 0 < C) (hη : 0 < η) (hξ : 0 < ξ)
    (hdeg : ∀ v, (degree H v : ℝ) ≤ Δ) (hcod : ∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ C)
    {ι : Type*} (W : ι → Finset V → ℝ) (K : Finset ι)
    (hW0 : ∀ k ∈ K, ∀ e ∈ H, 0 ≤ W k e) (hWpos : ∀ k ∈ K, 0 < weight (W k) H)
    (hWmax : ∀ k ∈ K, ∀ e ∈ H, W k e ≤ η * weight (W k) H)
    (hfail : ((H.biUnion id).card * p : ℝ) * Real.exp (-(ξ ^ 2 * Δ /
        (2 * C * (r * ((p : ℝ) ^ (r - 1)) ^ 2 / p + ξ * (p : ℝ) ^ (r - 1))))) +
      (2 * K.card * p : ℝ) * Real.exp (-(ξ ^ 2 /
        (2 * Δ * η * (r * ((p : ℝ) ^ r) ^ 2 / p + ξ * (p : ℝ) ^ r)))) < 1) :
    ∃ τ : V → Fin p, (∀ x i, (degree (part H τ i) x : ℝ) ≤ (1 + ξ) * Δ / (p : ℝ) ^ (r - 1)) ∧
      ∀ k ∈ K, ∀ i, |weight (W k) (part H τ i) - weight (W k) H / (p : ℝ) ^ r| ≤
        ξ * (weight (W k) H / (p : ℝ) ^ r) := by
  classical
  obtain ⟨τ, h1, h2, -⟩ := vertex_partition_ext hp H r hr huni Δ C η ξ hΔ hC hη hξ hdeg hcod W K
    hW0 hWpos hWmax (fun _ => False) 0 (by unfold pProb pE; simp) (by linarith)
  exact ⟨τ, h1, h2⟩

end Pseudorandom

end FlattenedPS12

/- PseudorandomLib.EdgePartition -/
section FlattenedPS13
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Step 2: a random edge partition

Every edge receives one of `q` colours uniformly at random. For a family of edge sets `A i`
(the parts of Step 1) let `cls A f i j` be the edges of `A i` with colour `j`. With positive
probability all degrees, codegrees and relevant weights of all classes are close to their
expectations (upper bounds only).
-/

namespace Pseudorandom

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges of `A i` with colour `j`. -/
def cls {p q : ℕ} (A : Fin p → Finset (Finset V)) (f : Finset V → Fin q) (i : Fin p)
    (j : Fin q) : Finset (Finset V) :=
  (A i).filter (fun e => f e = j)

omit [Fintype V] [DecidableEq V] in
theorem cls_subset {p q : ℕ} (A : Fin p → Finset (Finset V)) (f : Finset V → Fin q) (i : Fin p)
    (j : Fin q) : cls A f i j ⊆ A i := filter_subset _ _

/- ## Colour classes of single edges -/

section Single

variable {q : ℕ}

theorem cyl_single_eq (S : Finset (Finset V)) (w : Finset V → ℝ) (j : Fin q)
    (f : Finset V → Fin q) :
    cyl S w (fun e => {e}) j f = ∑ e ∈ S.filter (fun e => f e = j), w e := by
  classical
  unfold cyl
  rw [sum_filter]
  refine sum_congr rfl fun e _ => ?_
  simp only [mem_singleton, forall_eq]
  split_ifs <;> simp

theorem pE_cyl_single (hq : 0 < q) (S : Finset (Finset V)) (w : Finset V → ℝ) (j : Fin q) :
    pE (unif (Finset V) q) (cyl S w (fun e => {e}) j) = (∑ e ∈ S, w e) * (1 / q) := by
  rw [cyl_pE hq, sum_mul]
  simp

omit [Fintype V] in
theorem cylGap_single_le (S : Finset (Finset V)) (w : Finset V → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hw : ∀ e ∈ S, w e ≤ L) (v : Finset V) : cylGap S w (fun e => {e}) v ≤ L := by
  classical
  unfold cylGap
  by_cases hv : v ∈ S
  · have : S.filter (fun s => v ∈ ({s} : Finset (Finset V))) = {v} := by
      ext s; simp only [mem_filter, mem_singleton]; constructor
      · rintro ⟨_, h⟩; exact h.symm
      · rintro rfl; exact ⟨hv, rfl⟩
    rw [this, sum_singleton]; exact hw v hv
  · have : S.filter (fun s => v ∈ ({s} : Finset (Finset V))) = ∅ := by
      rw [filter_eq_empty_iff]; intro s hs h; rw [mem_singleton] at h; exact hv (h ▸ hs)
    rw [this, sum_empty]; exact hL

/-- Tail bound for the weight of a colour class. -/
theorem single_tail (hq : 0 < q) (S : Finset (Finset V)) (w : Finset V → ℝ)
    (hw0 : ∀ e ∈ S, 0 ≤ w e) (L Wt : ℝ) (hL : 0 < L) (hwL : ∀ e ∈ S, w e ≤ L)
    (hWt : ∑ e ∈ S, w e ≤ Wt) (j : Fin q) (t : ℝ) (ht : 0 < t) :
    pProb (unif (Finset V) q) (fun f => t ≤ cyl S w (fun e => {e}) j f -
        pE (unif (Finset V) q) (cyl S w (fun e => {e}) j)) ≤
      Real.exp (-(t ^ 2 / (2 * (L * Wt / q + L * t)))) := by
  refine cyl_upper hq S w hw0 (fun e => {e}) j L Wt hL
    (cylGap_single_le S w L hL.le hwL) ?_ t ht
  simpa using hWt

end Single

/- ## Degrees and codegrees outside the vertex set of `H` -/

omit [Fintype V] in
theorem codegree_eq_zero_of_not_mem (A H : Finset (Finset V)) (hA : A ⊆ H) {x y : V}
    (h : x ∉ H.biUnion id ∨ y ∉ H.biUnion id) : codegree A x y = 0 := by
  unfold codegree
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro e he ⟨hx, hy⟩
  rcases h with h | h
  · exact h (mem_biUnion.mpr ⟨e, hA he, hx⟩)
  · exact h (mem_biUnion.mpr ⟨e, hA he, hy⟩)

/- ## Existence of a good edge partition -/

/-- **Step 2.** A random edge partition is good with positive probability; an additional bad
event `Bad` of probability at most `πB` can be avoided at the same time. -/
theorem edge_partition_ext {p q : ℕ} (hq : 0 < q) (H : Finset (Finset V))
    (A : Fin p → Finset (Finset V)) (hA : ∀ i, A i ⊆ H) (D₁ C t₃ t₄ : ℝ) (ht₃ : 0 < t₃)
    (ht₄ : 0 < t₄) (hdeg : ∀ i x, (degree (A i) x : ℝ) ≤ D₁)
    (hcod : ∀ i x y, x ≠ y → (codegree (A i) x y : ℝ) ≤ C)
    {ι : Type*} (W : ι → Finset V → ℝ) (K : Finset ι) (η β γ : ℝ) (hη : 0 < η) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hW0 : ∀ k ∈ K, ∀ e ∈ H, 0 ≤ W k e) (hWpos : ∀ k ∈ K, 0 < weight (W k) H)
    (hWmax : ∀ k ∈ K, ∀ e ∈ H, W k e ≤ η * weight (W k) H)
    (hWA : ∀ k ∈ K, ∀ i, weight (W k) (A i) ≤ β * weight (W k) H)
    (Bad : (Finset V → Fin q) → Prop) (πB : ℝ) (hBad : pProb (unif (Finset V) q) Bad ≤ πB)
    (hfail : ((H.biUnion id).card * p * q : ℝ) *
        Real.exp (-(t₃ ^ 2 / (2 * (1 * D₁ / q + 1 * t₃)))) +
      ((H.biUnion id).card ^ 2 * p * q : ℝ) *
        Real.exp (-(t₄ ^ 2 / (2 * (1 * C / q + 1 * t₄)))) +
      (K.card * p * q : ℝ) * Real.exp (-(γ ^ 2 / (2 * η * (β / q + γ)))) + πB < 1) :
    ∃ f : Finset V → Fin q,
      (∀ i j x, (degree (cls A f i j) x : ℝ) ≤ D₁ / q + t₃) ∧
      (∀ i j x y, x ≠ y → (codegree (cls A f i j) x y : ℝ) ≤ C / q + t₄) ∧
      (∀ k ∈ K, ∀ i j, weight (W k) (cls A f i j) ≤ β * weight (W k) H / q +
        γ * weight (W k) H) ∧ ¬ Bad f := by
  classical
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hP := unif_isPMF (ι := Finset V) q hq
  set U := H.biUnion id with hU
  set Sd : Fin p → V → Finset (Finset V) := fun i x => (A i).filter (fun e => x ∈ e)
  set Sc : Fin p → V × V → Finset (Finset V) :=
    fun i xy => (A i).filter (fun e => xy.1 ∈ e ∧ xy.2 ∈ e)
  have hdegS : ∀ i x (j : Fin q) (f : Finset V → Fin q), (degree (cls A f i j) x : ℝ) =
      cyl (Sd i x) (fun _ => 1) (fun e => {e}) j f := by
    intro i x j f
    rw [cyl_single_eq, sum_const, nsmul_eq_mul, mul_one]
    unfold degree cls
    congr 2
    ext e; simp only [Sd, mem_filter]; tauto
  have hcodS : ∀ i x y (j : Fin q) (f : Finset V → Fin q), (codegree (cls A f i j) x y : ℝ) =
      cyl (Sc i (x, y)) (fun _ => 1) (fun e => {e}) j f := by
    intro i x y j f
    rw [cyl_single_eq, sum_const, nsmul_eq_mul, mul_one]
    unfold codegree cls
    congr 2
    ext e; simp only [Sc, mem_filter]; tauto
  have hwS : ∀ k i (j : Fin q) (f : Finset V → Fin q), weight (W k) (cls A f i j) = cyl (A i) (W k) (fun e => {e}) j f := by
    intro k i j f
    rw [cyl_single_eq]; rfl
  set P3 := U ×ˢ ((univ : Finset (Fin p)) ×ˢ (univ : Finset (Fin q)))
  set P4 := (U ×ˢ U).filter (fun xy => xy.1 ≠ xy.2) ×ˢ
    ((univ : Finset (Fin p)) ×ˢ (univ : Finset (Fin q)))
  set P5 := K ×ˢ ((univ : Finset (Fin p)) ×ˢ (univ : Finset (Fin q)))
  set bad3 : (Finset V → Fin q) → Prop := fun f => ∃ a ∈ P3,
    t₃ ≤ cyl (Sd a.2.1 a.1) (fun _ => 1) (fun e => {e}) a.2.2 f -
      pE (unif (Finset V) q) (cyl (Sd a.2.1 a.1) (fun _ => 1) (fun e => {e}) a.2.2)
  set bad4 : (Finset V → Fin q) → Prop := fun f => ∃ a ∈ P4,
    t₄ ≤ cyl (Sc a.2.1 a.1) (fun _ => 1) (fun e => {e}) a.2.2 f -
      pE (unif (Finset V) q) (cyl (Sc a.2.1 a.1) (fun _ => 1) (fun e => {e}) a.2.2)
  set bad5 : (Finset V → Fin q) → Prop := fun f => ∃ a ∈ P5,
    γ * weight (W a.1) H ≤ cyl (A a.2.1) (W a.1) (fun e => {e}) a.2.2 f -
      pE (unif (Finset V) q) (cyl (A a.2.1) (W a.1) (fun e => {e}) a.2.2)
  have h3 : pProb (unif (Finset V) q) bad3 ≤
      (U.card * p * q : ℝ) * Real.exp (-(t₃ ^ 2 / (2 * (1 * D₁ / q + 1 * t₃)))) := by
    refine (pProb_exists_le hP _ _).trans ?_
    refine (sum_le_sum fun a _ => single_tail hq (Sd a.2.1 a.1) (fun _ => 1)
      (fun _ _ => zero_le_one) 1 D₁ one_pos (fun _ _ => le_rfl) ?_ a.2.2 t₃ ht₃).trans
      (le_of_eq ?_)
    · have := hdeg a.2.1 a.1
      unfold degree at this
      simpa [Sd] using this
    · rw [sum_const, card_product, card_product, card_univ, card_univ, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h4 : pProb (unif (Finset V) q) bad4 ≤
      (U.card ^ 2 * p * q : ℝ) * Real.exp (-(t₄ ^ 2 / (2 * (1 * C / q + 1 * t₄)))) := by
    refine (pProb_exists_le hP _ _).trans ?_
    refine (sum_le_sum fun a ha => single_tail hq (Sc a.2.1 a.1) (fun _ => 1)
      (fun _ _ => zero_le_one) 1 C one_pos (fun _ _ => le_rfl) ?_ a.2.2 t₄ ht₄).trans ?_
    · have hne : a.1.1 ≠ a.1.2 := (mem_filter.mp (mem_product.mp ha).1).2
      have := hcod a.2.1 a.1.1 a.1.2 hne
      unfold codegree at this
      simpa [Sc] using this
    · rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [card_product, card_product, card_univ, card_univ, Fintype.card_fin,
        Fintype.card_fin]
      have : ((U ×ˢ U).filter (fun xy => xy.1 ≠ xy.2)).card ≤ U.card ^ 2 := by
        refine (card_filter_le _ _).trans ?_
        rw [card_product, sq]
      push_cast
      have h' : (((U ×ˢ U).filter (fun xy => xy.1 ≠ xy.2)).card : ℝ) ≤ U.card ^ 2 := by
        exact_mod_cast this
      have : (0 : ℝ) ≤ p * q := by positivity
      nlinarith
  have h5 : pProb (unif (Finset V) q) bad5 ≤
      (K.card * p * q : ℝ) * Real.exp (-(γ ^ 2 / (2 * η * (β / q + γ)))) := by
    refine (pProb_exists_le hP _ _).trans ?_
    refine (sum_le_sum (g := fun _ => Real.exp (-(γ ^ 2 / (2 * η * (β / q + γ)))))
      fun a ha => ?_).trans (le_of_eq ?_)
    · have hk := (mem_product.mp ha).1
      set ω := weight (W a.1) H
      have hω := hWpos a.1 hk
      have h := single_tail hq (A a.2.1) (W a.1) (fun e he => hW0 a.1 hk e (hA _ he))
        (η * ω) (β * ω) (by positivity) (fun e he => hWmax a.1 hk e (hA _ he))
        (hWA a.1 hk a.2.1) a.2.2 (γ * ω) (by positivity)
      refine h.trans (le_of_eq ?_)
      have : 0 < β + γ * q := by positivity
      have hω0 : ω ≠ 0 := hω.ne'
      congr 2
      field_simp
    · rw [sum_const, card_product, card_product, card_univ, card_univ, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hall : pProb (unif (Finset V) q) (fun f => bad3 f ∨ bad4 f ∨ bad5 f ∨ Bad f) < 1 := by
    have := pProb_or_le hP bad3 (fun f => bad4 f ∨ bad5 f ∨ Bad f)
    have := pProb_or_le hP bad4 (fun f => bad5 f ∨ Bad f)
    have := pProb_or_le hP bad5 Bad
    linarith
  obtain ⟨f, _, hf⟩ := exists_of_pProb_lt_one hP hall
  simp only [not_or] at hf
  obtain ⟨n3, n4, n5, n6⟩ := hf
  refine ⟨f, fun i j x => ?_, fun i j x y hxy => ?_, fun k hk i j => ?_, n6⟩
  · by_cases hx : x ∈ U
    · have hn : ¬ (t₃ ≤ cyl (Sd i x) (fun _ => 1) (fun e => {e}) j f -
          pE (unif (Finset V) q) (cyl (Sd i x) (fun _ => 1) (fun e => {e}) j)) :=
        fun h => n3 ⟨(x, i, j), by simp [P3, hx], h⟩
      push_neg at hn
      rw [pE_cyl_single hq] at hn
      rw [hdegS]
      have hd := hdeg i x
      have : (∑ e ∈ Sd i x, (fun _ => (1 : ℝ)) e) = degree (A i) x := by
        simp only [sum_const, nsmul_eq_mul, mul_one]; rfl
      rw [this] at hn
      have : (degree (A i) x : ℝ) * (1 / q) ≤ D₁ / q := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hd hqR.le
      linarith
    · rw [degree_eq_zero_of_not_mem_biUnion _ H ((cls_subset A f i j).trans (hA i)) hx]
      have : 0 ≤ D₁ := le_trans (by positivity) (hdeg i x)
      simp only [Nat.cast_zero]
      positivity
  · by_cases hU2 : x ∈ U ∧ y ∈ U
    · have hn : ¬ (t₄ ≤ cyl (Sc i (x, y)) (fun _ => 1) (fun e => {e}) j f -
          pE (unif (Finset V) q) (cyl (Sc i (x, y)) (fun _ => 1) (fun e => {e}) j)) :=
        fun h => n4 ⟨((x, y), i, j), by simp [P4, hU2.1, hU2.2, hxy], h⟩
      push_neg at hn
      rw [pE_cyl_single hq] at hn
      rw [hcodS]
      have hd := hcod i x y hxy
      have : (∑ e ∈ Sc i (x, y), (fun _ => (1 : ℝ)) e) = codegree (A i) x y := by
        simp only [sum_const, nsmul_eq_mul, mul_one]; rfl
      rw [this] at hn
      have : (codegree (A i) x y : ℝ) * (1 / q) ≤ C / q := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hd hqR.le
      linarith
    · rw [not_and_or] at hU2
      rw [codegree_eq_zero_of_not_mem _ H ((cls_subset A f i j).trans (hA i)) hU2]
      have : 0 ≤ C := le_trans (by positivity) (hcod i x y hxy)
      simp only [Nat.cast_zero]
      positivity
  · have hn : ¬ (γ * weight (W k) H ≤ cyl (A i) (W k) (fun e => {e}) j f -
        pE (unif (Finset V) q) (cyl (A i) (W k) (fun e => {e}) j)) :=
      fun h => n5 ⟨(k, i, j), by simp [P5, hk], h⟩
    push_neg at hn
    rw [pE_cyl_single hq] at hn
    rw [hwS]
    have hb := hWA k hk i
    have : (∑ e ∈ A i, W k e) * (1 / q) ≤ β * weight (W k) H / q := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hb hqR.le
    linarith

/-- **Step 2.** A random edge partition is good with positive probability. -/
theorem edge_partition {p q : ℕ} (hq : 0 < q) (H : Finset (Finset V))
    (A : Fin p → Finset (Finset V)) (hA : ∀ i, A i ⊆ H) (D₁ C t₃ t₄ : ℝ) (ht₃ : 0 < t₃)
    (ht₄ : 0 < t₄) (hdeg : ∀ i x, (degree (A i) x : ℝ) ≤ D₁)
    (hcod : ∀ i x y, x ≠ y → (codegree (A i) x y : ℝ) ≤ C)
    {ι : Type*} (W : ι → Finset V → ℝ) (K : Finset ι) (η β γ : ℝ) (hη : 0 < η) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hW0 : ∀ k ∈ K, ∀ e ∈ H, 0 ≤ W k e) (hWpos : ∀ k ∈ K, 0 < weight (W k) H)
    (hWmax : ∀ k ∈ K, ∀ e ∈ H, W k e ≤ η * weight (W k) H)
    (hWA : ∀ k ∈ K, ∀ i, weight (W k) (A i) ≤ β * weight (W k) H)
    (hfail : ((H.biUnion id).card * p * q : ℝ) *
        Real.exp (-(t₃ ^ 2 / (2 * (1 * D₁ / q + 1 * t₃)))) +
      ((H.biUnion id).card ^ 2 * p * q : ℝ) *
        Real.exp (-(t₄ ^ 2 / (2 * (1 * C / q + 1 * t₄)))) +
      (K.card * p * q : ℝ) * Real.exp (-(γ ^ 2 / (2 * η * (β / q + γ)))) < 1) :
    ∃ f : Finset V → Fin q,
      (∀ i j x, (degree (cls A f i j) x : ℝ) ≤ D₁ / q + t₃) ∧
      (∀ i j x y, x ≠ y → (codegree (cls A f i j) x y : ℝ) ≤ C / q + t₄) ∧
      ∀ k ∈ K, ∀ i j, weight (W k) (cls A f i j) ≤ β * weight (W k) H / q +
        γ * weight (W k) H := by
  classical
  obtain ⟨f, h1, h2, h3, -⟩ := edge_partition_ext hq H A hA D₁ C t₃ t₄ ht₃ ht₄ hdeg hcod W K
    η β γ hη hβ hγ hW0 hWpos hWmax hWA (fun _ => False) 0 (by unfold pProb pE; simp) (by linarith)
  exact ⟨f, h1, h2, h3⟩

end Pseudorandom

end FlattenedPS13

/- PseudorandomLib.Thinning -/
section FlattenedPS14
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Thinning a random set of edges to exact marginals

If a random set of edges `M` contains every edge `e ∈ A` with probability at least `x`, then
deleting every edge `e` independently with a suitable probability produces a random subset
`N ⊆ M ∩ A` that contains every edge of `A` with probability exactly `x`.
-/

namespace Pseudorandom

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The marginal probability of an edge. -/
noncomputable def marg (μ : Finset (Finset V) → ℝ) (e : Finset V) : ℝ :=
  ∑ M, μ M * (if e ∈ M then 1 else 0)

/-- **Thinning.** -/
theorem thinning (A : Finset (Finset V)) (μ : Finset (Finset V) → ℝ) (hμ0 : ∀ M, 0 ≤ μ M)
    (hμ1 : ∑ M, μ M = 1) (x : ℝ) (hx0 : 0 ≤ x) (hmarg : ∀ e ∈ A, x ≤ marg μ e) :
    ∃ ν : Finset (Finset V) → ℝ, (∀ N, 0 ≤ ν N) ∧ ∑ N, ν N = 1 ∧
      (∀ N, ν N ≠ 0 → ∃ M, μ M ≠ 0 ∧ N ⊆ M ∧ N ⊆ A) ∧ ∀ e ∈ A, marg ν e = x := by
  classical
  -- keep probabilities
  set s : Finset V → ℝ := fun e => if e ∈ A then x / marg μ e else 0 with hs
  have hs0 : ∀ e, 0 ≤ s e := by
    intro e
    simp only [hs]
    split_ifs with he
    · exact div_nonneg hx0 (hx0.trans (hmarg e he))
    · exact le_rfl
  have hs1 : ∀ e, s e ≤ 1 := by
    intro e
    simp only [hs]
    split_ifs with he
    · rcases (hx0.trans (hmarg e he)).lt_or_eq with hpos | hzero
      · rw [div_le_one hpos]; exact hmarg e he
      · rw [← hzero, div_zero]; norm_num
    · norm_num
  set Pc : Finset V → Bool → ℝ := fun e b => if b then s e else 1 - s e with hPc
  have hP : IsPMF Pc := by
    refine ⟨fun e b => ?_, fun e => ?_⟩
    · simp only [hPc]; split_ifs
      · exact hs0 e
      · linarith [hs1 e]
    · simp [hPc]
  set thin : Finset (Finset V) → (Finset V → Bool) → Finset (Finset V) :=
    fun M c => M.filter (fun e => e ∈ A ∧ c e = true) with hthin
  set ν : Finset (Finset V) → ℝ :=
    fun N => ∑ M, μ M * pE Pc (fun c => if thin M c = N then 1 else 0) with hν
  refine ⟨ν, fun N => ?_, ?_, fun N hN => ?_, fun e he => ?_⟩
  · exact sum_nonneg fun M _ => mul_nonneg (hμ0 M)
      (pE_nonneg hP fun c => by split_ifs <;> norm_num)
  · simp only [hν]
    rw [sum_comm]
    conv_rhs => rw [← hμ1]
    refine sum_congr rfl fun M _ => ?_
    rw [← mul_sum, ← pE_sum]
    have : (fun c => ∑ N, (if thin M c = N then (1 : ℝ) else 0)) = fun _ => 1 := by
      funext c; simp
    rw [this, pE_const hP, mul_one]
  · obtain ⟨M, _, hM⟩ := exists_ne_zero_of_sum_ne_zero hN
    have hμM : μ M ≠ 0 := left_ne_zero_of_mul hM
    have hE := right_ne_zero_of_mul hM
    obtain ⟨c, _, hc⟩ := exists_ne_zero_of_sum_ne_zero hE
    have hc' := right_ne_zero_of_mul hc
    have hNc : thin M c = N := by by_contra h; exact hc' (if_neg h)
    refine ⟨M, hμM, ?_, ?_⟩
    · rw [← hNc]; exact filter_subset _ _
    · rw [← hNc]; intro f hf; exact (mem_filter.mp hf).2.1
  · unfold marg
    simp only [hν]
    simp_rw [sum_mul]
    rw [sum_comm]
    have key : ∀ M, ∑ N, μ M * pE Pc (fun c => if thin M c = N then (1 : ℝ) else 0) *
        (if e ∈ N then 1 else 0) = μ M * ((if e ∈ M then 1 else 0) * s e) := by
      intro M
      simp_rw [mul_assoc]
      rw [← mul_sum]
      congr 1
      have h1 : ∀ N, pE Pc (fun c => if thin M c = N then (1 : ℝ) else 0) *
          (if e ∈ N then 1 else 0) =
          pE Pc (fun c => (if thin M c = N then (1 : ℝ) else 0) * (if e ∈ N then 1 else 0)) := by
        intro N; rw [mul_comm, ← pE_const_mul]; congr 1; funext c; ring
      simp_rw [h1]
      rw [← pE_sum]
      have h2 : (fun c => ∑ N, (if thin M c = N then (1 : ℝ) else 0) *
          (if e ∈ N then 1 else 0)) = fun c => (if e ∈ M then 1 else 0) *
            (if c e = true then 1 else 0) := by
        funext c
        rw [sum_eq_single (thin M c)]
        · simp only [if_true, one_mul, hthin, mem_filter]
          by_cases heM : e ∈ M <;> by_cases hce : c e = true <;> simp [heM, hce, he]
        · intro N _ hN; rw [if_neg (Ne.symm hN), zero_mul]
        · intro h; exact absurd (mem_univ _) h
      rw [h2, pE_const_mul, pE_coord hP e (fun b => if b = true then (1 : ℝ) else 0)]
      simp [hPc]
    simp_rw [key]
    have : ∀ M, μ M * ((if e ∈ M then (1 : ℝ) else 0) * s e) =
        μ M * (if e ∈ M then 1 else 0) * s e := fun M => by ring
    simp_rw [this]
    rw [← sum_mul]
    change marg μ e * s e = x
    simp only [hs, if_pos he]
    rcases (hx0.trans (hmarg e he)).lt_or_eq with hpos | hzero
    · field_simp
    · have hx : x = 0 := le_antisymm (hzero ▸ hmarg e he) hx0
      rw [← hzero, hx]; simp

end Pseudorandom

end FlattenedPS14

/- PseudorandomLib.RandomMatching -/
section FlattenedPS15
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Step 3: combining random matchings of the parts

We are given vertex-disjoint parts `i ∈ [p]`, each split into `q` edge classes `A i j`, and
for each class a random matching `N ⊆ A i j` that contains every edge of `A i j` with
probability exactly `x`. For every part independently we pick a uniformly random class `j`
and a random matching of that class. The union `M` is a matching, every edge of every class
is in `M` with probability `x / q`, and the weight of `M` is concentrated by the
bounded-differences inequality (one coordinate per part).
-/

namespace Pseudorandom

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- `ω(N ∩ A)` as a sum over `A`. -/
theorem weight_inter_eq (w : Finset V → ℝ) (N A : Finset (Finset V)) :
    weight w (N ∩ A) = ∑ e ∈ A, w e * (if e ∈ N then 1 else 0) := by
  classical
  unfold weight
  rw [inter_comm, ← filter_mem_eq_inter, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

/-- Expected weight of `N ∩ A` for a random `N` with exact marginals on `A`. -/
theorem sum_weight_inter (w : Finset V → ℝ) (A : Finset (Finset V))
    (ν : Finset (Finset V) → ℝ) (x : ℝ) (hmarg : ∀ e ∈ A, marg ν e = x) :
    ∑ N, ν N * weight w (N ∩ A) = x * weight w A := by
  simp_rw [weight_inter_eq, mul_sum]
  rw [sum_comm, weight, mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [← hmarg e he, marg, sum_mul]
  exact sum_congr rfl fun N _ => by ring

/-- **Step 3.** -/
theorem random_matching {p q : ℕ} (hq : 0 < q) (H : Finset (Finset V))
    (hne : ∀ e ∈ H, e.Nonempty)
    (A : Fin p → Fin q → Finset (Finset V)) (hAH : ∀ i j, A i j ⊆ H)
    (hdisj : ∀ i i', i ≠ i' → ∀ j j', ∀ e ∈ A i j, ∀ f ∈ A i' j', Disjoint e f)
    (ν : Fin p → Fin q → Finset (Finset V) → ℝ) (hν0 : ∀ i j N, 0 ≤ ν i j N)
    (hν1 : ∀ i j, ∑ N, ν i j N = 1)
    (hνsupp : ∀ i j N, ν i j N ≠ 0 → IsMatching N ∧ N ⊆ A i j)
    (x : ℝ) (hνmarg : ∀ i j, ∀ e ∈ A i j, marg (ν i j) e = x)
    {ι : Type*} (W : ι → Finset V → ℝ) (K : Finset ι) (hW0 : ∀ k ∈ K, ∀ e ∈ H, 0 ≤ W k e)
    (c t : ι → ℝ) (hc : ∀ k ∈ K, 0 < c k) (ht : ∀ k ∈ K, 0 < t k)
    (hcb : ∀ k ∈ K, ∀ i j, weight (W k) (A i j) ≤ c k)
    (hfail : ∑ k ∈ K, 2 * Real.exp (-(t k ^ 2 / (2 * (p * c k ^ 2 + c k * t k)))) < 1) :
    ∃ M ⊆ H, IsMatching M ∧ ∀ k ∈ K,
      |weight (W k) M - x / q * ∑ i, ∑ j, weight (W k) (A i j)| < t k := by
  classical
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  -- the product space
  set P : Fin p → Fin q × Finset (Finset V) → ℝ := fun i a => ν i a.1 a.2 / q with hPdef
  have hP : IsPMF P := by
    refine ⟨fun i a => div_nonneg (hν0 _ _ _) hqR.le, fun i => ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [hPdef]
    simp_rw [← sum_div, hν1]
    simp [hqR.ne']
  set g : ι → Fin p → Fin q × Finset (Finset V) → ℝ :=
    fun k i a => weight (W k) (a.2 ∩ A i a.1) with hgdef
  set F : ι → (Fin p → Fin q × Finset (Finset V)) → ℝ := fun k ω => ∑ i, g k i (ω i)
    with hFdef
  set Mω : (Fin p → Fin q × Finset (Finset V)) → Finset (Finset V) :=
    fun ω => univ.biUnion (fun i => (ω i).2 ∩ A i (ω i).1) with hMdef
  -- basic facts
  have hg0 : ∀ k ∈ K, ∀ i a, 0 ≤ g k i a := fun k hk i a =>
    sum_nonneg fun e he => hW0 k hk e (hAH _ _ (mem_inter.mp he).2)
  have hgc : ∀ k ∈ K, ∀ i a, g k i a ≤ c k := by
    intro k hk i a
    refine le_trans ?_ (hcb k hk i a.1)
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right
      fun e he _ => hW0 k hk e (hAH _ _ he)
  have hEF : ∀ k, pE P (F k) = x / q * ∑ i, ∑ j, weight (W k) (A i j) := by
    intro k
    simp only [hFdef]
    rw [pE_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [pE_coord hP i (g k i), Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [hPdef, hgdef]
    have := sum_weight_inter (W k) (A i j) (ν i j) x (hνmarg i j)
    have e2 : ∑ N, ν i j N / q * weight (W k) (N ∩ A i j) =
        (∑ N, ν i j N * weight (W k) (N ∩ A i j)) / q := by
      rw [sum_div]; exact sum_congr rfl fun N _ => by ring
    rw [e2, this]; ring
  have hgap : ∀ k ∈ K, CoordGap (F k) (fun _ => c k) := by
    intro k hk i ω a b
    simp only [hFdef]
    rw [← sum_sub_distrib, sum_eq_single i]
    · simp only [Function.update_self]
      have h1 := hg0 k hk i a; have h2 := hg0 k hk i b
      have h3 := hgc k hk i a; have h4 := hgc k hk i b
      rw [abs_le]; constructor <;> linarith
    · intro i' _ hi'
      simp [Function.update_of_ne hi']
    · intro h; exact absurd (mem_univ i) h
  have hrare : ∀ k, CoordRare (F k) (fun _ => (univ : Finset (Fin q × Finset (Finset V)))) :=
    fun k i ω a b ha _ => absurd (mem_univ a) ha
  have hq1 : ∀ i, ∑ a ∈ (univ : Finset (Fin q × Finset (Finset V))), P i a ≤ 1 :=
    fun i => le_of_eq (hP.2 i)
  have htail : ∀ k ∈ K, pProb P (fun ω => t k ≤ F k ω - pE P (F k)) +
      pProb P (fun ω => t k ≤ pE P (F k) - F k ω) ≤
        2 * Real.exp (-(t k ^ 2 / (2 * (p * c k ^ 2 + c k * t k)))) := by
    intro k hk
    have hsum : (∑ _i : Fin p, (1 : ℝ) * c k ^ 2) = p * c k ^ 2 := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]
    have h1 := pE_upper_tail P hP (F k) (fun _ => c k) (fun _ => 1) _ (c k) (hc k hk)
      (fun _ => ⟨(hc k hk).le, le_rfl⟩) (hgap k hk) (hrare k) hq1 (t k) (ht k hk)
    have h2 := pE_lower_tail P hP (F k) (fun _ => c k) (fun _ => 1) _ (c k) (hc k hk)
      (fun _ => ⟨(hc k hk).le, le_rfl⟩) (hgap k hk) (hrare k) hq1 (t k) (ht k hk)
    rw [hsum] at h1 h2
    linarith
  set bad : (Fin p → Fin q × Finset (Finset V)) → Prop := fun ω =>
    ∃ k ∈ K, t k ≤ F k ω - pE P (F k) ∨ t k ≤ pE P (F k) - F k ω
  have hbad : pProb P bad < 1 := by
    refine lt_of_le_of_lt ((pProb_exists_le hP K _).trans ?_) hfail
    exact sum_le_sum fun k hk => (pProb_or_le hP _ _).trans (htail k hk)
  obtain ⟨ω, hω, hgood⟩ := exists_of_pProb_lt_one hP hbad
  -- the outcome has positive weight in every coordinate
  have hpos : ∀ i, ν i (ω i).1 (ω i).2 ≠ 0 := by
    intro i h
    have : pw P ω = 0 := by
      unfold pw
      exact prod_eq_zero (mem_univ i) (by simp [hPdef, h])
    linarith
  have hsupp : ∀ i, IsMatching (ω i).2 ∧ (ω i).2 ⊆ A i (ω i).1 := fun i =>
    hνsupp i _ _ (hpos i)
  have hpd : ((univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint
      (fun i => (ω i).2 ∩ A i (ω i).1) := by
    intro i _ i' _ hii'
    rw [Function.onFun, Finset.disjoint_left]
    intro e he he'
    have h1 := (mem_inter.mp he).2
    have h2 := (mem_inter.mp he').2
    have := hdisj i i' hii' _ _ e h1 e h2
    rw [disjoint_self_iff_empty] at this
    exact (hne e (hAH _ _ h1)).ne_empty this
  have hweight : ∀ k, weight (W k) (Mω ω) = F k ω := by
    intro k
    simp only [hMdef, hFdef, hgdef, weight]
    rw [sum_biUnion hpd]
  refine ⟨Mω ω, ?_, ?_, fun k hk => ?_⟩
  · intro e he
    simp only [hMdef, mem_biUnion] at he
    obtain ⟨i, _, hi⟩ := he
    exact hAH _ _ (mem_inter.mp hi).2
  · intro e he f hf hef
    simp only [hMdef, mem_biUnion] at he hf
    obtain ⟨i, _, hi⟩ := he
    obtain ⟨i', _, hi'⟩ := hf
    by_cases hii : i = i'
    · subst hii
      exact (hsupp i).1 e (mem_inter.mp hi).1 f (mem_inter.mp hi').1 hef
    · exact hdisj i i' hii _ _ e (mem_inter.mp hi).2 f (mem_inter.mp hi').2
  · rw [hweight, ← hEF k, abs_sub_lt_iff]
    have h1 : ¬ (t k ≤ F k ω - pE P (F k)) := fun h => hgood ⟨k, hk, Or.inl h⟩
    have h2 : ¬ (t k ≤ pE P (F k) - F k ω) := fun h => hgood ⟨k, hk, Or.inr h⟩
    push_neg at h1 h2
    exact ⟨h1, h2⟩

end Pseudorandom

end FlattenedPS15

/- PseudorandomLib.Numerics12 -/
section FlattenedPS16
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Numerical estimates for the proof of Theorem 1.2

Each lemma bounds one of the exponents appearing in the failure probabilities of Steps 1–3
from below by `Δ^ε / 64`.
-/

namespace Pseudorandom

theorem rpow_sq' {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) : (Δ ^ x) ^ 2 = Δ ^ (2 * x) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ.le]; norm_num; ring_nf

/-- Degrees in Step 1. -/
theorem e2_bound {Δ ε δ ξ C P p X : ℝ} (r : ℕ) (hΔ : 0 < Δ) (hξ : ξ = Δ ^ (-(2 * ε)))
    (hξ1 : ξ ≤ 1) (hC : C = Δ ^ (1 - δ)) (hp1 : 1 ≤ p) (hP1 : 1 ≤ P)
    (hPX : P ^ 2 ≤ X ^ (2 * r))
    (h5 : 128 * (r + 1) * X ^ (2 * r) * Δ ^ ε ≤ Δ ^ (δ - 4 * ε)) :
    Δ ^ ε / 64 ≤ ξ ^ 2 * Δ / (2 * C * (r * P ^ 2 / p + ξ * P)) := by
  have hξ0 : 0 < ξ := by rw [hξ]; exact Real.rpow_pos_of_pos hΔ _
  have hC0 : 0 < C := by rw [hC]; exact Real.rpow_pos_of_pos hΔ _
  have hid : ξ ^ 2 * Δ / C = Δ ^ (δ - 4 * ε) := by
    rw [hξ, hC, rpow_sq' hΔ, div_eq_iff (Real.rpow_pos_of_pos hΔ _).ne',
      ← Real.rpow_add_one hΔ.ne', ← Real.rpow_add hΔ]; ring_nf
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hden : r * P ^ 2 / p + ξ * P ≤ (r + 1) * X ^ (2 * r) := by
    have h1 : r * P ^ 2 / p ≤ r * P ^ 2 := div_le_self (by positivity) hp1
    have h2 : ξ * P ≤ P ^ 2 := by nlinarith
    nlinarith
  have hpos : 0 < r * P ^ 2 / p + ξ * P := by positivity
  have hX : 0 < X ^ (2 * r) := lt_of_lt_of_le (by positivity) hPX
  have hεp : 0 < Δ ^ ε := Real.rpow_pos_of_pos hΔ _
  calc Δ ^ ε / 64 ≤ 64 * Δ ^ ε := by linarith
    _ = 128 * (r + 1) * X ^ (2 * r) * Δ ^ ε / (2 * ((r + 1) * X ^ (2 * r))) := by
        field_simp; ring
    _ ≤ Δ ^ (δ - 4 * ε) / (2 * ((r + 1) * X ^ (2 * r))) := by gcongr
    _ ≤ Δ ^ (δ - 4 * ε) / (2 * (r * P ^ 2 / p + ξ * P)) := by
        gcongr
    _ = ξ ^ 2 * Δ / (2 * C * (r * P ^ 2 / p + ξ * P)) := by
        rw [← hid]; field_simp

/-- Weights in Step 1. -/
theorem e1_bound {Δ ε δ ξ η p X : ℝ} (r : ℕ) (hΔ : 0 < Δ) (hξ : ξ = Δ ^ (-(2 * ε)))
    (hξ1 : ξ ≤ 1) (hη : η = Δ ^ (-(1 + δ))) (hp1 : 1 ≤ p)
    (hpX : (p ^ r) ^ 2 ≤ X ^ (2 * r))
    (h5 : 128 * (r + 1) * X ^ (2 * r) * Δ ^ ε ≤ Δ ^ (δ - 4 * ε)) :
    Δ ^ ε / 64 ≤ ξ ^ 2 / (2 * Δ * η * (r * (p ^ r) ^ 2 / p + ξ * p ^ r)) := by
  have hξ0 : 0 < ξ := by rw [hξ]; exact Real.rpow_pos_of_pos hΔ _
  have hη0 : 0 < η := by rw [hη]; exact Real.rpow_pos_of_pos hΔ _
  have hid : ξ ^ 2 / (Δ * η) = Δ ^ (δ - 4 * ε) := by
    rw [hξ, hη, rpow_sq' hΔ, div_eq_iff (by positivity), mul_comm Δ,
      ← Real.rpow_add_one hΔ.ne', ← Real.rpow_add hΔ]; ring_nf
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hpr : 1 ≤ p ^ r := one_le_pow₀ hp1
  have hden : r * (p ^ r) ^ 2 / p + ξ * p ^ r ≤ (r + 1) * X ^ (2 * r) := by
    have h1 : r * (p ^ r) ^ 2 / p ≤ r * (p ^ r) ^ 2 := div_le_self (by positivity) hp1
    have h2 : ξ * p ^ r ≤ (p ^ r) ^ 2 := by nlinarith
    nlinarith
  have hpos : 0 < r * (p ^ r) ^ 2 / p + ξ * p ^ r := by positivity
  have hX : 0 < X ^ (2 * r) := lt_of_lt_of_le (by positivity) hpX
  have hεp : 0 < Δ ^ ε := Real.rpow_pos_of_pos hΔ _
  calc Δ ^ ε / 64 ≤ 64 * Δ ^ ε := by linarith
    _ = 128 * (r + 1) * X ^ (2 * r) * Δ ^ ε / (2 * ((r + 1) * X ^ (2 * r))) := by
        field_simp; ring
    _ ≤ Δ ^ (δ - 4 * ε) / (2 * ((r + 1) * X ^ (2 * r))) := by gcongr
    _ ≤ Δ ^ (δ - 4 * ε) / (2 * (r * (p ^ r) ^ 2 / p + ξ * p ^ r)) := by
        gcongr
    _ = ξ ^ 2 / (2 * Δ * η * (r * (p ^ r) ^ 2 / p + ξ * p ^ r)) := by
        rw [← hid]; field_simp

/-- Degrees in Step 2. -/
theorem e3_bound {Δ ε a ξ m : ℝ} (hΔ : 1 ≤ Δ) (hξ : ξ = Δ ^ (-(2 * ε)))
    (hξ1 : ξ ≤ 1 / 2) (hm : Δ ^ a / 2 ≤ m) (ha : 5 * ε ≤ a) :
    Δ ^ ε / 64 ≤ (ξ * m) ^ 2 / (2 * (1 * ((1 + ξ) * m) + 1 * (ξ * m))) := by
  have hΔ0 : 0 < Δ := by linarith
  have hξ0 : 0 < ξ := by rw [hξ]; exact Real.rpow_pos_of_pos hΔ0 _
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have heq : (ξ * m) ^ 2 / (2 * (1 * ((1 + ξ) * m) + 1 * (ξ * m))) =
      ξ ^ 2 * m / (2 * (1 + 2 * ξ)) := by
    field_simp; ring
  rw [heq]
  have hid : ξ ^ 2 * Δ ^ a = Δ ^ (a - 4 * ε) := by
    rw [hξ, rpow_sq' hΔ0, ← Real.rpow_add hΔ0]; ring_nf
  have hpow : Δ ^ ε ≤ Δ ^ (a - 4 * ε) := Real.rpow_le_rpow_of_exponent_le hΔ (by linarith)
  have h1 : ξ ^ 2 * (Δ ^ a / 2) ≤ ξ ^ 2 * m := by gcongr
  rw [le_div_iff₀ (by positivity)]
  have h2 : 2 * (1 + 2 * ξ) ≤ 4 := by linarith
  have : 0 ≤ ξ ^ 2 * m := by positivity
  nlinarith

/-- Codegrees in Step 2. -/
theorem e4_bound {Δ ε c t : ℝ} (hΔ : 0 < Δ) (ht : t = Δ ^ ε / 2) (hc0 : 0 ≤ c) (hct : c ≤ t) :
    Δ ^ ε / 64 ≤ t ^ 2 / (2 * (1 * c + 1 * t)) := by
  have ht0 : 0 < t := by rw [ht]; have := Real.rpow_pos_of_pos hΔ ε; positivity
  rw [le_div_iff₀ (by positivity)]
  have : Δ ^ ε = 2 * t := by rw [ht]; ring
  rw [this]
  nlinarith

/-- Weights in Step 2. -/
theorem e5_bound {Δ ε ξ η β γ q pr : ℝ} (hΔ : 0 < Δ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1 / 2)
    (hη : 0 < η) (hq : 0 < q) (hpr : 0 < pr) (hβ : β = (1 + ξ) / pr) (hγ : γ = 1 / (2 * q * pr))
    (hηqp : η * (q * pr) ≤ 4 * Δ ^ (-ε)) :
    Δ ^ ε / 64 ≤ γ ^ 2 / (2 * η * (β / q + γ)) := by
  have hu : β / q + γ ≤ 2 / (q * pr) := by
    have : β / q + γ = (3 + 2 * ξ) / (2 * (q * pr)) := by rw [hβ, hγ]; field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hq hpr]
  have hu0 : 0 < β / q + γ := by rw [hβ, hγ]; positivity
  have hneg : Δ ^ (-ε) = 1 / Δ ^ ε := by rw [Real.rpow_neg hΔ.le, one_div]
  have hεp : 0 < Δ ^ ε := Real.rpow_pos_of_pos hΔ _
  rw [hneg] at hηqp
  have hkey : η * (q * pr) * Δ ^ ε ≤ 4 := by
    calc η * (q * pr) * Δ ^ ε ≤ 4 * (1 / Δ ^ ε) * Δ ^ ε :=
          mul_le_mul_of_nonneg_right hηqp hεp.le
      _ = 4 := by field_simp
  rw [le_div_iff₀ (by positivity)]
  calc Δ ^ ε / 64 * (2 * η * (β / q + γ)) ≤ Δ ^ ε / 64 * (2 * η * (2 / (q * pr))) := by
        gcongr
    _ = (η * (q * pr) * Δ ^ ε) / (16 * (q * pr) ^ 2) := by field_simp; ring
    _ ≤ 4 / (16 * (q * pr) ^ 2) := by gcongr
    _ = γ ^ 2 := by rw [hγ]; field_simp; ring

/-- Concentration in Step 3. -/
theorem e6_bound {Δ ε a b ξ β γ q p P ω Y : ℝ} (r : ℕ) (hΔ : 1 ≤ Δ) (hξ0 : 0 ≤ ξ)
    (hξ1 : ξ ≤ 1 / 2) (hε : 0 ≤ ε) (ha : 0 ≤ a) (hq : 0 < q) (hp : Δ ^ b ≤ p) (hP : 0 < P) (hY : Y = Δ ^ (1 - a))
    (hqP : Y ≤ q * P) (hpr : p ^ r = p * P) (hβ : β = (1 + ξ) / p ^ r)
    (hγ : γ = 1 / (2 * q * p ^ r)) (hb : b = 2 * a + 3 * ε) (hω : 0 < ω) :
    Δ ^ ε / 64 ≤ (Δ ^ (-ε) * ω / (2 * Δ)) ^ 2 /
      (2 * (p * ((β / q + γ) * ω) ^ 2 + (β / q + γ) * ω * (Δ ^ (-ε) * ω / (2 * Δ)))) := by
  have hΔ0 : 0 < Δ := by linarith
  have hp0 : 0 < p := lt_of_lt_of_le (Real.rpow_pos_of_pos hΔ0 _) hp
  have hY0 : 0 < Y := by rw [hY]; exact Real.rpow_pos_of_pos hΔ0 _
  set s := Δ ^ (-ε) / (2 * Δ) with hs
  have hs0 : 0 < s := by positivity
  set u := β / q + γ with hudef
  have hu0 : 0 < u := by rw [hudef, hβ, hγ]; positivity
  have hpr0 : 0 < p ^ r := by positivity
  have hu : u ≤ 2 / (q * (p * P)) := by
    have : u = (3 + 2 * ξ) / (2 * (q * (p * P))) := by
      rw [hudef, hβ, hγ, hpr]; field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < q * (p * P) := by positivity
    nlinarith
  -- reduce to `ω`-free statement
  have hred : (Δ ^ (-ε) * ω / (2 * Δ)) ^ 2 /
      (2 * (p * (u * ω) ^ 2 + u * ω * (Δ ^ (-ε) * ω / (2 * Δ)))) =
      s ^ 2 / (2 * (p * u ^ 2 + u * s)) := by
    have hsω : Δ ^ (-ε) * ω / (2 * Δ) = s * ω := by rw [hs]; ring
    rw [hsω, show (s * ω) ^ 2 = s ^ 2 * ω ^ 2 by ring,
      show 2 * (p * (u * ω) ^ 2 + u * ω * (s * ω)) = 2 * (p * u ^ 2 + u * s) * ω ^ 2 by ring,
      mul_div_mul_right _ _ (by positivity)]
  rw [hred]
  -- the key powers
  have hsY_eq : s * Y = Δ ^ (-ε - a) / 2 := by
    have e : Δ ^ (-ε) * Δ ^ (1 - a) = Δ ^ (-ε - a) * Δ := by
      rw [← Real.rpow_add hΔ0, ← Real.rpow_add_one hΔ0.ne']; ring_nf
    rw [hs, hY, div_mul_eq_mul_div, e]
    field_simp
  have hsY : s * Y ≤ 1 / 2 := by
    rw [hsY_eq]
    have : Δ ^ (-ε - a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hΔ (by linarith)
    linarith
  have hB : s ^ 2 * (Y ^ 2 * Δ ^ b) = Δ ^ ε / 4 := by
    have : s ^ 2 * (Y ^ 2 * Δ ^ b) = (s * Y) ^ 2 * Δ ^ b := by ring
    rw [this, hsY_eq, div_pow, rpow_sq' hΔ0, div_mul_eq_mul_div, ← Real.rpow_add hΔ0, hb]
    ring_nf
  set w := u * (q * (p * P)) with hw
  have hw2 : w ≤ 2 := by
    rw [hw]; rwa [le_div_iff₀ (by positivity)] at hu
  have hw0 : 0 ≤ w := by positivity
  have hZ : Y ^ 2 * Δ ^ b ≤ (q * P) ^ 2 * p := by
    have h1 : Y ^ 2 ≤ (q * P) ^ 2 := by gcongr
    have : 0 ≤ Δ ^ b := (Real.rpow_pos_of_pos hΔ0 _).le
    calc Y ^ 2 * Δ ^ b ≤ (q * P) ^ 2 * Δ ^ b := by gcongr
      _ ≤ (q * P) ^ 2 * p := by gcongr
  have hA : (p * u ^ 2 + u * s) * (Y ^ 2 * Δ ^ b) ≤ 5 := by
    have h1 : p * u ^ 2 * (Y ^ 2 * Δ ^ b) ≤ w ^ 2 := by
      calc p * u ^ 2 * (Y ^ 2 * Δ ^ b) ≤ p * u ^ 2 * ((q * P) ^ 2 * p) := by gcongr
        _ = w ^ 2 := by rw [hw]; ring
    have h2 : u * s * (Y ^ 2 * Δ ^ b) ≤ w * (s * Y) := by
      have : Y * Δ ^ b ≤ (q * P) * p := by
        have : 0 ≤ Δ ^ b := (Real.rpow_pos_of_pos hΔ0 _).le
        calc Y * Δ ^ b ≤ (q * P) * Δ ^ b := by gcongr
          _ ≤ (q * P) * p := by gcongr
      calc u * s * (Y ^ 2 * Δ ^ b) = u * s * Y * (Y * Δ ^ b) := by ring
        _ ≤ u * s * Y * ((q * P) * p) := by gcongr
        _ = w * (s * Y) := by rw [hw]; ring
    have h3 : w * (s * Y) ≤ 2 * (1 / 2) := by
      apply mul_le_mul hw2 hsY (by positivity) (by norm_num)
    have hw4 : w ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hw0 hw2 2
    have : (p * u ^ 2 + u * s) * (Y ^ 2 * Δ ^ b) =
        p * u ^ 2 * (Y ^ 2 * Δ ^ b) + u * s * (Y ^ 2 * Δ ^ b) := by ring
    linarith
  have hZ0 : 0 < Y ^ 2 * Δ ^ b := by
    have := Real.rpow_pos_of_pos hΔ0 b; positivity
  have hεp : 0 < Δ ^ ε := Real.rpow_pos_of_pos hΔ0 _
  have hden0 : 0 < 2 * (p * u ^ 2 + u * s) := by positivity
  rw [le_div_iff₀ hden0]
  refine le_of_mul_le_mul_right ?_ hZ0
  rw [hB]
  have := mul_le_mul_of_nonneg_left hA (show 0 ≤ Δ ^ ε / 32 by positivity)
  calc Δ ^ ε / 64 * (2 * (p * u ^ 2 + u * s)) * (Y ^ 2 * Δ ^ b) =
        Δ ^ ε / 32 * ((p * u ^ 2 + u * s) * (Y ^ 2 * Δ ^ b)) := by ring
    _ ≤ Δ ^ ε / 32 * 5 := this
    _ ≤ Δ ^ ε / 4 := by linarith

end Pseudorandom

end FlattenedPS16

/- PseudorandomLib.Assembly12 -/
section FlattenedPS17
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Assembling the proof of Theorem 1.2

`core_1_2` carries out Steps 1–3 for a fixed (large) `Δ` satisfying the numerical conditions
collected in `Facts12`. The nibble theorem enters as the hypothesis `hnib`.
-/

namespace Pseudorandom

open Finset

/-- The numerical conditions on `Δ`. -/
structure Facts12 (r : ℕ) (δ ε a b ρ κ σ D₀ D : ℝ) : Prop where
  h1 : 2 ≤ D
  h2 : (2 * D ^ b) ^ (r - 1) ≤ D ^ (1 - a)
  h3 : 2 * (2 * D ^ b) ^ (r - 1) * D ^ (a - δ) ≤ D ^ ε
  h4 : D ^ (-(2 * ε)) ≤ 1 / 2
  h5 : 128 * (r + 1) * (2 * D ^ b) ^ (2 * r) * D ^ ε ≤ D ^ (δ - 4 * ε)
  h6 : 64 * r ^ 2 * D ^ 2 * Real.exp (2 * D ^ (ε ^ 2) - D ^ ε / 64) < 1
  h7 : D₀ ≤ D ^ a / 2
  h8 : D ^ ε ≤ (D ^ a / 2) ^ κ
  h9 : D ^ (ε ^ 2) ≤ (D ^ a / 2) ^ σ
  h10 : (D ^ a / 2) ^ (-ρ) + 4 * D ^ (-(2 * ε)) ≤ D ^ (-ε) / 2
  h11 : 1 ≤ D ^ a / 2

theorem num_aux1 {r Δ e : ℝ} (hr : 2 ≤ r) (hΔ : 1 ≤ Δ) (he : 1 ≤ e) :
    (r * e + 2 * e) * (2 * Δ) ≤ 64 * r ^ 2 * Δ ^ 2 * (e * e) := by
  have h1 : r * e + 2 * e ≤ 2 * r * e := by nlinarith
  have h2 : e ≤ e * e := by nlinarith
  have h3 : Δ ≤ Δ ^ 2 := by nlinarith
  have h4 : r ≤ r ^ 2 := by nlinarith
  calc (r * e + 2 * e) * (2 * Δ) ≤ 2 * r * e * (2 * Δ) := by gcongr
    _ = 4 * (r * (e * Δ)) := by ring
    _ ≤ 64 * (r ^ 2 * ((e * e) * Δ ^ 2)) := by
        have : r * (e * Δ) ≤ r ^ 2 * ((e * e) * Δ ^ 2) :=
          mul_le_mul h4 (mul_le_mul h2 h3 (by linarith) (by nlinarith)) (by nlinarith)
            (by nlinarith)
        have : 0 ≤ r * (e * Δ) := mul_nonneg (by linarith) (by nlinarith)
        linarith
    _ = 64 * r ^ 2 * Δ ^ 2 * (e * e) := by ring

theorem num_aux2 {r Δ e : ℝ} (hr : 2 ≤ r) (hΔ : 1 ≤ Δ) (he : 1 ≤ e) :
    r * e * (2 * Δ) * (2 * Δ) + (r * e) ^ 2 * (2 * Δ) * (2 * Δ) + e * (2 * Δ) * (2 * Δ) ≤
      64 * r ^ 2 * Δ ^ 2 * (e * e) := by
  have h2 : e ≤ e * e := by nlinarith
  have h4 : r ≤ r ^ 2 := by nlinarith
  have h5 : r * e ≤ r ^ 2 * (e * e) := mul_le_mul h4 h2 (by linarith) (by nlinarith)
  have h6 : e ≤ r ^ 2 * (e * e) := by nlinarith
  have hΔ2 : 0 ≤ Δ ^ 2 := by positivity
  have : r * e * (2 * Δ) * (2 * Δ) + (r * e) ^ 2 * (2 * Δ) * (2 * Δ) + e * (2 * Δ) * (2 * Δ) =
      4 * Δ ^ 2 * (r * e + r ^ 2 * (e * e) + e) := by ring
  rw [this]
  have : r * e + r ^ 2 * (e * e) + e ≤ 3 * (r ^ 2 * (e * e)) := by linarith
  nlinarith

theorem num_aux3 {r Δ e : ℝ} (hr : 2 ≤ r) (hΔ : 1 ≤ Δ) (he : 1 ≤ e) :
    2 * e ≤ 64 * r ^ 2 * Δ ^ 2 * (e * e) := by
  have h2 : e ≤ e * e := by nlinarith
  have h1 : 1 ≤ r ^ 2 * Δ ^ 2 := by
    have hr1 : 1 ≤ r ^ 2 := by nlinarith
    have hD1 : 1 ≤ Δ ^ 2 := by nlinarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ r ^ 2 * Δ ^ 2 := mul_le_mul hr1 hD1 zero_le_one (by linarith)
  have h3 : e * e ≤ r ^ 2 * Δ ^ 2 * (e * e) := le_mul_of_one_le_left (by nlinarith) h1
  calc 2 * e ≤ 64 * (e * e) := by linarith
    _ ≤ 64 * (r ^ 2 * Δ ^ 2 * (e * e)) := by linarith
    _ = 64 * r ^ 2 * Δ ^ 2 * (e * e) := by ring

/-- The final comparison of expectations. -/
theorem final_estimate {ω wM S P Δ ξ ν Dt q x₀ e : ℝ} (hω : 0 < ω) (hΔ : 0 < Δ) (hξ0 : 0 ≤ ξ)
    (hξ1 : ξ ≤ 1 / 2) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hP : 0 < P) (hq : 0 < q) (hDt : 0 < Dt)
    (hDtq : q * Dt = (1 + 2 * ξ) * Δ / P) (hx₀ : x₀ = (1 - ν) / Dt)
    (hS : |S - ω / P| ≤ ξ * (ω / P)) (hM : |wM - x₀ / q * S| < e * ω / (2 * Δ))
    (hsmall : ν + 4 * ξ ≤ e / 2) :
    |wM - ω / Δ| ≤ e * (ω / Δ) := by
  have hE : x₀ / q * S = (1 - ν) * (S * P) / ((1 + 2 * ξ) * Δ) := by
    have : Dt = (1 + 2 * ξ) * Δ / P / q := by rw [← hDtq]; field_simp
    rw [hx₀, this]; field_simp
  rw [abs_le] at hS
  have hZ1 : (1 - ξ) * ω ≤ S * P := by
    have := mul_le_mul_of_nonneg_right hS.1 hP.le
    have e1 : (ω / P - ξ * (ω / P)) * P = (1 - ξ) * ω := by field_simp
    nlinarith [this]
  have hZ2 : S * P ≤ (1 + ξ) * ω := by
    have := mul_le_mul_of_nonneg_right hS.2 hP.le
    have e1 : (ω / P + ξ * (ω / P)) * P = (1 + ξ) * ω := by field_simp
    nlinarith [this]
  have hden : 0 < (1 + 2 * ξ) * Δ := by positivity
  have hup : x₀ / q * S ≤ ω / Δ := by
    rw [hE, div_le_div_iff₀ hden hΔ]
    have h1 : (1 - ν) * (S * P) ≤ 1 * ((1 + ξ) * ω) := by
      apply mul_le_mul (by linarith) hZ2 _ zero_le_one
      nlinarith
    nlinarith
  have hlo : (1 - ν - 3 * ξ) * (ω / Δ) ≤ x₀ / q * S := by
    rw [hE, mul_div_assoc', div_le_div_iff₀ hΔ hden]
    have h1 : (1 - ν) * ((1 - ξ) * ω) ≤ (1 - ν) * (S * P) :=
      mul_le_mul_of_nonneg_left hZ1 (by linarith)
    have h2 : (1 - ν - 3 * ξ) * (1 + 2 * ξ) ≤ (1 - ν) * (1 - ξ) := by nlinarith
    have hωΔ : 0 < ω * Δ := by positivity
    nlinarith
  rw [abs_lt] at hM
  rw [abs_le]
  have hωΔ : 0 < ω / Δ := by positivity
  have hsplit : e * ω / (2 * Δ) = e / 2 * (ω / Δ) := by ring
  rw [hsplit] at hM
  constructor
  · nlinarith
  · nlinarith

set_option maxHeartbeats 4000000 in
/-- Steps 1–3 of the proof of Theorem 1.2 for a fixed `Δ`. -/
theorem core_1_2 (r : ℕ) (hr : 2 ≤ r) (δ ε a b ρ κ σ D₀ : ℝ) (hε : 0 < ε) (ha0 : 0 < a)
    (hb : b = 2 * a + 3 * ε) (hb1 : b ≤ 1) (ha5 : 5 * ε ≤ a)
    (hδa : a + 4 * ε ≤ δ) (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ) (hσ : 0 ≤ σ)
    (hnib : ∀ D : ℝ, D₀ ≤ D → ∀ (V : Type) [Fintype V] [DecidableEq V]
      (H : Finset (Finset V)), IsUniform H r → (∀ v, (degree H v : ℝ) ≤ D) →
      (∀ u w, u ≠ w → (codegree H u w : ℝ) ≤ D ^ κ) → (H.card : ℝ) ≤ Real.exp (D ^ σ) →
      ∃ μ : Finset (Finset V) → ℝ, (∀ M, 0 ≤ μ M) ∧ ∑ M, μ M = 1 ∧
        (∀ M, μ M ≠ 0 → IsMatching M ∧ M ⊆ H) ∧
        ∀ e ∈ H, (1 - D ^ (-ρ)) / D ≤ ∑ M, μ M * (if e ∈ M then 1 else 0))
    (Δ : ℝ) (F : Facts12 r δ ε a b ρ κ σ D₀ Δ)
    (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)) (huni : IsUniform H r)
    (hdeg : ∀ v, (degree H v : ℝ) ≤ Δ)
    (hcod : ∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ Δ ^ (1 - δ))
    (hcard : (H.card : ℝ) ≤ Real.exp (Δ ^ (ε ^ 2)))
    (ι : Type) [Fintype ι] (W : ι → Finset V → ℝ) (hW0 : ∀ k, ∀ e ∈ H, 0 ≤ W k e)
    (hι : (Fintype.card ι : ℝ) ≤ Real.exp (Δ ^ (ε ^ 2))) :
    ∃ M ⊆ H, IsMatching M ∧
      ∀ k, (∀ e ∈ H, W k e * Δ ^ (1 + δ) ≤ weight (W k) H) →
        |weight (W k) M - weight (W k) H / Δ| ≤ Δ ^ (-ε) * (weight (W k) H / Δ) := by
  classical
  have hD2 := F.h1
  have hD0 : 0 < Δ := by linarith
  have hD1 : 1 ≤ Δ := by linarith
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set ξ : ℝ := Δ ^ (-(2 * ε)) with hξ
  have hξ0 : 0 < ξ := Real.rpow_pos_of_pos hD0 _
  have hξ1 : ξ ≤ 1 / 2 := F.h4
  set C : ℝ := Δ ^ (1 - δ) with hC
  have hC0 : 0 < C := Real.rpow_pos_of_pos hD0 _
  set η : ℝ := Δ ^ (-(1 + δ)) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hD0 _
  set Xb : ℝ := 2 * Δ ^ b with hXb
  have hDb1 : 1 ≤ Δ ^ b := Real.one_le_rpow hD1 (by linarith)
  have hDbD : Δ ^ b ≤ Δ := by
    simpa using Real.rpow_le_rpow_of_exponent_le hD1 hb1
  have hXb1 : 1 ≤ Xb := by rw [hXb]; linarith
  -- the number of parts
  set p : ℕ := ⌈Δ ^ b⌉₊ with hpdef
  have hp_ge : Δ ^ b ≤ p := Nat.le_ceil _
  have hp_le : (p : ℝ) ≤ Xb := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Δ ^ b by linarith)
    rw [hXb]; linarith
  have hp1 : (1 : ℝ) ≤ p := hDb1.trans hp_ge
  have hp0 : 0 < p := by exact_mod_cast (lt_of_lt_of_le one_pos hp1)
  have hpD : (p : ℝ) ≤ 2 * Δ := by rw [hXb] at hp_le; linarith
  set P : ℝ := (p : ℝ) ^ (r - 1) with hPdef
  have hP1 : 1 ≤ P := one_le_pow₀ hp1
  have hPX : P ≤ Xb ^ (r - 1) := pow_le_pow_left₀ (by linarith) hp_le _
  set Y : ℝ := Δ ^ (1 - a) with hY
  have hPY : P ≤ Y := hPX.trans F.h2
  have hY1 : 1 ≤ Y := hP1.trans hPY
  have hpr : (p : ℝ) ^ r = p * P := by
    rw [hPdef, ← pow_succ']; congr 1; omega
  -- the number of edge classes
  set q : ℕ := ⌈Y / P⌉₊ with hqdef
  have hq_ge : Y / P ≤ q := Nat.le_ceil _
  have hq0 : 0 < q := Nat.ceil_pos.mpr (by positivity)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqP_ge : Y ≤ q * P := by rwa [div_le_iff₀ (by linarith)] at hq_ge
  have hqP_le : q * P ≤ 2 * Y := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Y / P by positivity)
    rw [← hqdef] at this
    have h2 : (q : ℝ) * P < (Y / P + 1) * P := mul_lt_mul_of_pos_right this (by linarith)
    rw [add_mul, div_mul_cancel₀ _ (by linarith), one_mul] at h2
    linarith
  have hYD : Y ≤ Δ := by
    simpa using Real.rpow_le_rpow_of_exponent_le hD1 (show 1 - a ≤ 1 by linarith)
  have hq_le : (q : ℝ) ≤ 2 * Δ := by
    have : (q : ℝ) ≤ q * P := le_mul_of_one_le_right hqR.le hP1
    linarith
  -- the hypergraph
  have hne : ∀ e ∈ H, e.Nonempty := fun e he => by rw [← card_pos, huni e he]; omega
  set U := H.biUnion id with hU
  set X₀ : ℝ := Δ ^ (ε ^ 2) with hX₀
  set Y₀ : ℝ := Δ ^ ε / 64 with hY₀
  have heX : 1 ≤ Real.exp X₀ := Real.one_le_exp (Real.rpow_pos_of_pos hD0 _).le
  have hUcard : (U.card : ℝ) ≤ r * Real.exp X₀ := by
    have h1 : U.card ≤ ∑ e ∈ H, (id e).card := card_biUnion_le
    have h2 : ∑ e ∈ H, (id e).card = H.card * r := sum_const_nat (fun e he => huni e he)
    have h3 : (U.card : ℝ) ≤ H.card * r := by exact_mod_cast h2 ▸ h1
    have : (0 : ℝ) ≤ r := by positivity
    calc (U.card : ℝ) ≤ H.card * r := h3
      _ ≤ Real.exp X₀ * r := mul_le_mul_of_nonneg_right hcard this
      _ = r * Real.exp X₀ := mul_comm _ _
  -- the relevant weight functions
  set K : Finset ι := univ.filter (fun k => (∀ e ∈ H, W k e * Δ ^ (1 + δ) ≤ weight (W k) H) ∧
    0 < weight (W k) H) with hK
  have hKcard : (K.card : ℝ) ≤ Real.exp X₀ :=
    le_trans (by exact_mod_cast card_le_univ K) hι
  have hWpos : ∀ k ∈ K, 0 < weight (W k) H := fun k hk => (mem_filter.mp hk).2.2
  have hWmax : ∀ k ∈ K, ∀ e ∈ H, W k e ≤ η * weight (W k) H := by
    intro k hk e he
    have h := (mem_filter.mp hk).2.1 e he
    have hpos : 0 < Δ ^ (1 + δ) := Real.rpow_pos_of_pos hD0 _
    rw [hη, Real.rpow_neg hD0.le, ← div_eq_inv_mul, le_div_iff₀ hpos]
    exact h
  have hunion : 64 * r ^ 2 * Δ ^ 2 * (Real.exp X₀ * Real.exp X₀) * Real.exp (-Y₀) < 1 := by
    have := F.h6
    rw [show 2 * Δ ^ (ε ^ 2) - Δ ^ ε / 64 = X₀ + X₀ + -Y₀ by rw [hX₀, hY₀]; ring,
      Real.exp_add, Real.exp_add] at this
    linarith
  have hexpY : ∀ E : ℝ, Y₀ ≤ E → Real.exp (-E) ≤ Real.exp (-Y₀) := fun E h =>
    Real.exp_le_exp.mpr (by linarith)
  have hY₀pos : 0 < Real.exp (-Y₀) := Real.exp_pos _
  -- Step 1: the vertex partition
  have hXb2 : P ^ 2 ≤ Xb ^ (2 * r) := by
    calc P ^ 2 ≤ (Xb ^ (r - 1)) ^ 2 := pow_le_pow_left₀ (by linarith) hPX 2
      _ = Xb ^ (2 * (r - 1)) := by rw [← pow_mul, mul_comm]
      _ ≤ Xb ^ (2 * r) := pow_le_pow_right₀ hXb1 (by omega)
  have hXbr : ((p : ℝ) ^ r) ^ 2 ≤ Xb ^ (2 * r) := by
    calc ((p : ℝ) ^ r) ^ 2 ≤ (Xb ^ r) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hp_le r) 2
      _ = Xb ^ (2 * r) := by rw [← pow_mul, mul_comm]
  have hE2 := e2_bound r hD0 hξ (by linarith) hC hp1 hP1 hXb2 F.h5
  have hE1 := e1_bound r hD0 hξ (by linarith) hη hp1 hXbr F.h5
  obtain ⟨τ, hτdeg, hτw⟩ := vertex_partition hp0 H r (by omega) huni Δ C η ξ hD0 hC0 hη0 hξ0
    hdeg hcod W K (fun k _ => hW0 k) hWpos hWmax (by
      refine lt_of_le_of_lt ?_ hunion
      have e1 := hexpY _ hE2
      have e2 := hexpY _ hE1
      have hU0 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
      have hK0 : (0 : ℝ) ≤ K.card := Nat.cast_nonneg _
      have hp0' : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      calc (U.card * p : ℝ) * Real.exp (-(ξ ^ 2 * Δ / (2 * C * (r * P ^ 2 / p + ξ * P)))) +
            (2 * K.card * p : ℝ) * Real.exp (-(ξ ^ 2 / (2 * Δ * η *
              (r * ((p : ℝ) ^ r) ^ 2 / p + ξ * (p : ℝ) ^ r))))
          ≤ (U.card * p : ℝ) * Real.exp (-Y₀) + (2 * K.card * p : ℝ) * Real.exp (-Y₀) := by
            gcongr
        _ = (U.card + 2 * K.card) * p * Real.exp (-Y₀) := by ring
        _ ≤ (r * Real.exp X₀ + 2 * Real.exp X₀) * (2 * Δ) * Real.exp (-Y₀) := by gcongr
        _ ≤ 64 * r ^ 2 * Δ ^ 2 * (Real.exp X₀ * Real.exp X₀) * Real.exp (-Y₀) :=
            mul_le_mul_of_nonneg_right (num_aux1 hrR hD1 heX) hY₀pos.le)
  -- Step 2: the edge partition
  set A : Fin p → Finset (Finset V) := part H τ with hAdef
  set m : ℝ := Δ / (q * P) with hmdef
  have hqP0 : 0 < (q : ℝ) * P := by positivity
  have hm_ge : Δ ^ a / 2 ≤ m := by
    have hDY : Δ / Y = Δ ^ a := by
      rw [hY, div_eq_iff (Real.rpow_pos_of_pos hD0 _).ne', ← Real.rpow_add hD0]
      simp
    rw [hmdef, ← hDY, div_div]
    exact div_le_div_of_nonneg_left hD0.le (by positivity) (by linarith)
  set D₁ : ℝ := (1 + ξ) * Δ / P with hD₁
  set t₃ : ℝ := ξ * Δ / (q * P) with ht₃
  set t₄ : ℝ := Δ ^ ε / 2 with ht₄
  set β : ℝ := (1 + ξ) / (p : ℝ) ^ r with hβ
  set γ : ℝ := 1 / (2 * q * (p : ℝ) ^ r) with hγ
  have ht₃0 : 0 < t₃ := by positivity
  have ht₄0 : 0 < t₄ := by have := Real.rpow_pos_of_pos hD0 ε; positivity
  have hβ0 : 0 ≤ β := by positivity
  have hγ0 : 0 < γ := by positivity
  have hD₁q : D₁ / q = (1 + ξ) * m := by
    rw [hD₁, hmdef]; field_simp
  have ht₃m : t₃ = ξ * m := by rw [ht₃, hmdef]; ring
  have hWA : ∀ k ∈ K, ∀ i, weight (W k) (A i) ≤ β * weight (W k) H := by
    intro k hk i
    have h := hτw k hk i
    rw [abs_le] at h
    have : β * weight (W k) H = weight (W k) H / (p : ℝ) ^ r +
        ξ * (weight (W k) H / (p : ℝ) ^ r) := by rw [hβ]; ring
    rw [this]; linarith [h.2]
  have hCq : C / q ≤ t₄ := by
    have h1 : C / q ≤ C * P / Y := by
      rw [div_le_div_iff₀ hqR (by linarith)]
      nlinarith
    have h2 : C * P / Y = P * Δ ^ (a - δ) := by
      rw [hC, hY, mul_comm, mul_div_assoc, ← Real.rpow_sub hD0]; ring_nf
    have h3 : P * Δ ^ (a - δ) ≤ Xb ^ (r - 1) * Δ ^ (a - δ) :=
      mul_le_mul_of_nonneg_right hPX (Real.rpow_pos_of_pos hD0 _).le
    have h4 := F.h3
    rw [ht₄]
    rw [← hXb] at h4
    linarith
  have hCq0 : 0 ≤ C / q := by positivity
  have hE3 : Y₀ ≤ t₃ ^ 2 / (2 * (1 * D₁ / q + 1 * t₃)) := by
    have := e3_bound hD1 hξ hξ1 hm_ge ha5
    rw [mul_div_assoc, hD₁q, ht₃m]; exact this
  have hE4 : Y₀ ≤ t₄ ^ 2 / (2 * (1 * C / q + 1 * t₄)) := by
    have := e4_bound hD0 ht₄ hCq0 hCq
    rw [mul_div_assoc]; exact this
  have hηqp : η * (q * (p : ℝ) ^ r) ≤ 4 * Δ ^ (-ε) := by
    have h1 : η * (q * (p : ℝ) ^ r) = η * ((q * P) * p) := by rw [hpr]; ring
    have h2 : η * ((q * P) * p) ≤ η * ((2 * Y) * Xb) := by
      gcongr
    have h3 : η * ((2 * Y) * Xb) = 4 * Δ ^ (-(1 + δ) + (1 - a) + b) := by
      rw [hη, hY, hXb, Real.rpow_add hD0, Real.rpow_add hD0]; ring
    have h4 : Δ ^ (-(1 + δ) + (1 - a) + b) ≤ Δ ^ (-ε) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by rw [hb]; linarith)
    linarith
  have hE5 : Y₀ ≤ γ ^ 2 / (2 * η * (β / q + γ)) :=
    e5_bound hD0 hξ0.le hξ1 hη0 hqR (by positivity) hβ hγ hηqp
  obtain ⟨f, hfdeg, hfcod, hfw⟩ := edge_partition hq0 H A (fun i => part_subset H τ i) D₁ C
    t₃ t₄ ht₃0 ht₄0 (fun i x => hτdeg x i)
    (fun i x y hxy => le_trans (by exact_mod_cast codegree_mono (part_subset H τ i) x y)
      (hcod x y hxy))
    W K η β γ hη0 hβ0 hγ0 (fun k _ => hW0 k) hWpos hWmax hWA (by
      refine lt_of_le_of_lt ?_ hunion
      have e3 := hexpY _ hE3
      have e4 := hexpY _ hE4
      have e5 := hexpY _ hE5
      have hU0 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
      have hK0 : (0 : ℝ) ≤ K.card := Nat.cast_nonneg _
      have hp0' : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      calc (U.card * p * q : ℝ) * Real.exp (-(t₃ ^ 2 / (2 * (1 * D₁ / q + 1 * t₃)))) +
            (U.card ^ 2 * p * q : ℝ) * Real.exp (-(t₄ ^ 2 / (2 * (1 * C / q + 1 * t₄)))) +
            (K.card * p * q : ℝ) * Real.exp (-(γ ^ 2 / (2 * η * (β / q + γ))))
          ≤ (U.card * p * q : ℝ) * Real.exp (-Y₀) + (U.card ^ 2 * p * q : ℝ) * Real.exp (-Y₀) +
            (K.card * p * q : ℝ) * Real.exp (-Y₀) := by gcongr
        _ = (U.card * p * q + U.card ^ 2 * p * q + K.card * p * q : ℝ) * Real.exp (-Y₀) := by
            ring
        _ ≤ (r * Real.exp X₀ * (2 * Δ) * (2 * Δ) + (r * Real.exp X₀) ^ 2 * (2 * Δ) * (2 * Δ) +
            Real.exp X₀ * (2 * Δ) * (2 * Δ)) * Real.exp (-Y₀) := by gcongr
        _ ≤ 64 * r ^ 2 * Δ ^ 2 * (Real.exp X₀ * Real.exp X₀) * Real.exp (-Y₀) :=
            mul_le_mul_of_nonneg_right (num_aux2 hrR hD1 heX) hY₀pos.le)
  -- Step 3: random matchings of the classes
  set B : Fin p → Fin q → Finset (Finset V) := fun i j => cls A f i j with hBdef
  have hBH : ∀ i j, B i j ⊆ H := fun i j => (cls_subset A f i j).trans (part_subset H τ i)
  set Dt : ℝ := D₁ / q + t₃ with hDt
  have hm0 : 0 < m := lt_of_lt_of_le (by have := F.h11; linarith) hm_ge
  have hDt_eq : Dt = (1 + 2 * ξ) * m := by rw [hDt, hD₁q, ht₃m]; ring
  have hDt_ge : Δ ^ a / 2 ≤ Dt := by
    rw [hDt_eq]; nlinarith
  have hDt1 : 1 ≤ Dt := F.h11.trans hDt_ge
  have hDt0 : 0 < Dt := by linarith
  set νr : ℝ := Dt ^ (-ρ) with hνr
  have hνr0 : 0 ≤ νr := (Real.rpow_pos_of_pos hDt0 _).le
  have hνr_le : νr ≤ (Δ ^ a / 2) ^ (-ρ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith [F.h11]) hDt_ge (by linarith)
  have hνr1 : νr ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hDt1 (by linarith)
  set x₀ : ℝ := (1 - νr) / Dt with hx₀
  have hx₀0 : 0 ≤ x₀ := div_nonneg (by linarith) hDt0.le
  have hdist : ∀ i j, ∃ ν : Finset (Finset V) → ℝ, (∀ N, 0 ≤ ν N) ∧ ∑ N, ν N = 1 ∧
      (∀ N, ν N ≠ 0 → IsMatching N ∧ N ⊆ B i j) ∧ ∀ e ∈ B i j, marg ν e = x₀ := by
    intro i j
    have hcodB : ∀ u w, u ≠ w → (codegree (B i j) u w : ℝ) ≤ Dt ^ κ := by
      intro u w huw
      have h1 := hfcod i j u w huw
      have h2 : Δ ^ ε ≤ Dt ^ κ :=
        F.h8.trans (Real.rpow_le_rpow (by linarith [F.h11]) hDt_ge hκ)
      have : C / q + t₄ ≤ Δ ^ ε := by rw [ht₄] at hCq ⊢; linarith
      linarith
    have hcardB : ((B i j).card : ℝ) ≤ Real.exp (Dt ^ σ) := by
      have h1 : ((B i j).card : ℝ) ≤ H.card := by exact_mod_cast card_le_card (hBH i j)
      have h2 : X₀ ≤ Dt ^ σ := F.h9.trans (Real.rpow_le_rpow (by linarith [F.h11]) hDt_ge hσ)
      exact h1.trans (hcard.trans (Real.exp_le_exp.mpr h2))
    obtain ⟨μ, hμ0, hμ1, hμsupp, hμmarg⟩ := hnib Dt (F.h7.trans hDt_ge) V (B i j)
      (fun e he => huni e (hBH i j he)) (fun v => hfdeg i j v) hcodB hcardB
    obtain ⟨ν, hν0, hν1, hνsupp, hνmarg⟩ := thinning (B i j) μ hμ0 hμ1 x₀ hx₀0
      (fun e he => hμmarg e he)
    refine ⟨ν, hν0, hν1, fun N hN => ?_, hνmarg⟩
    obtain ⟨M, hM, hNM, hNB⟩ := hνsupp N hN
    have hMm := (hμsupp M hM).1
    exact ⟨fun e he g hg heg => hMm e (hNM he) g (hNM hg) heg, hNB⟩
  choose ν hν0 hν1 hνsupp hνmarg using hdist
  have hdisj : ∀ i i', i ≠ i' → ∀ j j', ∀ e ∈ B i j, ∀ g ∈ B i' j', Disjoint e g := by
    intro i i' hii j j' e he g hg
    have he' : ∀ v ∈ e, τ v = i := (mem_filter.mp ((cls_subset A f i j) he)).2
    have hg' : ∀ v ∈ g, τ v = i' := (mem_filter.mp ((cls_subset A f i' j') hg)).2
    rw [Finset.disjoint_left]
    intro v hve hvg
    exact hii ((he' v hve).symm.trans (hg' v hvg))
  set c : ι → ℝ := fun k => (β / q + γ) * weight (W k) H with hcdef
  set t : ι → ℝ := fun k => Δ ^ (-ε) * weight (W k) H / (2 * Δ) with htdef
  have hu0 : 0 < β / q + γ := by positivity
  have hc : ∀ k ∈ K, 0 < c k := fun k hk => mul_pos hu0 (hWpos k hk)
  have ht : ∀ k ∈ K, 0 < t k := fun k hk => by
    have := hWpos k hk; have := Real.rpow_pos_of_pos hD0 (-ε); simp only [htdef]; positivity
  have hcb : ∀ k ∈ K, ∀ i j, weight (W k) (B i j) ≤ c k := by
    intro k hk i j
    have := hfw k hk i j
    simp only [hcdef]
    calc weight (W k) (B i j) ≤ β * weight (W k) H / q + γ * weight (W k) H := this
      _ = (β / q + γ) * weight (W k) H := by ring
  have hE6 : ∀ k ∈ K, Y₀ ≤ t k ^ 2 / (2 * (p * c k ^ 2 + c k * t k)) := by
    intro k hk
    simp only [htdef, hcdef]
    exact e6_bound r hD1 hξ0.le hξ1 hε.le ha0.le hqR hp_ge (by linarith) hY hqP_ge hpr hβ hγ hb
      (hWpos k hk)
  obtain ⟨M, hMH, hMm, hMw⟩ := random_matching hq0 H hne B hBH hdisj ν hν0 hν1 hνsupp x₀
    hνmarg W K (fun k _ => hW0 k) c t hc ht hcb (by
      refine lt_of_le_of_lt ?_ hunion
      calc ∑ k ∈ K, 2 * Real.exp (-(t k ^ 2 / (2 * (p * c k ^ 2 + c k * t k))))
          ≤ ∑ k ∈ K, 2 * Real.exp (-Y₀) :=
            sum_le_sum fun k hk => by have := hexpY _ (hE6 k hk); linarith
        _ = 2 * K.card * Real.exp (-Y₀) := by rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ 2 * Real.exp X₀ * Real.exp (-Y₀) := by gcongr
        _ ≤ 64 * r ^ 2 * Δ ^ 2 * (Real.exp X₀ * Real.exp X₀) * Real.exp (-Y₀) :=
            mul_le_mul_of_nonneg_right (num_aux3 hrR hD1 heX) hY₀pos.le)
  refine ⟨M, hMH, hMm, fun k hk => ?_⟩
  by_cases hkK : k ∈ K
  · have hω := hWpos k hkK
    have hfib : ∑ i, ∑ j, weight (W k) (B i j) = ∑ i, weight (W k) (A i) :=
      sum_congr rfl fun i _ => sum_fiberwise (A i) f (W k)
    have hS : |∑ i, weight (W k) (A i) - weight (W k) H / P| ≤ ξ * (weight (W k) H / P) := by
      have e1 : weight (W k) H / P = ∑ _i : Fin p, weight (W k) H / (p : ℝ) ^ r := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hpr]
        field_simp
      rw [e1, ← sum_sub_distrib, mul_sum]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hτw k hkK i)
    have hDtq : (q : ℝ) * Dt = (1 + 2 * ξ) * Δ / P := by
      rw [hDt_eq, hmdef]; field_simp
    have hM := hMw k hkK
    rw [hfib] at hM
    exact final_estimate hω hD0 hξ0.le hξ1 hνr0 hνr1 (by linarith) hqR hDt0 hDtq hx₀ hS hM
      (by linarith [F.h10])
  · have h0 : weight (W k) H = 0 := by
      refine le_antisymm ?_ (sum_nonneg fun e he => hW0 k e he)
      by_contra hpos
      push_neg at hpos
      exact hkK (mem_filter.mpr ⟨mem_univ _, hk, hpos⟩)
    have hz : ∀ e ∈ H, W k e = 0 := (sum_eq_zero_iff_of_nonneg (fun e he => hW0 k e he)).mp h0
    have hM0 : weight (W k) M = 0 := sum_eq_zero fun e he => hz e (hMH he)
    rw [h0, hM0]; simp

end Pseudorandom

end FlattenedPS17

/- PseudorandomLib.Eventually12 -/
section FlattenedPS18
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # The numerical conditions of Theorem 1.2 hold for all large `Δ` -/

namespace Pseudorandom

open Filter

/-- `C D^α ≤ D^β` eventually, for `α < β`. -/
theorem eventually_mul_rpow_le_rpow {α β : ℝ} (h : α < β) (C : ℝ) :
    ∀ᶠ D : ℝ in atTop, C * D ^ α ≤ D ^ β := by
  rcases le_or_gt C 0 with hC | hC
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
    have h1 : C * D ^ α ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC (Real.rpow_pos_of_pos hD _).le
    exact h1.trans (Real.rpow_pos_of_pos hD _).le
  · filter_upwards [eventually_rpow_le_mul_rpow (σ := α) (γ := β) (c := 1 / C) h (by positivity)]
      with D hD
    calc C * D ^ α ≤ C * (1 / C * D ^ β) := mul_le_mul_of_nonneg_left hD hC.le
      _ = D ^ β := by field_simp

theorem two_mul_rpow_pow {D : ℝ} (hD : 0 < D) (b : ℝ) (n : ℕ) :
    (2 * D ^ b) ^ n = 2 ^ n * D ^ (b * n) := by
  rw [mul_pow, ← Real.rpow_natCast (D ^ b), ← Real.rpow_mul hD.le]

theorem rpow_div_two_rpow {D : ℝ} (hD : 0 < D) (a κ : ℝ) :
    (D ^ a / 2) ^ κ = D ^ (a * κ) / 2 ^ κ := by
  rw [Real.div_rpow (Real.rpow_pos_of_pos hD _).le (by norm_num), ← Real.rpow_mul hD.le]

/-- All numerical conditions hold for large `Δ`. -/
theorem eventually_facts12 (r : ℕ) (hr : 2 ≤ r) {δ ε a b ρ κ σ : ℝ} (D₀ : ℝ) (hε : 0 < ε)
    (hε1 : ε < 1) (ha : 0 < a)
    (e2 : b * ((r - 1 : ℕ) : ℝ) < 1 - a) (e3 : b * ((r - 1 : ℕ) : ℝ) + (a - δ) < ε)
    (e5 : b * ((2 * r : ℕ) : ℝ) + ε < δ - 4 * ε) (e8 : ε < a * κ) (e9 : ε ^ 2 < a * σ)
    (e10 : ε < a * ρ) :
    ∀ᶠ D : ℝ in atTop, Facts12 r δ ε a b ρ κ σ D₀ D := by
  have hε2 : ε ^ 2 < ε := by nlinarith
  have hε2pos : 0 < ε ^ 2 := by positivity
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    eventually_mul_rpow_le_rpow e2 (2 ^ (r - 1)),
    eventually_mul_rpow_le_rpow e3 (2 * 2 ^ (r - 1)),
    eventually_const_le_rpow (by positivity : (0 : ℝ) < 2 * ε) 2,
    eventually_mul_rpow_le_rpow e5 (128 * (r + 1) * 2 ^ (2 * r)),
    eventually_rpow_le_mul_rpow (c := 1 / 512) hε2 (by norm_num),
    eventually_const_le_rpow hε (512 * Real.log (64 * r ^ 2)),
    eventually_mul_log_le_rpow hε 1024,
    eventually_const_le_rpow ha (2 * D₀),
    eventually_mul_rpow_le_rpow e8 (2 ^ κ),
    eventually_mul_rpow_le_rpow e9 (2 ^ σ),
    eventually_mul_rpow_le_rpow (show -(a * ρ) < -ε by linarith) (4 * 2 ^ ρ),
    eventually_mul_rpow_le_rpow (show -(2 * ε) < -ε by linarith) 16,
    eventually_const_le_rpow ha 2]
    with D hD2 f2 f3 f4 f5 f6a f6b f6c f7 f8 f9 f10a f10b f11
  have hD0 : 0 < D := by linarith
  have hDε : 0 < D ^ ε := Real.rpow_pos_of_pos hD0 _
  refine ⟨hD2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [two_mul_rpow_pow hD0]; exact f2
  · rw [two_mul_rpow_pow hD0, mul_assoc (2 : ℝ), mul_assoc, ← Real.rpow_add hD0, ← mul_assoc]
    exact f3
  · rw [Real.rpow_neg hD0.le, inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hD0 _)
      (by norm_num)]
    linarith
  · rw [two_mul_rpow_pow hD0]
    calc 128 * (r + 1) * (2 ^ (2 * r) * D ^ (b * ((2 * r : ℕ) : ℝ))) * D ^ ε =
        128 * (r + 1) * 2 ^ (2 * r) * D ^ (b * ((2 * r : ℕ) : ℝ) + ε) := by
          rw [Real.rpow_add hD0]; ring
      _ ≤ _ := f5
  · -- the union bound
    have hlog : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
    have hsum : Real.log (64 * r ^ 2) + 2 * Real.log D + (2 * D ^ (ε ^ 2) - D ^ ε / 64) < 0 := by
      have : 2 * Real.log D ≤ D ^ ε / 512 := by linarith
      have : Real.log (64 * r ^ 2) ≤ D ^ ε / 512 := by linarith
      have : D ^ (ε ^ 2) ≤ D ^ ε / 512 := by linarith
      linarith
    have hr0 : (0 : ℝ) < 64 * r ^ 2 := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      positivity
    have : 64 * r ^ 2 * D ^ 2 * Real.exp (2 * D ^ (ε ^ 2) - D ^ ε / 64) =
        Real.exp (Real.log (64 * r ^ 2) + 2 * Real.log D + (2 * D ^ (ε ^ 2) - D ^ ε / 64)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hr0, show 2 * Real.log D = Real.log (D ^ 2)
        by rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
    rw [this]
    calc _ < Real.exp 0 := Real.exp_lt_exp.mpr hsum
      _ = 1 := Real.exp_zero
  · linarith
  · rw [rpow_div_two_rpow hD0, le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _), mul_comm]
    exact f8
  · rw [rpow_div_two_rpow hD0, le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _), mul_comm]
    exact f9
  · have e : (D ^ a / 2) ^ (-ρ) = 2 ^ ρ * D ^ (-(a * ρ)) := by
      rw [rpow_div_two_rpow hD0, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
        mul_comm, mul_neg]
    rw [e]; linarith
  · linarith

end Pseudorandom

end FlattenedPS18

/- PseudorandomLib.Theorem12 -/
section FlattenedPS19
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Theorem 1.2 of Ehard–Glock–Joos (statement and proof)

**Theorem 1.2.** Suppose `δ ∈ (0,1)` and `r ∈ ℕ` with `r ≥ 2`, and let `ε := δ / (50 r²)`.
Then there exists `Δ₀` such that for all `Δ ≥ Δ₀` the following holds. Let `H` be an
`r`-uniform hypergraph with `Δ(H) ≤ Δ`, `Δ_c(H) ≤ Δ^{1-δ}` and `e(H) ≤ exp(Δ^{ε²})`. Suppose
that `W` is a set of at most `exp(Δ^{ε²})` weight functions on `E(H)`. Then there is a matching
`M` in `H` such that `ω(M) = (1 ± Δ^{-ε}) ω(E(H)) / Δ` for all `ω ∈ W` with
`ω(E(H)) ≥ max_{e ∈ E(H)} ω(e) Δ^{1+δ}`.

Formalization choices:
* The family `W` is an indexed family `W : ι → (Finset V → ℝ)` over a finite type `ι`
  (repetitions are allowed, which only makes the statement more general).
* Weights only need to be nonnegative on the edges of `H`.
* The condition `ω(E(H)) ≥ max_e ω(e) Δ^{1+δ}` is written edge by edge; for nonempty `H` this
  is the same condition, and for empty `H` both sides of the conclusion are `0`.
* `ω(M) = (1 ± Δ^{-ε}) ω(E(H))/Δ` is written as `|ω(M) - ω(E(H))/Δ| ≤ Δ^{-ε} ω(E(H))/Δ`.
-/

namespace Pseudorandom

open Finset

/-- **Theorem 1.2** (Ehard–Glock–Joos). -/
theorem theorem_1_2 (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (r : ℕ) (hr : 2 ≤ r) :
    ∃ Δ₀ : ℝ, ∀ Δ : ℝ, Δ₀ ≤ Δ →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
      IsUniform H r →
      (∀ v, (degree H v : ℝ) ≤ Δ) →
      (∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ Δ ^ (1 - δ)) →
      (H.card : ℝ) ≤ Real.exp (Δ ^ ((δ / (50 * r ^ 2)) ^ 2)) →
      ∀ (ι : Type) [Fintype ι] (W : ι → Finset V → ℝ),
      (∀ k, ∀ e ∈ H, 0 ≤ W k e) →
      (Fintype.card ι : ℝ) ≤ Real.exp (Δ ^ ((δ / (50 * r ^ 2)) ^ 2)) →
      ∃ M ⊆ H, IsMatching M ∧
        ∀ k, (∀ e ∈ H, W k e * Δ ^ (1 + δ) ≤ weight (W k) H) →
          |weight (W k) M - weight (W k) H / Δ| ≤
            Δ ^ (-(δ / (50 * r ^ 2))) * (weight (W k) H / Δ) := by
  set ε : ℝ := δ / (50 * r ^ 2) with hεdef
  have hR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hR0 : (0 : ℝ) < r := by linarith
  have hεδ : ε * (50 * r ^ 2) = δ := by rw [hεdef]; field_simp
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hε1 : ε < 1 := by nlinarith
  set a : ℝ := 10 * r * ε with ha
  set b : ℝ := 2 * a + 3 * ε with hb
  set ρ : ℝ := 3 / (20 * r) with hρ
  set σ : ℝ := 3 * ε / (20 * r) with hσ
  have ha0 : 0 < a := by positivity
  have hρ0 : 0 < ρ := by positivity
  have hσ0 : 0 ≤ σ := by positivity
  have haρ : a * ρ = 3 / 2 * ε := by rw [ha, hρ]; field_simp; ring
  have haσ : a * σ = 3 / 2 * ε ^ 2 := by rw [ha, hσ]; field_simp; ring
  have hr1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hr2 : ((2 * r : ℕ) : ℝ) = 2 * r := by push_cast; ring
  have hsum : (2 * r + 4) * ρ + ρ + σ < 1 := by
    have : (2 * r + 4) * ρ + ρ + σ = (6 * r + 15 + 3 * ε) / (20 * r) := by
      rw [hρ, hσ]; field_simp; ring
    rw [this, div_lt_one (by positivity)]
    linarith
  have hr2' : (20 * r + 3 : ℝ) ≤ 50 * r ^ 2 := by nlinarith
  have hb1 : b ≤ 1 := by
    calc b = (20 * r + 3) * ε := by rw [hb, ha]; ring
      _ ≤ 50 * r ^ 2 * ε := mul_le_mul_of_nonneg_right hr2' hε.le
      _ = δ := by rw [← hεδ]; ring
      _ ≤ 1 := hδ1.le
  have ha5 : 5 * ε ≤ a := by
    have := mul_le_mul_of_nonneg_right (show (5 : ℝ) ≤ 10 * r by linarith) hε.le
    rw [ha]; linarith
  have hδa : a + 4 * ε ≤ δ := by
    have h1 : (10 * r + 4 : ℝ) ≤ 50 * r ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 hε.le
    rw [ha, ← hεδ]; linarith
  obtain ⟨D₀, hD₀⟩ := Nibble.nibble_marginal r hr hρ0 hρ0.le hσ0 hsum
  have e2 : b * ((r - 1 : ℕ) : ℝ) < 1 - a := by
    rw [hr1, hb, ha]
    have : (20 * r ^ 2 - 7 * r - 3) * ε < 50 * r ^ 2 * ε := by nlinarith
    nlinarith
  have e3 : b * ((r - 1 : ℕ) : ℝ) + (a - δ) < ε := by
    rw [hr1, hb, ha, ← hεδ]; nlinarith
  have e5 : b * ((2 * r : ℕ) : ℝ) + ε < δ - 4 * ε := by
    rw [hr2, hb, ha, ← hεδ]
    have : 0 < (10 * r ^ 2 - 6 * r - 5) * ε := by
      apply mul_pos _ hε; nlinarith
    nlinarith
  have e8 : ε < a * ρ := by rw [haρ]; linarith
  have e9 : ε ^ 2 < a * σ := by
    rw [haσ]; have : 0 < ε ^ 2 := by positivity
    linarith
  obtain ⟨Δ₀, hΔ₀⟩ := Filter.eventually_atTop.mp (eventually_facts12 r hr D₀ hε hε1 ha0
    e2 e3 e5 e8 e9 e8)
  refine ⟨Δ₀, fun Δ hΔ V _ _ H huni hdeg hcod hcard ι _ W hW0 hι => ?_⟩
  exact core_1_2 r hr δ ε a b ρ ρ σ D₀ hε ha0 rfl hb1 ha5 hδa hρ0.le hρ0.le hσ0
    (fun D hD V _ _ H => hD₀ D hD V H) Δ (hΔ₀ Δ hΔ) V H huni hdeg hcod hcard ι W hW0 hι

end Pseudorandom

end FlattenedPS19

/- PseudorandomLib.PippengerSpencer.Polynomial -/
section FlattenedPS20
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/- # Chromatic index under polynomial codegrees

**Theorem.** Let `r ≥ 2` and `δ ∈ (0,1)`. There are `γ > 0` and `D₀` such that every
`r`-uniform hypergraph `H` with maximum degree `≤ D`, codegrees `≤ D^{1-δ}` and at most
`exp(D^γ)` edges has a proper edge colouring with at most `D + D^{1-γ}` colours, whenever
`D ≥ D₀`.

Proof: apply Theorem 1.2 to the `(r+1)`-uniform colour hypergraph with `⌊D⌋` colours, with one
weight function per vertex `v` counting the edges at `v`. The resulting matching colours all but
`O(D^{1-ε})` edges at every vertex of large degree, and the leftover hypergraph has maximum degree
`O(D^{1-ε} + D^δ)`; it is coloured greedily.
-/

namespace Pseudorandom.PS

open Finset Filter

/-- `D exp(D^γ) ≤ exp(D^κ)` eventually, for `0 < γ < κ`. -/
theorem eventually_mul_exp_le_exp {γ κ : ℝ} (hγκ : γ < κ) (hκ : 0 < κ) :
    ∀ᶠ D : ℝ in atTop, D * Real.exp (D ^ γ) ≤ Real.exp (D ^ κ) := by
  filter_upwards [eventually_mul_log_le_rpow hκ 2,
    eventually_rpow_le_mul_rpow hγκ (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_gt_atTop (0 : ℝ)] with D h1 h2 h3
  calc D * Real.exp (D ^ γ) = Real.exp (Real.log D + D ^ γ) := by
        rw [Real.exp_add, Real.exp_log h3]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- The final numerical inequality for the number of colours. -/
theorem eventually_colour_count (r : ℝ) (hr : 0 < r) {δ e γ : ℝ} (hδ : δ < 1 - γ)
    (he : 1 - e < 1 - γ) (hγ : γ < 1) :
    ∀ᶠ D : ℝ in atTop, r * (2 * D ^ δ + 2 + D ^ (1 - e)) + 1 ≤ D ^ (1 - γ) := by
  filter_upwards [eventually_rpow_le_mul_rpow hδ (by positivity : (0 : ℝ) < 1 / (8 * r)),
    eventually_rpow_le_mul_rpow he (by positivity : (0 : ℝ) < 1 / (4 * r)),
    eventually_const_le_rpow (by linarith : (0 : ℝ) < 1 - γ) (2 * (2 * r + 1))]
    with D h1 h2 h3
  have e1 : r * (2 * D ^ δ) ≤ D ^ (1 - γ) / 4 := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * r)
    calc r * (2 * D ^ δ) = 2 * r * D ^ δ := by ring
      _ ≤ 2 * r * (1 / (8 * r) * D ^ (1 - γ)) := this
      _ = D ^ (1 - γ) / 4 := by field_simp; ring
  have e2 : r * D ^ (1 - e) ≤ D ^ (1 - γ) / 4 := by
    have := mul_le_mul_of_nonneg_left h2 hr.le
    calc r * D ^ (1 - e) ≤ r * (1 / (4 * r) * D ^ (1 - γ)) := this
      _ = D ^ (1 - γ) / 4 := by field_simp
  nlinarith

end PS

open Finset Filter PS in
/-- **Chromatic index under polynomial codegrees.** -/
theorem chromatic_index_polynomial (r : ℕ) (hr : 2 ≤ r) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ D₀ : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V))
      (D : ℝ), D₀ ≤ D → IsUniform H r → (∀ v, (degree H v : ℝ) ≤ D) →
      (∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ D ^ (1 - δ)) →
      (H.card : ℝ) ≤ Real.exp (D ^ γ) →
      ∃ (m : ℕ) (c : Finset V → Fin m), (m : ℝ) ≤ D + D ^ (1 - γ) ∧
        IsProperEdgeColouring H m c := by
  set e : ℝ := δ / (50 * ((r + 1 : ℕ) : ℝ) ^ 2) with he_def
  have hR : (3 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by push_cast; exact_mod_cast (by omega : 3 ≤ r + 1)
  have he0 : 0 < e := by positivity
  have he1 : e < 1 := by
    rw [he_def, div_lt_one (by positivity)]; nlinarith
  have heδ : e < δ := by
    have h50 : (1 : ℝ) < 50 * ((r + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    rw [he_def, div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left h50 hδ0]
  set γ : ℝ := min (e ^ 2 / 2) ((1 - δ) / 2) with hγ_def
  have hγ0 : 0 < γ := lt_min (by positivity) (by linarith)
  have hγe2 : γ < e ^ 2 := by
    have := sq_pos_of_pos he0
    have : γ ≤ e ^ 2 / 2 := min_le_left _ _
    linarith
  have he2e : e ^ 2 < e := by nlinarith
  have hγδ : δ < 1 - γ := by
    have : γ ≤ (1 - δ) / 2 := min_le_right _ _
    linarith
  have hγ1 : γ < 1 := by linarith
  obtain ⟨Δ₀, hT⟩ := theorem_1_2 δ hδ0 hδ1 (r + 1) (by omega)
  have hrR : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp ((eventually_ge_atTop Δ₀).and
    ((eventually_ge_atTop (max 2 (r : ℝ))).and
    ((eventually_mul_exp_le_exp hγe2 (by positivity)).and
    (eventually_colour_count (r : ℝ) hrR (e := e) hγδ (by linarith) hγ1))))
  refine ⟨γ, hγ0, D₀, fun V _ _ H D hD huni hdeg hcod hcard => ?_⟩
  obtain ⟨hΔ₀, hD2, hexp, hcount⟩ := hD₀ D hD
  have hD2' : (2 : ℝ) ≤ D := (le_max_left _ _).trans hD2
  have hDr : (r : ℝ) ≤ D := (le_max_right _ _).trans hD2
  have hDpos : 0 < D := by linarith
  set C : ℕ := ⌊D⌋₊ with hC_def
  have hCD : (C : ℝ) ≤ D := Nat.floor_le hDpos.le
  have hDC : D < C + 1 := Nat.lt_floor_add_one D
  have hC0 : 0 < C := by
    have : (0 : ℝ) < C := by linarith
    exact_mod_cast this
  have hne : ∀ f ∈ H, f.Nonempty := fun f hf => by
    rw [← card_pos, huni f hf]; omega
  set G := colourHyp H C with hG_def
  set s : Finset V := H.biUnion id with hs_def
  -- hypotheses of Theorem 1.2 for the colour hypergraph
  have hGuni : IsUniform G (r + 1) := colourHyp_uniform huni
  have hGdeg : ∀ y, (degree G y : ℝ) ≤ D := by
    intro y
    rcases y with f | ⟨v, c⟩
    · exact (Nat.cast_le.mpr (degree_colourHyp_inl H f)).trans hCD
    · exact (Nat.cast_le.mpr (degree_colourHyp_inr H v c)).trans (hdeg v)
  have hone : (1 : ℝ) ≤ D ^ (1 - δ) := Real.one_le_rpow (by linarith) (by linarith)
  have hGcod : ∀ y z, y ≠ z → (codegree G y z : ℝ) ≤ D ^ (1 - δ) := by
    intro y z hyz
    rcases codegree_colourHyp_le (C := C) H y z hyz with h | ⟨u, v, huv, h⟩
    · exact (Nat.cast_le.mpr h).trans (by simpa using hone)
    · exact (Nat.cast_le.mpr h).trans (hcod u v huv)
  have hcap : D * Real.exp (D ^ γ) ≤ Real.exp (D ^ ((δ / (50 * ((r + 1 : ℕ) : ℝ) ^ 2)) ^ 2)) :=
    hexp
  have hGcard : (G.card : ℝ) ≤ Real.exp (D ^ ((δ / (50 * ((r + 1 : ℕ) : ℝ) ^ 2)) ^ 2)) := by
    have h1 : (G.card : ℝ) ≤ H.card * C := by exact_mod_cast card_colourHyp_le H
    have h2 : (H.card : ℝ) * C ≤ Real.exp (D ^ γ) * D :=
      mul_le_mul hcard hCD (Nat.cast_nonneg _) (Real.exp_pos _).le
    linarith
  have hscard : (Fintype.card {v // v ∈ s} : ℝ) ≤
      Real.exp (D ^ ((δ / (50 * ((r + 1 : ℕ) : ℝ) ^ 2)) ^ 2)) := by
    rw [Fintype.card_coe]
    have h1 : s.card ≤ ∑ f ∈ H, (id f).card := card_biUnion_le
    have h2 : ∑ f ∈ H, (id f).card = H.card * r := by
      rw [sum_const_nat (m := r) (fun f hf => by simpa using huni f hf)]
    have h3 : (s.card : ℝ) ≤ H.card * r := by exact_mod_cast h2 ▸ h1
    have h4 : (H.card : ℝ) * r ≤ Real.exp (D ^ γ) * D :=
      mul_le_mul hcard hDr (Nat.cast_nonneg _) (Real.exp_pos _).le
    linarith
  obtain ⟨M, hMG, hM, hW⟩ := hT D hΔ₀ (Finset V ⊕ (V × Fin C)) G hGuni hGdeg hGcod hGcard
    {v // v ∈ s} (fun v => wv v.1) (fun k x _ => wv_nonneg _ _) hscard
  -- the leftover hypergraph has small degrees
  set L := H \ col H M with hL_def
  set Lb : ℝ := 2 * D ^ δ + 2 + D ^ (1 - e) with hLb_def
  have hDδ : 0 ≤ D ^ δ := Real.rpow_nonneg hDpos.le _
  have hDe : 0 ≤ D ^ (1 - e) := Real.rpow_nonneg hDpos.le _
  have hLdeg : ∀ v, (degree L v : ℝ) ≤ Lb := by
    intro v
    have hsplit := degree_sdiff_col H M v
    have hsplitR : (degree L v : ℝ) =
        degree H v - (((col H M).filter (fun f => v ∈ f)).card : ℝ) := by
      rw [← hsplit]; push_cast; ring
    by_cases hv : v ∈ s
    · by_cases hbig : D ^ (1 + δ) ≤ (degree H v : ℝ) * C
      · have hcond : ∀ x ∈ G, wv v x * D ^ (1 + δ) ≤ weight (wv v) G := by
          intro x hx
          rw [weight_colourHyp hne]
          have := wv_le_one hx v
          have hp : 0 ≤ D ^ (1 + δ) := Real.rpow_nonneg hDpos.le _
          exact (mul_le_of_le_one_left hp this).trans hbig
        have hk := hW ⟨v, hv⟩ hcond
        simp only at hk
        rw [weight_matching hne hMG hM, weight_colourHyp hne] at hk
        have habs := (abs_le.mp hk).1
        set d : ℝ := (degree H v : ℝ) with hd_def
        have hd0 : 0 ≤ d := Nat.cast_nonneg _
        have hdD : d ≤ D := hdeg v
        have hDneg : D ^ (-e) * (d * C / D) ≤ D ^ (1 - e) := by
          have h1 : d * C / D ≤ D := by
            rw [div_le_iff₀ hDpos]
            exact mul_le_mul hdD hCD (Nat.cast_nonneg _) hDpos.le
          have h2 : D ^ (-e) * D = D ^ (1 - e) := by
            rw [show (1 - e) = -e + 1 by ring, Real.rpow_add hDpos, Real.rpow_one]
          calc D ^ (-e) * (d * C / D) ≤ D ^ (-e) * D :=
                mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hDpos.le _)
            _ = _ := h2
        have hdC : d - d * C / D ≤ 1 := by
          have : d - d * C / D = d * (D - C) / D := by field_simp
          rw [this, div_le_one hDpos]
          have : D - C ≤ 1 := by linarith
          calc d * (D - C) ≤ d * 1 := mul_le_mul_of_nonneg_left this hd0
            _ ≤ D := by linarith
        rw [hsplitR]
        linarith
      · push Not at hbig
        have hCD2 : D ≤ 2 * C := by linarith
        have hdsmall : (degree H v : ℝ) ≤ 2 * D ^ δ := by
          have hpow : D ^ (1 + δ) = D * D ^ δ := by
            rw [Real.rpow_add hDpos, Real.rpow_one]
          rw [hpow] at hbig
          by_contra hcon
          push Not at hcon
          have hC0' : (0 : ℝ) ≤ C := Nat.cast_nonneg _
          have h1 := mul_le_mul_of_nonneg_right hcon.le hC0'
          have h2 := mul_le_mul_of_nonneg_right hCD2 hDδ
          linarith
        have : (degree L v : ℝ) ≤ degree H v := by
          rw [hsplitR]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
            (((col H M).filter (fun f => v ∈ f)).card : ℝ))]
        linarith
    · have h0 : degree H v = 0 := by
        unfold degree
        rw [card_eq_zero, filter_eq_empty_iff]
        intro f hf hvf
        exact hv (mem_biUnion.mpr ⟨f, hf, hvf⟩)
      have : degree L v ≤ degree H v := degree_mono' sdiff_subset v
      rw [h0] at this
      have : (degree L v : ℝ) = 0 := by exact_mod_cast Nat.le_zero.mp this
      rw [this]; positivity
  set Δ' : ℕ := ⌊Lb⌋₊ with hΔ'_def
  have hLdeg' : ∀ v, degree L v ≤ Δ' := fun v => Nat.le_floor (hLdeg v)
  obtain ⟨c₂, hc₂⟩ := exists_greedy_colouring r Δ' L
    (fun f hf => huni f (sdiff_subset hf)) hLdeg'
  have hglue := (colOf_proper H hM hC0).glue hc₂
  rw [union_sdiff_of_subset (col_subset H M)] at hglue
  refine ⟨C + (r * Δ' + 1), _, ?_, hglue⟩
  have hΔ'le : (Δ' : ℝ) ≤ Lb := Nat.floor_le (by positivity)
  push_cast
  have : (r : ℝ) * Δ' ≤ r * Lb := mul_le_mul_of_nonneg_left hΔ'le hrR.le
  linarith

end Pseudorandom

end FlattenedPS20


/-!
Hurley-Pirot first-moment coloring for locally sparse graphs, plus reduction from
linear hypergraphs with r <= |A| < 2*r, r >= 50000, 10^9 * r^2 <= n.
-/

namespace E19HurleyPirot

open Finset
open scoped BigOperators

section ConvexHelper

/-- Auxiliary function f(x) = x * exp(-a / x) on [0, infinity); note f(0) = 0 in Lean. -/
noncomputable def xExpNegDiv (a x : ℝ) : ℝ := x * Real.exp (-a / x)

lemma xExpNegDiv_zero (a : ℝ) : xExpNegDiv a 0 = 0 := by
  simp [xExpNegDiv]

lemma xExpNegDiv_nonneg (a : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ xExpNegDiv a x := by
  unfold xExpNegDiv
  exact mul_nonneg hx (Real.exp_pos _).le

lemma xExpNegDiv_monotoneOn {a : ℝ} (ha : 0 ≤ a) :
    MonotoneOn (xExpNegDiv a) (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with rfl | hxpos
  · rw [xExpNegDiv_zero]; exact xExpNegDiv_nonneg a hy
  · have hypos : 0 < y := lt_of_lt_of_le hxpos hxy
    unfold xExpNegDiv
    apply mul_le_mul hxy _ (Real.exp_pos _).le hypos.le
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left ha hxpos hxy

lemma hasDerivAt_xExpNegDiv {a x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (xExpNegDiv a) ((1 + a / x) * Real.exp (-a / x)) x := by
  have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx
  have h1 : HasDerivAt (fun t : ℝ => -a / t) (a / x ^ 2) x := by
    have hm := hinv.const_mul (-a)
    have hfun : (fun t : ℝ => -a * t⁻¹) = (fun t : ℝ => -a / t) := funext fun t => (div_eq_mul_inv (-a) t).symm
    have hval : -a * -(x ^ 2)⁻¹ = a / x ^ 2 := by field_simp [hx]
    rwa [hfun, hval] at hm
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-a / t))
      (Real.exp (-a / x) * (a / x ^ 2)) x := h1.exp
  have h3 := (hasDerivAt_id x).mul h2
  have hval : 1 * Real.exp (-a / x) + id x * (Real.exp (-a / x) * (a / x ^ 2)) =
      (1 + a / x) * Real.exp (-a / x) := by
    simp only [id_eq]
    field_simp [hx]
  rw [hval] at h3
  exact h3

lemma hasDerivAt_xExpNegDiv_deriv {a x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => (1 + a / t) * Real.exp (-a / t))
      (a ^ 2 / x ^ 3 * Real.exp (-a / x)) x := by
  have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx
  have h0 : HasDerivAt (fun t : ℝ => 1 + a / t) (-(a / x ^ 2)) x := by
    have hm := (hinv.const_mul a).const_add (1 : ℝ)
    have hfun : (fun t : ℝ => 1 + a * t⁻¹) = (fun t : ℝ => 1 + a / t) := funext fun t => by rw [div_eq_mul_inv]
    have hval : a * -(x ^ 2)⁻¹ = -(a / x ^ 2) := by field_simp [hx]
    rwa [hfun, hval] at hm
  have h1 : HasDerivAt (fun t : ℝ => -a / t) (a / x ^ 2) x := by
    have hm := hinv.const_mul (-a)
    have hfun : (fun t : ℝ => -a * t⁻¹) = (fun t : ℝ => -a / t) := funext fun t => (div_eq_mul_inv (-a) t).symm
    have hval : -a * -(x ^ 2)⁻¹ = a / x ^ 2 := by field_simp [hx]
    rwa [hfun, hval] at hm
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-a / t))
      (Real.exp (-a / x) * (a / x ^ 2)) x := h1.exp
  have h3 := h0.mul h2
  have hval : -(a / x ^ 2) * Real.exp (-a / x) + (1 + a / x) * (Real.exp (-a / x) * (a / x ^ 2)) =
      a ^ 2 / x ^ 3 * Real.exp (-a / x) := by field_simp [hx]; ring
  rw [hval] at h3
  exact h3

lemma convexOn_Ioi_xExpNegDiv (a : ℝ) :
    ConvexOn ℝ (Set.Ioi 0) (xExpNegDiv a) := by
  have hdiff : DifferentiableOn ℝ (xExpNegDiv a) (Set.Ioi 0) :=
    fun x hx => (hasDerivAt_xExpNegDiv (ne_of_gt hx)).differentiableAt.differentiableWithinAt
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      deriv (xExpNegDiv a) x = (1 + a / x) * Real.exp (-a / x) :=
    fun x hx => (hasDerivAt_xExpNegDiv (ne_of_gt hx)).deriv
  have hdiff2 : DifferentiableOn ℝ (deriv (xExpNegDiv a)) (Set.Ioi 0) := by
    intro x hx
    have hd : DifferentiableWithinAt ℝ (fun t => (1 + a / t) * Real.exp (-a / t)) (Set.Ioi 0) x :=
      (hasDerivAt_xExpNegDiv_deriv (a := a) (ne_of_gt hx)).differentiableAt.differentiableWithinAt
    exact hd.congr (fun y hy => hderiv y hy) (hderiv x hx)
  refine convexOn_of_deriv2_nonneg (convex_Ioi 0) hdiff.continuousOn
    (by simpa [interior_Ioi] using hdiff) (by simpa [interior_Ioi] using hdiff2) ?_
  intro x hx
  rw [interior_Ioi] at hx
  have hEq : deriv (xExpNegDiv a) =ᶠ[nhds x] (fun t => (1 + a / t) * Real.exp (-a / t)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact hderiv y hy
  change 0 ≤ deriv (deriv (xExpNegDiv a)) x
  rw [Filter.EventuallyEq.deriv_eq hEq, (hasDerivAt_xExpNegDiv_deriv (ne_of_gt hx)).deriv]
  have hxpos : 0 < x := hx
  positivity

lemma convexOn_Ici_xExpNegDiv {a : ℝ} (ha : 0 ≤ a) :
    ConvexOn ℝ (Set.Ici 0) (xExpNegDiv a) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy α β hα hβ hsum
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with rfl | hxpos
  · rcases eq_or_lt_of_le (show (0 : ℝ) ≤ y from hy) with rfl | hypos
    · simp [xExpNegDiv_zero]
    · simp only [smul_eq_mul, mul_zero, zero_add, xExpNegDiv_zero]
      rcases eq_or_lt_of_le hβ with rfl | hβpos
      · simp [xExpNegDiv_zero]
      · unfold xExpNegDiv
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hβpos.le
        apply mul_le_mul_of_nonneg_left _ hypos.le
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left ha (mul_pos hβpos hypos) (by nlinarith)
  · rcases eq_or_lt_of_le (show (0 : ℝ) ≤ y from hy) with rfl | hypos
    · simp only [smul_eq_mul, mul_zero, add_zero, xExpNegDiv_zero]
      rcases eq_or_lt_of_le hα with rfl | hαpos
      · simp [xExpNegDiv_zero]
      · unfold xExpNegDiv
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hαpos.le
        apply mul_le_mul_of_nonneg_left _ hxpos.le
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left ha (mul_pos hαpos hxpos) (by nlinarith)
    · exact (convexOn_Ioi_xExpNegDiv a).2 hxpos hypos hα hβ hsum

lemma one_sub_inv_ge_exp {m : ℝ} (hm : 1 < m) :
    Real.exp (-(1 / (m - 1))) ≤ 1 - 1 / m := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m - 1 := by linarith
  have h1 : 1 + 1 / (m - 1) ≤ Real.exp (1 / (m - 1)) := by
    linarith [Real.add_one_le_exp (1 / (m - 1))]
  have h2 : 1 + 1 / (m - 1) = m / (m - 1) := by field_simp [hm1.ne']; ring
  rw [h2] at h1
  rw [Real.exp_neg]
  have h3 : (Real.exp (1 / (m - 1)))⁻¹ ≤ (m / (m - 1))⁻¹ :=
    inv_anti₀ (div_pos hm0 hm1) h1
  calc (Real.exp (1 / (m - 1)))⁻¹ ≤ (m / (m - 1))⁻¹ := h3
    _ = 1 - 1 / m := by field_simp [hm0.ne', hm1.ne']

lemma sum_exp_neg_ge_xExpNegDiv {ι : Type*} (s : Finset ι) (w : ι → ℝ) {a : ℝ}
    (hsum : ∑ x ∈ s, w x ≤ a) :
    xExpNegDiv a (s.card : ℝ) ≤ ∑ x ∈ s, Real.exp (-(w x)) := by
  by_cases hs : s.Nonempty
  · have hcard : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
    have hjen := convexOn_exp.map_sum_le (t := s)
      (w := fun _ => (s.card : ℝ)⁻¹) (p := fun x => -(w x))
      (fun _ _ => inv_nonneg.mpr hcard.le)
      (by simp [hcard.ne'])
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjen
    have hle : -a / (s.card : ℝ) ≤ (s.card : ℝ)⁻¹ * ∑ x ∈ s, -(w x) := by
      rw [Finset.sum_neg_distrib, mul_neg, neg_div, inv_mul_eq_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right hsum hcard.le
    have h1 : Real.exp (-a / (s.card : ℝ)) ≤ (s.card : ℝ)⁻¹ * ∑ x ∈ s, Real.exp (-(w x)) :=
      (Real.exp_le_exp.mpr hle).trans hjen
    unfold xExpNegDiv
    calc (s.card : ℝ) * Real.exp (-a / (s.card : ℝ))
        ≤ (s.card : ℝ) * ((s.card : ℝ)⁻¹ * ∑ x ∈ s, Real.exp (-(w x))) :=
          mul_le_mul_of_nonneg_left h1 hcard.le
      _ = ∑ x ∈ s, Real.exp (-(w x)) := by field_simp [hcard.ne']
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    simp [xExpNegDiv_zero]

end ConvexHelper

section ListColorings

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (adj : V → V → Prop) [DecidableRel adj]

/-- Restrict a coloring to a subset H by zeroing out vertices outside H. -/
def restrict {k : ℕ} [NeZero k] (H : Finset V) (c : V → Fin k) : V → Fin k :=
  fun v => if v ∈ H then c v else 0

omit [Fintype V] in
lemma restrict_apply_of_mem {k : ℕ} [NeZero k] {H : Finset V} {c : V → Fin k} {v : V} (hv : v ∈ H) :
    restrict H c v = c v := if_pos hv

omit [Fintype V] in
lemma restrict_apply_of_not_mem {k : ℕ} [NeZero k] {H : Finset V} {c : V → Fin k} {v : V} (hv : v ∉ H) :
    restrict H c v = 0 := if_neg hv

omit [Fintype V] in
lemma restrict_restrict {k : ℕ} [NeZero k] {H₁ H₂ : Finset V} (h : H₁ ⊆ H₂) (c : V → Fin k) :
    restrict H₁ (restrict H₂ c) = restrict H₁ c := by
  funext v
  by_cases hv : v ∈ H₁
  · simp [restrict, hv, h hv]
  · simp [restrict, hv]

/-- Proper list colorings of X, normalized to 0 outside X. -/
def listCols {k : ℕ} [NeZero k] (X : Finset V) (L : V → Finset (Fin k)) : Finset (V → Fin k) :=
  Finset.univ.filter fun c =>
    (∀ v, v ∉ X → c v = 0) ∧
    (∀ v ∈ X, c v ∈ L v) ∧
    (∀ u ∈ X, ∀ w ∈ X, adj u w → c u ≠ c w)

/-- Available colors at v given a coloring c on H. -/
def avail {k : ℕ} (H : Finset V) (L : V → Finset (Fin k)) (c : V → Fin k) (v : V) : Finset (Fin k) :=
  (L v).filter fun x => ∀ u ∈ H, adj u v → c u ≠ x

lemma card_avail_ge {k : ℕ} (H : Finset V) (L : V → Finset (Fin k)) (c : V → Fin k) (v : V) :
    (L v).card - (H.filter (fun u => adj u v)).card ≤ (avail adj H L c v).card := by
  have hsub : L v \ avail adj H L c v ⊆ (H.filter (fun u => adj u v)).image c := by
    intro x hx
    rw [mem_sdiff] at hx
    unfold avail at hx
    rw [mem_filter] at hx
    push Not at hx
    obtain ⟨u, huH, hadj, hcu⟩ := hx.2 hx.1
    exact mem_image.mpr ⟨u, mem_filter.mpr ⟨huH, hadj⟩, hcu⟩
  have hle : (L v \ avail adj H L c v).card ≤ (H.filter (fun u => adj u v)).card :=
    (card_le_card hsub).trans card_image_le
  have hav : avail adj H L c v ⊆ L v := filter_subset _ _
  have hsd := card_sdiff_add_card_eq_card hav
  omega

/-- Fiber decomposition for inserting one vertex v not in X. -/
lemma card_listCols_insert_filter {k : ℕ} [NeZero k]
    (hsym : ∀ u w, adj u w → adj w u) (hirr : ∀ u, ¬ adj u u)
    {X : Finset V} {v : V} (hv : v ∉ X) (L : V → Finset (Fin k))
    (P : (V → Fin k) → Prop) [DecidablePred P]
    (Q : Fin k → Prop) [DecidablePred Q] :
    ((listCols adj (insert v X) L).filter (fun c => P (restrict X c) ∧ Q (c v))).card =
      ∑ c' ∈ (listCols adj X L).filter P, ((avail adj X L c' v).filter Q).card := by
  let S := (listCols adj (insert v X) L).filter (fun c => P (restrict X c) ∧ Q (c v))
  let T := (listCols adj X L).filter P
  have hmaps : ∀ c ∈ S, restrict X c ∈ T := by
    intro c hc
    simp only [S, T, listCols, mem_filter, mem_univ, true_and] at hc ⊢
    refine ⟨⟨?_, ?_, ?_⟩, hc.2.1⟩
    · intro w hw; exact restrict_apply_of_not_mem hw
    · intro w hw; rw [restrict_apply_of_mem hw]; exact hc.1.2.1 w (mem_insert_of_mem hw)
    · intro u hu w hw hadj
      rw [restrict_apply_of_mem hu, restrict_apply_of_mem hw]
      exact hc.1.2.2 u (mem_insert_of_mem hu) w (mem_insert_of_mem hw) hadj
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun c' hc' => ?_
  simp only [listCols, mem_filter, mem_univ, true_and] at hc'
  refine Finset.card_bij (fun c _ => c v) ?_ ?_ ?_
  · intro c hc
    simp only [S, listCols, mem_filter, mem_univ, true_and] at hc
    obtain ⟨⟨⟨_, hL, hprop⟩, _, hQv⟩, hres⟩ := hc
    rw [mem_filter]
    refine ⟨?_, hQv⟩
    unfold avail
    rw [mem_filter]
    refine ⟨hL v (mem_insert_self v X), fun u huX hadj => ?_⟩
    have hcu : c' u = c u := by
      have := congrFun hres u
      simpa [restrict, huX] using this.symm
    rw [hcu]
    exact hprop u (mem_insert_of_mem huX) v (mem_insert_self v X) hadj
  · intro c₁ hc₁ c₂ hc₂ hveq
    simp only [S, listCols, mem_filter, mem_univ, true_and] at hc₁ hc₂
    funext w
    by_cases hwv : w = v
    · subst hwv; exact hveq
    · by_cases hwX : w ∈ X
      · have h1 := congrFun hc₁.2 w
        have h2 := congrFun hc₂.2 w
        simp only [restrict, hwX, ↓reduceIte] at h1 h2
        rw [h1, h2]
      · have hwI : w ∉ insert v X := by simp [hwv, hwX]
        rw [hc₁.1.1.1 w hwI, hc₂.1.1.1 w hwI]
  · intro x hx
    rw [mem_filter] at hx
    unfold avail at hx
    rw [mem_filter] at hx
    refine ⟨Function.update c' v x, ?_, Function.update_self v x c'⟩
    simp only [S, listCols, mem_filter, mem_univ, true_and]
    have hres : restrict X (Function.update c' v x) = c' := by
      funext w
      by_cases hwX : w ∈ X
      · have hne : w ≠ v := fun h => hv (h ▸ hwX)
        simp [restrict, hwX, Function.update_of_ne hne]
      · simp [restrict, hwX, hc'.1.1 w hwX]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, hres⟩
    · intro w hw
      have hwv : w ≠ v := fun h => hw (h ▸ mem_insert_self v X)
      have hwX : w ∉ X := fun h => hw (mem_insert_of_mem h)
      rw [Function.update_of_ne hwv]
      exact hc'.1.1 w hwX
    · intro w hw
      rcases mem_insert.mp hw with rfl | hwX
      · rw [Function.update_self]; exact hx.1.1
      · have hwv : w ≠ v := fun h => hv (h ▸ hwX)
        rw [Function.update_of_ne hwv]; exact hc'.1.2.1 w hwX
    · intro u hu w hw hadj
      rcases mem_insert.mp hu with huEq | huX <;> rcases mem_insert.mp hw with hwEq | hwX
      · rw [huEq, hwEq] at hadj; exact (hirr v hadj).elim
      · have hwv : w ≠ v := fun h => hv (h ▸ hwX)
        rw [huEq, Function.update_self, Function.update_of_ne hwv]
        exact (hx.1.2 w hwX (hsym _ _ (huEq ▸ hadj))).symm
      · have huv : u ≠ v := fun h => hv (h ▸ huX)
        rw [hwEq, Function.update_of_ne huv, Function.update_self]
        exact hx.1.2 u huX (hwEq ▸ hadj)
      · have huv : u ≠ v := fun h => hv (h ▸ huX)
        have hwv : w ≠ v := fun h => hv (h ▸ hwX)
        rw [Function.update_of_ne huv, Function.update_of_ne hwv]
        exact hc'.1.2.2 u huX w hwX hadj
    · rw [hres]; exact hc'.2
    · rw [Function.update_self]; exact hx.2

/-- Lemma 2.1 of Hurley-Pirot (2021): avoidance probability for a single color x on X. -/
lemma lemma_maxdeg {k : ℕ} [NeZero k]
    (hsym : ∀ u w, adj u w → adj w u) (hirr : ∀ u, ¬ adj u u)
    (X : Finset V) (L : V → Finset (Fin k))
    (hdeg : ∀ u ∈ X, (X.filter (fun w => adj w u)).card < (L u).card)
    (x : Fin k) :
    ∀ S ⊆ X,
      ((listCols adj X L).card : ℝ) *
        ∏ u ∈ S.filter (fun u => x ∈ L u),
          (1 - 1 / ((L u).card - (X.filter (fun w => adj w u)).card : ℝ)) ≤
      (((listCols adj X L).filter (fun c => ∀ u ∈ S, c u ≠ x)).card : ℝ) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert v S hvS ih =>
    intro hSX
    have hvX : v ∈ X := hSX (mem_insert_self v S)
    have hSub : S ⊆ X := (subset_insert v S).trans hSX
    have hIH := ih hSub
    let X' := X.erase v
    have hvX' : v ∉ X' := notMem_erase v X
    have hXeq : insert v X' = X := insert_erase hvX
    let P : (V → Fin k) → Prop := fun c => ∀ u ∈ S, c u ≠ x
    have hstep1 : ((listCols adj X L).filter (fun c => ∀ u ∈ insert v S, c u ≠ x)).card =
        ∑ c' ∈ (listCols adj X' L).filter P, ((avail adj X' L c' v).filter (· ≠ x)).card := by
      have hrewrite : (listCols adj X L).filter (fun c => ∀ u ∈ insert v S, c u ≠ x) =
          (listCols adj (insert v X') L).filter (fun c => P (restrict X' c) ∧ c v ≠ x) := by
        rw [hXeq]
        ext c
        simp only [mem_filter, P, mem_insert, forall_eq_or_imp]
        constructor
        · rintro ⟨hc, hvx, hSx⟩
          refine ⟨hc, fun u huS => ?_, hvx⟩
          have huX' : u ∈ X' := mem_erase.mpr ⟨fun h => hvS (h ▸ huS), hSub huS⟩
          rw [restrict_apply_of_mem huX']
          exact hSx u huS
        · rintro ⟨hc, hSx, hvx⟩
          refine ⟨hc, hvx, fun u huS => ?_⟩
          have huX' : u ∈ X' := mem_erase.mpr ⟨fun h => hvS (h ▸ huS), hSub huS⟩
          have := hSx u huS
          rwa [restrict_apply_of_mem huX'] at this
      rw [hrewrite, card_listCols_insert_filter adj hsym hirr hvX' L P (· ≠ x)]
    have hstep0 : ((listCols adj X L).filter (fun c => ∀ u ∈ S, c u ≠ x)).card =
        ∑ c' ∈ (listCols adj X' L).filter P, (avail adj X' L c' v).card := by
      have hrewrite : (listCols adj X L).filter (fun c => ∀ u ∈ S, c u ≠ x) =
          (listCols adj (insert v X') L).filter (fun c => P (restrict X' c) ∧ (fun _ => True) (c v)) := by
        rw [hXeq]
        ext c
        simp only [mem_filter, P, and_true]
        constructor
        · rintro ⟨hc, hSx⟩
          refine ⟨hc, fun u huS => ?_⟩
          have huX' : u ∈ X' := mem_erase.mpr ⟨fun h => hvS (h ▸ huS), hSub huS⟩
          rw [restrict_apply_of_mem huX']
          exact hSx u huS
        · rintro ⟨hc, hSx⟩
          refine ⟨hc, fun u huS => ?_⟩
          have huX' : u ∈ X' := mem_erase.mpr ⟨fun h => hvS (h ▸ huS), hSub huS⟩
          have := hSx u huS
          rwa [restrict_apply_of_mem huX'] at this
      rw [hrewrite, card_listCols_insert_filter adj hsym hirr hvX' L P (fun _ => True)]
      simp
    have hdeg_eq : (X'.filter (fun w => adj w v)).card = (X.filter (fun w => adj w v)).card := by
      congr 1; ext w
      simp only [X', mem_filter, mem_erase]
      exact ⟨fun ⟨⟨_, hX⟩, ha⟩ => ⟨hX, ha⟩, fun ⟨hX, ha⟩ => ⟨⟨fun h => hirr v (h ▸ ha), hX⟩, ha⟩⟩
    by_cases hxL : x ∈ L v
    · have hfilt : (insert v S).filter (fun u => x ∈ L u) = insert v (S.filter (fun u => x ∈ L u)) := by
        rw [filter_insert, if_pos hxL]
      have hvNot : v ∉ S.filter (fun u => x ∈ L u) := fun h => hvS (mem_filter.mp h).1
      rw [hfilt, prod_insert hvNot]
      have hpos : (0 : ℝ) < (L v).card - (X.filter (fun w => adj w v)).card := by
        have hlt : ((X.filter (fun w => adj w v)).card : ℝ) < (L v).card := by
          exact_mod_cast hdeg v hvX
        linarith
      have hfac_nonneg : 0 ≤ 1 - 1 / ((L v).card - (X.filter (fun w => adj w v)).card : ℝ) := by
        have h1 : (1 : ℝ) ≤ (L v).card - (X.filter (fun w => adj w v)).card := by
          have hlt : ((X.filter (fun w => adj w v)).card : ℝ) + 1 ≤ (L v).card := by
            exact_mod_cast hdeg v hvX
          linarith
        rw [sub_nonneg, div_le_one hpos]; exact h1
      have hfib : (1 - 1 / ((L v).card - (X.filter (fun w => adj w v)).card : ℝ)) *
          (((listCols adj X L).filter (fun c => ∀ u ∈ S, c u ≠ x)).card : ℝ) ≤
          (((listCols adj X L).filter (fun c => ∀ u ∈ insert v S, c u ≠ x)).card : ℝ) := by
        rw [hstep1, hstep0]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun c' _ => ?_
        have hge : ((L v).card - (X.filter (fun w => adj w v)).card : ℝ) ≤ (avail adj X' L c' v).card := by
          have := card_avail_ge adj X' L c' v
          rw [hdeg_eq] at this
          have hlt := hdeg v hvX
          have : (L v).card - (X.filter (fun w => adj w v)).card ≤ (avail adj X' L c' v).card := this
          have hsub_cast : ((L v).card - (X.filter (fun w => adj w v)).card : ℝ) =
              (((L v).card - (X.filter (fun w => adj w v)).card : ℕ) : ℝ) := by
            rw [Nat.cast_sub hlt.le]
          rw [hsub_cast]; exact_mod_cast this
        have hmpos : (0 : ℝ) < (avail adj X' L c' v).card := lt_of_lt_of_le hpos hge
        have hcard_ne : ((avail adj X' L c' v).card : ℝ) - 1 ≤
            (((avail adj X' L c' v).filter (· ≠ x)).card : ℝ) := by
          have heq : (avail adj X' L c' v).filter (· ≠ x) = (avail adj X' L c' v).erase x := by
            ext y; simp [and_comm]
          rw [heq]
          by_cases hxm : x ∈ avail adj X' L c' v
          · rw [card_erase_of_mem hxm, Nat.cast_sub (Finset.one_le_card.mpr ⟨x, hxm⟩)]; simp
          · rw [erase_eq_of_notMem hxm]; linarith
        calc (1 - 1 / ((L v).card - (X.filter (fun w => adj w v)).card : ℝ)) * (avail adj X' L c' v).card
            ≤ (1 - 1 / (avail adj X' L c' v).card) * (avail adj X' L c' v).card := by
              apply mul_le_mul_of_nonneg_right _ hmpos.le
              rw [sub_le_sub_iff_left]
              exact div_le_div_of_nonneg_left zero_le_one hpos hge
          _ = (avail adj X' L c' v).card - 1 := by field_simp [hmpos.ne']
          _ ≤ (((avail adj X' L c' v).filter (· ≠ x)).card : ℝ) := hcard_ne
      calc ((listCols adj X L).card : ℝ) *
            ((1 - 1 / ((L v).card - (X.filter (fun w => adj w v)).card : ℝ)) *
              ∏ u ∈ S.filter (fun u => x ∈ L u),
                (1 - 1 / ((L u).card - (X.filter (fun w => adj w u)).card : ℝ)))
          = (1 - 1 / ((L v).card - (X.filter (fun w => adj w v)).card : ℝ)) *
            (((listCols adj X L).card : ℝ) *
              ∏ u ∈ S.filter (fun u => x ∈ L u),
                (1 - 1 / ((L u).card - (X.filter (fun w => adj w u)).card : ℝ))) := by ring
        _ ≤ (1 - 1 / ((L v).card - (X.filter (fun w => adj w v)).card : ℝ)) *
            (((listCols adj X L).filter (fun c => ∀ u ∈ S, c u ≠ x)).card : ℝ) :=
              mul_le_mul_of_nonneg_left hIH hfac_nonneg
        _ ≤ (((listCols adj X L).filter (fun c => ∀ u ∈ insert v S, c u ≠ x)).card : ℝ) := hfib
    · have hfilt : (insert v S).filter (fun u => x ∈ L u) = S.filter (fun u => x ∈ L u) := by
        rw [filter_insert, if_neg hxL]
      rw [hfilt]
      have heq_cards : ((listCols adj X L).filter (fun c => ∀ u ∈ insert v S, c u ≠ x)).card =
          ((listCols adj X L).filter (fun c => ∀ u ∈ S, c u ≠ x)).card := by
        congr 1; ext c
        simp only [mem_filter, listCols, mem_univ, true_and, mem_insert, forall_eq_or_imp]
        refine ⟨fun ⟨hc, _, hS⟩ => ⟨hc, hS⟩, fun ⟨hc, hS⟩ => ⟨hc, fun hcv => hxL (hcv ▸ hc.2.1 v hvX), hS⟩⟩
      rw [heq_cards]
      exact hIH

end ListColorings

section MainInduction

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (adj : V → V → Prop) [DecidableRel adj]

/-- Constant full palette Fin k. -/
def fullL (k : ℕ) : V → Finset (Fin k) := fun _ => Finset.univ

/-- Proper k-colorings of H (zero outside H). -/
abbrev cols {k : ℕ} [NeZero k] (H : Finset V) : Finset (V → Fin k) :=
  listCols adj H (fullL k)

lemma card_cols_empty {k : ℕ} [NeZero k] : (cols adj (k := k) ∅).card = 1 := by
  have : cols adj (k := k) ∅ = {fun _ => 0} := by
    ext c
    simp only [cols, listCols, mem_filter, mem_univ, true_and, notMem_empty,
      not_false_eq_true, forall_const, mem_singleton, funext_iff]
    simp
  rw [this, card_singleton]

/-- Fiber decomposition for a partition H' = H1 ⊔ X0 where H1 and X0 are disjoint. -/
lemma fiber_sum_disjoint {k : ℕ} [NeZero k]
    (hsym : ∀ u w, adj u w → adj w u)
    {H' H₁ X₀ : Finset V} (hdisj : Disjoint H₁ X₀) (hunion : H₁ ∪ X₀ = H')
    (c₁ : V → Fin k) (hc₁ : c₁ ∈ cols adj (k := k) H₁)
    (g : (V → Fin k) → ℝ) :
    let L₁ : V → Finset (Fin k) := fun u => avail adj H₁ (fullL k) c₁ u
    ∑ c ∈ (cols adj (k := k) H').filter (fun c => restrict H₁ c = c₁), g c =
      ∑ c₂ ∈ listCols adj X₀ L₁, g (fun w => if w ∈ H₁ then c₁ w else c₂ w) := by
  intro L₁
  refine Finset.sum_bij (fun c _ => restrict X₀ c) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [cols, listCols, mem_filter, mem_univ, true_and] at hc ⊢
    obtain ⟨⟨hzero, _, hprop⟩, hres⟩ := hc
    refine ⟨fun w hw => restrict_apply_of_not_mem hw, ?_, ?_⟩
    · intro u huX₀
      rw [restrict_apply_of_mem huX₀]
      unfold L₁ avail fullL
      rw [mem_filter]
      refine ⟨mem_univ _, fun w hwH₁ hadj => ?_⟩
      have hcw : c₁ w = c w := by
        have := congrFun hres w
        simpa [restrict, hwH₁] using this.symm
      rw [hcw]
      exact hprop w (hunion ▸ mem_union_left X₀ hwH₁) u (hunion ▸ mem_union_right H₁ huX₀) hadj
    · intro u hu w hw hadj
      rw [restrict_apply_of_mem hu, restrict_apply_of_mem hw]
      exact hprop u (hunion ▸ mem_union_right H₁ hu) w (hunion ▸ mem_union_right H₁ hw) hadj
  · intro c hc a ha heq
    simp only [cols, listCols, mem_filter, mem_univ, true_and] at hc ha
    funext w
    by_cases hw₁ : w ∈ H₁
    · have h1 := congrFun hc.2 w
      have h2 := congrFun ha.2 w
      simp only [restrict, hw₁, ↓reduceIte] at h1 h2
      rw [h1, h2]
    · by_cases hw₀ : w ∈ X₀
      · have h := congrFun heq w
        simpa [restrict, hw₀] using h
      · have hwH' : w ∉ H' := by rw [← hunion, mem_union]; push Not; exact ⟨hw₁, hw₀⟩
        rw [hc.1.1 w hwH', ha.1.1 w hwH']
  · intro c₂ hc₂
    simp only [listCols, mem_filter, mem_univ, true_and] at hc₂
    simp only [cols, listCols, mem_filter, mem_univ, true_and] at hc₁
    let c : V → Fin k := fun w => if w ∈ H₁ then c₁ w else c₂ w
    have hres₁ : restrict H₁ c = c₁ := by
      funext w
      by_cases hw₁ : w ∈ H₁
      · simp [restrict, c, hw₁]
      · simp [restrict, c, hw₁, hc₁.1 w hw₁]
    have hres₀ : restrict X₀ c = c₂ := by
      funext w
      by_cases hw₀ : w ∈ X₀
      · have hw₁ : w ∉ H₁ := Finset.disjoint_right.mp hdisj hw₀
        simp [restrict, c, hw₀, hw₁]
      · simp [restrict, c, hw₀, hc₂.1 w hw₀]
    refine ⟨c, ?_, hres₀⟩
    simp only [cols, listCols, mem_filter, mem_univ, true_and]
    refine ⟨⟨?_, fun _ _ => mem_univ _, ?_⟩, hres₁⟩
    · intro w hw
      have hw₁ : w ∉ H₁ := fun h => hw (hunion ▸ mem_union_left X₀ h)
      have hw₀ : w ∉ X₀ := fun h => hw (hunion ▸ mem_union_right H₁ h)
      simp [c, hw₁, hc₂.1 w hw₀]
    · intro u hu w hw hadj
      rw [← hunion, mem_union] at hu hw
      rcases hu with hu₁ | hu₀ <;> rcases hw with hw₁ | hw₀
      · simp only [c, hu₁, hw₁, ↓reduceIte]
        exact hc₁.2.2 u hu₁ w hw₁ hadj
      · have hw₁ : w ∉ H₁ := Finset.disjoint_right.mp hdisj hw₀
        simp only [c, hu₁, hw₁, ↓reduceIte]
        have := hc₂.2.1 w hw₀
        unfold L₁ avail at this
        exact (mem_filter.mp this).2 u hu₁ hadj
      · have hu₁ : u ∉ H₁ := Finset.disjoint_right.mp hdisj hu₀
        simp only [c, hu₁, hw₁, ↓reduceIte]
        have := hc₂.2.1 u hu₀
        unfold L₁ avail at this
        exact ((mem_filter.mp this).2 w hw₁ (hsym _ _ hadj)).symm
      · have hu₁ : u ∉ H₁ := Finset.disjoint_right.mp hdisj hu₀
        have hw₁ : w ∉ H₁ := Finset.disjoint_right.mp hdisj hw₀
        simp only [c, hu₁, hw₁, ↓reduceIte]
        exact hc₂.2.2 u hu₀ w hw₀ hadj
  · intro c hc
    simp only [cols, listCols, mem_filter, mem_univ, true_and] at hc
    congr 1; funext w
    by_cases hw₁ : w ∈ H₁
    · have h1 := congrFun hc.2 w
      simp only [restrict, hw₁, ↓reduceIte] at h1
      simpa [hw₁] using h1
    · by_cases hw₀ : w ∈ X₀
      · simp [restrict, hw₁, hw₀]
      · have hwH' : w ∉ H' := by rw [← hunion, mem_union]; push Not; exact ⟨hw₁, hw₀⟩
        simp [restrict, hw₁, hw₀, hc.1.1 w hwH']

set_option maxHeartbeats 800000 in
/-- Hurley-Pirot (2021) first-moment induction for locally sparse graphs. -/
theorem hurley_pirot_induction {k : ℕ} [NeZero k]
    (hsym : ∀ u w, adj u w → adj w u) (hirr : ∀ u, ¬ adj u u)
    (Δ d_max : ℕ)
    (hΔ : ∀ v : V, (Finset.univ.filter (fun u => adj u v)).card ≤ Δ)
    (hd : ∀ v u : V, adj u v → ((Finset.univ.filter (fun w => adj w v)).filter (fun w => adj w u)).card ≤ d_max)
    (ℓ : ℝ) (hℓpos : 0 < ℓ) (_hℓk : ℓ ≤ k)
    (hk0pos : 0 < (k : ℝ) - (Δ : ℝ) * (10 * (d_max + 1 : ℕ) : ℝ) / ℓ)
    (hmain : ℓ ≤ xExpNegDiv ((10 / 9 : ℝ) * (Δ : ℝ))
      ((k : ℝ) - (Δ : ℝ) * (10 * (d_max + 1 : ℕ) : ℝ) / ℓ)) :
    ∀ H : Finset V, 0 < (cols adj (k := k) H).card ∧
      ∀ v ∈ H, ℓ * ((cols adj (k := k) (H.erase v)).card : ℝ) ≤ ((cols adj (k := k) H).card : ℝ) := by
  let t : ℕ := 10 * (d_max + 1)
  let a : ℝ := (10 / 9 : ℝ) * (Δ : ℝ)
  have ha0 : 0 ≤ a := by positivity
  let k0 : ℝ := (k : ℝ) - (Δ : ℝ) * (t : ℝ) / ℓ
  have hk0_eq : k0 = (k : ℝ) - (Δ : ℝ) * (10 * (d_max + 1 : ℕ) : ℝ) / ℓ := by
    unfold k0 t; push_cast; rfl
  have hk0pos' : 0 < k0 := by rw [hk0_eq]; exact hk0pos
  have hmain' : ℓ ≤ xExpNegDiv a k0 := by rw [hk0_eq]; exact hmain
  intro H
  induction hn : H.card using Nat.strong_induction_on generalizing H with
  | h m ih =>
    by_cases hH : H = ∅
    · subst hH
      exact ⟨by rw [card_cols_empty]; omega, fun v hv => (notMem_empty v hv).elim⟩
    · have hstep : ∀ v ∈ H, ℓ * ((cols adj (k := k) (H.erase v)).card : ℝ) ≤
          ((cols adj (k := k) H).card : ℝ) := by
        intro v hvH
        let H' := H.erase v
        have hH'lt : H'.card < m := by rw [← hn]; exact card_erase_lt_of_mem hvH
        obtain ⟨hH'pos, hH'ih⟩ := ih H'.card hH'lt H' rfl
        have hvH' : v ∉ H' := notMem_erase v H
        have hH'eq : insert v H' = H := insert_erase hvH
        -- Express |cols H| as sum of |avail H' c v| over c ∈ cols H'
        have htot : ((cols adj (k := k) H).card : ℝ) =
            ∑ c ∈ cols adj (k := k) H', ((avail adj H' (fullL k) c v).card : ℝ) := by
          have h1 := card_listCols_insert_filter adj hsym hirr hvH' (fullL k) (fun _ => True) (fun _ => True)
          simp only [and_self, filter_true, hH'eq] at h1
          exact_mod_cast h1
        rw [htot]
        -- Neighborhood of v in H' and complement H0
        let N := H'.filter (fun u => adj u v)
        let H₀ := H' \ N
        have hNsub : N ⊆ H' := filter_subset _ _
        have hH₀sub : H₀ ⊆ H' := sdiff_subset
        have hNcard : N.card ≤ Δ :=
          (card_le_card (fun u hu => mem_filter.mpr ⟨mem_univ u, (mem_filter.mp hu).2⟩)).trans (hΔ v)
        -- Good and bad subsets of N depending on c0 ∈ cols H0
        let B₀ : (V → Fin k) → Finset V := fun c₀ =>
          N.filter (fun u => (avail adj H₀ (fullL k) c₀ u).card < t)
        let X₀ : (V → Fin k) → Finset V := fun c₀ =>
          N.filter (fun u => t ≤ (avail adj H₀ (fullL k) c₀ u).card)
        let H₁ : (V → Fin k) → Finset V := fun c₀ => H' \ X₀ c₀
        -- L0(c) := colors not used by B0(restrict H0 c)
        let L₀ : (V → Fin k) → Finset (Fin k) := fun c =>
          Finset.univ.filter (fun x => ∀ u ∈ B₀ (restrict H₀ c), c u ≠ x)
        -- Step A: Markov bound for each u ∈ N
        have hmarkov : ∀ u ∈ N,
            (((cols adj (k := k) H').filter (fun c => u ∈ B₀ (restrict H₀ c))).card : ℝ) ≤
              (t : ℝ) / ℓ * ((cols adj (k := k) H').card : ℝ) := by
          intro u huN
          have huH' : u ∈ H' := hNsub huN
          have hsub_u : H₀ ⊆ H'.erase u := by
            intro w hw
            rw [mem_sdiff] at hw
            exact mem_erase.mpr ⟨fun h => hw.2 (h ▸ huN), hw.1⟩
          let E := (cols adj (k := k) H').filter (fun c => u ∈ B₀ (restrict H₀ c))
          let E' := (cols adj (k := k) H').filter
            (fun c => (avail adj (H'.erase u) (fullL k) (restrict (H'.erase u) c) u).card ≤ t)
          have hEE' : E ⊆ E' := by
            intro c hc
            simp only [E, E', B₀, mem_filter] at hc ⊢
            refine ⟨hc.1, ?_⟩
            have hlt := hc.2.2
            have hav_sub : avail adj (H'.erase u) (fullL k) (restrict (H'.erase u) c) u ⊆
                avail adj H₀ (fullL k) (restrict H₀ c) u := by
              intro x hx
              unfold avail at hx ⊢
              rw [mem_filter] at hx ⊢
              refine ⟨hx.1, fun w hwH₀ hadj => ?_⟩
              have hw' := hsub_u hwH₀
              have h1 := hx.2 w hw' hadj
              simp only [restrict, hw', hwH₀, ↓reduceIte] at h1 ⊢
              exact h1
            exact (card_le_card hav_sub).trans hlt.le
          have hE'card : E'.card ≤ t * (cols adj (k := k) (H'.erase u)).card := by
            have huNot : u ∉ H'.erase u := notMem_erase u H'
            have heq : insert u (H'.erase u) = H' := insert_erase huH'
            have hfib := card_listCols_insert_filter adj hsym hirr huNot (fullL k)
              (fun c'' => (avail adj (H'.erase u) (fullL k) c'' u).card ≤ t) (fun _ => True)
            simp only [and_true, filter_true, heq] at hfib
            change E'.card ≤ _
            rw [show E' = (cols adj (k := k) H').filter
              (fun c => (avail adj (H'.erase u) (fullL k) (restrict (H'.erase u) c) u).card ≤ t) from rfl]
            rw [hfib]
            calc ∑ c'' ∈ (cols adj (k := k) (H'.erase u)).filter
                    (fun c'' => (avail adj (H'.erase u) (fullL k) c'' u).card ≤ t),
                    (avail adj (H'.erase u) (fullL k) c'' u).card
                ≤ ∑ _c'' ∈ (cols adj (k := k) (H'.erase u)).filter
                    (fun c'' => (avail adj (H'.erase u) (fullL k) c'' u).card ≤ t), t :=
                  Finset.sum_le_sum fun c'' hc'' => (mem_filter.mp hc'').2
              _ ≤ ∑ _c'' ∈ cols adj (k := k) (H'.erase u), t :=
                  Finset.sum_le_sum_of_subset (filter_subset _ _)
              _ = (cols adj (k := k) (H'.erase u)).card * t := by simp
              _ = t * (cols adj (k := k) (H'.erase u)).card := mul_comm _ _
          have hih_u := hH'ih u huH'
          have hcard_le : (E.card : ℝ) ≤ (t : ℝ) * ((cols adj (k := k) (H'.erase u)).card : ℝ) := by
            exact_mod_cast (card_le_card hEE').trans hE'card
          calc (E.card : ℝ) ≤ (t : ℝ) * ((cols adj (k := k) (H'.erase u)).card : ℝ) := hcard_le
            _ = (t : ℝ) / ℓ * (ℓ * ((cols adj (k := k) (H'.erase u)).card : ℝ)) := by field_simp [hℓpos.ne']
            _ ≤ (t : ℝ) / ℓ * ((cols adj (k := k) H').card : ℝ) :=
              mul_le_mul_of_nonneg_left hih_u (by positivity)
        -- Step B: Lower bound on sum of |L0(c)|
        have hsumL0 : k0 * ((cols adj (k := k) H').card : ℝ) ≤
            ∑ c ∈ cols adj (k := k) H', ((L₀ c).card : ℝ) := by
          have hpt : ∀ c ∈ cols adj (k := k) H',
              (k : ℝ) - ((B₀ (restrict H₀ c)).card : ℝ) ≤ ((L₀ c).card : ℝ) := by
            intro c _
            have hsub : Finset.univ \ L₀ c ⊆ (B₀ (restrict H₀ c)).image c := by
              intro x hx
              rw [mem_sdiff] at hx
              unfold L₀ at hx
              rw [mem_filter] at hx
              push Not at hx
              obtain ⟨u, hu, hcu⟩ := hx.2 (mem_univ x)
              exact mem_image.mpr ⟨u, hu, hcu⟩
            have hle : (Finset.univ \ L₀ c).card ≤ (B₀ (restrict H₀ c)).card :=
              (card_le_card hsub).trans card_image_le
            have hsd : (Finset.univ \ L₀ c).card + (L₀ c).card = k := by
              rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ, Fintype.card_fin]
            have hnat : k ≤ (L₀ c).card + (B₀ (restrict H₀ c)).card := by omega
            have hreal : (k : ℝ) ≤ ((L₀ c).card : ℝ) + ((B₀ (restrict H₀ c)).card : ℝ) := by
              exact_mod_cast hnat
            linarith
          have hsumB : ∑ c ∈ cols adj (k := k) H', ((B₀ (restrict H₀ c)).card : ℝ) =
              ∑ u ∈ N, (((cols adj (k := k) H').filter (fun c => u ∈ B₀ (restrict H₀ c))).card : ℝ) := by
            have hnat : ∑ c ∈ cols adj (k := k) H', (B₀ (restrict H₀ c)).card =
                ∑ u ∈ N, ((cols adj (k := k) H').filter (fun c => u ∈ B₀ (restrict H₀ c))).card := by
              have h1 : ∀ c, (B₀ (restrict H₀ c)).card =
                  ∑ u ∈ N, if u ∈ B₀ (restrict H₀ c) then 1 else 0 := fun c => by
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
                congr 1; ext u; simp only [mem_filter, B₀, and_self_left]
              simp_rw [h1, Finset.card_filter]
              exact Finset.sum_comm
            exact_mod_cast hnat
          have hsumB_le : ∑ c ∈ cols adj (k := k) H', ((B₀ (restrict H₀ c)).card : ℝ) ≤
              (Δ : ℝ) * (t : ℝ) / ℓ * ((cols adj (k := k) H').card : ℝ) := by
            rw [hsumB]
            calc ∑ u ∈ N, (((cols adj (k := k) H').filter (fun c => u ∈ B₀ (restrict H₀ c))).card : ℝ)
                ≤ ∑ _u ∈ N, ((t : ℝ) / ℓ * ((cols adj (k := k) H').card : ℝ)) :=
                  Finset.sum_le_sum hmarkov
              _ = (N.card : ℝ) * ((t : ℝ) / ℓ * ((cols adj (k := k) H').card : ℝ)) := by simp
              _ ≤ (Δ : ℝ) * ((t : ℝ) / ℓ * ((cols adj (k := k) H').card : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hNcard) (by positivity)
              _ = (Δ : ℝ) * (t : ℝ) / ℓ * ((cols adj (k := k) H').card : ℝ) := by ring
          calc k0 * ((cols adj (k := k) H').card : ℝ)
              = (k : ℝ) * ((cols adj (k := k) H').card : ℝ) -
                (Δ : ℝ) * (t : ℝ) / ℓ * ((cols adj (k := k) H').card : ℝ) := by unfold k0; ring
            _ ≤ ∑ c ∈ cols adj (k := k) H', ((k : ℝ) - ((B₀ (restrict H₀ c)).card : ℝ)) := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm _ (k : ℝ)]
                linarith
            _ ≤ ∑ c ∈ cols adj (k := k) H', ((L₀ c).card : ℝ) := Finset.sum_le_sum hpt
        -- Step C: Fiberwise lower bound sum_c |avail H' c v| >= sum_c f_a(|L0(c)|)
        have hfiber_tot : ∑ c ∈ cols adj (k := k) H', xExpNegDiv a ((L₀ c).card : ℝ) ≤
            ∑ c ∈ cols adj (k := k) H', ((avail adj H' (fullL k) c v).card : ℝ) := by
          -- First group by c0 = restrict H0 c ∈ cols H0
          have hmaps0 : ∀ c ∈ cols adj (k := k) H', restrict H₀ c ∈ cols adj (k := k) H₀ := by
            intro c hc
            simp only [cols, listCols, mem_filter, mem_univ, true_and] at hc ⊢
            exact ⟨fun w hw => restrict_apply_of_not_mem hw, fun _ _ => mem_univ _,
              fun u hu w hw hadj => by
                rw [restrict_apply_of_mem hu, restrict_apply_of_mem hw]
                exact hc.2.2 u (hH₀sub hu) w (hH₀sub hw) hadj⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps0 (f := fun c => xExpNegDiv a ((L₀ c).card : ℝ)),
              ← Finset.sum_fiberwise_of_maps_to hmaps0 (f := fun c => ((avail adj H' (fullL k) c v).card : ℝ))]
          refine Finset.sum_le_sum fun c₀ hc₀ => ?_
          -- Now group the c0-fiber by c1 = restrict (H1 c0) c ∈ cols (H1 c0)
          have hH₁sub : H₁ c₀ ⊆ H' := sdiff_subset
          have hX₀sub : X₀ c₀ ⊆ H' := (filter_subset _ _).trans hNsub
          have hdisj : Disjoint (H₁ c₀) (X₀ c₀) := disjoint_sdiff_self_left
          have hunion : H₁ c₀ ∪ X₀ c₀ = H' := sdiff_union_of_subset hX₀sub
          have hH₀sub₁ : H₀ ⊆ H₁ c₀ := by
            intro w hw
            exact mem_sdiff.mpr ⟨hH₀sub hw, fun hx => (mem_sdiff.mp hw).2 (mem_filter.mp hx).1⟩
          have hB₀sub₁ : B₀ c₀ ⊆ H₁ c₀ := by
            intro w hw
            have hwf := mem_filter.mp hw
            refine mem_sdiff.mpr ⟨hNsub hwf.1, fun hx => ?_⟩
            have hge := (mem_filter.mp hx).2
            omega
          let F₀ := (cols adj (k := k) H').filter (fun c => restrict H₀ c = c₀)
          have hmaps1 : ∀ c ∈ F₀, restrict (H₁ c₀) c ∈ cols adj (k := k) (H₁ c₀) := by
            intro c hc
            have hcH' := (mem_filter.mp hc).1
            simp only [cols, listCols, mem_filter, mem_univ, true_and] at hcH' ⊢
            exact ⟨fun w hw => restrict_apply_of_not_mem hw, fun _ _ => mem_univ _,
              fun u hu w hw hadj => by
                rw [restrict_apply_of_mem hu, restrict_apply_of_mem hw]
                exact hcH'.2.2 u (hH₁sub hu) w (hH₁sub hw) hadj⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps1 (f := fun c => xExpNegDiv a ((L₀ c).card : ℝ)),
              ← Finset.sum_fiberwise_of_maps_to hmaps1 (f := fun c => ((avail adj H' (fullL k) c v).card : ℝ))]
          refine Finset.sum_le_sum fun c₁ hc₁ => ?_
          -- Check if the (c0, c1)-fiber is nonempty; if restrict H0 c1 ≠ c0, it is empty!
          by_cases hcompat : restrict H₀ c₁ = c₀
          · -- Rewrite filter (c ∈ F0 ∧ restrict (H1 c0) c = c1) to (c ∈ cols H' ∧ restrict (H1 c0) c = c1)
            have hfeq : F₀.filter (fun c => restrict (H₁ c₀) c = c₁) =
                (cols adj (k := k) H').filter (fun c => restrict (H₁ c₀) c = c₁) := by
              ext c
              simp only [F₀, mem_filter]
              refine ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, ?_⟩, h3⟩⟩
              rw [← hcompat, ← h3, restrict_restrict hH₀sub₁]
            rw [hfeq]
            let L₁ : V → Finset (Fin k) := fun u => avail adj (H₁ c₀) (fullL k) c₁ u
            -- Rewrite both sums via fiber_sum_disjoint
            rw [fiber_sum_disjoint adj hsym hdisj hunion c₁ hc₁,
                fiber_sum_disjoint adj hsym hdisj hunion c₁ hc₁]
            -- On this fiber, L0 is constant = L0_c1!
            let L₀c₁ : Finset (Fin k) := Finset.univ.filter (fun x => ∀ u ∈ B₀ c₀, c₁ u ≠ x)
            have hL₀const : ∀ c₂ ∈ listCols adj (X₀ c₀) L₁,
                L₀ (fun w => if w ∈ H₁ c₀ then c₁ w else c₂ w) = L₀c₁ := by
              intro c₂ _
              have hres0 : restrict H₀ (fun w => if w ∈ H₁ c₀ then c₁ w else c₂ w) = c₀ := by
                funext w
                by_cases hw : w ∈ H₀
                · have h1 := congrFun hcompat w
                  simp only [restrict, hw, ↓reduceIte, hH₀sub₁ hw] at h1 ⊢
                  exact h1
                · have h1 := congrFun hcompat w
                  simp only [restrict, hw, ↓reduceIte] at h1 ⊢
                  exact h1
              unfold L₀ L₀c₁
              rw [hres0]
              ext x
              simp only [mem_filter, mem_univ, true_and]
              exact ⟨fun h u hu => by simpa [hB₀sub₁ hu] using h u hu,
                     fun h u hu => by simpa [hB₀sub₁ hu] using h u hu⟩
            -- Simplify LHS to |listCols X0 L1| * f_a(|L0c1|)
            have hlhs : ∑ c₂ ∈ listCols adj (X₀ c₀) L₁,
                xExpNegDiv a ((L₀ (fun w => if w ∈ H₁ c₀ then c₁ w else c₂ w)).card : ℝ) =
                ((listCols adj (X₀ c₀) L₁).card : ℝ) * xExpNegDiv a (L₀c₁.card : ℝ) := by
              rw [Finset.sum_congr rfl (fun c₂ hc₂ => by rw [hL₀const c₂ hc₂])]
              simp [nsmul_eq_mul]
            rw [hlhs]
            -- For each c2 ∈ listCols X0 L1, avail H' (glue c1 c2) v contains {x ∈ L0c1 | ∀ u ∈ X0 c0, c2 u ≠ x}
            have hrhs_ge : ∑ x ∈ L₀c₁,
                (((listCols adj (X₀ c₀) L₁).filter (fun c₂ => ∀ u ∈ X₀ c₀, c₂ u ≠ x)).card : ℝ) ≤
                ∑ c₂ ∈ listCols adj (X₀ c₀) L₁,
                  ((avail adj H' (fullL k) (fun w => if w ∈ H₁ c₀ then c₁ w else c₂ w) v).card : ℝ) := by
              have hnat : ∑ x ∈ L₀c₁,
                  ((listCols adj (X₀ c₀) L₁).filter (fun c₂ => ∀ u ∈ X₀ c₀, c₂ u ≠ x)).card ≤
                  ∑ c₂ ∈ listCols adj (X₀ c₀) L₁,
                    (avail adj H' (fullL k) (fun w => if w ∈ H₁ c₀ then c₁ w else c₂ w) v).card := by
                calc ∑ x ∈ L₀c₁, ((listCols adj (X₀ c₀) L₁).filter (fun c₂ => ∀ u ∈ X₀ c₀, c₂ u ≠ x)).card
                    = ∑ c₂ ∈ listCols adj (X₀ c₀) L₁,
                        (L₀c₁.filter (fun x => ∀ u ∈ X₀ c₀, c₂ u ≠ x)).card := by
                      simp_rw [card_filter]
                      exact Finset.sum_comm
                  _ ≤ ∑ c₂ ∈ listCols adj (X₀ c₀) L₁,
                        (avail adj H' (fullL k) (fun w => if w ∈ H₁ c₀ then c₁ w else c₂ w) v).card := by
                      refine Finset.sum_le_sum fun c₂ _ => card_le_card fun x hx => ?_
                      rw [mem_filter] at hx
                      unfold avail fullL
                      rw [mem_filter]
                      refine ⟨mem_univ x, fun u huH' hadj => ?_⟩
                      have huN : u ∈ N := mem_filter.mpr ⟨huH', hadj⟩
                      by_cases huX : u ∈ X₀ c₀
                      · have hu1 : u ∉ H₁ c₀ := Finset.disjoint_right.mp hdisj huX
                        simpa [hu1] using hx.2 u huX
                      · have huB : u ∈ B₀ c₀ :=
                          mem_filter.mpr ⟨huN, Nat.lt_of_not_ge fun hge => huX (mem_filter.mpr ⟨huN, hge⟩)⟩
                        have hu1 : u ∈ H₁ c₀ := hB₀sub₁ huB
                        simpa [hu1] using (mem_filter.mp hx.1).2 u huB
              exact_mod_cast hnat
            -- Check degree condition for lemma_maxdeg on (X0 c0, L1)
            have hL₁_sub : ∀ u ∈ X₀ c₀, L₁ u ⊆ avail adj H₀ (fullL k) c₀ u := by
              intro u _ x hx
              dsimp only [L₁] at hx
              unfold avail at hx ⊢
              rw [mem_filter] at hx ⊢
              refine ⟨hx.1, fun w hwH₀ hadj => ?_⟩
              have hw1 := hH₀sub₁ hwH₀
              have h := hx.2 w hw1 hadj
              have hc0w : c₀ w = c₁ w := by
                have := congrFun hcompat w
                simpa [restrict, hwH₀] using this.symm
              rwa [hc0w]
            have hL₁_gap : ∀ u ∈ X₀ c₀,
                (avail adj H₀ (fullL k) c₀ u).card - d_max ≤
                  (L₁ u).card - ((X₀ c₀).filter (fun w => adj w u)).card := by
              intro u huX
              have huN : u ∈ N := (mem_filter.mp huX).1
              -- Every element of avail H0 c0 u \ L1 u is c1 w for some w ∈ B0 c0 with adj w u
              have hdiff_sub : avail adj H₀ (fullL k) c₀ u \ L₁ u ⊆
                  ((B₀ c₀).filter (fun w => adj w u)).image c₁ := by
                intro x hx
                obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
                dsimp only [L₁] at hx2
                unfold avail fullL at hx2
                rw [mem_filter] at hx2
                push Not at hx2
                obtain ⟨w, hw1, hadj, hcw⟩ := hx2 (mem_univ x)
                have hwNot0 : w ∉ H₀ := by
                  intro hw0
                  have h := (mem_filter.mp hx1).2 w hw0 hadj
                  have hc0w : c₀ w = c₁ w := by
                    have := congrFun hcompat w
                    simpa [restrict, hw0] using this.symm
                  exact h (hc0w.trans hcw)
                have hwN : w ∈ N := by
                  have hwH' := hH₁sub hw1
                  by_contra hwn
                  exact hwNot0 (mem_sdiff.mpr ⟨hwH', hwn⟩)
                have hwB : w ∈ B₀ c₀ := by
                  have hwNotX : w ∉ X₀ c₀ := Finset.disjoint_left.mp hdisj hw1
                  exact mem_filter.mpr ⟨hwN, Nat.lt_of_not_ge fun hge => hwNotX (mem_filter.mpr ⟨hwN, hge⟩)⟩
                exact mem_image.mpr ⟨w, mem_filter.mpr ⟨hwB, hadj⟩, hcw⟩
              have hdiff_le : (avail adj H₀ (fullL k) c₀ u \ L₁ u).card ≤
                  ((B₀ c₀).filter (fun w => adj w u)).card :=
                (card_le_card hdiff_sub).trans card_image_le
              have hBX_disj : Disjoint ((B₀ c₀).filter (fun w => adj w u)) ((X₀ c₀).filter (fun w => adj w u)) :=
                Finset.disjoint_left.mpr fun w h1 h2 => by
                  have hb := (mem_filter.mp (mem_filter.mp h1).1).2
                  have hx := (mem_filter.mp (mem_filter.mp h2).1).2
                  omega
              have hBX_sub : (B₀ c₀).filter (fun w => adj w u) ∪ (X₀ c₀).filter (fun w => adj w u) ⊆
                  (Finset.univ.filter (fun w => adj w v)).filter (fun w => adj w u) := by
                intro w hw
                rw [mem_union] at hw
                rcases hw with hw | hw <;> rw [mem_filter] at hw ⊢
                · exact ⟨mem_filter.mpr ⟨mem_univ w, (mem_filter.mp (mem_filter.mp hw.1).1).2⟩, hw.2⟩
                · exact ⟨mem_filter.mpr ⟨mem_univ w, (mem_filter.mp (mem_filter.mp hw.1).1).2⟩, hw.2⟩
              have hsum_deg : ((B₀ c₀).filter (fun w => adj w u)).card +
                  ((X₀ c₀).filter (fun w => adj w u)).card ≤ d_max := by
                rw [← card_union_of_disjoint hBX_disj]
                exact (card_le_card hBX_sub).trans (hd v u (mem_filter.mp huN).2)
              have hsd := card_sdiff_add_card_eq_card (hL₁_sub u huX)
              omega
            have hdegX₀ : ∀ u ∈ X₀ c₀, ((X₀ c₀).filter (fun w => adj w u)).card < (L₁ u).card := by
              intro u huX
              have hge := hL₁_gap u huX
              have ht := (mem_filter.mp huX).2
              omega
            -- Apply lemma_maxdeg to each x ∈ L0c1
            have hper_x : ∀ x ∈ L₀c₁,
                ((listCols adj (X₀ c₀) L₁).card : ℝ) *
                  Real.exp (- ∑ u ∈ (X₀ c₀).filter (fun u => x ∈ L₁ u),
                    1 / (((avail adj H₀ (fullL k) c₀ u).card : ℝ) - (d_max : ℝ) - 1)) ≤
                (((listCols adj (X₀ c₀) L₁).filter (fun c₂ => ∀ u ∈ X₀ c₀, c₂ u ≠ x)).card : ℝ) := by
              intro x _
              have hmd := lemma_maxdeg adj hsym hirr (X₀ c₀) L₁ hdegX₀ x (X₀ c₀) Subset.rfl
              refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hmd
              rw [← Finset.sum_neg_distrib, Real.exp_sum]
              refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun u hu => ?_
              have huX : u ∈ X₀ c₀ := (mem_filter.mp hu).1
              have ht : t ≤ (avail adj H₀ (fullL k) c₀ u).card := (mem_filter.mp huX).2
              have hm1 : (1 : ℝ) < ((avail adj H₀ (fullL k) c₀ u).card : ℝ) - (d_max : ℝ) := by
                have : 1 + d_max < (avail adj H₀ (fullL k) c₀ u).card := by omega
                have hreal : (1 : ℝ) + (d_max : ℝ) < ((avail adj H₀ (fullL k) c₀ u).card : ℝ) := by
                  exact_mod_cast this
                linarith
              have hm_le : ((avail adj H₀ (fullL k) c₀ u).card : ℝ) - (d_max : ℝ) ≤
                  ((L₁ u).card : ℝ) - (((X₀ c₀).filter (fun w => adj w u)).card : ℝ) := by
                have h1 := hL₁_gap u huX
                have h2 := hdegX₀ u huX
                have h3 : d_max ≤ (avail adj H₀ (fullL k) c₀ u).card := by omega
                have hcast : (((avail adj H₀ (fullL k) c₀ u).card - d_max : ℕ) : ℝ) ≤
                    (((L₁ u).card - ((X₀ c₀).filter (fun w => adj w u)).card : ℕ) : ℝ) := by
                  exact_mod_cast h1
                rw [Nat.cast_sub h3, Nat.cast_sub h2.le] at hcast
                exact hcast
              calc Real.exp (-(1 / (((avail adj H₀ (fullL k) c₀ u).card : ℝ) - (d_max : ℝ) - 1)))
                  ≤ 1 - 1 / (((avail adj H₀ (fullL k) c₀ u).card : ℝ) - (d_max : ℝ)) :=
                    one_sub_inv_ge_exp hm1
                _ ≤ 1 - 1 / (((L₁ u).card : ℝ) - (((X₀ c₀).filter (fun w => adj w u)).card : ℝ)) := by
                    rw [sub_le_sub_iff_left]
                    exact div_le_div_of_nonneg_left zero_le_one (by linarith) hm_le
            -- Double sum bound <= a = (10/9) * Δ
            have hdouble : ∑ x ∈ L₀c₁, ∑ u ∈ (X₀ c₀).filter (fun u => x ∈ L₁ u),
                1 / (((avail adj H₀ (fullL k) c₀ u).card : ℝ) - (d_max : ℝ) - 1) ≤ a := by
              let f : V → ℝ := fun u => 1 / (((avail adj H₀ (fullL k) c₀ u).card : ℝ) - (d_max : ℝ) - 1)
              have hswap : ∑ x ∈ L₀c₁, ∑ u ∈ (X₀ c₀).filter (fun u => x ∈ L₁ u), f u =
                  ∑ u ∈ X₀ c₀, ((L₀c₁.filter (fun x => x ∈ L₁ u)).card : ℝ) * f u := by
                simp_rw [Finset.sum_filter]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              rw [hswap]
              calc ∑ u ∈ X₀ c₀, ((L₀c₁.filter (fun x => x ∈ L₁ u)).card : ℝ) * f u
                  ≤ ∑ u ∈ X₀ c₀, ((avail adj H₀ (fullL k) c₀ u).card : ℝ) * f u := by
                    refine Finset.sum_le_sum fun u hu => ?_
                    have ht : t ≤ (avail adj H₀ (fullL k) c₀ u).card := (mem_filter.mp hu).2
                    have hfpos : 0 ≤ f u := by
                      unfold f
                      have : (d_max : ℝ) + 1 < ((avail adj H₀ (fullL k) c₀ u).card : ℝ) := by
                        exact_mod_cast (by omega : d_max + 1 < (avail adj H₀ (fullL k) c₀ u).card)
                      exact div_nonneg zero_le_one (by linarith)
                    have hcle : (L₀c₁.filter (fun x => x ∈ L₁ u)).card ≤ (avail adj H₀ (fullL k) c₀ u).card :=
                      (card_le_card (fun x hx => (mem_filter.mp hx).2)).trans (card_le_card (hL₁_sub u hu))
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcle) hfpos
                _ ≤ ∑ _u ∈ X₀ c₀, (10 / 9 : ℝ) := by
                    refine Finset.sum_le_sum fun u hu => ?_
                    have ht : t ≤ (avail adj H₀ (fullL k) c₀ u).card := (mem_filter.mp hu).2
                    unfold f
                    rw [mul_one_div]
                    have hden : (0 : ℝ) < ((avail adj H₀ (fullL k) c₀ u).card : ℝ) - (d_max : ℝ) - 1 := by
                      have : d_max + 1 < (avail adj H₀ (fullL k) c₀ u).card := by omega
                      have hreal : (d_max : ℝ) + 1 < ((avail adj H₀ (fullL k) c₀ u).card : ℝ) := by exact_mod_cast this
                      linarith
                    rw [div_le_iff₀ hden]
                    have hnat : 9 * (avail adj H₀ (fullL k) c₀ u).card ≤
                        10 * ((avail adj H₀ (fullL k) c₀ u).card - d_max - 1) := by omega
                    have hreal : (9 : ℝ) * ((avail adj H₀ (fullL k) c₀ u).card : ℝ) ≤
                        10 * (((avail adj H₀ (fullL k) c₀ u).card : ℝ) - (d_max : ℝ) - 1) := by
                      have hsub : ((avail adj H₀ (fullL k) c₀ u).card - d_max - 1 : ℕ) =
                          (avail adj H₀ (fullL k) c₀ u).card - (d_max + 1) := by omega
                      have hle : d_max + 1 ≤ (avail adj H₀ (fullL k) c₀ u).card := by omega
                      have h1 : (9 : ℝ) * ((avail adj H₀ (fullL k) c₀ u).card : ℝ) ≤
                          10 * (((avail adj H₀ (fullL k) c₀ u).card - (d_max + 1) : ℕ) : ℝ) := by
                        exact_mod_cast (by omega : 9 * (avail adj H₀ (fullL k) c₀ u).card ≤
                          10 * ((avail adj H₀ (fullL k) c₀ u).card - (d_max + 1)))
                      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one] at h1
                      linarith
                    linarith
                _ = ((X₀ c₀).card : ℝ) * (10 / 9 : ℝ) := by simp
                _ ≤ (Δ : ℝ) * (10 / 9 : ℝ) := by
                    have hXle : (X₀ c₀).card ≤ Δ := (card_le_card (filter_subset _ _)).trans hNcard
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hXle) (by norm_num)
                _ = a := by unfold a; ring
            -- Combine via sum_exp_neg_ge_xExpNegDiv
            calc ((listCols adj (X₀ c₀) L₁).card : ℝ) * xExpNegDiv a (L₀c₁.card : ℝ)
                ≤ ((listCols adj (X₀ c₀) L₁).card : ℝ) *
                    ∑ x ∈ L₀c₁, Real.exp (- ∑ u ∈ (X₀ c₀).filter (fun u => x ∈ L₁ u),
                      1 / (((avail adj H₀ (fullL k) c₀ u).card : ℝ) - (d_max : ℝ) - 1)) :=
                  mul_le_mul_of_nonneg_left (sum_exp_neg_ge_xExpNegDiv L₀c₁ _ hdouble) (Nat.cast_nonneg _)
              _ = ∑ x ∈ L₀c₁, ((listCols adj (X₀ c₀) L₁).card : ℝ) *
                    Real.exp (- ∑ u ∈ (X₀ c₀).filter (fun u => x ∈ L₁ u),
                      1 / (((avail adj H₀ (fullL k) c₀ u).card : ℝ) - (d_max : ℝ) - 1)) :=
                  Finset.mul_sum _ _ _
              _ ≤ ∑ x ∈ L₀c₁,
                    (((listCols adj (X₀ c₀) L₁).filter (fun c₂ => ∀ u ∈ X₀ c₀, c₂ u ≠ x)).card : ℝ) :=
                  Finset.sum_le_sum hper_x
              _ ≤ ∑ c₂ ∈ listCols adj (X₀ c₀) L₁,
                    ((avail adj H' (fullL k) (fun w => if w ∈ H₁ c₀ then c₁ w else c₂ w) v).card : ℝ) := hrhs_ge
          · -- Incompatible c1: fiber is empty
            have hempty : F₀.filter (fun c => restrict (H₁ c₀) c = c₁) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro c hc h1
              apply hcompat
              rw [← h1, restrict_restrict hH₀sub₁]
              exact (mem_filter.mp hc).2
            rw [hempty]
            simp
        -- Step D: Jensen on xExpNegDiv a over c ∈ cols H'
        have hCpos : (0 : ℝ) < ((cols adj (k := k) H').card : ℝ) := by exact_mod_cast hH'pos
        have hjen := (convexOn_Ici_xExpNegDiv ha0).map_sum_le
          (t := cols adj (k := k) H')
          (w := fun _ => ((cols adj (k := k) H').card : ℝ)⁻¹)
          (p := fun c => ((L₀ c).card : ℝ))
          (fun _ _ => inv_nonneg.mpr hCpos.le)
          (by simp [hCpos.ne'])
          (fun _ _ => Set.mem_Ici.mpr (Nat.cast_nonneg _))
        simp only [smul_eq_mul, ← Finset.mul_sum] at hjen
        have havg : k0 ≤ ((cols adj (k := k) H').card : ℝ)⁻¹ *
            ∑ c ∈ cols adj (k := k) H', ((L₀ c).card : ℝ) := by
          rw [inv_mul_eq_div, le_div_iff₀ hCpos]
          exact hsumL0
        have hmono : xExpNegDiv a k0 ≤
            xExpNegDiv a (((cols adj (k := k) H').card : ℝ)⁻¹ *
              ∑ c ∈ cols adj (k := k) H', ((L₀ c).card : ℝ)) :=
          xExpNegDiv_monotoneOn ha0 hk0pos'.le (le_trans hk0pos'.le havg) havg
        have h1 : ℓ ≤ ((cols adj (k := k) H').card : ℝ)⁻¹ *
            ∑ c ∈ cols adj (k := k) H', xExpNegDiv a ((L₀ c).card : ℝ) :=
          hmain'.trans (hmono.trans hjen)
        calc ℓ * ((cols adj (k := k) H').card : ℝ)
            ≤ ((cols adj (k := k) H').card : ℝ) *
                (((cols adj (k := k) H').card : ℝ)⁻¹ *
                  ∑ c ∈ cols adj (k := k) H', xExpNegDiv a ((L₀ c).card : ℝ)) := by
              rw [mul_comm ℓ]
              exact mul_le_mul_of_nonneg_left h1 hCpos.le
          _ = ∑ c ∈ cols adj (k := k) H', xExpNegDiv a ((L₀ c).card : ℝ) := by
              field_simp [hCpos.ne']
          _ ≤ ∑ c ∈ cols adj (k := k) H', ((avail adj H' (fullL k) c v).card : ℝ) := hfiber_tot
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hH
      have hH'lt : (H.erase v).card < m := by rw [← hn]; exact card_erase_lt_of_mem hv
      have hH'pos := (ih (H.erase v).card hH'lt (H.erase v) rfl).1
      have hge := hstep v hv
      have hpos_real : (0 : ℝ) < ((cols adj (k := k) H).card : ℝ) :=
        lt_of_lt_of_le (mul_pos hℓpos (by exact_mod_cast hH'pos)) hge
      exact ⟨by exact_mod_cast hpos_real, hstep⟩

theorem colorable_of_locally_sparse {k : ℕ} [NeZero k]
    (hsym : ∀ u w, adj u w → adj w u) (hirr : ∀ u, ¬ adj u u)
    (Δ d_max : ℕ)
    (hΔ : ∀ v : V, (Finset.univ.filter (fun u => adj u v)).card ≤ Δ)
    (hd : ∀ v u : V, adj u v → ((Finset.univ.filter (fun w => adj w v)).filter (fun w => adj w u)).card ≤ d_max)
    (ℓ : ℝ) (hℓpos : 0 < ℓ) (hℓk : ℓ ≤ k)
    (hk0pos : 0 < (k : ℝ) - (Δ : ℝ) * (10 * (d_max + 1 : ℕ) : ℝ) / ℓ)
    (hmain : ℓ ≤ xExpNegDiv ((10 / 9 : ℝ) * (Δ : ℝ))
      ((k : ℝ) - (Δ : ℝ) * (10 * (d_max + 1 : ℕ) : ℝ) / ℓ)) :
    ∃ c : V → Fin k, ∀ u w, adj u w → c u ≠ c w := by
  have hpos := (hurley_pirot_induction adj hsym hirr Δ d_max hΔ hd ℓ hℓpos hℓk hk0pos hmain Finset.univ).1
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  simp only [cols, listCols, mem_filter, mem_univ, true_and] at hc
  exact ⟨c, fun u w hadj => hc.2.2 u trivial w trivial hadj⟩

end MainInduction

end E19HurleyPirot

namespace E19FaberHarrisBridge

open Finset
open scoped BigOperators

section HypergraphBounds

/-- In a linear hypergraph where every edge has size >= r, each vertex has degree <= (n-1)/(r-1). -/
lemma vertex_degree_le {n r : ℕ} (hr : 2 ≤ r) (K : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hsize : ∀ A ∈ K, r ≤ A.card) (v : Fin n) :
    (K.filter (fun A => v ∈ A)).card ≤ (n - 1) / (r - 1) := by
  let S := K.filter (fun A => v ∈ A)
  have hpd : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase v) := by
    intro A hA B hB hne
    rw [Finset.mem_coe, mem_filter] at hA hB
    rw [Function.onFun, Finset.disjoint_left]
    intro w hwA hwB
    rw [mem_erase] at hwA hwB
    have hsub : ({v, w} : Finset (Fin n)) ⊆ A ∩ B := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.mpr ⟨hA.2, hB.2⟩
      · exact mem_inter.mpr ⟨hwA.2, hwB.2⟩
    have h2 : 2 ≤ (A ∩ B).card := by
      calc 2 = ({v, w} : Finset (Fin n)).card := (card_pair hwA.1.symm).symm
        _ ≤ (A ∩ B).card := card_le_card hsub
    have h1 := hlin A hA.1 B hB.1 hne
    omega
  have hbi : (S.biUnion (fun A => A.erase v)).card = ∑ A ∈ S, (A.erase v).card :=
    Finset.card_biUnion hpd
  have hsub_u : S.biUnion (fun A => A.erase v) ⊆ Finset.univ.erase v := by
    intro w hw
    rw [mem_biUnion] at hw
    obtain ⟨A, _, hwA⟩ := hw
    exact mem_erase.mpr ⟨(mem_erase.mp hwA).1, mem_univ w⟩
  have hle_n : ∑ A ∈ S, (A.erase v).card ≤ n - 1 := by
    calc ∑ A ∈ S, (A.erase v).card
        = (S.biUnion (fun A => A.erase v)).card := hbi.symm
      _ ≤ (Finset.univ.erase v).card := card_le_card hsub_u
      _ = n - 1 := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  have hge : S.card * (r - 1) ≤ ∑ A ∈ S, (A.erase v).card := by
    calc S.card * (r - 1) = ∑ _A ∈ S, (r - 1) := by simp
      _ ≤ ∑ A ∈ S, (A.erase v).card := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hAf := mem_filter.mp hA
          rw [card_erase_of_mem hAf.2]
          have := hsize A hAf.1
          omega
  exact (Nat.le_div_iff_mul_le (by omega : 0 < r - 1)).mpr (hge.trans hle_n)

/-- Total number of edges in a linear hypergraph with edge sizes >= 2 is at most n * n. -/
lemma edge_card_le_sq {n : ℕ} (K : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hsize : ∀ A ∈ K, 2 ≤ A.card) :
    K.card ≤ n * n := by
  classical
  have hex : ∀ A : K, ∃ p : Fin n × Fin n, p.1 ∈ A.val ∧ p.2 ∈ A.val ∧ p.1 ≠ p.2 := fun A => by
    have h2 : 1 < A.val.card := by have := hsize A.val A.property; omega
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp h2
    exact ⟨(x, y), hx, hy, hne⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro A B hab
    by_contra hne
    have hne' : A.val ≠ B.val := fun h => hne (Subtype.ext h)
    have hsub : ({(f A).1, (f A).2} : Finset (Fin n)) ⊆ A.val ∩ B.val := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.mpr ⟨(hf A).1, hab ▸ (hf B).1⟩
      · exact mem_inter.mpr ⟨(hf A).2.1, hab ▸ (hf B).2.1⟩
    have h2 : 2 ≤ (A.val ∩ B.val).card := by
      calc 2 = ({(f A).1, (f A).2} : Finset (Fin n)).card := (card_pair (hf A).2.2).symm
        _ ≤ (A.val ∩ B.val).card := card_le_card hsub
    have h1 := hlin A.val A.property B.val B.property hne'
    omega
  have hcard : Fintype.card K ≤ Fintype.card (Fin n × Fin n) := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_coe] using hcard

/-- Line graph degree bound: each edge A intersects at most (2r - 1) * ((n - 1) / (r - 1)) edges. -/
lemma line_graph_degree_le {n r : ℕ} (hr : 2 ≤ r) (K : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hsize : ∀ A ∈ K, r ≤ A.card) (hmax : ∀ A ∈ K, A.card < 2 * r) (A : K) :
    (Finset.univ.filter (fun B : K => B ≠ A ∧ (B.val ∩ A.val).Nonempty)).card ≤
      (2 * r - 1) * ((n - 1) / (r - 1)) := by
  let S := Finset.univ.filter (fun B : K => B ≠ A ∧ (B.val ∩ A.val).Nonempty)
  have hsub : S.image Subtype.val ⊆ A.val.biUnion (fun v => K.filter (fun B => v ∈ B)) := by
    intro B hB
    rw [mem_image] at hB
    obtain ⟨B', hB', rfl⟩ := hB
    have hne := (mem_filter.mp hB').2.2
    obtain ⟨v, hv⟩ := hne
    rw [mem_inter] at hv
    exact mem_biUnion.mpr ⟨v, hv.2, mem_filter.mpr ⟨B'.property, hv.1⟩⟩
  have hcard_eq : (S.image Subtype.val).card = S.card :=
    Finset.card_image_of_injective S Subtype.val_injective
  calc S.card = (S.image Subtype.val).card := hcard_eq.symm
    _ ≤ (A.val.biUnion (fun v => K.filter (fun B => v ∈ B))).card := card_le_card hsub
    _ ≤ ∑ v ∈ A.val, (K.filter (fun B => v ∈ B)).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ A.val, ((n - 1) / (r - 1)) :=
        Finset.sum_le_sum fun v _ => vertex_degree_le hr K hlin hsize v
    _ = A.val.card * ((n - 1) / (r - 1)) := by simp
    _ ≤ (2 * r - 1) * ((n - 1) / (r - 1)) :=
        Nat.mul_le_mul_right _ (by have := hmax A.val A.property; omega)

/-- Local neighborhood degree bound in the line graph: for intersecting B ≠ A,
    common neighbors of A and B number at most (n-1)/(r-1) + (2r)*(2r). -/
lemma local_neighborhood_degree_le {n r : ℕ} (hr : 2 ≤ r) (K : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hsize : ∀ A ∈ K, r ≤ A.card) (hmax : ∀ A ∈ K, A.card < 2 * r)
    (A B : K) (hBA : B ≠ A ∧ (B.val ∩ A.val).Nonempty) :
    ((Finset.univ.filter (fun C : K => C ≠ A ∧ (C.val ∩ A.val).Nonempty)).filter
      (fun C : K => C ≠ B ∧ (C.val ∩ B.val).Nonempty)).card ≤
      (n - 1) / (r - 1) + (2 * r) * (2 * r) := by
  classical
  obtain ⟨v₀, hv₀⟩ := hBA.2
  rw [mem_inter] at hv₀
  let T := (Finset.univ.filter (fun C : K => C ≠ A ∧ (C.val ∩ A.val).Nonempty)).filter
    (fun C : K => C ≠ B ∧ (C.val ∩ B.val).Nonempty)
  let T₁ := T.filter (fun C : K => v₀ ∈ C.val)
  let T₂ := T.filter (fun C : K => v₀ ∉ C.val)
  have hsplit : T.card = T₁.card + T₂.card := by
    rw [← card_filter_add_card_filter_not (s := T) (p := fun C : K => v₀ ∈ C.val)]
  have hT₁ : T₁.card ≤ (n - 1) / (r - 1) := by
    have hsub : T₁.image Subtype.val ⊆ K.filter (fun C => v₀ ∈ C) := by
      intro C hC
      rw [mem_image] at hC
      obtain ⟨C', hC', rfl⟩ := hC
      exact mem_filter.mpr ⟨C'.property, (mem_filter.mp hC').2⟩
    have hce : (T₁.image Subtype.val).card = T₁.card :=
      Finset.card_image_of_injective T₁ Subtype.val_injective
    exact hce ▸ (card_le_card hsub).trans (vertex_degree_le hr K hlin hsize v₀)
  have hT₂ : T₂.card ≤ (2 * r) * (2 * r) := by
    have hex : ∀ C : T₂, ∃ p : Fin n × Fin n,
        p ∈ A.val ×ˢ B.val ∧ p.1 ∈ C.val.val ∧ p.2 ∈ C.val.val ∧ p.1 ≠ p.2 := fun C => by
      have hCT := (mem_filter.mp C.property).1
      have hv₀C : v₀ ∉ C.val.val := (mem_filter.mp C.property).2
      have hCA : (C.val.val ∩ A.val).Nonempty := (mem_filter.mp (mem_filter.mp hCT).1).2.2
      have hCB : (C.val.val ∩ B.val).Nonempty := (mem_filter.mp hCT).2.2
      obtain ⟨u, hu⟩ := hCA
      obtain ⟨w, hw⟩ := hCB
      rw [mem_inter] at hu hw
      have huw : u ≠ w := by
        intro heq
        subst heq
        have hsub : ({v₀, u} : Finset (Fin n)) ⊆ B.val ∩ A.val := by
          intro x hx
          rw [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_inter.mpr hv₀
          · exact mem_inter.mpr ⟨hw.2, hu.2⟩
        have hv₀u : v₀ ≠ u := fun h => hv₀C (h ▸ hu.1)
        have h2 : 2 ≤ (B.val ∩ A.val).card := by
          calc 2 = ({v₀, u} : Finset (Fin n)).card := (card_pair hv₀u).symm
            _ ≤ (B.val ∩ A.val).card := card_le_card hsub
        have h1 := hlin B.val B.property A.val A.property (fun h => hBA.1 (Subtype.ext h))
        omega
      exact ⟨(u, w), mem_product.mpr ⟨hu.2, hw.2⟩, hu.1, hw.1, huw⟩
    choose g hg using hex
    have hinj : Function.Injective g := by
      intro C₁ C₂ heq
      by_contra hne
      have hne' : C₁.val.val ≠ C₂.val.val := fun h => hne (Subtype.ext (Subtype.ext h))
      have hsub : ({(g C₁).1, (g C₁).2} : Finset (Fin n)) ⊆ C₁.val.val ∩ C₂.val.val := by
        intro x hx
        rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_inter.mpr ⟨(hg C₁).2.1, heq ▸ (hg C₂).2.1⟩
        · exact mem_inter.mpr ⟨(hg C₁).2.2.1, heq ▸ (hg C₂).2.2.1⟩
      have h2 : 2 ≤ (C₁.val.val ∩ C₂.val.val).card := by
        calc 2 = ({(g C₁).1, (g C₁).2} : Finset (Fin n)).card := (card_pair (hg C₁).2.2.2).symm
          _ ≤ (C₁.val.val ∩ C₂.val.val).card := card_le_card hsub
      have h1 := hlin C₁.val.val C₁.val.property C₂.val.val C₂.val.property hne'
      omega
    have hcard : T₂.card ≤ (A.val ×ˢ B.val).card := by
      have hsub : (Finset.univ.image g) ⊆ A.val ×ˢ B.val := by
        intro p hp
        rw [mem_image] at hp
        obtain ⟨C, _, rfl⟩ := hp
        exact (hg C).1
      calc T₂.card = Fintype.card T₂ := (Fintype.card_coe T₂).symm
        _ = (Finset.univ : Finset T₂).card := (Finset.card_univ).symm
        _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (A.val ×ˢ B.val).card := card_le_card hsub
    have hprod : (A.val ×ˢ B.val).card ≤ (2 * r) * (2 * r) := by
      rw [card_product]
      exact Nat.mul_le_mul (hmax A.val A.property).le (hmax B.val B.property).le
    exact hcard.trans hprod
  change T.card ≤ (n - 1) / (r - 1) + 2 * r * (2 * r)
  omega

/-- Large-r theorem (Part 2): for r >= 50000 and 10^9 * r^2 <= n, K is n-colorable. -/
theorem large_r_colorable {r n : ℕ} (hr : 50000 ≤ r) (hn : 1000000000 * r * r ≤ n)
    (K : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hmax : ∀ A ∈ K, A.card < 2 * r) :
    ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have hn_big : 1000000000 ≤ n := by
    have : 1 ≤ r * r := by nlinarith
    nlinarith
  have : NeZero n := ⟨by omega⟩
  let adj : K → K → Prop := fun A B => A ≠ B ∧ (A.val ∩ B.val).Nonempty
  have hsym : ∀ u w : K, adj u w → adj w u := fun u w ⟨hne, hne'⟩ =>
    ⟨hne.symm, by rwa [Finset.inter_comm]⟩
  have hirr : ∀ u : K, ¬ adj u u := fun u h => h.1 rfl
  let Δ : ℕ := 21 * n / 10
  let d_max : ℕ := n / 10000
  have hΔ : ∀ A : K, (Finset.univ.filter (fun B : K => adj B A)).card ≤ Δ := by
    intro A
    have h1 := line_graph_degree_le (by omega) K hlin hsize hmax A
    refine h1.trans ?_
    let q := (n - 1) / (r - 1)
    have hq : q * (r - 1) ≤ n := (Nat.div_mul_le_self (n - 1) (r - 1)).trans (Nat.sub_le n 1)
    have hmul : (2 * r - 1) * q * 10 ≤ 21 * n := by
      have h20 : 10 * (2 * r - 1) ≤ 21 * (r - 1) := by omega
      calc (2 * r - 1) * q * 10 = (10 * (2 * r - 1)) * q := by ring
        _ ≤ (21 * (r - 1)) * q := Nat.mul_le_mul_right q h20
        _ = 21 * (q * (r - 1)) := by ring
        _ ≤ 21 * n := Nat.mul_le_mul_left 21 hq
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 10)).mpr hmul
  have hd : ∀ A B : K, adj B A →
      ((Finset.univ.filter (fun C : K => adj C A)).filter (fun C : K => adj C B)).card ≤ d_max := by
    intro A B hBA
    have h1 := local_neighborhood_degree_le (by omega) K hlin hsize hmax A B hBA
    refine h1.trans ?_
    let q := (n - 1) / (r - 1)
    have hq : q * (r - 1) ≤ n := (Nat.div_mul_le_self (n - 1) (r - 1)).trans (Nat.sub_le n 1)
    have hq4 : 40000 * q ≤ n := by
      have h4 : 40000 ≤ r - 1 := by omega
      calc 40000 * q = q * 40000 := mul_comm _ _
        _ ≤ q * (r - 1) := Nat.mul_le_mul_left q h4
        _ ≤ n := hq
    have hr4 : 40000 * (2 * r * (2 * r)) ≤ n := by nlinarith
    have hsum : (q + 2 * r * (2 * r)) * 10000 ≤ n := by omega
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 10000)).mpr hsum
  let ℓ : ℝ := (n : ℝ) / 50
  have hn_real : (1000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
  have hℓpos : 0 < ℓ := by unfold ℓ; linarith
  have hℓk : ℓ ≤ (n : ℝ) := by unfold ℓ; linarith
  have hΔ_real : (Δ : ℝ) ≤ (21 : ℝ) / 10 * (n : ℝ) := by
    have : (Δ : ℝ) * 10 ≤ (21 * n : ℕ) := by
      exact_mod_cast Nat.div_mul_le_self (21 * n) 10
    push_cast at this; linarith
  have hd_real : (d_max : ℝ) ≤ (n : ℝ) / 10000 := by
    have : (d_max : ℝ) * 10000 ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n 10000
    linarith
  have ht_real : (10 * (d_max + 1 : ℕ) : ℝ) ≤ (11 : ℝ) / 10000 * (n : ℝ) := by
    push_cast; linarith
  have hsub_le : (Δ : ℝ) * (10 * (d_max + 1 : ℕ) : ℝ) / ℓ ≤ (15 : ℝ) / 100 * (n : ℝ) := by
    have hnum : (Δ : ℝ) * (10 * (d_max + 1 : ℕ) : ℝ) ≤
        ((21 : ℝ) / 10 * (n : ℝ)) * ((11 : ℝ) / 10000 * (n : ℝ)) :=
      mul_le_mul hΔ_real ht_real (by positivity) (by positivity)
    rw [div_le_iff₀ hℓpos]
    unfold ℓ
    nlinarith
  have hk0_ge : (85 : ℝ) / 100 * (n : ℝ) ≤ (n : ℝ) - (Δ : ℝ) * (10 * (d_max + 1 : ℕ) : ℝ) / ℓ := by
    linarith
  have hk0pos : 0 < (n : ℝ) - (Δ : ℝ) * (10 * (d_max + 1 : ℕ) : ℝ) / ℓ := by linarith
  have hmain : ℓ ≤ E19HurleyPirot.xExpNegDiv ((10 / 9 : ℝ) * (Δ : ℝ))
      ((n : ℝ) - (Δ : ℝ) * (10 * (d_max + 1 : ℕ) : ℝ) / ℓ) := by
    let k0 := (n : ℝ) - (Δ : ℝ) * (10 * (d_max + 1 : ℕ) : ℝ) / ℓ
    have harg : (10 / 9 : ℝ) * (Δ : ℝ) / k0 ≤ 3 := by
      rw [div_le_iff₀ hk0pos]
      nlinarith
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp3 : Real.exp 3 < 27 := by
      have h3 : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      nlinarith [Real.exp_pos 1, sq_nonneg (Real.exp 1)]
    have hexp_neg : (1 : ℝ) / 27 ≤ Real.exp (-((10 / 9 : ℝ) * (Δ : ℝ)) / k0) := by
      calc (1 : ℝ) / 27 = (27 : ℝ)⁻¹ := by norm_num
        _ ≤ (Real.exp 3)⁻¹ := inv_anti₀ (Real.exp_pos 3) hexp3.le
        _ = Real.exp (-3) := (Real.exp_neg 3).symm
        _ ≤ Real.exp (-((10 / 9 : ℝ) * (Δ : ℝ)) / k0) := by
            apply Real.exp_le_exp.mpr
            rw [neg_div]; linarith
    unfold E19HurleyPirot.xExpNegDiv
    calc ℓ = (n : ℝ) / 50 := rfl
      _ ≤ (85 : ℝ) / 100 * (n : ℝ) * ((1 : ℝ) / 27) := by linarith
      _ ≤ k0 * ((1 : ℝ) / 27) := mul_le_mul_of_nonneg_right hk0_ge (by norm_num)
      _ ≤ k0 * Real.exp (-((10 / 9 : ℝ) * (Δ : ℝ)) / k0) :=
          mul_le_mul_of_nonneg_left hexp_neg hk0pos.le
  obtain ⟨c, hc⟩ := E19HurleyPirot.colorable_of_locally_sparse adj hsym hirr Δ d_max hΔ hd
    ℓ hℓpos hℓk hk0pos hmain
  exact ⟨c, fun A B hne hmeet => hc A B ⟨hne, hmeet⟩⟩

end HypergraphBounds

section SmallRBridge

/-- Pad an edge A of size < 2*r with private dummy vertices to uniform size 2*r - 1. -/
def padEdge (r n : ℕ) (A : Finset (Fin n)) :
    Finset (Fin n ⊕ (Finset (Fin n) × Fin (2 * r))) :=
  A.image Sum.inl ∪
    (Finset.univ.filter (fun j : Fin (2 * r) => j.val < 2 * r - 1 - A.card)).image
      (fun j => Sum.inr (A, j))

lemma mem_padEdge_inl {r n : ℕ} {A : Finset (Fin n)} {x : Fin n} :
    Sum.inl x ∈ padEdge r n A ↔ x ∈ A := by
  unfold padEdge
  simp

lemma mem_padEdge_inr {r n : ℕ} {A B : Finset (Fin n)} {j : Fin (2 * r)} :
    Sum.inr (B, j) ∈ padEdge r n A ↔ B = A ∧ j.val < 2 * r - 1 - A.card := by
  unfold padEdge
  simp [and_comm, eq_comm]

lemma padEdge_injective {r n : ℕ} : Function.Injective (padEdge r n) := by
  intro A B h
  ext x
  rw [← mem_padEdge_inl (r := r), h, mem_padEdge_inl]

lemma card_padEdge {r n : ℕ} (hr : 1 ≤ r) {A : Finset (Fin n)} (hmax : A.card < 2 * r) :
    (padEdge r n A).card = 2 * r - 1 := by
  unfold padEdge
  have hdisj : Disjoint (A.image Sum.inl)
      ((Finset.univ.filter (fun j : Fin (2 * r) => j.val < 2 * r - 1 - A.card)).image
        (fun j : Fin (2 * r) => (Sum.inr (A, j) : Fin n ⊕ (Finset (Fin n) × Fin (2 * r))))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_image] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1
    obtain ⟨_, _, h⟩ := hx2
    exact Sum.inr_ne_inl h
  rw [card_union_of_disjoint hdisj]
  have h1 : (A.image (Sum.inl : Fin n → Fin n ⊕ (Finset (Fin n) × Fin (2 * r)))).card = A.card :=
    card_image_of_injective A Sum.inl_injective
  have hinj : Function.Injective (fun j : Fin (2 * r) => (Sum.inr (A, j) : Fin n ⊕ (Finset (Fin n) × Fin (2 * r)))) :=
    fun j₁ j₂ h => by injection h with h'; injection h'
  have h2 : ((Finset.univ.filter (fun j : Fin (2 * r) => j.val < 2 * r - 1 - A.card)).image
      (fun j : Fin (2 * r) => (Sum.inr (A, j) : Fin n ⊕ (Finset (Fin n) × Fin (2 * r))))).card =
      2 * r - 1 - A.card := by
    rw [card_image_of_injective _ hinj]
    have hbij : (Finset.univ.filter (fun j : Fin (2 * r) => j.val < 2 * r - 1 - A.card)).card =
        (Finset.range (2 * r - 1 - A.card)).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; exact mem_range.mpr (mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro m hm
        have hlt : m < 2 * r - 1 - A.card := mem_range.mp hm
        exact ⟨⟨m, by omega⟩, mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩
    rw [hbij, card_range]
  rw [h1, h2]
  omega

lemma inter_padEdge_card_le_one {r n : ℕ} {A B : Finset (Fin n)} (hne : A ≠ B)
    (hlin : (A ∩ B).card ≤ 1) : (padEdge r n A ∩ padEdge r n B).card ≤ 1 := by
  have hsub : padEdge r n A ∩ padEdge r n B ⊆ (A ∩ B).image Sum.inl := by
    intro x hx
    rw [mem_inter] at hx
    rcases x with v | ⟨C, j⟩
    · rw [mem_padEdge_inl, mem_padEdge_inl] at hx
      exact mem_image.mpr ⟨v, mem_inter.mpr hx, rfl⟩
    · rw [mem_padEdge_inr, mem_padEdge_inr] at hx
      exact (hne (hx.1.1.symm.trans hx.2.1)).elim
  exact (card_le_card hsub).trans (card_image_le.trans hlin)

/-- Elementary polynomial-vs-exponential bound: for γ > 0, there exists D1 >= 1 such that
    for all D >= D1, 4 * D^2 <= exp (D ^ γ). -/
lemma four_sq_le_exp_rpow {γ : ℝ} (hγ : 0 < γ) :
    ∃ D₁ : ℝ, 1 ≤ D₁ ∧ ∀ D : ℝ, D₁ ≤ D → 4 * D ^ 2 ≤ Real.exp (D ^ γ) := by
  let m : ℕ := Nat.ceil (3 / γ) + 1
  have hm_ge : (3 : ℝ) ≤ (m : ℝ) * γ := by
    have h1 : 3 / γ ≤ (Nat.ceil (3 / γ) : ℝ) := Nat.le_ceil (3 / γ)
    have h2 : 3 / γ ≤ (m : ℝ) := by
      have : (Nat.ceil (3 / γ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    exact (div_le_iff₀ hγ).mp h2
  refine ⟨max 1 (4 * (Nat.factorial m : ℝ)), le_max_left _ _, fun D hD => ?_⟩
  have hD1 : 1 ≤ D := (le_max_left _ _).trans hD
  have hDf : 4 * (Nat.factorial m : ℝ) ≤ D := (le_max_right _ _).trans hD
  have hDpos : 0 < D := by linarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hpow_le : D ^ (3 : ℝ) ≤ (D ^ γ) ^ m := by
    rw [← Real.rpow_natCast (D ^ γ) m, ← Real.rpow_mul hDpos.le, mul_comm γ (m : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hD1 hm_ge
  have hexp_ge : (D ^ γ) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (D ^ γ) :=
    Real.pow_div_factorial_le_exp (D ^ γ) (Real.rpow_nonneg hDpos.le γ) m
  have hD3 : D ^ (3 : ℝ) = D ^ 2 * D := by
    have : (3 : ℝ) = (3 : ℕ) := by norm_num
    rw [this, Real.rpow_natCast]; ring
  have h4 : 4 * D ^ 2 ≤ D ^ (3 : ℝ) / (Nat.factorial m : ℝ) := by
    rw [le_div_iff₀ hfac_pos, hD3]
    nlinarith [sq_nonneg D]
  exact h4.trans ((div_le_div_of_nonneg_right hpow_le hfac_pos.le).trans hexp_ge)

end SmallRBridge

end E19FaberHarrisBridge


namespace E19FaberHarrisFinal

open Finset E19FaberHarrisBridge

/-- Small-r theorem (Part 3): for any fixed r >= 3, Pseudorandom.chromatic_index_polynomial
    gives N such that every linear hypergraph on n >= N vertices with r <= |A| < 2r is n-colorable. -/
theorem small_r_single (r : ℕ) (hr : 3 ≤ r) :
    ∃ N : ℕ, ∀ (n : ℕ) (K : Finset (Finset (Fin n))), N ≤ n →
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ A ∈ K, r ≤ A.card) →
      (∀ A ∈ K, A.card < 2 * r) →
      ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  obtain ⟨γ, hγpos, D₀, hcolor⟩ :=
    Pseudorandom.chromatic_index_polynomial (2 * r - 1) (by omega) (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨D₁, hD₁1, hD₁⟩ := four_sq_le_exp_rpow hγpos
  let N : ℕ := max 2 (2 * (Nat.ceil (max D₀ D₁) + 1))
  refine ⟨N, fun n K hn hlin hsize hmax => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  let D : ℝ := (n : ℝ) / 2
  have hD_ge_max : max D₀ D₁ ≤ D := by
    have h1 : 2 * (Nat.ceil (max D₀ D₁) + 1) ≤ n := (le_max_right _ _).trans hn
    have h2 : (Nat.ceil (max D₀ D₁) : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 : ℝ) * ((Nat.ceil (max D₀ D₁) : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    exact (Nat.le_ceil _).trans h2
  have hD₀le : D₀ ≤ D := (le_max_left _ _).trans hD_ge_max
  have hD₁le : D₁ ≤ D := (le_max_right _ _).trans hD_ge_max
  have hD1 : (1 : ℝ) ≤ D := hD₁1.trans hD₁le
  let V := Fin n ⊕ (Finset (Fin n) × Fin (2 * r))
  let H : Finset (Finset V) := K.image (padEdge r n)
  have hUni : Pseudorandom.IsUniform H (2 * r - 1) := by
    intro e he
    rw [mem_image] at he
    obtain ⟨A, hA, rfl⟩ := he
    exact card_padEdge (by omega) (hmax A hA)
  have hDeg : ∀ v : V, (Pseudorandom.degree H v : ℝ) ≤ D := by
    intro v
    rcases v with x | ⟨A, j⟩
    · have hsub : H.filter (fun e => Sum.inl x ∈ e) ⊆ (K.filter (fun B => x ∈ B)).image (padEdge r n) := by
        intro e he
        rw [mem_filter, mem_image] at he
        obtain ⟨⟨B, hB, rfl⟩, hmem⟩ := he
        rw [mem_padEdge_inl] at hmem
        exact mem_image.mpr ⟨B, mem_filter.mpr ⟨hB, hmem⟩, rfl⟩
      have hcard : Pseudorandom.degree H (Sum.inl x) ≤ n / 2 := by
        have h1 : Pseudorandom.degree H (Sum.inl x) ≤ (K.filter (fun B => x ∈ B)).card :=
          (card_le_card hsub).trans card_image_le
        have h2 := vertex_degree_le (by omega) K hlin hsize x
        have h3 : (n - 1) / (r - 1) ≤ n / 2 := by
          have hr2 : 2 ≤ r - 1 := by omega
          exact (Nat.div_le_div_left hr2 (by norm_num)).trans (Nat.div_le_div_right (Nat.sub_le n 1))
        exact h1.trans (h2.trans h3)
      have hreal : ((n / 2 : ℕ) : ℝ) ≤ D := by
        have : ((n / 2 : ℕ) : ℝ) * 2 ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 2
        unfold D; linarith
      exact (by exact_mod_cast hcard : (Pseudorandom.degree H (Sum.inl x) : ℝ) ≤ ((n / 2 : ℕ) : ℝ)).trans hreal
    · have hsub : H.filter (fun e => Sum.inr (A, j) ∈ e) ⊆ {padEdge r n A} := by
        intro e he
        rw [mem_filter, mem_image] at he
        obtain ⟨⟨B, _, rfl⟩, hmem⟩ := he
        rw [mem_padEdge_inr] at hmem
        rw [mem_singleton, hmem.1]
      have hcard : Pseudorandom.degree H (Sum.inr (A, j)) ≤ 1 :=
        (card_le_card hsub).trans (by simp)
      exact (by exact_mod_cast hcard : (Pseudorandom.degree H (Sum.inr (A, j)) : ℝ) ≤ 1).trans hD1
  have hCod : ∀ u v : V, u ≠ v → (Pseudorandom.codegree H u v : ℝ) ≤ D ^ (1 - (1 / 2 : ℝ)) := by
    intro u v huv
    have hcod1 : Pseudorandom.codegree H u v ≤ 1 := by
      rw [Pseudorandom.codegree, Finset.card_le_one]
      intro e₁ he₁ e₂ he₂
      rw [mem_filter, mem_image] at he₁ he₂
      obtain ⟨⟨A, hA, rfl⟩, hu1, hv1⟩ := he₁
      obtain ⟨⟨B, hB, rfl⟩, hu2, hv2⟩ := he₂
      by_contra hne
      have hAB : A ≠ B := fun h => hne (by rw [h])
      have hsub : ({u, v} : Finset V) ⊆ padEdge r n A ∩ padEdge r n B := by
        intro z hz
        rw [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_inter.mpr ⟨hu1, hu2⟩
        · exact mem_inter.mpr ⟨hv1, hv2⟩
      have h2 : 2 ≤ (padEdge r n A ∩ padEdge r n B).card := by
        calc 2 = ({u, v} : Finset V).card := (card_pair huv).symm
          _ ≤ (padEdge r n A ∩ padEdge r n B).card := card_le_card hsub
      have h1 := inter_padEdge_card_le_one (r := r) hAB (hlin A hA B hB hAB)
      omega
    have h1 : (Pseudorandom.codegree H u v : ℝ) ≤ 1 := by exact_mod_cast hcod1
    refine h1.trans ?_
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hD1 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)
  have hCard : (H.card : ℝ) ≤ Real.exp (D ^ γ) := by
    have hle : H.card ≤ n * n :=
      card_image_le.trans (edge_card_le_sq K hlin fun A hA => (by have := hsize A hA; omega))
    have hreal : (H.card : ℝ) ≤ 4 * D ^ 2 := by
      have : (H.card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hle
      unfold D; linarith
    exact hreal.trans (hD₁ D hD₁le)
  obtain ⟨m, c, hm, hProper⟩ := hcolor V H D hD₀le hUni hDeg hCod hCard
  have hmn : m ≤ n := by
    have hrpow : D ^ (1 - γ) ≤ D := by
      have := Real.rpow_le_rpow_of_exponent_le hD1 (show 1 - γ ≤ 1 by linarith)
      simpa using this
    have hmr : (m : ℝ) ≤ (n : ℝ) := by
      unfold D at hm hrpow
      linarith
    exact_mod_cast hmr
  refine ⟨fun A => Fin.castLE hmn (c (padEdge r n A.val)), fun A B hne hmeet hc => ?_⟩
  have hceq : c (padEdge r n A.val) = c (padEdge r n B.val) :=
    Fin.ext (by simpa using congrArg Fin.val hc)
  have hAB : A.val ≠ B.val := fun h => hne (Subtype.ext h)
  have hdisj := hProper (padEdge r n A.val) (mem_image_of_mem _ A.property)
    (padEdge r n B.val) (mem_image_of_mem _ B.property) (fun h => hAB (padEdge_injective h)) hceq
  obtain ⟨v, hv⟩ := hmeet
  rw [mem_inter] at hv
  exact Finset.disjoint_left.mp hdisj (mem_padEdge_inl.mpr hv.1) (mem_padEdge_inl.mpr hv.2)

/-- Combined Faber-Harris medium-edge theorem: r >= 3, M * r^2 <= n, r <= |A| < 2*r -> n-colorable. -/
theorem faber_harris_dyadic :
    ∃ M : ℕ, 0 < M ∧ ∀ r : ℕ, 3 ≤ r →
      ∀ (n : ℕ) (K : Finset (Finset (Fin n))), M * r * r ≤ n →
        (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
        (∀ A ∈ K, r ≤ A.card) →
        (∀ A ∈ K, A.card < 2 * r) →
        ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have hsmall : ∀ r : ℕ, ∃ N : ℕ,
      ∀ (n : ℕ) (K : Finset (Finset (Fin n))), 3 ≤ r → N ≤ n →
        (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
        (∀ A ∈ K, r ≤ A.card) →
        (∀ A ∈ K, A.card < 2 * r) →
        ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
    intro r
    by_cases hr : 3 ≤ r
    · obtain ⟨N, hN⟩ := small_r_single r hr
      exact ⟨N, fun n K _ => hN n K⟩
    · exact ⟨0, fun _ _ h => (hr h).elim⟩
  choose N hN using hsmall
  let M : ℕ := max 1000000000 ((Finset.Ico 3 50000).sup N)
  refine ⟨M, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun r hr n K hMn hlin hsize hmax => ?_⟩
  by_cases hbig : 50000 ≤ r
  · have hn_ge : 1000000000 * r * r ≤ n := by
      have hM1 : 1000000000 ≤ M := le_max_left _ _
      exact (Nat.mul_le_mul_right r (Nat.mul_le_mul_right r hM1)).trans hMn
    exact large_r_colorable hbig hn_ge K hlin hsize hmax
  · have hr_mem : r ∈ Finset.Ico 3 50000 := mem_Ico.mpr ⟨hr, by omega⟩
    have hNr : N r ≤ M := (Finset.le_sup hr_mem).trans (le_max_right _ _)
    have hM_le_n : M ≤ n := by
      have : 1 ≤ r * r := by nlinarith
      calc M = M * 1 := (mul_one M).symm
        _ ≤ M * (r * r) := Nat.mul_le_mul_left M this
        _ = M * r * r := by ring
        _ ≤ n := hMn
    exact hN r n K hr (hNr.trans hM_le_n) hlin hsize hmax

end E19FaberHarrisFinal


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 :=
  E19FaberHarrisFinal.faber_harris_dyadic
