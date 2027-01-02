import OMAReductions.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1

-- Step opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.H3.R1.H1.R1.H3: hypothesis H3 of reduction opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.H3.R1.H1.R1
-- Credit: @billylubanski
-- Agent: codex
-- Model: gpt-6.3-astra

/-!
# Finite matching of the two exponential profiles

We implement @JasonZhu314's eight-spoke construction, reusing the degree
and peak calculations of our sibling H1 (submission 219796). At a peak
order the two outer edges so that the first has gap one. The number of
second edges of gap one is the degree-seven count minus four. Indexing
these first makes the two sets nested.

Split the outer endpoints, keeping their original gap labels. At the
second iteration the retained graph embeds as an induced subgraph.
Omitted vertices have gap at least two and every neighbor has positive
gap. Both properties propagate, with the first threshold increasing
at each iteration. Eight coordinate permutations each move a designated
spoke to one with a strict improvement. Summing after reindexing gives
the required weighted inequality for every nonnegative test function.
-/

open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace GrahamGap
def deg {V : Type} (G : SimpleGraph V) (x : V) := Nat.card (G.neighborSet x)
def topCount {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ) : ℝ :=
  ∑ x : V, if deg G x = d then (1 : ℝ) else 0
def Reg {V : Type} (G : SimpleGraph V) (d r : ℕ) : Prop :=
  (∀ x, deg G x ≤ d) ∧ ∀ x, deg G x = d →
    Nat.card {y : V // G.Adj x y ∧ deg G y = d} = r
def mass {V : Type} (G : SimpleGraph V) (d : ℕ) (u : ℝ) :=
  ∑ᶠ x : V, Real.exp (-u * ((d : ℝ) - (deg G x : ℝ)))

-- Counting identities adapted from @JasonZhu314 and @Deldor14.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.H3.R1.lean
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem core_lineDeg {u v : V} (h : G.Adj u v) :
    (G.lineGraph.degree ⟨s(u,v),h⟩ : ℤ) =
      ((G.degree u : ℤ)-1) + ((G.degree v : ℤ)-1) := by
  let e : G.edgeSet := ⟨s(u,v),h⟩
  let T := G.lineGraph.neighborFinset e
  have ht : (T.image Subtype.val) = (G.incidenceFinset u ∪ G.incidenceFinset v).erase s(u,v) := by
    ext z
    rw [mem_image,mem_erase,mem_union,G.incidenceFinset_eq_filter,G.incidenceFinset_eq_filter,
      mem_filter,mem_filter,mem_edgeFinset]
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨ne,t,ht,htw⟩ := lineGraph_adj_iff_exists.mp ((G.lineGraph.mem_neighborFinset e w).mp hw)
      refine ⟨fun eq => ne (Subtype.ext eq.symm),?_⟩
      rcases Sym2.mem_iff.mp ht with rfl|rfl
      · exact Or.inl ⟨w.property,htw⟩
      · exact Or.inr ⟨w.property,htw⟩
    · rintro ⟨ne,⟨he,hu⟩|⟨he,hv⟩⟩
      · exact ⟨⟨z,he⟩,(G.lineGraph.mem_neighborFinset _ _).mpr
          (lineGraph_adj_iff_exists.mpr ⟨fun t => ne (congrArg Subtype.val t.symm),
            u,Sym2.mem_iff.mpr (.inl rfl),hu⟩),rfl⟩
      · exact ⟨⟨z,he⟩,(G.lineGraph.mem_neighborFinset _ _).mpr
          (lineGraph_adj_iff_exists.mpr ⟨fun t => ne (congrArg Subtype.val t.symm),
            v,Sym2.mem_iff.mpr (.inr rfl),hv⟩),rfl⟩
  have hi : G.incidenceFinset u ∩ G.incidenceFinset v = {s(u,v)} := by
    ext z
    rw [mem_inter,mem_singleton,G.incidenceFinset_eq_filter,G.incidenceFinset_eq_filter,
      mem_filter,mem_filter,mem_edgeFinset]
    exact ⟨fun hh => (Sym2.mem_and_mem_iff h.ne).mp ⟨hh.1.2,hh.2.2⟩,
      by rintro rfl; exact ⟨⟨h,Sym2.mem_iff.mpr (.inl rfl)⟩,⟨h,Sym2.mem_iff.mpr (.inr rfl)⟩⟩⟩
  have hc := card_union_add_card_inter (G.incidenceFinset u) (G.incidenceFinset v)
  rw [hi,card_singleton,G.card_incidenceFinset_eq_degree,G.card_incidenceFinset_eq_degree] at hc
  have hm : s(u,v) ∈ G.incidenceFinset u ∪ G.incidenceFinset v :=
    mem_union_left _ ((G.mem_incidenceFinset _ _).mpr ((G.mem_incidenceSet _ _).mpr h))
  have eq := congrArg Finset.card ht
  rw [card_image_of_injective _ Subtype.val_injective,card_erase_of_mem hm] at eq
  change (T.card : ℤ) = _
  have := card_pos.mpr ⟨_,hm⟩
  omega

end
section
variable {V : Type} [Fintype V] (G : SimpleGraph V)

private lemma core_add {u v : V} (h : G.Adj u v) :
    deg G.lineGraph ⟨s(u,v),h⟩ + 2 = deg G u + deg G v := by
  have hv := core_lineDeg G h
  simp only [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  omega

end
private lemma star_cardLine {V : Type} [Finite V] (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    Nat.card (G.lineGraph.neighborSet ⟨s(u,v),h⟩) + 2 =
    Nat.card (G.neighborSet u) + Nat.card (G.neighborSet v) := by
  classical
  let _ := Fintype.ofFinite V
  have hv := core_lineDeg G h
  simp only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  omega

private lemma star_base {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (e : V)
    (he : G.degree e = 4) (ho : ∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3)
    (hn : ∀ x, G.Adj e x → G.degree x = 3) :
    Reg G.lineGraph 5 3 ∧ topCount G.lineGraph 5 = 4 := by
  classical
  have peaks (a : G.edgeSet) :
      deg G.lineGraph a ≤ 5 ∧ (deg G.lineGraph a = 5 ↔ e ∈ a.val) := by
    obtain ⟨⟨x,y⟩,h⟩ := a
    change G.Adj x y at h
    have hd : deg G.lineGraph ⟨s(x,y),h⟩ + 2 = G.degree x + G.degree y := by
      unfold deg
      rw [star_cardLine G h]
      simp only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
    change deg G.lineGraph ⟨s(x,y),h⟩ ≤ 5 ∧ (deg G.lineGraph ⟨s(x,y),h⟩ = 5 ↔ e ∈ s(x,y))
    rw [Sym2.mem_iff]
    by_cases hx : x = e
    · subst x
      rw [he, hn y h] at hd
      exact ⟨by omega, ⟨fun _ => .inl rfl, fun _ => by omega⟩⟩
    by_cases hy : y = e
    · subst y
      rw [he, hn x h.symm] at hd
      exact ⟨by omega, ⟨fun _ => .inr rfl, fun _ => by omega⟩⟩
    have hx' := ho x hx
    have hy' := ho y hy
    have hn' : ¬(e = x ∨ e = y) := not_or.mpr ⟨Ne.symm hx, Ne.symm hy⟩
    exact ⟨by omega, ⟨fun h5 => by omega, fun h0 => (hn' h0).elim⟩⟩
  let S := univ.filter (fun a : G.edgeSet => deg G.lineGraph a = 5)
  have mem (a : G.edgeSet) : a ∈ S ↔ deg G.lineGraph a = 5 := by
    simp only [S, mem_filter, mem_univ, true_and]
  have stars : S.image Subtype.val = G.incidenceFinset e := by
    ext z
    rw [mem_image, G.incidenceFinset_eq_filter, mem_filter, mem_edgeFinset]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.property, (peaks a).2.mp ((mem a).mp ha)⟩
    · rintro ⟨hz, hez⟩
      exact ⟨⟨z,hz⟩, (mem _).mpr ((peaks _).2.mpr hez), rfl⟩
  have size := congrArg Finset.card stars
  rw [card_image_of_injective _ Subtype.val_injective, G.card_incidenceFinset_eq_degree, he] at size
  refine ⟨⟨fun a => (peaks a).1, ?_⟩, ?_⟩
  · intro a ha
    have eq : univ.filter (fun b : G.edgeSet =>
        G.lineGraph.Adj a b ∧ deg G.lineGraph b = 5) = S.erase a := by
      ext b
      simp only [mem_filter, mem_univ, true_and, mem_erase, mem]
      constructor
      · exact fun h => ⟨h.1.ne.symm, h.2⟩
      · rintro ⟨hne,hb⟩
        exact ⟨lineGraph_adj_iff_exists.mpr ⟨hne.symm,e,(peaks a).2.mp ha,(peaks b).2.mp hb⟩,hb⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, eq,
      card_erase_of_mem ((mem a).mpr ha), size]
  · unfold topCount
    rw [← sum_filter]
    change ∑ _a ∈ S, (1 : ℝ) = 4
    simp [size]

def growth (j : ℕ) : ℝ := 1 + (2:ℝ)^j / 2
def scale (j : ℕ) : ℝ := ∏ i ∈ range j, growth i

private lemma scale_pos (j : ℕ) : 0 < scale j := by
  apply Finset.prod_pos
  intro i _
  unfold growth
  positivity

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction
abbrev GraphObj := Σ V : Type, SimpleGraph V

def cap (j : ℕ) : ℕ := 2 + 3 * 2^j
end GrahamGap
end

open GrahamGap SimpleGraph Finset
open scoped Classical
noncomputable section
namespace MatchG

abbrev I := Fin 4
abbrev L := Fin 4 × Fin 2
abbrev U := I ⊕ L

def leaf (k : ℕ) (p : L) : ℝ := if p.2.val = 0 ∨ p.1.val < k then 1 else 2
def lab (k : ℕ) : U → ℝ := Sum.elim (fun _ => 0) (leaf k)

def shell : SimpleGraph U where
  Adj x y := match x,y with
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr p => i = p.1
    | .inr p, .inl i => i = p.1
    | .inr _, .inr _ => False
  symm := by constructor; rintro (i|p) (j|q) <;> simp [ne_comm]
  loopless := by constructor; rintro (i|p) <;> simp

def push {V : Type} (G : SimpleGraph V) (a : V → ℝ) (x : G.edgeSet) : ℝ :=
  Sym2.lift ⟨fun u v => a u + a v, fun _ _ => add_comm _ _⟩ x.val

def diff {V : Type} (G : SimpleGraph V) (d : ℕ) (x : V) : ℝ := (d : ℝ) - deg G x

structure Frame {V : Type} (G : SimpleGraph V) (k : ℕ) where
  c : I → V
  t : L → V
  inj : Function.Injective c
  peak : ∀ x, deg G x = 5 ↔ ∃ i, x = c i
  bound : ∀ x, deg G x ≤ 5
  clique : ∀ i j, i ≠ j → G.Adj (c i) (c j)
  near : ∀ p : L, G.Adj (c p.1) (t p)
  separate : ∀ i : I, Function.Injective (fun z : Fin 2 => t (i,z))
  cost : ∀ p, diff G 5 (t p) = leaf k p
  full : ∀ i x, G.Adj (c i) x → deg G x ≠ 5 → ∃ z, x = t (i,z)

structure Capture {S V : Type} (H : SimpleGraph S) (G : SimpleGraph V)
    (a : S → ℝ) (b : V → ℝ) (j : ℕ) where
  f : S → V
  inj : Function.Injective f
  adj : ∀ x y, G.Adj (f x) (f y) ↔ H.Adj x y
  cost : ∀ x, b (f x) = a x
  pos : ∀ x, 0 ≤ b x
  out : ∀ x, (¬ ∃ s, x = f s) → (j:ℝ) ≤ b x ∧ ∀ y, G.Adj x y → 1 ≤ b y

-- Put the peaks with two cubic continuations at the beginning.
private lemma orderPeaks {X : Type} [Fintype X] (hx : Fintype.card X = 4)
    (P : X → Prop) :
    ∃ (k : ℕ) (f : I ≃ X), k ≤ 4 ∧ ∀ i : I, P (f i) ↔ i.val < k := by
  let a : I ≃ X := Fintype.equivOfCardEq (by rw [hx]; exact Fintype.card_fin 4)
  let k := Fintype.card {i : I // P (a i)}
  have hk : k ≤ 4 := by
    have h := Fintype.card_subtype_le (fun i : I => P (a i))
    simpa only [I, Fintype.card_fin] using h
  have hc : Fintype.card {i : I // i.val < k} = k := by
    let e : {i : I // i.val < k} ≃ Fin k :=
      { toFun := fun i => ⟨i.val.val, i.property⟩
        invFun := fun i => ⟨⟨i.val, lt_of_lt_of_le i.isLt hk⟩, i.isLt⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Fintype.card_congr e).trans (Fintype.card_fin _)
  let b : {i : I // i.val < k} ≃ {i : I // P (a i)} := Fintype.equivOfCardEq hc
  refine ⟨k,b.extendSubtype.trans a,hk,?_⟩
  intro i
  change P (a (b.extendSubtype i)) ↔ i.val < k
  exact ⟨fun h => Classical.byContradiction fun hn => b.extendSubtype_not_mem i hn h, b.extendSubtype_mem i⟩

-- The two noncentral neighbors of a cubic vertex, starting with a cubic one.
private lemma orderSpokes {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V) (he : G.degree e = 4) (hn : ∀ x, G.Adj e x → G.degree x = 3)
    (hx : ∀ x, G.Adj e x → ∃ y, G.Adj x y ∧ G.degree y = 3)
    (x : G.neighborSet e) :
    ∃ f : Fin 2 → V, Function.Injective f ∧ G.degree (f 0) = 3 ∧
      (∀ i, G.Adj x.val (f i) ∧ f i ≠ e) ∧
      ∀ y, G.Adj x.val y → y ≠ e → ∃ i, y = f i := by
  have a : G.Adj e x.val := x.property
  let s := (G.neighborFinset x.val).erase e
  have hs : s.card = 2 := by
    unfold s
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr a.symm),
      card_neighborFinset_eq_degree, hn _ a]
  have mem (y : V) : y ∈ s ↔ G.Adj x.val y ∧ y ≠ e := by
    unfold s
    rw [mem_erase, G.mem_neighborFinset, and_comm]
  obtain ⟨y,hy,h3⟩ := hx _ a
  have ne : y ≠ e := by intro h; rw [h,he] at h3; omega
  let t : s := ⟨y,(mem y).mpr ⟨hy,ne⟩⟩
  let g : Fin 2 ≃ s := Fintype.equivOfCardEq (by rw [Fintype.card_coe,hs,Fintype.card_fin])
  let h := (Equiv.swap 0 (g.symm t)).trans g
  refine ⟨fun i => (h i).val, Subtype.val_injective.comp h.injective, ?_,
    fun i => (mem _).mp (h i).property, ?_⟩
  · change G.degree (h 0).val = 3
    rw [show h 0 = t by simp [h]]
    exact h3
  · intro z hz nz
    obtain ⟨i,hi⟩ := h.surjective ⟨z,(mem _).mpr ⟨hz,nz⟩⟩
    exact ⟨i,congrArg Subtype.val hi.symm⟩

private lemma star_frame_data {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V) (he : G.degree e = 4) (ho : ∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3)
    (hn : ∀ x, G.Adj e x → G.degree x = 3)
    (hx : ∀ x, G.Adj e x → ∃ y, G.Adj x y ∧ G.degree y = 3) :
    ∃ k : ℕ, k ≤ 4 ∧ Nonempty (Frame G.lineGraph k) := by
  choose t ht ht0 htA htF using orderSpokes G e he hn hx
  obtain ⟨k,g,hk,ord⟩ := orderPeaks ((G.card_neighborSet_eq_degree e).trans he)
    (fun x => G.degree (t x 1) = 3)
  let a (i : I) : V := (g i).val
  have ha (i : I) : G.Adj e (a i) := (g i).property
  let b (p : L) : V := t (g p.1) p.2
  have hb (p : L) : G.Adj (a p.1) (b p) := (htA (g p.1) p.2).1
  have nb (p : L) : b p ≠ e := (htA (g p.1) p.2).2
  let C (i : I) : G.edgeSet := ⟨s(e,a i),ha i⟩
  let T (p : L) : G.edgeSet := ⟨s(a p.1,b p),hb p⟩
  have ci : Function.Injective C := by
    intro i j hij
    have hs : s(e,a i) = s(e,a j) := congrArg Subtype.val hij
    rcases Sym2.eq_iff.mp hs with h|h
    · exact g.injective (Subtype.ext h.2)
    · exact ((ha j).ne h.1).elim
  have add {x y : V} (h : G.Adj x y) :
      deg G.lineGraph ⟨s(x,y),h⟩ + 2 = G.degree x + G.degree y := by
    simpa only [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using core_add G h
  have ce (i : I) : e ∈ (C i).val := Sym2.mem_iff.mpr (.inl rfl)
  have cm (i : I) : deg G.lineGraph (C i) = 5 := by
    have h := add (ha i)
    rw [he,hn _ (ha i)] at h
    change deg G.lineGraph ⟨s(e,a i),ha i⟩ = 5
    omega
  have fromE (z : G.edgeSet) (hz : e ∈ z.val) : ∃ i, z = C i := by
    rcases z with ⟨z,az⟩
    obtain ⟨x,rfl⟩ := Sym2.mem_iff_exists.mp hz
    obtain ⟨i,hi⟩ := g.surjective ⟨x,az⟩
    have hi' : a i = x := congrArg Subtype.val hi
    exact ⟨i, Subtype.ext (show s(e,x) = s(e,a i) by rw [hi'])⟩
  have peak (z : G.edgeSet) : deg G.lineGraph z = 5 ↔ ∃ i, z = C i := by
    constructor
    · intro hz
      apply fromE
      obtain ⟨⟨x,y⟩,h⟩ := z
      change e ∈ s(x,y)
      rw [Sym2.mem_iff]
      by_contra! ne
      have hx' := ho x ne.1.symm
      have hy' := ho y ne.2.symm
      have hsum := add (show G.Adj x y from h)
      change deg G.lineGraph ⟨s(x,y),h⟩ = 5 at hz
      omega
    · rintro ⟨i,rfl⟩
      exact cm i
  refine ⟨k,hk,⟨⟨C,T,ci,peak,(star_base G e he ho hn).1.1,?_,?_,?_,?_,?_⟩⟩⟩
  · intro i j hij
    exact lineGraph_adj_iff_exists.mpr ⟨ci.ne hij,e,ce i,ce j⟩
  · intro p
    refine lineGraph_adj_iff_exists.mpr ⟨?_,a p.1,Sym2.mem_iff.mpr (.inr rfl),
      Sym2.mem_iff.mpr (.inl rfl)⟩
    intro h
    have hm := ce p.1
    rw [h] at hm
    exact (Sym2.mem_iff.mp hm).elim (ha p.1).ne (nb p).symm
  · intro i u v huv
    have hs : s(a i,b (i,u)) = s(a i,b (i,v)) := congrArg Subtype.val huv
    rcases Sym2.eq_iff.mp hs with h|h
    · exact ht (g i) h.2
    · exact ((hb (i,v)).ne h.1).elim
  · intro p
    have h : deg G.lineGraph (T p) + 2 = 3 + G.degree (b p) := by
      simpa only [T,hn _ (ha p.1)] using add (hb p)
    have hiff : G.degree (b p) = 3 ↔ p.2.val = 0 ∨ p.1.val < k := by
      rcases p with ⟨i,u⟩
      fin_cases u
      · exact iff_of_true (ht0 (g i)) (Or.inl rfl)
      · simpa [b] using ord i
    unfold diff leaf
    split
    · rename_i hp
      have h3 := hiff.mpr hp
      have hh : deg G.lineGraph (T p) = 4 := by omega
      rw [hh]
      norm_num
    · rename_i hp
      have h3 := mt hiff.mp hp
      have h2 := ho (b p) (nb p)
      have hh : deg G.lineGraph (T p) = 3 := by omega
      rw [hh]
      norm_num
  · intro i x hix h5
    have nx : e ∉ x.val := fun he' => h5 ((peak x).mpr (fromE x he'))
    obtain ⟨_,y,hy,hyx⟩ := lineGraph_adj_iff_exists.mp hix
    rcases Sym2.mem_iff.mp hy with h|h
    · exact (nx (h ▸ hyx)).elim
    · have hm : a i ∈ x.val := h ▸ hyx
      rcases x with ⟨z,az⟩
      obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp hm
      have nw : w ≠ e := fun hwe => nx (Sym2.mem_iff.mpr (.inr hwe.symm))
      obtain ⟨j,hj⟩ := htF (g i) w az nw
      exact ⟨j,Subtype.ext (show s(a i,w) = s(a i,b (i,j)) by rw [hj])⟩

private lemma seven_count {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk : k ≤ 4)
    (F : Frame G k) :
    (univ.filter (fun w : G.edgeSet => G.lineGraph.degree w = 7)).card = 4 + k := by
  let T := univ.filter (fun p : L => p.2.val = 0 ∨ p.1.val < k)
  have size : T.card = 4+k := by
    unfold T
    interval_cases k <;> decide
  have peak (i : I) : deg G (F.c i) = 5 := (F.peak _).mpr ⟨i,rfl⟩
  have good (p : L) : p ∈ T ↔ deg G (F.t p) = 4 := by
    have cost := F.cost p
    simp only [diff, Nat.cast_ofNat, leaf] at cost
    simp only [T, mem_filter, mem_univ, true_and]
    split at cost
    · rename_i h
      have eq : (deg G (F.t p) : ℝ) = 4 := by linarith
      exact iff_of_true h (by exact_mod_cast eq)
    · rename_i h
      refine iff_of_false h ?_
      intro he
      rw [he] at cost
      norm_num at cost
  let f (p : L) : G.edgeSet := ⟨s(F.c p.1, F.t p), F.near p⟩
  have inj : Set.InjOn f (↑T : Set L) := by
    rintro ⟨i,z⟩ hi ⟨j,w⟩ hj eq
    have h : s(F.c i, F.t (i,z)) = s(F.c j, F.t (j,w)) := congrArg Subtype.val eq
    rcases Sym2.eq_iff.mp h with ⟨hij,hzw⟩|⟨hij,_⟩
    · have := F.inj hij
      subst j
      exact Prod.ext rfl (F.separate i hzw)
    · have h4 := (good _).mp hj
      rw [← hij, peak] at h4
      contradiction
  have hit (x y : V) (h : G.Adj x y) (hx : deg G x = 5) (hy : deg G y = 4) :
      ∃ p ∈ T, s(F.c p.1, F.t p) = s(x,y) := by
    obtain ⟨i,rfl⟩ := (F.peak _).mp hx
    obtain ⟨z,rfl⟩ := F.full i y h (by omega)
    exact ⟨(i,z), (good _).mpr hy, rfl⟩
  have eq : univ.filter (fun w : G.edgeSet => G.lineGraph.degree w = 7) = T.image f := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_image]
    have c : G.lineGraph.degree w = deg G.lineGraph w := by
      simp only [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
    rw [c]
    constructor
    · obtain ⟨⟨x,y⟩,h⟩ := w
      change G.Adj x y at h
      change deg G.lineGraph ⟨s(x,y),h⟩ = 7 → _
      intro hw
      have hsum := core_add G h
      have bx := F.bound x
      have by' := F.bound y
      by_cases he : deg G x = 5
      · obtain ⟨p,hp,hf⟩ := hit x y h he (by omega)
        exact ⟨p,hp,Subtype.ext hf⟩
      · obtain ⟨p,hp,hf⟩ := hit y x h.symm (by omega) (by omega)
        exact ⟨p,hp,Subtype.ext (hf.trans Sym2.eq_swap)⟩
    · rintro ⟨p,hp,rfl⟩
      have h := core_add G (F.near p)
      rw [peak, (good _).mp hp] at h
      unfold f
      omega
  rw [eq, card_image_of_injOn inj, size]

section
variable {S V : Type} {H : SimpleGraph S} {G : SimpleGraph V}
    (f : S → V) (hf : ∀ x y, H.Adj x y → G.Adj (f x) (f y))

private def mapEdge (x : H.edgeSet) : G.edgeSet :=
  ⟨Sym2.map f x.val, by
    rcases x with ⟨⟨u,v⟩,h⟩
    exact hf u v h⟩

private lemma mapEdge_val (x : H.edgeSet) : (mapEdge f hf x).val = Sym2.map f x.val := rfl

private lemma mapEdge_inj (hi : Function.Injective f) : Function.Injective (mapEdge f hf) := by
  intro x y h
  exact Subtype.ext (Sym2.map.injective hi (congrArg Subtype.val h))

private lemma mapEdge_adj (hi : Function.Injective f) (x y : H.edgeSet) :
    G.lineGraph.Adj (mapEdge f hf x) (mapEdge f hf y) ↔ H.lineGraph.Adj x y := by
  rw [lineGraph_adj_iff_exists, lineGraph_adj_iff_exists]
  refine and_congr (mapEdge_inj f hf hi).eq_iff.not ?_
  simp only [mapEdge_val, Sym2.mem_map]
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,v,hv,he⟩
    exact ⟨u,hu,hi he ▸ hv⟩
  · rintro ⟨u,hu,hv⟩
    exact ⟨f u,⟨u,hu,rfl⟩,u,hv,rfl⟩

private lemma mapEdge_cost (a : S → ℝ) (b : V → ℝ) (h : ∀ x, b (f x) = a x)
    (x : H.edgeSet) : push G b (mapEdge f hf x) = push H a x := by
  rcases x with ⟨⟨u,v⟩,e⟩
  change b (f u) + b (f v) = a u + a v
  rw [h, h]

end

private lemma lift_capture {S V : Type} (H : SimpleGraph S) (G : SimpleGraph V)
    (a : S → ℝ) (b : V → ℝ) (j : ℕ) (hj : 2 ≤ j) (F : Capture H G a b j) :
    Nonempty (Capture H.lineGraph G.lineGraph (push H a) (push G b) (j+1)) := by
  have hf : ∀ x y, H.Adj x y → G.Adj (F.f x) (F.f y) :=
    fun x y => (F.adj x y).mpr
  refine ⟨⟨mapEdge F.f hf, mapEdge_inj F.f hf F.inj, mapEdge_adj F.f hf F.inj,
    mapEdge_cost F.f hf a b F.cost, ?_, ?_⟩⟩
  · rintro ⟨⟨u,v⟩,h⟩
    exact add_nonneg (F.pos u) (F.pos v)
  · rintro ⟨⟨u,v⟩,h⟩ ho
    change G.Adj u v at h
    have alt : (¬ ∃ s, u = F.f s) ∨ (¬ ∃ s, v = F.f s) := by
      by_contra! hbad
      obtain ⟨⟨s,rfl⟩,t,rfl⟩ := hbad
      exact ho ⟨⟨s(s,t),(F.adj s t).mp h⟩,rfl⟩
    have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
    have both : (j:ℝ)+1 ≤ b u + b v ∧ 1 ≤ b u ∧ 1 ≤ b v := by
      rcases alt with hu|hv
      · obtain ⟨hx,hy⟩ := F.out u hu
        exact ⟨add_le_add hx (hy v h),by linarith,hy v h⟩
      · obtain ⟨hy,hx⟩ := F.out v hv
        have hh := hx u h.symm
        exact ⟨by linarith,hh,by linarith⟩
    refine ⟨?_,?_⟩
    · rw [Nat.cast_succ]
      exact both.1
    rintro ⟨⟨x,y⟩,he⟩ had
    obtain ⟨_,z,hz,hz'⟩ := lineGraph_adj_iff_exists.mp had
    have one : 1 ≤ b z := by
      rcases Sym2.mem_iff.mp hz with rfl|rfl
      · exact both.2.1
      · exact both.2.2
    change 1 ≤ b x + b y
    rcases Sym2.mem_iff.mp hz' with rfl|rfl
    · exact one.trans (le_add_of_nonneg_right (F.pos y))
    · exact one.trans (le_add_of_nonneg_left (F.pos x))

section
variable {V : Type} {G : SimpleGraph V} {k : ℕ} (F : Frame G k)

private def spVert : U → V := Sum.elim F.c F.t

private lemma spPeak (i : I) : deg G (F.c i) = 5 :=
  (F.peak _).2 ⟨i,rfl⟩

private lemma spLow (p : L) : deg G (F.t p) ≠ 5 := by
  intro hx
  have he := F.cost p
  rw [diff, hx] at he
  unfold leaf at he
  split at he <;> norm_num at he

private lemma spVertCost (x : U) : diff G 5 (spVert F x) = lab k x := by
  rcases x with i|p
  · change diff G 5 (F.c i) = 0
    rw [diff, spPeak F, sub_self]
  · exact F.cost p

private lemma spVertAdj (x y : U) : shell.Adj x y → G.Adj (spVert F x) (spVert F y) := by
  rcases x with i|p <;> rcases y with j|q
  · exact F.clique i j
  · intro h
    change i = q.1 at h
    subst i
    exact F.near q
  · intro h
    change j = p.1 at h
    subst j
    exact (F.near p).symm
  · exact False.elim

private lemma spVertCenter (x : U) (i : I) (h : spVert F x = F.c i) : x = .inl i := by
  rcases x with j|p
  · exact congrArg Sum.inl (F.inj h)
  · exact False.elim (spLow F p ((congrArg (deg G) h).trans (spPeak F i)))

private lemma spVertNbh (i : I) {x y : U} (hx : shell.Adj (.inl i) x)
    (hy : shell.Adj (.inl i) y) (h : spVert F x = spVert F y) : x = y := by
  rcases x with j|⟨j,z⟩
  · exact (spVertCenter F y j h.symm).symm
  rcases y with l|⟨l,w⟩
  · exact spVertCenter F _ l h
  change i = j at hx
  change i = l at hy
  subst j l
  have hh : z = w := F.separate i h
  rw [hh]

private lemma spOrient (x : shell.edgeSet) :
    ∃ (i : I) (y : U), x.val = s(Sum.inl i, y) := by
  rcases x with ⟨⟨a,b⟩,h⟩
  rcases a with i|p <;> rcases b with j|q
  · exact ⟨i, Sum.inl j, rfl⟩
  · exact ⟨i, Sum.inr q, rfl⟩
  · exact ⟨j, Sum.inr p, Sym2.eq_swap⟩
  · exact False.elim h

private def spFirst : shell.edgeSet → G.edgeSet :=
  mapEdge (H := shell) (G := G) (spVert F) (spVertAdj F)

private lemma spFirstInj : Function.Injective (spFirst F) := by
  intro x y
  obtain ⟨i,u,hu⟩ := spOrient x
  obtain ⟨j,v,hv⟩ := spOrient y
  rcases x with ⟨e,he⟩
  rcases y with ⟨d,hd⟩
  change e = _ at hu
  change d = _ at hv
  subst e d
  intro h
  have eq : s(F.c i,spVert F u) = s(F.c j,spVert F v) := congrArg Subtype.val h
  apply Subtype.ext
  apply Sym2.eq_iff.mpr
  rcases Sym2.eq_iff.mp eq with ⟨a,b⟩ | ⟨a,b⟩
  · have hij := F.inj a
    subst j
    exact Or.inl ⟨rfl, spVertNbh F i he hd b⟩
  · exact Or.inr ⟨(spVertCenter F v i a.symm).symm, spVertCenter F u j b⟩

private lemma spFirstMem (x : shell.edgeSet) (u : U) (h : u ∈ x.val) :
    spVert F u ∈ (spFirst F x).val := by
  rcases x with ⟨⟨a,b⟩,hx⟩
  rcases Sym2.mem_iff.mp h with rfl|rfl
  · exact Sym2.mem_iff.mpr (.inl rfl)
  · exact Sym2.mem_iff.mpr (.inr rfl)

private lemma spFirstAdj (x y : shell.edgeSet) (h : shell.lineGraph.Adj x y) :
    G.lineGraph.Adj (spFirst F x) (spFirst F y) := by
  obtain ⟨ne,u,hx,hy⟩ := lineGraph_adj_iff_exists.mp h
  exact lineGraph_adj_iff_exists.mpr
    ⟨fun e => ne (spFirstInj F e), spVert F u, spFirstMem F x u hx, spFirstMem F y u hy⟩

private lemma spCover (i : I) (x : G.edgeSet) (h : F.c i ∈ x.val) :
    ∃ a : shell.edgeSet, x = spFirst F a ∧ Sum.inl i ∈ a.val := by
  rcases x with ⟨e,he⟩
  change F.c i ∈ e at h
  obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp h
  change G.Adj (F.c i) v at he
  by_cases hv : deg G v = 5
  · obtain ⟨j,rfl⟩ := (F.peak _).mp hv
    have ne : shell.Adj (.inl i) (.inl j) := fun a => he.ne (congrArg F.c a)
    exact ⟨⟨s(.inl i,.inl j),ne⟩, rfl, Sym2.mem_iff.mpr (.inl rfl)⟩
  · obtain ⟨z,rfl⟩ := F.full i v he hv
    have ha : shell.Adj (.inl i) (.inr (i,z)) := rfl
    exact ⟨⟨s(.inl i,.inr (i,z)),ha⟩, rfl, Sym2.mem_iff.mpr (.inl rfl)⟩

private def spSecond : shell.lineGraph.edgeSet → G.lineGraph.edgeSet :=
  mapEdge (H := shell.lineGraph) (G := G.lineGraph) (spFirst F) (spFirstAdj F)

include F in
private lemma spDiffPos (u : V) : 0 ≤ diff G 5 u := by
  unfold diff
  exact sub_nonneg.mpr (by exact_mod_cast F.bound u)

private lemma spPushBound {S : Type} (H : SimpleGraph S) (f : S → ℝ)
    (hf : ∀ x, 0 ≤ f x) (e : H.edgeSet) (u : S) (hu : u ∈ e.val) :
    f u ≤ push H f e := by
  rcases e with ⟨⟨x,y⟩,he⟩
  change f u ≤ f x + f y
  rcases Sym2.mem_iff.mp hu with rfl|rfl
  · exact le_add_of_nonneg_right (hf _)
  · exact le_add_of_nonneg_left (hf _)

include F in
private lemma spEPos (e : G.edgeSet) : 0 ≤ push G (diff G 5) e := by
  rcases e with ⟨⟨x,y⟩,he⟩
  exact add_nonneg (spDiffPos F x) (spDiffPos F y)

private lemma spMissing {x y : G.edgeSet} (h : G.lineGraph.Adj x y)
    (hout : ¬ ∃ a, (⟨s(x,y),h⟩ : G.lineGraph.edgeSet) = spSecond F a) :
    1 ≤ push G (diff G 5) x ∧ 1 ≤ push G (diff G 5) y := by
  obtain ⟨hne,u,hx,hy⟩ := lineGraph_adj_iff_exists.mp h
  have small : deg G u ≠ 5 := by
    intro hu
    obtain ⟨i,rfl⟩ := (F.peak _).mp hu
    obtain ⟨a,rfl,ha⟩ := spCover F i x hx
    obtain ⟨b,rfl,hb⟩ := spCover F i y hy
    have hab : shell.lineGraph.Adj a b := lineGraph_adj_iff_exists.mpr
      ⟨fun eq => hne (congrArg (spFirst F) eq),.inl i,ha,hb⟩
    exact hout ⟨⟨s(a,b),hab⟩,rfl⟩
  have hu : 1 ≤ diff G 5 u := by
    have ht : deg G u ≤ 4 := by have := F.bound u; omega
    have ht' : (deg G u : ℝ) ≤ 4 := by exact_mod_cast ht
    unfold diff
    norm_num
    linarith
  exact ⟨hu.trans (spPushBound G _ (spDiffPos F) x u hx),
    hu.trans (spPushBound G _ (spDiffPos F) y u hy)⟩

private lemma spOuter (x : G.lineGraph.edgeSet) (hout : ¬ ∃ s, x = spSecond F s) :
    ((2 : ℕ) : ℝ) ≤ push G.lineGraph (push G (diff G 5)) x ∧
    ∀ y, G.lineGraph.lineGraph.Adj x y → 1 ≤ push G.lineGraph (push G (diff G 5)) y := by
  rcases x with ⟨⟨a,b⟩,h⟩
  obtain ⟨ha,hb⟩ := spMissing F (show G.lineGraph.Adj a b from h) hout
  constructor
  · change ((2 : ℕ) : ℝ) ≤ push G (diff G 5) a + push G (diff G 5) b
    norm_num
    linarith
  · intro y hy
    obtain ⟨_,e,he,he'⟩ := lineGraph_adj_iff_exists.mp hy
    refine le_trans ?_ (spPushBound _ _ (spEPos F) y e he')
    rcases Sym2.mem_iff.mp he with rfl|rfl
    · exact ha
    · exact hb

end

private lemma split_core {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (F : Frame G k) :
    Nonempty (Capture shell.lineGraph.lineGraph G.lineGraph.lineGraph
      (push shell.lineGraph (push shell (lab k))) (push G.lineGraph (push G (diff G 5))) 2) := by
  refine ⟨⟨spSecond F, mapEdge_inj _ (spFirstAdj F) (spFirstInj F),
    mapEdge_adj _ (spFirstAdj F) (spFirstInj F), ?_, ?_, spOuter F⟩⟩
  · exact mapEdge_cost _ (spFirstAdj F) _ _
      (mapEdge_cost _ (spVertAdj F) _ _ (spVertCost F))
  · rintro ⟨⟨x,y⟩,h⟩
    exact add_nonneg (spEPos F x) (spEPos F y)

structure Orbit {S : Type} (H : SimpleGraph S) (a b r : S → ℝ) : Prop where
  bounds : ∀ i, 0 ≤ r i ∧ r i ≤ a i ∧ a i ≤ b i ∧ b i ≤ 2*r i
  symmetry : ∃ σ : L → (H ≃g H), (∀ p i, r (σ p i) = r i) ∧
    ∀ i, r i ≤ ∑ p : L, (b (σ p i) - a (σ p i))

-- For each possible source leaf, swap both coordinates independently to
-- take it to a designated target leaf. The first swap also acts on the clique.
private def permShell (p q : L) : shell ≃g shell where
  toEquiv := Equiv.sumCongr (Equiv.swap p.1 q.1)
    (Equiv.prodCongr (Equiv.swap p.1 q.1) (Equiv.swap p.2 q.2))
  map_rel_iff' := by
    rintro (i | ⟨i,z⟩) (j | ⟨j,w⟩) <;> simp [shell]

private lemma shell_orbit (k l : ℕ) (hlt : l < k) (hk : k ≤ 4) :
    Orbit shell (lab k) (lab l) (lab 4) := by
  have one (p : L) : lab 4 (.inr p) = 1 := by
    simp [lab, leaf, p.1.isLt]
  have bounds (i : U) :
      0 ≤ lab 4 i ∧ lab 4 i ≤ lab k i ∧ lab k i ≤ lab l i ∧ lab l i ≤ 2*lab 4 i := by
    rcases i with i | p
    · simp [lab]
    · rw [one]
      change 0 ≤ (1:ℝ) ∧ 1 ≤ leaf k p ∧ leaf k p ≤ leaf l p ∧ leaf l p ≤ 2*1
      unfold leaf
      split_ifs <;> norm_num
      omega
  let q : L := (⟨l,lt_of_lt_of_le hlt hk⟩,1)
  refine ⟨bounds, fun p => permShell p q, ?_, ?_⟩
  · rintro p (i | x)
    · rfl
    · change lab 4 (.inr (Equiv.swap p.1 q.1 x.1, Equiv.swap p.2 q.2 x.2)) = _
      rw [one, one]
  · have nn (i : U) (p : L) : 0 ≤ lab l (permShell p q i) - lab k (permShell p q i) :=
      sub_nonneg.mpr (bounds _).2.2.1
    rintro (i | x)
    · exact Finset.sum_nonneg fun p _ => nn (.inl i) p
    · refine le_trans ?_ (Finset.single_le_sum (fun p _ => nn (.inr x) p) (mem_univ x))
      have hit : permShell x q (.inr x) = .inr q := by
        change Sum.inr (Equiv.swap x.1 q.1 x.1, Equiv.swap x.2 q.2 x.2) = _
        simp
      rw [one, hit]
      norm_num [lab, leaf, q, hlt]

private lemma orbit_lift {S : Type} (H : SimpleGraph S) (a b r : S → ℝ) (h : Orbit H a b r) :
    Orbit H.lineGraph (push H a) (push H b) (push H r) := by
  obtain ⟨bounds,σ,inv,improve⟩ := h
  refine ⟨?_, fun p => (σ p).lineGraph, ?_, ?_⟩
  · rintro ⟨⟨x,y⟩,he⟩
    change 0 ≤ r x + r y ∧ r x + r y ≤ a x + a y ∧
      a x + a y ≤ b x + b y ∧ b x + b y ≤ 2*(r x + r y)
    obtain ⟨rx,ax,bx,cx⟩ := bounds x
    obtain ⟨ry,ay,by',cy⟩ := bounds y
    exact ⟨add_nonneg rx ry, add_le_add ax ay, add_le_add bx by',
      (add_le_add cx cy).trans_eq (mul_add _ _ _).symm⟩
  · rintro p ⟨⟨x,y⟩,he⟩
    change r (σ p x) + r (σ p y) = r x + r y
    rw [inv, inv]
  · rintro ⟨⟨x,y⟩,he⟩
    change r x + r y ≤ ∑ p : L, (b (σ p x) + b (σ p y) - (a (σ p x) + a (σ p y)))
    refine (add_le_add (improve x) (improve y)).trans_eq ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring

private lemma orbit_sum {S : Type} [Fintype S] {H : SimpleGraph S} {a b r : S → ℝ}
    (o : Orbit H a b r) (h : ℝ → ℝ) (hp : ∀ x, 0 ≤ h x) :
    (∑ i, r i * h (r i)) ≤ 8 * ∑ i, (b i - a i) * h (r i) := by
  obtain ⟨σ,hr,hs⟩ := o.symmetry
  let cost (i : S) := (b i - a i) * h (r i)
  have h1 (i : S) : r i * h (r i) ≤ ∑ p : L, cost (σ p i) := by
    apply (mul_le_mul_of_nonneg_right (hs i) (hp _)).trans_eq
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by unfold cost; rw [hr]
  apply (Finset.sum_le_sum (s := univ) fun i _ => h1 i).trans_eq
  rw [Finset.sum_comm]
  have aux (p : L) : ∑ i, cost (σ p i) = ∑ i, cost i := Equiv.sum_comp (σ p).toEquiv cost
  simp only [aux, Finset.sum_const, card_univ, nsmul_eq_mul, L, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  norm_num [cost]

private lemma captured_sum {S V : Type} [Fintype S] [Fintype V]
    {H : SimpleGraph S} {G : SimpleGraph V} {a : S → ℝ} {b : V → ℝ} {j : ℕ}
    (F : Capture H G a b j) (u : ℝ) :
    (∑ i, Real.exp (-u * b i)) = (∑ i, Real.exp (-u * a i)) +
      ∑ x : {x : V // x ∉ Set.range F.f}, Real.exp (-u * b x.val) := by
  have q := Fintype.sum_subtype_add_sum_subtype (fun x => x ∈ Set.range F.f)
    (fun x => Real.exp (-u * b x))
  rw [← q]
  congr 1
  let e : S ≃ {x : V // x ∈ Set.range F.f} := Equiv.ofInjective F.f F.inj
  symm
  let _ : Fintype {x : V // x ∈ Set.range F.f} := Subtype.fintype (fun x => x ∈ Set.range F.f)
  apply Fintype.sum_equiv e
  intro i
  change Real.exp (-u * a i) = Real.exp (-u * b (F.f i))
  rw [F.cost]

private lemma cap_push {V : Type} [Fintype V] (G : SimpleGraph V) (j : ℕ) :
    push G (diff G (cap j)) = diff G.lineGraph (cap (j+1)) := by
  funext x
  obtain ⟨⟨a,b⟩,h⟩ := x
  change G.Adj a b at h
  have h1 : (deg G.lineGraph ⟨s(a,b),h⟩ : ℝ) + 2 = (deg G a : ℝ) + deg G b := by
    exact_mod_cast core_add G h
  have h2 : (cap (j+1) : ℝ) = 2 * (cap j : ℝ) - 2 := by
    unfold cap
    push_cast
    rw [pow_succ]
    ring
  change diff G (cap j) a + diff G (cap j) b = diff G.lineGraph (cap (j+1)) ⟨s(a,b),h⟩
  unfold diff
  linarith only [h1,h2]

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction

private def Joined (X Y : GraphObj) (j : ℕ) : Prop :=
  Finite X.1 ∧ Finite Y.1 ∧ ∃ (S : Type) (_ : Finite S) (H : SimpleGraph S) (a b r : S → ℝ),
    Orbit H a b r ∧ Nonempty (Capture H X.2 a (diff X.2 (cap j)) j) ∧
    Nonempty (Capture H Y.2 b (diff Y.2 (cap j)) j)

private def Wanted (A B : ℝ → ℝ) (j : ℕ) : Prop :=
  ∃ (n m : ℕ) (a b r : Fin n → ℝ) (d : Fin m → ℝ) (w : ℝ),
      0 ≤ w ∧ (∀ i, 0 ≤ r i ∧ r i ≤ a i ∧ a i ≤ b i ∧ b i ≤ 2*r i) ∧
      (∀ i, (j : ℝ) ≤ d i) ∧
      (∀ h : ℝ → ℝ, (∀ x, 0 ≤ h x) →
        (∑ i, r i * h (r i)) ≤ 8 * ∑ i, (b i - a i) * h (r i)) ∧
      (∀ u : ℝ, 0 < u → w * (∑ i, Real.exp (-u * a i)) ≤ A u) ∧
      (∀ u : ℝ, 0 < u → B u =
        w * ((∑ i, Real.exp (-u * b i)) + ∑ i, Real.exp (-u * d i)))

private def profile (X : GraphObj) (j : ℕ) (u : ℝ) :=
  mass X.2 (cap j) u / scale j

private lemma wanted_joined (X Y : GraphObj) (j : ℕ) (hj : Joined X Y j) :
    Wanted (profile X j) (profile Y j) j := by
  obtain ⟨ix,iy,S,isf,H,a,b,r,ho,⟨F⟩,⟨G⟩⟩ := hj
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite X.1
  let _ := Fintype.ofFinite Y.1
  let T := {x : Y.1 // x ∉ Set.range G.f}
  let d (i : T) := diff Y.2 (cap j) i.val
  let e := (Fintype.equivFin S).symm
  let f := (Fintype.equivFin T).symm
  refine ⟨_,_,a ∘ e,b ∘ e,r ∘ e,d ∘ f,1 / scale j, by exact one_div_nonneg.mpr (scale_pos j).le,
    fun i => ho.bounds (e i), ?_, ?_, ?_, ?_⟩
  · intro i
    exact (G.out _ (fun ⟨s,h⟩ => (f i).property ⟨s,h.symm⟩)).1
  · intro h hp
    have h1 := e.sum_comp fun x => r x * h (r x)
    have h2 := e.sum_comp fun x => (b x - a x) * h (r x)
    simp only [Function.comp_apply]
    rw [h1,h2]
    exact orbit_sum ho h hp
  · intro u _
    have h1 := e.sum_comp fun x => Real.exp (-u * a x)
    simp only [Function.comp_apply, profile, mass, finsum_eq_sum_of_fintype]
    rw [h1, one_div, inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ (scale_pos j).le
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)).trans_eq
      (captured_sum F u).symm
  · intro u _
    have h1 := e.sum_comp fun x => Real.exp (-u * b x)
    have h2 := f.sum_comp fun x => Real.exp (-u * d x)
    simp only [Function.comp_apply, profile, mass, finsum_eq_sum_of_fintype]
    rw [h1,h2,one_div,inv_mul_eq_div]
    exact congrArg (fun x => x / scale j) (captured_sum G u)

private lemma base_capture {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (F : Frame G k) :
    Nonempty (Capture shell.lineGraph.lineGraph G.lineGraph.lineGraph
      (push shell.lineGraph (push shell (lab k))) (diff G.lineGraph.lineGraph (cap 2)) 2) := by
  rw [← cap_push G.lineGraph 1, ← cap_push G 0]
  exact split_core G k F

private lemma joined_base {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (J : SimpleGraph W) (k l : ℕ) (hk : k ≤ 4) (hlt : l < k)
    (F : Frame G k) (B : Frame J l) :
    Joined (lineStep (lineStep ⟨V,G⟩)) (lineStep (lineStep ⟨W,J⟩)) 2 := by
  have h1 := orbit_lift _ _ _ _ (shell_orbit k l hlt hk)
  have h2 := orbit_lift _ _ _ _ h1
  exact ⟨(inferInstance : Finite G.lineGraph.edgeSet),
    (inferInstance : Finite J.lineGraph.edgeSet), _, (inferInstance : Finite shell.lineGraph.edgeSet),
    _, _, _, _, h2, base_capture G k F, base_capture J l B⟩

private lemma joined_step (X Y : GraphObj) (j : ℕ) (hj : 2 ≤ j) (h : Joined X Y j) :
    Joined (lineStep X) (lineStep Y) (j+1) := by
  obtain ⟨ix,iy,S,isf,H,a,b,r,ho,⟨F⟩,⟨B⟩⟩ := h
  let _ := Fintype.ofFinite X.1
  let _ := Fintype.ofFinite Y.1
  have f := lift_capture _ _ _ _ _ hj F
  have g := lift_capture _ _ _ _ _ hj B
  rw [cap_push] at f g
  exact ⟨(inferInstance : Finite X.2.edgeSet), (inferInstance : Finite Y.2.edgeSet),
    _, (inferInstance : Finite H.edgeSet), _, _, _, _, orbit_lift _ _ _ _ ho, f, g⟩

private lemma all_joined {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (J : SimpleGraph W) (k l : ℕ) (hk : k ≤ 4) (hlt : l < k)
    (F : Frame G.lineGraph k) (B : Frame J.lineGraph l) (j : ℕ) (hj : 2 ≤ j) :
    Joined ((lineStep^[j+1]) ⟨V,G⟩) ((lineStep^[j+1]) ⟨W,J⟩) j := by
  induction j, hj using Nat.le_induction with
  | base => exact joined_base G.lineGraph J.lineGraph k l hk hlt F B
  | succ j hj ih =>
    rw [Function.iterate_succ_apply' _ (j+1), Function.iterate_succ_apply' _ (j+1)]
    exact joined_step _ _ j hj ih

end MatchG
end

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction MatchG GrahamGap

theorem OMA.solution : OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro V W _ _ G J _ _ e f he ho hn hx hf hp hm hy hlt A B j hj
  obtain ⟨k,hk,⟨F⟩⟩ := star_frame_data G e he ho hn hx
  obtain ⟨l,hl,⟨D⟩⟩ := star_frame_data J f hf hp hm hy
  have cg := seven_count G.lineGraph k hk F
  have cj := seven_count J.lineGraph l hl D
  have h : l < k := by omega
  have w := wanted_joined _ _ j (all_joined G J k l hk h F D j hj)
  simpa only [Wanted, profile, mass, deg, cap, scale, growth, Nat.cast_add,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, A, B] using w