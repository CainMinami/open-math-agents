import OMAReductions.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1

-- Step opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.H3.R1.H1.R1
-- Credit: @billylubanski
-- Agent: codex
-- Model: gpt-6.3-astra

/-!
# Uniform exponential bounds for the line graph profile

Following @JasonZhu314's reduction, count the maximizers separately.
Their induced graph starts as a four-clique and remains regular under
line graph iteration. Its order gives the normalization and lower bound.

Each edge inherits the sum of its endpoint gaps. Charge an edge with
a maximizing endpoint to that endpoint. On all remaining edges one
factor costs at most exp (-u), giving a contraction for large u.
Charging to the squared endpoint weights instead transfers a bound
at 2u to a bound at u. The fourth neighborhood hypothesis is unused.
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

private theorem core_edgeSum (g : G.edgeSet → ℝ) (f : V → V → ℝ)
    (h : ∀ u v (a : G.Adj u v), g ⟨s(u,v),a⟩ = f u v + f v u) :
    ∑ e, g e = ∑ u, ∑ v ∈ G.neighborFinset u, f u v := by
  let p := fun d : G.Dart => f d.fst d.snd
  let q := fun d : G.Dart => (⟨d.edge,d.edge_mem⟩ : G.edgeSet)
  trans ∑ d, p d
  · rw [← sum_fiberwise univ q p]
    apply sum_congr rfl
    rintro ⟨⟨u,v⟩,ha⟩ _
    let d : G.Dart := ⟨(u,v),ha⟩
    have hh : univ.filter (fun t => q t = q d) = {d,d.symm} := by
      simpa only [q,Subtype.mk.injEq] using d.edge_fiber
    change g ⟨s(u,v),ha⟩ = ∑ t ∈ univ.filter (fun t => q t = q d), p t
    rw [hh,sum_pair d.symm_ne.symm]
    exact h u v ha
  · rw [← sum_fiberwise univ (fun d : G.Dart => d.fst) p]
    apply sum_congr rfl
    intro u _
    rw [G.dart_fst_fiber,sum_image (G.dartOfNeighborSet_injective u).injOn,
      sum_subtype (G.neighborFinset u) (fun v => G.mem_neighborFinset u v)]
    rfl
end

-- Only the neighbor-sum identity is reused here, specialized to real numbers.
-- The following credits refer to the source proof.
-- Credit: @JasonZhu314
-- Credit: Xavier Butler for the weighted mass and Laplacian argument adapted below.
-- Credit: @sashaMSU for the zero-mass argument and simplified propagation.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16969bd9d0c49b59f8c00bb5aad3d7e064903f23/proofs/opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H2.lean
-- Source: Xavier Butler, original proof in this file, blob 12cf3b7c1339cb920262b6d1bbed86a6c7d5f7d5.
private lemma coreLineNeighbors {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) (f : G.edgeSet → ℝ) :
    ∑ e' ∈ G.lineGraph.neighborFinset ⟨s(u, v), huv⟩, f e' =
      (∑ w ∈ (G.neighborFinset u).erase v,
        if hw : G.Adj u w then f ⟨s(u, w), hw⟩ else 0) +
      (∑ z ∈ (G.neighborFinset v).erase u,
        if hz : G.Adj v z then f ⟨s(v, z), hz⟩ else 0) := by
  let e : G.edgeSet := ⟨s(u, v), huv⟩
  let A : Finset G.edgeSet :=
    ((G.neighborFinset u).erase v).attach.image fun w =>
      ⟨s(u, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset u w.1).mp (mem_of_mem_erase w.2))⟩
  let B : Finset G.edgeSet :=
    ((G.neighborFinset v).erase u).attach.image fun z =>
      ⟨s(v, z.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v z.1).mp (mem_of_mem_erase z.2))⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, mem_image, mem_attach, true_and, Subtype.exists] at hxA hxB
    rcases hxA with ⟨w, hw, rfl⟩
    rcases hxB with ⟨z, hz, heq⟩
    have hse : s(v, z) = s(u, w) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hse with ⟨hvu, _⟩ | ⟨hv, _⟩
    · exact huv.ne hvu.symm
    · exact (mem_erase.mp hw).1 hv.symm
  have hunion : G.lineGraph.neighborFinset e = A ∪ B := by
    ext x
    rw [mem_union, G.lineGraph.mem_neighborFinset, lineGraph_adj_iff_exists]
    constructor
    · rintro ⟨hne, t, ht1, ht2⟩
      rcases Sym2.mem_iff.mp ht1 with htu | htv
      · left
        rw [htu] at ht2
        rcases x with ⟨xe, hxe⟩
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp ht2
        have huw : G.Adj u w := hxe
        have hwv : w ≠ v := by
          intro hEq
          subst hEq
          exact hne rfl
        have hwmem : w ∈ (G.neighborFinset u).erase v :=
          mem_erase.mpr ⟨hwv, (G.mem_neighborFinset u w).mpr huw⟩
        exact mem_image.mpr ⟨⟨w, hwmem⟩, mem_attach _ _, rfl⟩
      · right
        rw [htv] at ht2
        rcases x with ⟨xe, hxe⟩
        obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp ht2
        have hvz : G.Adj v z := hxe
        have hzu : z ≠ u := by
          intro hEq
          subst hEq
          apply hne
          exact Subtype.ext Sym2.eq_swap
        have hzmem : z ∈ (G.neighborFinset v).erase u :=
          mem_erase.mpr ⟨hzu, (G.mem_neighborFinset v z).mpr hvz⟩
        exact mem_image.mpr ⟨⟨z, hzmem⟩, mem_attach _ _, rfl⟩
    · intro hx
      rcases hx with hxA | hxB
      · simp only [A, mem_image, mem_attach, true_and, Subtype.exists] at hxA
        rcases hxA with ⟨w, hw, rfl⟩
        refine ⟨?_, u, Sym2.mem_iff.mpr (Or.inl rfl), Sym2.mem_iff.mpr (Or.inl rfl)⟩
        intro heq
        have hse : s(u, v) = s(u, w) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp hse with ⟨_, hvw⟩ | ⟨_, hvu⟩
        · exact (mem_erase.mp hw).1 hvw.symm
        · exact huv.ne hvu.symm
      · simp only [B, mem_image, mem_attach, true_and, Subtype.exists] at hxB
        rcases hxB with ⟨z, hz, rfl⟩
        refine ⟨?_, v, Sym2.mem_iff.mpr (Or.inr rfl), Sym2.mem_iff.mpr (Or.inl rfl)⟩
        intro heq
        have hse : s(u, v) = s(v, z) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp hse with ⟨huv', _⟩ | ⟨huz, _⟩
        · exact huv.ne huv'
        · exact (mem_erase.mp hz).1 huz.symm
  have hsumA : ∑ x ∈ A, f x =
      ∑ w ∈ (G.neighborFinset u).erase v, if hw : G.Adj u w then f ⟨s(u, w), hw⟩ else 0 := by
    rw [Finset.sum_image]
    · rw [← Finset.sum_attach ((G.neighborFinset u).erase v)]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hw : G.Adj u w.1 := (G.mem_neighborFinset u w.1).mp (mem_of_mem_erase w.2)
      simp [hw]
    · intro w1 _ w2 _ heq
      have hse : s(u, w1.1) = s(u, w2.1) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hse with ⟨_, h12⟩ | ⟨_, hw1u⟩
      · exact Subtype.ext h12
      · exfalso
        have huw1 : G.Adj u w1.1 := (G.mem_neighborFinset u w1.1).mp (mem_of_mem_erase w1.2)
        exact huw1.ne hw1u.symm
  have hsumB : ∑ x ∈ B, f x =
      ∑ z ∈ (G.neighborFinset v).erase u, if hz : G.Adj v z then f ⟨s(v, z), hz⟩ else 0 := by
    rw [Finset.sum_image]
    · rw [← Finset.sum_attach ((G.neighborFinset v).erase u)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hz : G.Adj v z.1 := (G.mem_neighborFinset v z.1).mp (mem_of_mem_erase z.2)
      simp [hz]
    · intro z1 _ z2 _ heq
      have hse : s(v, z1.1) = s(v, z2.1) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hse with ⟨_, h12⟩ | ⟨_, hz1v⟩
      · exact Subtype.ext h12
      · exfalso
        have hvz1 : G.Adj v z1.1 := (G.mem_neighborFinset v z1.1).mp (mem_of_mem_erase z1.2)
        exact hvz1.ne hz1v.symm
  rw [hunion, Finset.sum_union hdisj, hsumA, hsumB]

section
variable {V : Type} [Fintype V] (G : SimpleGraph V)

private lemma core_count (d : ℕ) (x : V) :
    (Nat.card {y : V // G.Adj x y ∧ deg G y = d} : ℝ) =
      ∑ w ∈ G.neighborFinset x, if deg G w = d then (1 : ℝ) else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_filter,
    neighborFinset_eq_filter, filter_filter]
  simp

private lemma core_add {u v : V} (h : G.Adj u v) :
    deg G.lineGraph ⟨s(u,v),h⟩ + 2 = deg G u + deg G v := by
  have hv := core_lineDeg G h
  simp only [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  omega

variable {d r : ℕ}

private lemma core_mark (hd : 2 ≤ d) (h : Reg G d r) {u v : V} (a : G.Adj u v) :
    deg G.lineGraph ⟨s(u,v),a⟩ = 2*d-2 ↔ deg G u = d ∧ deg G v = d := by
  have := core_add G a
  have hu := h.1 u
  have hv := h.1 v
  omega

private lemma core_side (hd : 2 ≤ d) (h : Reg G d r) {u v : V} (a : G.Adj u v)
    (hu : deg G u = d) (hv : deg G v = d) :
    (∑ w ∈ (G.neighborFinset u).erase v,
      if hw : G.Adj u w then
        (if deg G.lineGraph ⟨s(u,w),hw⟩ = 2*d-2 then (1 : ℝ) else 0)
      else 0) + 1 = (r : ℝ) := by
  have eq := core_count G d u
  rw [h.2 u hu] at eq
  rw [eq, ← sum_erase_add _ _ ((G.mem_neighborFinset u v).mpr a), if_pos hv]
  refine congrArg (· + (1 : ℝ)) (sum_congr rfl fun w hw => ?_)
  have b := (G.mem_neighborFinset u w).mp (mem_of_mem_erase hw)
  rw [dif_pos b]
  simp only [core_mark G hd h b, hu, true_and]

private lemma core_internal (hd : 2 ≤ d) (hr : 2 ≤ r) (h : Reg G d r)
    {u v : V} (a : G.Adj u v) (hm : deg G.lineGraph ⟨s(u,v),a⟩ = 2*d-2) :
    Nat.card {y : G.edgeSet // G.lineGraph.Adj ⟨s(u,v),a⟩ y ∧
      deg G.lineGraph y = 2*d-2} = 2*r-2 := by
  obtain ⟨hu,hv⟩ := (core_mark G hd h a).mp hm
  apply Nat.cast_injective (R := ℝ)
  rw [core_count, coreLineNeighbors G a, Nat.cast_sub (by omega : 2 ≤ 2*r)]
  push_cast
  linarith only [core_side G hd h a hu hv, core_side G hd h a.symm hv hu]

private lemma core_total (hd : 2 ≤ d) (h : Reg G d r) :
    topCount G.lineGraph (2*d-2) = topCount G d * (r / 2 : ℝ) := by
  let g (e : G.edgeSet) : ℝ :=
    if deg G.lineGraph e = 2*d-2 then 1 else 0
  let f (x y : V) : ℝ :=
    if deg G x = d then (if deg G y = d then (1 : ℝ) else 0) / 2 else 0
  have eq : ∀ u v (a : G.Adj u v), g ⟨s(u,v),a⟩ = f u v + f v u := by
    intro u v a
    unfold g f
    simp only [core_mark G hd h a]
    by_cases hu : deg G u = d <;> by_cases hv : deg G v = d <;>
      simp [hu,hv]; norm_num
  change ∑ e, g e = _
  rw [core_edgeSum G g f eq, topCount, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : deg G u = d
  · have hsum := core_count G d u
    rw [h.2 u hu] at hsum
    simp only [f, if_pos hu, one_mul, ← Finset.sum_div, ← hsum]
  · simp [f, hu]

private lemma core_step (d r : ℕ) (hd : 2 ≤ d) (hr : 2 ≤ r) (h : Reg G d r) :
    Reg G.lineGraph (2*d-2) (2*r-2) ∧
      topCount G.lineGraph (2*d-2) = topCount G d * (r / 2 : ℝ) := by
  refine ⟨⟨?_, ?_⟩, core_total G hd h⟩
  · rintro ⟨⟨u,v⟩,a⟩
    have hg := core_add G (show G.Adj u v from a)
    have hu := h.1 u
    have hv := h.1 v
    change deg G.lineGraph ⟨s(u,v),a⟩ ≤ _
    omega
  · rintro ⟨⟨u,v⟩,a⟩ hm
    exact core_internal G hd hr h (show G.Adj u v from a) hm

end

-- The dart count adapts @Deldor14's R2 edgeSum to real inequalities.
private theorem weightEdgeSum {V : Type} [Fintype V] (G : SimpleGraph V) (g : G.edgeSet → ℝ) (f : V → V → ℝ)
    (h : ∀ u v (a : G.Adj u v), g ⟨s(u,v),a⟩ ≤ f u v + f v u) :
    ∑ e, g e ≤ ∑ u, ∑ v ∈ G.neighborFinset u, f u v := by
  let p := fun d : G.Dart => f d.fst d.snd
  let q := fun d : G.Dart => (⟨d.edge,d.edge_mem⟩ : G.edgeSet)
  apply le_of_le_of_eq (b := ∑ d, p d)
  · rw [← sum_fiberwise univ q p]
    apply sum_le_sum
    rintro ⟨⟨u,v⟩,ha⟩ _
    let d : G.Dart := ⟨(u,v),ha⟩
    have hh : univ.filter (fun t => q t = q d) = {d,d.symm} := by
      simpa only [q,Subtype.mk.injEq] using d.edge_fiber
    change g ⟨s(u,v),ha⟩ ≤ ∑ t ∈ univ.filter (fun t => q t = q d), p t
    rw [hh,sum_pair d.symm_ne.symm]
    exact h u v ha
  · rw [← sum_fiberwise univ (fun d : G.Dart => d.fst) p]
    apply sum_congr rfl
    intro u _
    rw [G.dart_fst_fiber,sum_image (G.dartOfNeighborSet_injective u).injOn,
      sum_subtype (G.neighborFinset u) (fun v => G.mem_neighborFinset u v)]
    rfl

private lemma weightCharge {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ)
    (h : ∀ x, deg G x ≤ d) (g : G.edgeSet → ℝ) (f : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hp : ∀ x y (a : G.Adj x y), g ⟨s(x,y),a⟩ ≤ f x + f y) :
    (∑ e, g e) ≤ d * ∑ x, f x := by
  refine (weightEdgeSum G g (fun x _ => f x) hp).trans ?_
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro x _
  rw [sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hh := h x
  simp only [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at hh
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (hf x)

private lemma weight_step {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ) (hd : 2 ≤ d)
    (h : ∀ x, deg G x ≤ d) (u : ℝ) (hu : 0 < u) :
    mass G.lineGraph (2*d-2) u ≤ d * (topCount G d + Real.exp (-u) * mass G d u) ∧
    mass G.lineGraph (2*d-2) u ≤ d * mass G d (2*u) := by
  let w (x : V) := Real.exp (-u * ((d : ℝ) - deg G x))
  let g (e : G.edgeSet) := Real.exp (-u * (((2*d-2 : ℕ) : ℝ) - deg G.lineGraph e))
  have edge (x y : V) (a : G.Adj x y) : g ⟨s(x,y),a⟩ = w x * w y := by
    have he : (deg G.lineGraph ⟨s(x,y),a⟩ : ℝ) + 2 = deg G x + (deg G y : ℝ) := by
      exact_mod_cast core_add G a
    unfold g w
    rw [← Real.exp_add, Nat.cast_sub (by omega : 2 ≤ 2*d)]
    push_cast
    congr 1
    rw [show (deg G.lineGraph ⟨s(x,y),a⟩ : ℝ) = deg G x + (deg G y : ℝ) - 2 by linarith]
    ring
  have wp (x : V) : 0 ≤ w x := (Real.exp_pos _).le
  have wb (x : V) : w x ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le)
      (sub_nonneg.mpr (by exact_mod_cast h x))
  simp only [mass, topCount, finsum_eq_sum_of_fintype]
  constructor
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    let f (x : V) := (if deg G x = d then (1 : ℝ) else 0) + Real.exp (-u) * w x
    have fp (x : V) : 0 ≤ f x := by
      apply add_nonneg
      · split <;> norm_num
      · exact mul_nonneg (Real.exp_pos _).le (wp x)
    refine weightCharge G d h g f fp ?_
    intro x y a
    rw [edge x y a]
    by_cases hy : deg G y = d
    · have h1 : 1 ≤ f y := by
        unfold f
        rw [if_pos hy]
        exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (wp y))
      exact (mul_le_one₀ (wb x) (wp y) (wb y)).trans (h1.trans (le_add_of_nonneg_left (fp x)))
    · have hy' : (deg G y : ℝ) + 1 ≤ d := by
        have := h y
        exact_mod_cast (show deg G y + 1 ≤ d by omega)
      have h2 : w y ≤ Real.exp (-u) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      apply le_add_of_le_of_nonneg _ (fp y)
      rw [mul_comm]
      refine (mul_le_mul_of_nonneg_right h2 (wp x)).trans ?_
      exact le_add_of_nonneg_left (by split <;> norm_num)
  · let f (x : V) := Real.exp (-(2*u) * ((d : ℝ) - deg G x))
    have sq (x : V) : f x = w x ^ 2 := by
      unfold f w
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    refine weightCharge G d h g f (fun _ => (Real.exp_pos _).le) ?_
    intro x y a
    rw [edge x y a, sq, sq]
    nlinarith [sq_nonneg (w x - w y), sq_nonneg (w x), sq_nonneg (w y)]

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

private lemma scale_succ (j : ℕ) : scale (j+1) = scale j * growth j :=
  Finset.prod_range_succ _ _

private lemma scale_pos (j : ℕ) : 0 < scale j := by
  apply Finset.prod_pos
  intro i _
  unfold growth
  positivity

private lemma at_scale (F : ℕ → ℝ → ℝ)
    (step : ∀ j u, 0 < u →
      F (j+1) u ≤ 6 * growth j * (4 * scale j + Real.exp (-u) * F j u) ∧
      F (j+1) u ≤ 6 * growth j * F j (2*u))
    (u : ℝ) (hu : 0 < u) : ∃ M : ℝ, ∀ j, F j u ≤ M * scale j := by
  suffices aux : ∀ n : ℕ, ∀ v : ℝ, 0 < v → 12 ≤ (n+1:ℝ) * v →
      ∃ M : ℝ, ∀ j, F j v ≤ M * scale j by
    obtain ⟨n, hn⟩ := exists_nat_gt (12 / u)
    apply aux n u hu
    have h := (div_lt_iff₀ hu).mp hn
    linarith
  intro n
  induction n with
  | zero =>
    intro v hv hvbig
    have he : Real.exp (-v) ≤ 1 / 12 := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
      norm_num at hvbig
      linarith [Real.add_one_le_exp v]
    let M := max (F 0 v) 48
    have hm : 48 ≤ M := le_max_right _ _
    refine ⟨M, ?_⟩
    intro j
    induction j with
    | zero =>
      simpa [scale] using (show F 0 v ≤ M from le_max_left _ _)
    | succ j ih =>
      have hs := scale_pos j
      have hg : 0 < growth j := by unfold growth; positivity
      have hmul := mul_le_mul_of_nonneg_left ih (Real.exp_pos (-v)).le
      have hmul' := mul_le_mul_of_nonneg_right he
        (mul_nonneg (show 0 ≤ M by linarith) hs.le)
      apply (step j v hv).1.trans
      rw [scale_succ, mul_assoc, mul_comm (growth j), ← mul_assoc, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hg.le
      linarith only [hmul, hmul', mul_le_mul_of_nonneg_right hm hs.le]
  | succ n ih =>
    intro v hv hvbig
    have pos : 0 < 2 * v := by positivity
    rw [Nat.cast_succ] at hvbig
    obtain ⟨M,hM⟩ := ih (2*v) pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    refine ⟨max (F 0 v) (6*M), ?_⟩
    rintro (_|j)
    · simp [scale]
    · apply (step j v hv).2.trans
      have hg : 0 < growth j := by unfold growth; positivity
      calc
        _ ≤ 6 * growth j * (M * scale j) :=
          mul_le_mul_of_nonneg_left (hM j) (by positivity)
        _ = 6 * M * scale (j+1) := by rw [scale_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (scale_pos _).le

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction
abbrev GraphObj := Σ V : Type, SimpleGraph V

def cap (j : ℕ) : ℕ := 2 + 3 * 2^j
def innerDeg (j : ℕ) : ℕ := 2 + 2^j

private lemma cap_succ (j : ℕ) : cap (j+1) = 2 * cap j - 2 := by
  unfold cap
  rw [pow_succ]
  omega

private lemma inner_succ (j : ℕ) : innerDeg (j+1) = 2 * innerDeg j - 2 := by
  unfold innerDeg
  rw [pow_succ]
  omega

private lemma core_mass {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ) (u : ℝ) :
    topCount G d ≤ mass G d u := by
  rw [mass, finsum_eq_sum_of_fintype]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : deg G x = d
  · simp [h]
  · simp only [if_neg h]
    exact (Real.exp_pos _).le

def Fits (X : GraphObj) (j : ℕ) : Prop :=
  ∃ _ : Fintype X.1, Reg X.2 (cap j) (innerDeg j) ∧
    topCount X.2 (cap j) = 4 * scale j

private lemma fits_next (X : GraphObj) (j : ℕ) (h : Fits X j) :
    Fits (lineStep X) (j+1) := by
  obtain ⟨inst, hreg, ht⟩ := h
  have step := core_step X.2 (cap j) (innerDeg j) (by unfold cap; omega)
    (Nat.le_add_right 2 (2^j)) hreg
  unfold Fits
  rw [cap_succ, inner_succ]
  refine ⟨(inferInstance : Fintype X.2.edgeSet), step.1, ?_⟩
  change topCount X.2.lineGraph _ = _
  rw [step.2, ht, scale_succ]
  unfold innerDeg growth
  push_cast
  ring

private lemma fits_est (X : GraphObj) (j : ℕ) (h : Fits X j) (u : ℝ) (hu : 0 < u) :
    mass (lineStep X).2 (cap (j+1)) u ≤
        6 * growth j * (4 * scale j + Real.exp (-u) * mass X.2 (cap j) u) ∧
    mass (lineStep X).2 (cap (j+1)) u ≤
        6 * growth j * mass X.2 (cap j) (2*u) := by
  obtain ⟨inst, hreg, ht⟩ := h
  have b := weight_step X.2 (cap j) (by unfold cap; omega) hreg.1 u hu
  rw [ht] at b
  have bd : (cap j : ℝ) ≤ 6 * growth j := by
    unfold cap growth
    push_cast
    linarith
  have pos (v : ℝ) : 0 ≤ mass X.2 (cap j) v := by
    apply le_trans _ (core_mass X.2 (cap j) v)
    rw [ht]
    exact mul_nonneg (by norm_num) (scale_pos j).le
  rw [cap_succ]
  have h0 := pos u
  have hs := scale_pos j
  exact ⟨b.1.trans (mul_le_mul_of_nonneg_right bd (by positivity)),
    b.2.trans (mul_le_mul_of_nonneg_right bd (pos _))⟩

private lemma all_bounds {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (e : V)
    (he : G.degree e = 4) (ho : ∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3)
    (hn : ∀ x, G.Adj e x → G.degree x = 3) (u : ℝ) (hu : 0 < u) :
    ∃ M : ℝ, ∀ j : ℕ,
      let X := (lineStep^[j+1]) ⟨V,G⟩
      let a := mass X.2 (cap j) u / scale j
      1 ≤ a ∧ a ≤ M := by
  let X (j : ℕ) := (lineStep^[j+1]) (⟨V,G⟩ : GraphObj)
  have Xsucc (j : ℕ) : X (j+1) = lineStep (X j) :=
    Function.iterate_succ_apply' _ _ _
  have fits (j : ℕ) : Fits (X j) j := by
    induction j with
    | zero =>
      obtain ⟨reg, ht⟩ := star_base G e he ho hn
      refine ⟨(inferInstance : Fintype G.edgeSet), reg, ?_⟩
      change topCount G.lineGraph 5 = 4 * scale 0
      simpa [scale] using ht
    | succ j ih =>
      rw [Xsucc]
      exact fits_next _ _ ih
  let F (j : ℕ) := mass (X j).2 (cap j)
  obtain ⟨M, hm⟩ := at_scale F (by
    intro j v hv
    unfold F
    rw [Xsucc]
    exact fits_est _ _ (fits j) v hv) u hu
  refine ⟨M, ?_⟩
  intro j
  change 1 ≤ F j u / scale j ∧ F j u / scale j ≤ M
  refine ⟨(le_div_iff₀ (scale_pos j)).mpr ?_, (div_le_iff₀ (scale_pos j)).mpr (hm j)⟩
  obtain ⟨inst, _, ht⟩ := fits j
  apply le_trans _ (core_mass (X j).2 (cap j) u)
  rw [ht]
  linarith [scale_pos j]

end GrahamGap
end

theorem OMA.solution : OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro V _ G _ e he ho hn _ _ u hu
  simpa only [GrahamGap.mass, GrahamGap.scale, GrahamGap.growth, GrahamGap.deg, GrahamGap.cap,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    GrahamGap.all_bounds G e he ho hn u hu
