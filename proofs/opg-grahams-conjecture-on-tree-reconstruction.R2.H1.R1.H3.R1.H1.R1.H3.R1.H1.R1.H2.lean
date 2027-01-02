import OMAReductions.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1

-- Step opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.H3.R1.H1.R1
-- Credit: @billylubanski
-- Agent: codex
-- Model: gpt-6.3-astra

/-!
# Comparing the profile and normalized order of an iterated line graph

We reuse our sibling H1 argument (submission 219796) below. The lower
estimate propagates the mass of each starting vertex using Xavier Butler's
weighted mean bound. The upper estimate uses convexity at edge midpoints.
On a bounded gap interval the two scalar estimates are close to the same
exponential. The H1 estimate at half the parameter controls both tails.
-/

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


-- Credit: @sashaMSU for the zero-mass argument and simplified propagation.
-- Source: Xavier Butler, original proof in this file, blob 12cf3b7c1339cb920262b6d1bbed86a6c7d5f7d5.
/-
Proof of `OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1.H2`
(weighted mass propagation and Laplacian maximum principle for iterated line graphs).

Author: Xavier Butler (with AI research assistance).

Strategy:
For any finite simple graph `G` on `V`, let `X_j = L^j(G)` be its `j`-th iterated line graph,
`deg_j(u)` the degree of `u` in `X_j`, `ex_j(u) = (deg_j(u) - 2) / 2^j` its normalized excess,
and `lap_j(u) = ∑_{v ~ u} (ex_j(u) - ex_j(v))` the graph Laplacian of normalized excess.

1. For every edge `e = {u, v}` of `X_j`, `deg_{j+1}(e) = deg_j(u) + deg_j(v) - 2`, so
   `ex_{j+1}(e) = (ex_j(u) + ex_j(v)) / 2`.
2. Summing over the neighbors of `e` in `L(X_j)` yields the exact Laplacian identity
     `lap_{j+1}({u, v}) = (lap_j(u) + lap_j(v)) / 2 - 2^(j - 1) * (ex_j(u) - ex_j(v))^2`,
   giving the unconditional maximum principle `lap_j(u) ≤ max_w lap_0(w) ≤ |V|^2 = 2 * C`
   for `C = |V|^2 / 2 ≥ 0`.
3. Starting from a unit mass `w_t = 1_{v_0}` at a vertex `v_0` with `deg_t(v_0) = 2 + 2^t * a > 2`
   and propagating `w_{j+1}({u, v}) = (w_j(u) + w_j(v)) / 2`, we have `0 ≤ w_j ≤ 1` (hence
   `M_j = ∑_u w_j(u) ≤ |V(X_j)|`). For `h_j = (∑_u w_j(u) ex_j(u)) / M_j`:
     `2 * M_{j+1} = (2 + 2^j * h_j) * M_j`,
     `2 * M_{j+1} * (h_j - h_{j+1}) = -2^j * ∑_u w_j(u) (ex_j(u) - h_j)^2 + (1/2) * ∑_u w_j(u) lap_j(u) ≤ C * M_j`.
   If the mass vanishes, both means vanish. Otherwise cancellation gives `(h_j - h_{j+1}) * (2 + 2^j * h_j) ≤ C`.
-/

namespace GrahamTransport

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction SimpleGraph Finset
open scoped Classical

private def iterStep (X : Σ V : Type, SimpleGraph V) : ℕ → Σ V : Type, SimpleGraph V
  | 0 => X
  | k + 1 => lineStep (iterStep X k)

private lemma iterStep_eq_iterate (X : Σ V : Type, SimpleGraph V) :
    ∀ k : ℕ, iterStep X k = lineStep^[k] X
  | 0 => rfl
  | k + 1 => by
    rw [iterStep, iterStep_eq_iterate X k, Function.iterate_succ_apply']

private instance iterStep_finite (X : Σ V : Type, SimpleGraph V) [Finite X.1] :
    ∀ k : ℕ, Finite (iterStep X k).1
  | 0 => ‹Finite X.1›
  | k + 1 => by
    have : Finite (iterStep X k).1 := iterStep_finite X k
    change Finite (iterStep X k).2.edgeSet
    infer_instance

private noncomputable instance iterStep_fintype (X : Σ V : Type, SimpleGraph V) [Finite X.1] (k : ℕ) :
    Fintype (iterStep X k).1 :=
  Fintype.ofFinite _

private lemma toFinset_eq_of_fintype {α : Type} (s : Set α) (i1 i2 : Fintype s) :
    (letI : Fintype s := i1; s.toFinset) = (letI : Fintype s := i2; s.toFinset) := by
  cases Subsingleton.elim i1 i2
  rfl

private lemma natCard_neighborSet_eq_degree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    Nat.card (G.neighborSet v) = G.degree v := by
  rw [Nat.card_eq_fintype_card, ← G.card_neighborSet_eq_degree]

private lemma edgeSum_real {V : Type} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet]
    (g : G.edgeSet → ℝ) (f : V → V → ℝ)
    (h : ∀ u v (a : G.Adj u v), g ⟨s(u, v), a⟩ = f u v + f v u) :
    ∑ e : G.edgeSet, g e = ∑ u : V, ∑ v ∈ G.neighborFinset u, f u v := by
  let p : G.Dart → ℝ := fun d => f d.fst d.snd
  let q : G.Dart → G.edgeSet := fun d => ⟨d.edge, d.edge_mem⟩
  have h1 : ∑ e : G.edgeSet, g e = ∑ d : G.Dart, p d := by
    rw [← Finset.sum_fiberwise univ q p]
    refine Finset.sum_congr rfl ?_
    rintro ⟨e, he⟩ _
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := he
      let d1 : G.Dart := ⟨(u, v), huv⟩
      let d2 : G.Dart := ⟨(v, u), huv.symm⟩
      have hd12 : d1 ≠ d2 := by
        intro heq
        have := congrArg (fun d : G.Dart => d.fst) heq
        exact huv.ne this
      have hfib : univ.filter (fun d : G.Dart => q d = ⟨s(u, v), huv⟩) = {d1, d2} := by
        ext d
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, q]
        constructor
        · intro hed
          have hval : s(d.fst, d.snd) = s(u, v) := congrArg Subtype.val hed
          rcases Sym2.eq_iff.mp hval with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · left
            exact Dart.ext _ _ (Prod.ext h1' h2')
          · right
            exact Dart.ext _ _ (Prod.ext h1' h2')
        · rintro (rfl | rfl)
          · rfl
          · exact Subtype.ext Sym2.eq_swap
      rw [hfib, sum_pair hd12]
      exact h u v huv
  have h2 : ∑ d : G.Dart, p d = ∑ u : V, ∑ v ∈ G.neighborFinset u, f u v := by
    rw [← Finset.sum_fiberwise univ (fun d : G.Dart => d.fst) p]
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_bij (fun d _ => d.snd) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [mem_filter, mem_univ, true_and] at hd
      rw [G.mem_neighborFinset, ← hd]
      exact d.adj
    · intro d1 hd1 d2 hd2 hsnd
      simp only [mem_filter, mem_univ, true_and] at hd1 hd2
      exact Dart.ext _ _ (Prod.ext (hd1.trans hd2.symm) hsnd)
    · intro v hv
      have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv
      exact ⟨⟨(u, v), huv⟩, by simp, rfl⟩
    · intro d hd
      simp only [mem_filter, mem_univ, true_and] at hd
      simp [p, hd]
  exact h1.trans h2

private lemma lineGraph_neighborFinset_sum {V : Type} [Fintype V] (G : SimpleGraph V)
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

private lemma lineGraph_degree_real {V : Type} [Fintype V] (G : SimpleGraph V)
    {u v : V} (huv : G.Adj u v) :
    (G.lineGraph.degree ⟨s(u, v), huv⟩ : ℝ) = (G.degree u : ℝ) + (G.degree v : ℝ) - 2 := by
  have hsum := lineGraph_neighborFinset_sum G huv (fun _ => (1 : ℝ))
  simp only [dite_eq_ite] at hsum
  have hL : ∑ _e' ∈ G.lineGraph.neighborFinset ⟨s(u, v), huv⟩, (1 : ℝ) =
      (G.lineGraph.degree ⟨s(u, v), huv⟩ : ℝ) := by
    simp [SimpleGraph.card_neighborFinset_eq_degree]
  have hA : (∑ w ∈ (G.neighborFinset u).erase v, if G.Adj u w then (1 : ℝ) else 0) =
      (G.degree u : ℝ) - 1 := by
    have hcongr : (∑ w ∈ (G.neighborFinset u).erase v, if G.Adj u w then (1 : ℝ) else 0) =
        ∑ _w ∈ (G.neighborFinset u).erase v, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [if_pos ((G.mem_neighborFinset u w).mp (mem_of_mem_erase hw))]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
    have hpos : 1 ≤ (G.neighborFinset u).card := Finset.card_pos.mpr ⟨v, hv⟩
    rw [Finset.card_erase_of_mem hv, G.card_neighborFinset_eq_degree]
    rw [Nat.cast_sub (by simpa [G.card_neighborFinset_eq_degree] using hpos), Nat.cast_one]
  have hB : (∑ z ∈ (G.neighborFinset v).erase u, if G.Adj v z then (1 : ℝ) else 0) =
      (G.degree v : ℝ) - 1 := by
    have hcongr : (∑ z ∈ (G.neighborFinset v).erase u, if G.Adj v z then (1 : ℝ) else 0) =
        ∑ _z ∈ (G.neighborFinset v).erase u, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [if_pos ((G.mem_neighborFinset v z).mp (mem_of_mem_erase hz))]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hu : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
    have hpos : 1 ≤ (G.neighborFinset v).card := Finset.card_pos.mpr ⟨u, hu⟩
    rw [Finset.card_erase_of_mem hu, G.card_neighborFinset_eq_degree]
    rw [Nat.cast_sub (by simpa [G.card_neighborFinset_eq_degree] using hpos), Nat.cast_one]
  linarith

private noncomputable def degAt (X : Σ V : Type, SimpleGraph V) (j : ℕ)
    (u : (iterStep X j).1) : ℝ :=
  (Nat.card ((iterStep X j).2.neighborSet u) : ℝ)

private noncomputable def exAt (X : Σ V : Type, SimpleGraph V) (j : ℕ)
    (u : (iterStep X j).1) : ℝ :=
  (degAt X j u - 2) / (2 : ℝ) ^ j

private noncomputable def lapAt (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ)
    (u : (iterStep X j).1) : ℝ :=
  ∑ v ∈ (iterStep X j).2.neighborFinset u, (exAt X j u - exAt X j v)

private lemma degAt_eq_ex (X : Σ V : Type, SimpleGraph V) (j : ℕ) (u : (iterStep X j).1) :
    degAt X j u = 2 + (2 : ℝ) ^ j * exAt X j u := by
  unfold exAt
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [h2]
  ring

private lemma exAt_succ (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ)
    {u v : (iterStep X j).1} (huv : (iterStep X j).2.Adj u v) :
    exAt X (j + 1) ⟨s(u, v), huv⟩ = (exAt X j u + exAt X j v) / 2 := by
  have hdeg : degAt X (j + 1) ⟨s(u, v), huv⟩ = degAt X j u + degAt X j v - 2 := by
    unfold degAt
    change (Nat.card ((iterStep X j).2.lineGraph.neighborSet ⟨s(u, v), huv⟩) : ℝ) = _
    rw [natCard_neighborSet_eq_degree, natCard_neighborSet_eq_degree,
      natCard_neighborSet_eq_degree]
    exact lineGraph_degree_real (iterStep X j).2 huv
  unfold exAt
  rw [hdeg, pow_succ]
  have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [h2]
  ring

private lemma lapAt_succ_le (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ)
    {u v : (iterStep X j).1} (huv : (iterStep X j).2.Adj u v) :
    lapAt X (j + 1) ⟨s(u, v), huv⟩ ≤ (lapAt X j u + lapAt X j v) / 2 := by
  let G := (iterStep X j).2
  let e : G.edgeSet := ⟨s(u, v), huv⟩
  have hlap : lapAt X (j + 1) e =
      ∑ e' ∈ G.lineGraph.neighborFinset e, (exAt X (j + 1) e - exAt X (j + 1) e') := by
    unfold lapAt
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    exact toFinset_eq_of_fintype _ _ _
  rw [hlap, lineGraph_neighborFinset_sum G huv]
  have hA :
      (∑ w ∈ (G.neighborFinset u).erase v,
        if hw : G.Adj u w then exAt X (j + 1) e - exAt X (j + 1) ⟨s(u, w), hw⟩ else 0) =
      (degAt X j u * (exAt X j v - exAt X j u) + lapAt X j u) / 2 := by
    have hterm :
        (∑ w ∈ (G.neighborFinset u).erase v,
          if hw : G.Adj u w then exAt X (j + 1) e - exAt X (j + 1) ⟨s(u, w), hw⟩ else 0) =
        ∑ w ∈ (G.neighborFinset u).erase v, (exAt X j v - exAt X j w) / 2 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (mem_of_mem_erase hw)
      rw [dif_pos huw, exAt_succ X j huv, exAt_succ X j huw]
      ring
    rw [hterm]
    have hvmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
    have hadd :
        (∑ w ∈ (G.neighborFinset u).erase v, (exAt X j v - exAt X j w) / 2) =
        ∑ w ∈ G.neighborFinset u, (exAt X j v - exAt X j w) / 2 := by
      rw [← Finset.add_sum_erase _ _ hvmem]
      simp
    rw [hadd, ← Finset.sum_div]
    congr 1
    have hsplit :
        (∑ w ∈ G.neighborFinset u, (exAt X j v - exAt X j w)) =
        (∑ _w ∈ G.neighborFinset u, (exAt X j v - exAt X j u)) +
        ∑ w ∈ G.neighborFinset u, (exAt X j u - exAt X j w) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [hsplit, Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
    have hdeg_u : (G.degree u : ℝ) = degAt X j u := by
      unfold degAt
      rw [natCard_neighborSet_eq_degree]
    have hlap_u : (∑ w ∈ G.neighborFinset u, (exAt X j u - exAt X j w)) = lapAt X j u := rfl
    rw [hdeg_u, hlap_u]
  have hB :
      (∑ z ∈ (G.neighborFinset v).erase u,
        if hz : G.Adj v z then exAt X (j + 1) e - exAt X (j + 1) ⟨s(v, z), hz⟩ else 0) =
      (degAt X j v * (exAt X j u - exAt X j v) + lapAt X j v) / 2 := by
    have hterm :
        (∑ z ∈ (G.neighborFinset v).erase u,
          if hz : G.Adj v z then exAt X (j + 1) e - exAt X (j + 1) ⟨s(v, z), hz⟩ else 0) =
        ∑ z ∈ (G.neighborFinset v).erase u, (exAt X j u - exAt X j z) / 2 := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp (mem_of_mem_erase hz)
      rw [dif_pos hvz, exAt_succ X j huv, exAt_succ X j hvz]
      ring
    rw [hterm]
    have humem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
    have hadd :
        (∑ z ∈ (G.neighborFinset v).erase u, (exAt X j u - exAt X j z) / 2) =
        ∑ z ∈ G.neighborFinset v, (exAt X j u - exAt X j z) / 2 := by
      rw [← Finset.add_sum_erase _ _ humem]
      simp
    rw [hadd, ← Finset.sum_div]
    congr 1
    have hsplit :
        (∑ z ∈ G.neighborFinset v, (exAt X j u - exAt X j z)) =
        (∑ _z ∈ G.neighborFinset v, (exAt X j u - exAt X j v)) +
        ∑ z ∈ G.neighborFinset v, (exAt X j v - exAt X j z) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      ring
    rw [hsplit, Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
    have hdeg_v : (G.degree v : ℝ) = degAt X j v := by
      unfold degAt
      rw [natCard_neighborSet_eq_degree]
    have hlap_v : (∑ z ∈ G.neighborFinset v, (exAt X j v - exAt X j z)) = lapAt X j v := rfl
    rw [hdeg_v, hlap_v]
  rw [hA, hB, degAt_eq_ex X j u, degAt_eq_ex X j v]
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
  have hsq : (0 : ℝ) ≤ (2 : ℝ) ^ j * (exAt X j u - exAt X j v) ^ 2 :=
    mul_nonneg hpow (sq_nonneg _)
  linarith

private lemma lapAt_le_bound {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∀ j : ℕ, ∀ u : (iterStep ⟨V, G⟩ j).1, lapAt ⟨V, G⟩ j u ≤ (Fintype.card V : ℝ) ^ 2 := by
  intro j
  induction j with
  | zero =>
    change ∀ u : V, lapAt ⟨V, G⟩ 0 u ≤ (Fintype.card V : ℝ) ^ 2
    intro u
    have hlap : lapAt ⟨V, G⟩ 0 u =
        ∑ v ∈ G.neighborFinset u, ((G.degree u : ℝ) - (G.degree v : ℝ)) := by
      unfold lapAt exAt degAt
      refine Finset.sum_congr ?_ fun v _ => ?_
      · exact toFinset_eq_of_fintype _ _ _
      · change ((Nat.card (G.neighborSet u) : ℝ) - 2) / 2 ^ 0 -
          ((Nat.card (G.neighborSet (v : V)) : ℝ) - 2) / 2 ^ 0 = _
        rw [natCard_neighborSet_eq_degree G u, natCard_neighborSet_eq_degree G (v : V)]
        ring
    rw [hlap]
    have hle1 : (∑ v ∈ G.neighborFinset u, ((G.degree u : ℝ) - (G.degree v : ℝ))) ≤
        ∑ _v ∈ G.neighborFinset u, (G.degree u : ℝ) := by
      refine Finset.sum_le_sum fun v _ => ?_
      have hv : (0 : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_nonneg _
      linarith
    have hdeg_le : (G.degree u : ℝ) ≤ (Fintype.card V : ℝ) := by
      have h1 : G.degree u ≤ Fintype.card V := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_le_univ _
      exact_mod_cast h1
    have hdeg0 : (0 : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_nonneg _
    rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree] at hle1
    nlinarith
  | succ j ih =>
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have h1 := lapAt_succ_le ⟨V, G⟩ j (u := u) (v := v) he
      linarith [ih u, ih v]

private noncomputable def wt (X : Σ V : Type, SimpleGraph V) (t : ℕ)
    (v₀ : (iterStep X t).1) : (d : ℕ) → (iterStep X (t + d)).1 → ℝ
  | 0 => fun u => if u = v₀ then 1 else 0
  | d + 1 => fun e =>
      Sym2.lift ⟨fun u v => (wt X t v₀ d u + wt X t v₀ d v) / 2, fun _ _ => by ring⟩ e.1

private lemma wt_bounds (X : Σ V : Type, SimpleGraph V) (t : ℕ) (v₀ : (iterStep X t).1) :
    ∀ d : ℕ, ∀ u : (iterStep X (t + d)).1, 0 ≤ wt X t v₀ d u ∧ wt X t v₀ d u ≤ 1 := by
  intro d
  induction d with
  | zero =>
    intro u
    unfold wt
    split_ifs <;> constructor <;> norm_num
  | succ d ih =>
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      change 0 ≤ (wt X t v₀ d u + wt X t v₀ d v) / 2 ∧
        (wt X t v₀ d u + wt X t v₀ d v) / 2 ≤ 1
      have hu := ih u
      have hv := ih v
      constructor <;> linarith

private noncomputable def massAt (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (v₀ : (iterStep X t).1) (d : ℕ) : ℝ :=
  ∑ u : (iterStep X (t + d)).1, wt X t v₀ d u

private noncomputable def meanExAt (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (v₀ : (iterStep X t).1) (d : ℕ) : ℝ :=
  (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * exAt X (t + d) u) / massAt X t v₀ d

private lemma massAt_zero (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (v₀ : (iterStep X t).1) :
    massAt X t v₀ 0 = 1 := by
  unfold massAt wt
  simp

private lemma meanExAt_zero (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (v₀ : (iterStep X t).1) :
    meanExAt X t v₀ 0 = exAt X t v₀ := by
  unfold meanExAt
  rw [massAt_zero, div_one]
  unfold wt
  simp

-- Cross multiplication also holds at zero mass, since every summand vanishes.
private lemma mass_mean (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (v₀ : (iterStep X t).1) (d : ℕ) :
    massAt X t v₀ d * meanExAt X t v₀ d =
      ∑ u, wt X t v₀ d u * exAt X (t + d) u := by
  by_cases h : massAt X t v₀ d = 0
  · have zero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ => (wt_bounds X t v₀ d u).1)).mp (show ∑ u, wt X t v₀ d u = 0 from h)
    rw [h,zero_mul]
    exact (sum_eq_zero fun u hu => by rw [zero u hu,zero_mul]).symm
  exact mul_div_cancel₀ _ h

private lemma massAt_le_card (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (v₀ : (iterStep X t).1) (d : ℕ) :
    massAt X t v₀ d ≤ (Nat.card (iterStep X (t + d)).1 : ℝ) := by
  unfold massAt
  calc
    ∑ u : (iterStep X (t + d)).1, wt X t v₀ d u
        ≤ ∑ _u : (iterStep X (t + d)).1, (1 : ℝ) :=
      Finset.sum_le_sum fun u _ => (wt_bounds X t v₀ d u).2
    _ = (Fintype.card (iterStep X (t + d)).1 : ℝ) := by simp
    _ = (Nat.card (iterStep X (t + d)).1 : ℝ) := by rw [Nat.card_eq_fintype_card]

private lemma two_mul_massAt_succ (X : Σ V : Type, SimpleGraph V) [Finite X.1] (t : ℕ)
    (v₀ : (iterStep X t).1) (d : ℕ) :
    2 * massAt X t v₀ (d + 1) =
      (2 + (2 : ℝ) ^ (t + d) * meanExAt X t v₀ d) * massAt X t v₀ d := by
  let G := (iterStep X (t + d)).2
  have hsum : 2 * massAt X t v₀ (d + 1) =
      ∑ u : (iterStep X (t + d)).1, degAt X (t + d) u * wt X t v₀ d u := by
    unfold massAt
    rw [Finset.mul_sum]
    have hedge := @edgeSum_real _ _ G (iterStep_fintype X (t + (d + 1)))
      (fun e => 2 * wt X t v₀ (d + 1) e)
      (fun u _ => wt X t v₀ d u) (fun u v huv => by
        change 2 * ((wt X t v₀ d u + wt X t v₀ d v) / 2) = wt X t v₀ d u + wt X t v₀ d v
        ring)
    refine hedge.trans (Finset.sum_congr rfl fun u _ => ?_)
    rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
    congr 1
    unfold degAt
    rw [natCard_neighborSet_eq_degree]
  rw [hsum]
  have hmean : (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * exAt X (t + d) u) =
      meanExAt X t v₀ d * massAt X t v₀ d := by
    rw [mul_comm, mass_mean]
  have hexp :
      (∑ u : (iterStep X (t + d)).1, degAt X (t + d) u * wt X t v₀ d u) =
      2 * massAt X t v₀ d + (2 : ℝ) ^ (t + d) *
        (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * exAt X (t + d) u) := by
    unfold massAt
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [degAt_eq_ex X (t + d) u]
    ring
  rw [hexp, hmean]
  ring

private lemma drop_step_bound {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (v₀ : (iterStep ⟨V, G⟩ t).1)
    (d : ℕ) :
    (meanExAt ⟨V, G⟩ t v₀ d - meanExAt ⟨V, G⟩ t v₀ (d + 1)) *
      (2 + (2 : ℝ) ^ (t + d) * meanExAt ⟨V, G⟩ t v₀ d) ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
  let X : Σ W : Type, SimpleGraph W := ⟨V, G⟩
  let H := (iterStep X (t + d)).2
  let M0 := massAt X t v₀ d
  let M1 := massAt X t v₀ (d + 1)
  let h0 := meanExAt X t v₀ d
  let h1 := meanExAt X t v₀ (d + 1)
  have h2M1 : 2 * M1 = (2 + (2 : ℝ) ^ (t + d) * h0) * M0 :=
    two_mul_massAt_succ X t v₀ d
  by_cases hM0pos : 0 < M0
  case neg =>
    have h := le_of_not_gt hM0pos
    have hz : M0 = 0 := le_antisymm h (sum_nonneg fun u _ => (wt_bounds X t v₀ d u).1)
    have hz' : M1 = 0 := by rw [hz,mul_zero] at h2M1; linarith
    have e0 : h0 = 0 := by simp [h0,meanExAt,show massAt X t v₀ d = 0 from hz]
    have e1 : h1 = 0 := by simp [h1,meanExAt,show massAt X t v₀ (d+1) = 0 from hz']
    change (h0 - h1) * (2 + (2 : ℝ) ^ (t + d) * h0) ≤ _
    rw [e0,e1,sub_self,zero_mul]
    positivity
  have hM1h1 : 2 * M1 * h1 =
      2 * ∑ e : (iterStep X (t + (d + 1))).1, wt X t v₀ (d + 1) e * exAt X (t + (d + 1)) e := by
    rw [mul_assoc]
    exact congrArg (2 * ·) (mass_mean X t v₀ (d+1))
  have hnext :
      2 * M1 * h1 =
      (∑ u : (iterStep X (t + d)).1, degAt X (t + d) u * wt X t v₀ d u * exAt X (t + d) u) -
      (1 / 2 : ℝ) * ∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * lapAt X (t + d) u := by
    rw [hM1h1, Finset.mul_sum]
    have hedge := @edgeSum_real _ _ H (iterStep_fintype X (t + (d + 1)))
      (fun e => 2 * (wt X t v₀ (d + 1) e * exAt X (t + (d + 1)) e))
      (fun u v => wt X t v₀ d u * (exAt X (t + d) u + exAt X (t + d) v) / 2)
      (fun u v huv => by
        have hstep : exAt X (t + (d + 1)) ⟨s(u, v), huv⟩ =
            (exAt X (t + d) u + exAt X (t + d) v) / 2 :=
          exAt_succ X (t + d) huv
        change 2 * (((wt X t v₀ d u + wt X t v₀ d v) / 2) *
          exAt X (t + (d + 1)) ⟨s(u, v), huv⟩) = _
        rw [hstep]
        ring)
    refine hedge.trans ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hinner :
        (∑ v ∈ H.neighborFinset u,
          wt X t v₀ d u * (exAt X (t + d) u + exAt X (t + d) v) / 2) =
        (∑ _v ∈ H.neighborFinset u, wt X t v₀ d u * exAt X (t + d) u) -
        (1 / 2 : ℝ) * (wt X t v₀ d u *
          ∑ v ∈ H.neighborFinset u, (exAt X (t + d) u - exAt X (t + d) v)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [hinner, Finset.sum_const, nsmul_eq_mul, H.card_neighborFinset_eq_degree]
    have hdu : (H.degree u : ℝ) = degAt X (t + d) u := by
      unfold degAt
      rw [natCard_neighborSet_eq_degree]
    have hlu : (∑ v ∈ H.neighborFinset u, (exAt X (t + d) u - exAt X (t + d) v)) =
        lapAt X (t + d) u := rfl
    rw [hdu, hlu]
    ring
  have hM0_sum : (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u) = M0 := rfl
  have hM0h0 : (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * exAt X (t + d) u) = M0 * h0 := by
    exact (mass_mean X t v₀ d).symm
  have hvar :
      0 ≤ ∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * (exAt X (t + d) u - h0) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (wt_bounds X t v₀ d u).1 (sq_nonneg _)
  have hvar_eq :
      (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * (exAt X (t + d) u - h0) ^ 2) =
      (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * (exAt X (t + d) u) ^ 2) - M0 * h0 ^ 2 := by
    have hexp :
        (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * (exAt X (t + d) u - h0) ^ 2) =
        (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * (exAt X (t + d) u) ^ 2) -
        2 * h0 * (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * exAt X (t + d) u) +
        h0 ^ 2 * (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    rw [hexp, hM0h0, hM0_sum]
    ring
  have hdeg_ex :
      (∑ u : (iterStep X (t + d)).1, degAt X (t + d) u * wt X t v₀ d u * exAt X (t + d) u) =
      2 * (M0 * h0) + (2 : ℝ) ^ (t + d) *
        (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * (exAt X (t + d) u) ^ 2) := by
    rw [← hM0h0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [degAt_eq_ex X (t + d) u]
    ring
  have hlap_sum :
      (∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * lapAt X (t + d) u) ≤
      (Fintype.card V : ℝ) ^ 2 * M0 := by
    rw [← hM0_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [mul_comm ((Fintype.card V : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left (lapAt_le_bound G (t + d) u) (wt_bounds X t v₀ d u).1
  have hpow0 : (0 : ℝ) ≤ (2 : ℝ) ^ (t + d) := by positivity
  have hmul :
      (h0 - h1) * (2 + (2 : ℝ) ^ (t + d) * h0) * M0 ≤ ((Fintype.card V : ℝ) ^ 2 / 2) * M0 := by
    have hdiff : (h0 - h1) * (2 + (2 : ℝ) ^ (t + d) * h0) * M0 = 2 * M1 * h0 - 2 * M1 * h1 := by
      rw [h2M1]
      ring
    rw [hdiff, hnext, hdeg_ex]
    have h2M1h0 : 2 * M1 * h0 = 2 * (M0 * h0) + (2 : ℝ) ^ (t + d) * (M0 * h0 ^ 2) := by
      rw [h2M1]
      ring
    rw [h2M1h0]
    have hvar_mul : 0 ≤ (2 : ℝ) ^ (t + d) *
        ((∑ u : (iterStep X (t + d)).1, wt X t v₀ d u * (exAt X (t + d) u) ^ 2) - M0 * h0 ^ 2) :=
      mul_nonneg hpow0 (hvar_eq ▸ hvar)
    linarith
  exact le_of_mul_le_mul_right hmul hM0pos

noncomputable def stepNorm (j d : ℕ) : ℝ :=
  ∏ i ∈ range d, (1 + 3 * (2:ℝ)^(j+i)/2)

noncomputable def gap (X : Σ V : Type, SimpleGraph V) (j : ℕ) (v : (iterStep X j).1) :=
  (2:ℝ)^j * (3 - exAt X j v)

private lemma upper_mid_exp (x y : ℝ) :
    Real.exp ((x+y)/2) ≤ Real.exp x / 2 + Real.exp y / 2 := by
  have hs : ∀ z : ℝ, Real.exp (z/2) ^ 2 = Real.exp z := by
    intro z
    rw [pow_two, ← Real.exp_add, add_halves]
  rw [add_div, Real.exp_add]
  nlinarith only [hs x, hs y, sq_nonneg (Real.exp (x/2) - Real.exp (y/2))]

private lemma upper_tangent (z a b : ℝ) (hz : z ≤ 3) (ha : 0 ≤ a) (hab : a ≤ b) :
    (2 + b*z) / 2 ≤ (1 + 3*b/2) * Real.exp (-(a/(3*a+2)) * (3-z)) := by
  have hb : 0 ≤ b := ha.trans hab
  have h := Real.add_one_le_exp (-(a/(3*a+2)) * (3-z))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+3*b/2))
  have hden : 0 < 3*a+2 := by positivity
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hz)]

private noncomputable def upperPotential (X : Σ V : Type, SimpleGraph V) [Finite X.1]
    (j i m : ℕ) : ℝ :=
  ∑ v : (iterStep X i).1,
    Real.exp (-(m : ℝ) * ((2:ℝ)^j / (3*2^j+2)) * (3 - exAt X i v))

private lemma upper_one (X : Σ V : Type, SimpleGraph V) [Finite X.1]
    (hx : ∀ i, ∀ v : (iterStep X i).1, 0 ≤ exAt X i v ∧ exAt X i v ≤ 3)
    (j i m : ℕ) (hji : j ≤ i) :
    upperPotential X j (i+1) m ≤
      (1 + 3*(2:ℝ)^i/2) * upperPotential X j i (m+1) := by
  let G := (iterStep X i).2
  let q := (2:ℝ)^j / (3*2^j+2)
  let logW := fun v => -(m:ℝ) * q * (3 - exAt X i v)
  let w := fun v => Real.exp (logW v)
  let mean : G.edgeSet → ℝ := fun e =>
    Sym2.lift ⟨fun u v => w u / 2 + w v / 2, fun _ _ => add_comm _ _⟩ e.1
  have bound : upperPotential X j (i+1) m ≤
      ∑ e : (iterStep X (i+1)).1, mean e := by
    refine Finset.sum_le_sum ?_
    intro e _
    change G.edgeSet at e
    obtain ⟨⟨u,v⟩,h⟩ := e
    change G.Adj u v at h
    change Real.exp (-(m:ℝ) * q * (3 - exAt X (i+1) ⟨s(u,v),h⟩)) ≤ w u / 2 + w v / 2
    rw [exAt_succ X i h]
    have hl : -(m:ℝ) * q * (3 - (exAt X i u + exAt X i v) / 2) =
        (logW u + logW v)/2 := by unfold logW; ring
    rw [hl]
    exact upper_mid_exp _ _
  have hedge := @edgeSum_real _ _ G (iterStep_fintype X (i+1))
    mean (fun u _ => w u / 2) (fun _ _ _ => rfl)
  refine (bound.trans_eq hedge).trans ?_
  unfold upperPotential
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro u _
  rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
  have hdeg : (G.degree u : ℝ) = 2 + (2:ℝ)^i * exAt X i u := by
    simpa only [degAt, natCard_neighborSet_eq_degree] using degAt_eq_ex X i u
  rw [hdeg]
  have ht := upper_tangent (exAt X i u) ((2:ℝ)^j) ((2:ℝ)^i) (hx i u).2
    (by positivity) (pow_le_pow_right₀ (by norm_num) hji)
  have hlog : -((↑(m+1) : ℝ)) * ((2:ℝ)^j / (3*2^j+2)) * (3 - exAt X i u) =
      -q * (3 - exAt X i u) + logW u := by
    unfold logW q
    push_cast
    ring
  rw [hlog, Real.exp_add, ← mul_assoc]
  convert mul_le_mul_of_nonneg_right ht (Real.exp_pos (logW u)).le using 1
  unfold w
  ring

private lemma upper_many (X : Σ V : Type, SimpleGraph V) [Finite X.1]
    (hx : ∀ i, ∀ v : (iterStep X i).1, 0 ≤ exAt X i v ∧ exAt X i v ≤ 3)
    (j d m : ℕ) :
    upperPotential X j (j+d) m ≤ stepNorm j d * upperPotential X j j (m+d) := by
  induction d generalizing m with
  | zero => simp [stepNorm]
  | succ d ih =>
    rw [← Nat.add_assoc]
    apply (upper_one X hx j (j+d) m (Nat.le_add_right _ _)).trans
    have h := mul_le_mul_of_nonneg_left (ih (m+1))
      (by positivity : (0:ℝ) ≤ 1 + 3*(2:ℝ)^(j+d)/2)
    refine h.trans_eq ?_
    rw [show m+1+d = m+d.succ by omega, ← mul_assoc]
    unfold stepNorm
    rw [Finset.prod_range_succ, mul_comm (1 + 3*(2:ℝ)^(j+d)/2)]

private lemma upperTransport (X : Σ V : Type, SimpleGraph V) [Finite X.1]
    (hx : ∀ i, ∀ v : (iterStep X i).1, 0 ≤ exAt X i v ∧ exAt X i v ≤ 3) (j d : ℕ) :
    (Nat.card (iterStep X (j+d)).1 : ℝ) / stepNorm j d ≤
      ∑ v : (iterStep X j).1, Real.exp (-((d:ℝ)/(3*2^j+2)) * gap X j v) := by
  have hp : 0 < stepNorm j d := by
    unfold stepNorm
    exact Finset.prod_pos (fun _ _ => by positivity)
  rw [div_le_iff₀ hp, mul_comm _ (stepNorm j d)]
  have hz : upperPotential X j (j+d) 0 = (Nat.card (iterStep X (j+d)).1 : ℝ) := by
    simp [upperPotential, Nat.card_eq_fintype_card]
  rw [← hz]
  refine (upper_many X hx j d 0).trans_eq ?_
  rw [Nat.zero_add]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro v _
  unfold gap
  congr 1
  ring

-- The weights from all seeds form a partition of unity even when some
-- individual seeds cease to have descendants.
private lemma lowerWtTotal (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j : ℕ) :
    ∀ d : ℕ, ∀ u : (iterStep X (j+d)).1,
      (∑ v : (iterStep X j).1, wt X j v d u) = 1 := by
  intro d
  induction d with
  | zero =>
    intro u
    unfold wt
    simp
  | succ d ih =>
    rintro ⟨a, ha⟩
    induction a using Sym2.ind with
    | _ x y =>
      change (∑ v : (iterStep X j).1, (wt X j v d x + wt X j v d y) / 2) = 1
      rw [← Finset.sum_div, Finset.sum_add_distrib, ih x, ih y]
      norm_num

private lemma massSum (X : Σ V : Type, SimpleGraph V) [Finite X.1] (j d : ℕ) :
    (∑ v : (iterStep X j).1, massAt X j v d) = (Nat.card (iterStep X (j+d)).1 : ℝ) := by
  unfold massAt
  rw [Finset.sum_comm, Nat.card_eq_fintype_card]
  simp [lowerWtTotal]

-- Keep the unspent tail of the geometric series inside the invariant.
private lemma lowerEnvelope (j : ℕ) (b C : ℝ) (h : ℕ → ℝ)
    (hb : 2 ≤ 3*b) (hC : 0 ≤ C)
    (hz : C ≤ (2:ℝ)^j * (h 0 - 3*b))
    (drop : ∀ k, (h k - h (k+1)) * (2 + (2:ℝ)^(j+k) * h k) ≤ C/2) (d : ℕ) :
    3*b ≤ h d := by
  have aux (k : ℕ) : C ≤ (2:ℝ)^(j+k) * (h k - 3*b) := by
    induction k with
    | zero => exact hz
    | succ k ih =>
      have hp : 0 < (2:ℝ)^(j+k) := by positivity
      have hh : 3*b ≤ h k := by
        apply sub_nonneg.mp
        exact nonneg_of_mul_nonneg_right (hC.trans ih) hp
      have hm : (2:ℝ)^(j+k) ≤ 2 + (2:ℝ)^(j+k) * h k := by
        nlinarith only [hp, mul_le_mul_of_nonneg_left (hb.trans hh) hp.le]
      have hl : (h k - h (k+1)) * (2:ℝ)^(j+k) ≤ C/2 := by
        by_cases ht : 0 ≤ h k - h (k+1)
        · exact (mul_le_mul_of_nonneg_left hm ht).trans (drop k)
        · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht) hp.le).trans
            (div_nonneg hC (by norm_num))
      rw [← Nat.add_assoc, pow_succ]
      linarith only [hl, ih]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hC.trans (aux d)) (by positivity))

private lemma lowerGrowth (j : ℕ) (b : ℝ) (h M : ℕ → ℝ)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hh : ∀ d, 3*b ≤ h d)
    (hz : M 0 = 1)
    (step : ∀ k, 2 * M (k+1) = (2 + (2:ℝ)^(j+k) * h k) * M k)
    (d : ℕ) : b^d ≤ M d / stepNorm j d := by
  have pos (k : ℕ) : 0 < stepNorm j k := by
    unfold stepNorm
    exact Finset.prod_pos fun i _ => by positivity
  apply (le_div_iff₀ (pos d)).mpr
  induction d with
  | zero => simp [stepNorm, hz]
  | succ d ih =>
    have grow : b * (1 + 3 * (2:ℝ)^(j+d)/2) ≤ (2 + (2:ℝ)^(j+d) * h d)/2 := by
      linarith only [hb', mul_le_mul_of_nonneg_left (hh d)
        (show 0 ≤ (2:ℝ)^(j+d) by positivity)]
    have hd : 0 ≤ M d := (mul_nonneg (pow_nonneg hb d) (pos d).le).trans ih
    have rate : 0 ≤ b * (1 + 3 * (2:ℝ)^(j+d)/2) := by positivity
    have next : stepNorm j (d+1) = stepNorm j d * (1 + 3 * (2:ℝ)^(j+d)/2) :=
      Finset.prod_range_succ _ _
    rw [pow_succ, next]
    calc
      _ = b^d * stepNorm j d * (b * (1 + 3 * (2:ℝ)^(j+d)/2)) := by ring
      _ ≤ M d * ((2 + (2:ℝ)^(j+d) * h d)/2) := mul_le_mul ih grow rate hd
      _ = M (d+1) := by linarith only [step d]

private lemma lowerTransport {V : Type} [Fintype V] (G : SimpleGraph V) (j d : ℕ)
    (v : (iterStep ⟨V,G⟩ j).1) (h0 : 0 ≤ gap ⟨V,G⟩ j v)
    (h : gap ⟨V,G⟩ j v + (Fintype.card V : ℝ)^2 ≤ 2^j) :
    (1 - (gap ⟨V,G⟩ j v + (Fintype.card V : ℝ)^2)/(3*2^j))^d ≤
      massAt ⟨V,G⟩ j v d / stepNorm j d := by
  let X : Σ V : Type, SimpleGraph V := ⟨V,G⟩
  let C := (Fintype.card V : ℝ)^2
  let b := 1 - (gap X j v + C)/(3*2^j)
  have hc : 0 ≤ C := sq_nonneg _
  have hp : 0 < (2:ℝ)^j := by positivity
  have hb : 2 ≤ 3*b := by
    have hs : (gap X j v + C)/(3*2^j) ≤ 1/3 :=
      (div_le_iff₀ (by positivity)).mpr (by
        change gap X j v + C ≤ (2:ℝ)^j at h
        linarith only [h])
    unfold b
    linarith only [hs]
  have hb' : b ≤ 1 :=
    sub_le_self _ (div_nonneg (add_nonneg h0 hc) (by positivity))
  refine lowerGrowth j b (meanExAt X j v) (massAt X j v) (by linarith only [hb])
    hb' ?_ (massAt_zero X j v) (two_mul_massAt_succ X j v) d
  intro k
  refine lowerEnvelope j b C (meanExAt X j v) hb hc ?_ (drop_step_bound G j v) k
  rw [meanExAt_zero]
  unfold b gap
  apply le_of_eq
  field_simp
  ring

private lemma window_sq (j : ℕ) (h : 4 ≤ j) : (j : ℝ)^2 ≤ 2^j := by
  induction j, h using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h4 : (4:ℝ) ≤ j := by exact_mod_cast hj
    rw [Nat.cast_succ, pow_succ _ j]
    nlinarith only [h4, ih, sq_nonneg ((j:ℝ) - 4)]

private lemma window_low (u C p x : ℝ) (d : ℕ) (hu : 0 < u) (hc : 0 ≤ C)
    (hp : 0 < p) (hx : 0 ≤ x) (hy : x+C ≤ p) (hd : (d:ℝ) ≤ 3*u*p)
    (hs : u*(C+1) ≤ 1/100000) (herr : u*(x+C)^2 ≤ p/100000) :
    (99995/100000)*Real.exp (-u*x) ≤ (1-(x+C)/(3*p))^d := by
  have hD : 0 < 3*p-(x+C) := by linarith
  have ht : 0 ≤ 1 - (x+C)/(3*p) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity : 0 < 3*p)]
    linarith
  let z := (x+C)/(3*p-(x+C))
  have hz : Real.exp (-z) ≤ 1 - (x+C)/(3*p) := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    calc
      (1:ℝ) = (1 - (x+C)/(3*p)) * (z+1) := by
        unfold z
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) ht
  have hm : (d:ℝ) * z ≤ u*x + 1/50000 := by
    unfold z
    rw [← mul_div_assoc, div_le_iff₀ hD]
    calc
      _ ≤ 3*u*p*(x+C) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = (u*x + u*C)*(3*p-(x+C)) + u*(x+C)^2 := by ring
      _ ≤ (u*x + 1/100000)*(3*p-(x+C)) + (1/100000)*(3*p-(x+C)) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (by linarith only [hs,hu]) hD.le
        · linarith only [herr,hy,hp]
      _ = _ := by ring
  have hconst : (99995:ℝ)/100000 ≤ Real.exp (-(1/50000)) := by
    linarith only [Real.add_one_le_exp (-(1/50000))]
  calc
    _ ≤ Real.exp (-(1/50000)) * Real.exp (-u*x) :=
      mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le
    _ ≤ Real.exp ((d:ℝ)*(-z)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [hm]
    _ = Real.exp (-z)^d := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hz d

private lemma window_up (u b δ x : ℝ) (hb : u-δ ≤ b) (hx : 0 ≤ x)
    (he : δ*x ≤ 1/100000) :
    Real.exp (-b*x) ≤ (100005/100000)*Real.exp (-u*x) := by
  have hconst : Real.exp (1/100000) ≤ (100005:ℝ)/100000 := by
    rw [show (1:ℝ)/100000 = -(-(1/100000)) by ring, Real.exp_neg, ← one_div,
      div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (-(1/100000))]
  calc
    _ ≤ Real.exp (1/100000) * Real.exp (-u*x) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [he,mul_le_mul_of_nonneg_right hb hx]
    _ ≤ _ := mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le

private lemma scalar_window (u C K : ℝ) (hu : 0 < u) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (small : u*(C+1) ≤ 1/100000) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      let n := ⌊3*u*2^j⌋₊
      let d := n-j
      j ≤ n ∧ K+C ≤ 2^j ∧ 3*u/4 ≤ (d:ℝ)/(3*2^j+2) ∧
        ∀ x : ℝ, 0 ≤ x → x ≤ K →
          (99995/100000)*Real.exp (-u*x) ≤ (1-(x+C)/(3*2^j))^d ∧
          Real.exp (-((d:ℝ)/(3*2^j+2))*x) ≤ (100005/100000)*Real.exp (-u*x) := by
  let δ := min (u/4) ((1/100000)/(K+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hdu : δ ≤ u/4 := min_le_left _ _
  have hdk : δ*(K+1) ≤ 1/100000 :=
    (le_div_iff₀ (by positivity : 0 < K+1)).mp (min_le_right _ _)
  obtain ⟨N,hN⟩ := exists_nat_gt
    (4 + (1+2*u) + 1/δ + (K+C) + 100000*u*(K+C)^2)
  refine ⟨N, ?_⟩
  intro j hj
  have hNj : (N:ℝ) ≤ j := by exact_mod_cast hj
  have hsq : 0 ≤ 100000*u*(K+C)^2 := by positivity
  have hi : 0 < 1/δ := by positivity
  have h4 : (4:ℝ) ≤ j := by linarith
  have hp : 0 < (2:ℝ)^j := by positivity
  have hj2 := window_sq j (by exact_mod_cast h4)
  have hjp : (j:ℝ) ≤ 2^j := by nlinarith only [h4,hj2,sq_nonneg ((j:ℝ)-1)]
  have hkc : K+C ≤ 2^j := by linarith
  have hδj : 1 ≤ (j:ℝ)*δ := (div_le_iff₀ hd).mp (by linarith)
  have hδp : (j:ℝ) ≤ 2^j * δ := by
    have h1 := mul_le_mul_of_nonneg_left hδj (Nat.cast_nonneg j)
    have h2 := mul_le_mul_of_nonneg_right hj2 hd.le
    linarith only [h1,h2]
  have hcut : ((j:ℝ)+1) + 2*u ≤ 3*δ*2^j := by
    have hb : 1+2*u ≤ (j:ℝ) := by linarith
    linarith only [hb, hδp, Nat.cast_nonneg (α := ℝ) j]
  have hjn : j ≤ ⌊3*u*2^j⌋₊ := by
    apply Nat.le_floor
    have hm := mul_le_mul_of_nonneg_right hdu hp.le
    linarith only [hcut, hm, hu, mul_pos hu hp]
  have hfloor := Nat.lt_floor_add_one (3*u*2^j)
  have hcoef : u-δ ≤ ((⌊3*u*2^j⌋₊-j : ℕ):ℝ)/(3*2^j+2) := by
    rw [Nat.cast_sub hjn, le_div_iff₀ (by positivity : (0:ℝ) < 3*2^j+2)]
    linarith only [hfloor, hcut, hd]
  refine ⟨hjn, hkc, le_trans (by linarith only [hdu]) hcoef, ?_⟩
  intro x hx hxK
  constructor
  · refine window_low u C _ x _ hu hc hp hx (by linarith only [hxK,hkc]) ?hd small ?he
    case he =>
      have hx2 := pow_le_pow_left₀ (show 0 ≤ x+C by positivity) (show x+C ≤ K+C by linarith only [hxK]) 2
      have hz := mul_le_mul_of_nonneg_left hx2 hu.le
      linarith
    case hd =>
      rw [Nat.cast_sub hjn]
      linarith only [Nat.floor_le (by positivity : (0:ℝ) ≤ 3*u*2^j),
        Nat.cast_nonneg (α := ℝ) j]
  · apply window_up _ _ δ _ hcoef hx
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hxK] : x ≤ K+1) hd.le) hdk

private lemma tailCut (u M : ℝ) (hu : 0 < u) (hm : 1 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, K < x → ∀ v : ℝ, 3*u/4 ≤ v →
      Real.exp (-v*x) ≤ 1/(20000*M) * Real.exp (-(u/2)*x) := by
  have hp : 0 < M := by linarith
  refine ⟨4*(20000*M)/u, by positivity, ?_⟩
  intro x hx v hv
  have hx0 : 0 < x := lt_trans (by positivity) hx
  have hb : 20000*M ≤ Real.exp (u*x/4) := by
    have := (div_lt_iff₀ hu).mp hx
    linarith [Real.add_one_le_exp (u*x/4)]
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity : 0 < 20000*M)]
  apply (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hv hx0.le]

private lemma sandwich {V : Type} [Fintype V] (x w : V → ℝ) (u t M S q K : ℝ)
    (hu : 0 < u) (ht : 3*u/4 ≤ t) (hm : 1 ≤ M)
    (cut : ∀ y : ℝ, K < y → ∀ v : ℝ, 3*u/4 ≤ v →
      Real.exp (-v*y) ≤ 1/(20000*M) * Real.exp (-(u/2)*y))
    (low : S ≤ ∑ i, Real.exp (-u * x i))
    (high : (∑ i, Real.exp (-(u/2) * x i)) ≤ M*S)
    (nonneg : ∀ i, 0 ≤ w i)
    (close : ∀ i, x i ≤ K →
      (99995/100000)*Real.exp (-u*x i) ≤ w i ∧
      Real.exp (-t*x i) ≤ (100005/100000)*Real.exp (-u*x i))
    (below : (∑ i, w i) = q) (above : q ≤ ∑ i, Real.exp (-t*x i)) :
    9999 * (∑ i, Real.exp (-u*x i)) ≤ 10000*q ∧
    10000*q ≤ 10001 * (∑ i, Real.exp (-u*x i)) := by
  let b (i : V) := 1/(20000*M) * Real.exp (-(u/2)*x i)
  have mp : 0 < M := by linarith
  have bs : (∑ i, b i) ≤ (∑ i, Real.exp (-u*x i)) / 20000 := by
    unfold b
    rw [← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left high (by positivity : (0:ℝ) ≤ 1 / (20000*M))).trans
    calc
      _ = S / 20000 := by field_simp
      _ ≤ _ := by linarith
  have bp (i : V) : 0 ≤ b i := by unfold b; positivity
  have a : (99995/100000) * (∑ i, Real.exp (-u*x i)) ≤ (∑ i, w i) + ∑ i, b i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rcases le_or_gt (x i) K with h|h
    · exact (close i h).1.trans (le_add_of_nonneg_right (bp i))
    · have hi : Real.exp (-u*x i) ≤ b i := cut _ h u (by linarith)
      linarith [nonneg i, Real.exp_pos (-u*x i)]
  have c : (∑ i, Real.exp (-t*x i)) ≤ (100005/100000) * (∑ i, Real.exp (-u*x i)) + ∑ i, b i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rcases le_or_gt (x i) K with h|h
    · exact (close i h).2.trans (le_add_of_nonneg_right (bp i))
    · apply (cut _ h t ht).trans
      exact le_add_of_nonneg_left (by positivity)
  constructor <;> linarith only [a,c,bs,below,above]

open GrahamGap

private lemma allEx {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (e : V)
    (he : G.degree e = 4) (ho : ∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3)
    (hn : ∀ x, G.Adj e x → G.degree x = 3) :
    let X : GraphObj := ⟨G.edgeSet,G.lineGraph⟩
    ∀ j, ∀ v : (iterStep X j).1, 0 ≤ exAt X j v ∧ exAt X j v ≤ 3 := by
  intro X j
  induction j with
  | zero =>
    intro v
    have high : deg G.lineGraph v ≤ 5 := (star_base G e he ho hn).1.1 v
    have low : 2 ≤ deg G.lineGraph v := by
      change G.edgeSet at v
      obtain ⟨⟨a,b⟩,ha⟩ := v
      have h := core_add G (show G.Adj a b from ha)
      have lb (x : V) : 2 ≤ deg G x := by
        simp only [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
        by_cases hxe : x = e
        · rw [hxe, he]; norm_num
        · have := ho x hxe
          omega
      have := lb a
      have := lb b
      change 2 ≤ deg G.lineGraph ⟨s(a,b),ha⟩
      omega
    have hh : degAt X 0 v ≤ 5 := by
      change (deg G.lineGraph v : ℝ) ≤ 5
      exact_mod_cast high
    have hl : 2 ≤ degAt X 0 v := by
      change 2 ≤ (deg G.lineGraph v : ℝ)
      exact_mod_cast low
    unfold exAt
    rw [pow_zero, div_one]
    constructor <;> linarith
  | succ j ih =>
    rintro ⟨⟨a,b⟩,h⟩
    rw [exAt_succ X j (show (iterStep X j).2.Adj a b from h)]
    constructor <;> linarith [ih a, ih b]

private noncomputable def profile (X : GraphObj) [Finite X.1] (j : ℕ) (u : ℝ) :=
  ∑ v : (iterStep X j).1, Real.exp (-u * gap X j v)

private lemma profile_eq (G : GraphObj) [Finite (lineStep G).1] (j : ℕ) (u : ℝ) :
    profile (lineStep G) j u =
      mass ((lineStep^[j+1]) G).2 (cap j) u := by
  rw [Function.iterate_succ_apply, ← iterStep_eq_iterate]
  unfold profile mass
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl ?_
  intro v _
  have hd := degAt_eq_ex (lineStep G) j v
  unfold gap cap
  change _ = Real.exp (-u * (((2+3*2^j:ℕ):ℝ) - degAt (lineStep G) j v))
  rw [hd]
  push_cast
  congr 1
  ring

private lemma norm_eq (G : GraphObj) (j d : ℕ) :
    (∏ i ∈ range j, ((2+3*(2:ℝ)^i)/(2+2^i))) *
        ((lineSeq G (j+d+1) : ℝ) / ∏ i ∈ range (j+d), (1+3*(2:ℝ)^i/2)) =
      ((Nat.card (iterStep (lineStep G) (j+d)).1 : ℝ) / stepNorm j d) / scale j := by
  have h : (∏ i ∈ range j, ((2+3*(2:ℝ)^i)/(2+2^i))) =
      (∏ i ∈ range j, (1+3*(2:ℝ)^i/2)) / scale j := by
    unfold scale
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    unfold growth
    field_simp
  rw [h, Finset.prod_range_add (fun i => 1+3*(2:ℝ)^i/2) j d]
  unfold lineSeq
  rw [Function.iterate_succ_apply, iterStep_eq_iterate]
  have hp : 0 < ∏ i ∈ range j, (1+3*(2:ℝ)^i/2) :=
    Finset.prod_pos fun _ _ => by positivity
  have hp' : 0 < stepNorm j d := Finset.prod_pos fun _ _ => by positivity
  have hs := scale_pos j
  change _ * (_ / (_ * stepNorm j d)) = _
  field_simp

private lemma comparison {V : Type} [Fintype V] (G : SimpleGraph V)
    (hx : ∀ j, ∀ v : (iterStep ⟨V,G⟩ j).1, 0 ≤ exAt ⟨V,G⟩ j v ∧ exAt ⟨V,G⟩ j v ≤ 3)
    (hb : ∀ u : ℝ, 0 < u → ∃ M : ℝ, ∀ j : ℕ, 1 ≤ profile ⟨V,G⟩ j u / scale j ∧
      profile ⟨V,G⟩ j u / scale j ≤ M) :
    let X : GraphObj := ⟨V,G⟩
    ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, 0 < u → u ≤ c → ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      let n := ⌊3*u*2^j⌋₊
      let d := n-j
      j ≤ n ∧ 9999*profile X j u ≤ 10000*((Nat.card (iterStep X (j+d)).1 : ℝ) / stepNorm j d) ∧
      10000*((Nat.card (iterStep X (j+d)).1 : ℝ) / stepNorm j d) ≤ 10001*profile X j u := by
  intro X
  let C := (Fintype.card V : ℝ)^2
  have hC : 0 ≤ C := sq_nonneg _
  refine ⟨(1/100000)/(C+1), by positivity, ?_⟩
  intro u hu hs
  obtain ⟨M,b⟩ := hb (u/2) (by positivity)
  have hm : 1 ≤ M := (b 0).1.trans (b 0).2
  obtain ⟨_,low⟩ := hb u hu
  obtain ⟨K,hK,cut⟩ := tailCut u M hu hm
  obtain ⟨N,hN⟩ := scalar_window u C K hu hC hK ((le_div_iff₀ (by positivity : 0 < C+1)).mp hs)
  refine ⟨N, ?_⟩
  intro j hj n d
  obtain ⟨jn,hc,ht,hw⟩ := hN j hj
  have hx0 (v : (iterStep X j).1) : 0 ≤ gap X j v :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (hx j v).2)
  have pos : 0 < stepNorm j d := Finset.prod_pos fun i _ => by positivity
  refine ⟨jn, sandwich (gap X j) (fun v => massAt X j v d / stepNorm j d)
    u ((d:ℝ)/(3*2^j+2)) M (scale j) _ K hu ht hm cut ?_ ?_ ?_ ?_ ?_ (upperTransport X hx j d)⟩
  · simpa only [one_mul, profile] using (le_div_iff₀ (scale_pos j)).mp (low j).1
  · exact (div_le_iff₀ (scale_pos j)).mp (b j).2
  · intro v
    exact div_nonneg (Finset.sum_nonneg fun w _ => (wt_bounds X j v d w).1) pos.le
  · intro v h
    obtain ⟨h1,h2⟩ := hw _ (hx0 v) h
    have bound : gap X j v + C ≤ 2^j := (add_le_add_left h C).trans hc
    exact ⟨h1.trans (lowerTransport G j d v (hx0 v) bound),h2⟩
  · rw [← Finset.sum_div, massSum]
end GrahamTransport

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction Finset GrahamTransport GrahamGap
open scoped Classical

theorem OMA.solution : OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro V _ G _ e he ho hn _ A O D
  let X : GraphObj := ⟨V,G⟩
  let : Finite (lineStep X).1 := (inferInstance : Finite G.edgeSet)
  have hb : ∀ u : ℝ, 0 < u → ∃ M : ℝ, ∀ j : ℕ,
      1 ≤ profile (lineStep X) j u / scale j ∧ profile (lineStep X) j u / scale j ≤ M := by
    intro u hu
    obtain ⟨M,hM⟩ := all_bounds G e he ho hn u hu
    refine ⟨M, fun j => ?_⟩
    rw [profile_eq X j u]
    exact hM j
  have ah (j : ℕ) (u : ℝ) : A j u = profile (lineStep X) j u / scale j := by
    rw [profile_eq]
    simp only [A, X, mass, scale, growth, deg, cap, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  obtain ⟨c,hc,h⟩ := comparison G.lineGraph (allEx G e he ho hn) hb
  refine ⟨c,hc,?_⟩
  intro u hu huc
  obtain ⟨N,hN⟩ := h u hu huc
  refine ⟨N,?_⟩
  intro j hj
  obtain ⟨jn,lo,hi⟩ := hN j hj
  let n := ⌊3*u*2^j⌋₊
  have ord : D j * O n =
      ((Nat.card (iterStep (lineStep X) (j+(n-j))).1 : ℝ)/stepNorm j (n-j))/scale j := by
    have z := norm_eq X j (n-j)
    have eq : j+(n-j) = n := Nat.add_sub_of_le jn
    rw [eq] at z ⊢
    exact z
  rw [ah, ord]
  have divide (a b s : ℝ) (hs : 0 < s) (h1 : 9999*a ≤ 10000*b) (h2 : 10000*b ≤ 10001*a) :
      9999*(a/s) ≤ 10000*(b/s) ∧ 10000*(b/s) ≤ 10001*(a/s) := by
    simp only [← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right h1 hs.le, div_le_div_of_nonneg_right h2 hs.le⟩
  exact divide _ _ _ (scale_pos j) lo hi