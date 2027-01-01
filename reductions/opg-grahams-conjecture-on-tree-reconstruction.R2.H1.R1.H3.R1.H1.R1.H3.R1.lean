import OMAReductions.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1

-- Reduction opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.H3.R1 of step opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.H3
-- Credit: @JasonZhu314

namespace OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction SimpleGraph Finset
open scoped Classical

-- One line step in, the four vertices of degree five form K4. Each
-- has two outside neighbors. Under H1's local assumptions their degrees
-- are either 4,4 or 4,3. The number of vertices of degree seven at the
-- next stage counts these external incidences of degree four.
def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W]
    (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (e : V) (f : W),
    G.degree e = 4 → (∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3) →
    (∀ x, G.Adj e x → G.degree x = 3) →
    J.degree f = 4 → (∀ x, x ≠ f → J.degree x = 2 ∨ J.degree x = 3) →
    (∀ x, J.Adj f x → J.degree x = 3) →
    (∀ x, G.Adj e x → ∃ y, G.Adj x y ∧ G.degree y = 3) →
    (∀ x, J.Adj f x → ∃ y, J.Adj x y ∧ J.degree y = 3) →
    (∀ k, lineSeq ⟨V,G⟩ k = lineSeq ⟨W,J⟩ k) →
    ((univ.filter (fun w : G.lineGraph.edgeSet => G.lineGraph.lineGraph.degree w = 7)).card : ℤ) =
    ((univ.filter (fun w : J.lineGraph.edgeSet => J.lineGraph.lineGraph.degree w = 7)).card : ℤ)

-- The leading incidences now agree. Compare the next discrepancy in
-- degree counts. On the left the other two neighbors of each spoke are
-- adjacent. On the right the neighbors of f induce a matching.
-- By collision_identity, equal counts at degree seven and the strict
-- inequality at degree twelve force more than two edges on the left
-- among the four neighbors of e. Their induced maximum degree is at
-- most two, and any two neighbors there of the same vertex are joined.
-- Thus the left neighborhood is a triangle and one isolated vertex.
def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W]
    (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (e : V) (f : W),
    G.degree e = 4 → (∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3) →
    (∀ x, G.Adj e x → G.degree x = 3) →
    J.degree f = 4 → (∀ x, x ≠ f → J.degree x = 2 ∨ J.degree x = 3) →
    (∀ x, J.Adj f x → J.degree x = 3) →
    (∀ x, G.Adj e x →
      ∃ y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ y ≠ e ∧ z ≠ e ∧ G.degree y = 3) →
    (∀ x, J.Adj f x → ∃! y, J.Adj f y ∧ J.Adj x y) →
    ((univ.filter (fun w : G.lineGraph.edgeSet => G.lineGraph.lineGraph.degree w = 7)).card : ℤ) =
    ((univ.filter (fun w : J.lineGraph.edgeSet => J.lineGraph.lineGraph.degree w = 7)).card : ℤ) →
    ((univ.filter (fun w : J.lineGraph.lineGraph.edgeSet => J.lineGraph.lineGraph.lineGraph.degree w = 12)).card : ℤ) <
    ((univ.filter (fun w : G.lineGraph.lineGraph.edgeSet => G.lineGraph.lineGraph.lineGraph.degree w = 12)).card : ℤ) →
    ∃ N, ∀ k : ℕ, N ≤ k → lineSeq ⟨W,J⟩ k < lineSeq ⟨V,G⟩ k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.lean
-- Credit: @JasonZhu314. The incidence and star calculations from the parent.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-grahams-conjecture-on-tree-reconstruction.R2.lean
-- Credit: @Deldor14. The following private counting lemmas from the
-- parent reduction convert the first three orders to degree moments.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9fe2eff0dfed58b063b8881a475eb2acabca4266/reductions/opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.lean
section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem lineDeg {u v : V} (h : G.Adj u v) :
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

private theorem edgeSum (g : G.edgeSet → ℤ) (f : V → V → ℤ)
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

section
variable {V : Type} (G : SimpleGraph V)

private theorem propagate (hc : G.Connected) (P : V → Prop) (u : V) (hu : P u)
    (step : ∀ a b, P a → G.Adj a b → P b) (v) : P v := by
  have t := (reachable_iff_reflTransGen u v).mp (hc.preconnected u v)
  induction t with
  | refl => exact hu
  | tail _ h ih => exact step _ _ ih h

variable [Fintype V] [DecidableRel G.Adj]

private theorem positive [Nontrivial V] (hc : G.Connected) (v : V) : 0 < G.degree v := by
  obtain ⟨w,hw⟩ := exists_ne v
  apply (G.degree_pos_iff_exists_adj v).mpr
  by_contra hn
  exact hw (propagate G hc (· = v) v rfl (by rintro _ y rfl h; exact (hn ⟨y,h⟩).elim) w)
end

private lemma rayLink {V : Type} {G : SimpleGraph V} {x y z : V}
    (a : G.Adj x y) (b : G.Adj x z) (h : y ≠ z) :
    G.lineGraph.Adj ⟨s(x,y),a⟩ ⟨s(x,z),b⟩ := by
  refine lineGraph_adj_iff_exists.mpr ⟨?_,x,Sym2.mem_iff.mpr (.inl rfl),
    Sym2.mem_iff.mpr (.inl rfl)⟩
  intro e
  have eq : s(x,y) = s(x,z) := congrArg Subtype.val e
  rcases Sym2.eq_iff.mp eq with hh|hh
  · exact h hh.2
  · exact h (hh.2.trans hh.1)

-- Only the neighbor-sum identity is reused here, specialized to integers.
-- The following credits refer to the source proof.
-- Credit: @JasonZhu314
-- Credit: Xavier Butler for the weighted mass and Laplacian argument adapted below.
-- Credit: @sashaMSU for the zero-mass argument and simplified propagation.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16969bd9d0c49b59f8c00bb5aad3d7e064903f23/proofs/opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H2.lean
-- Source: Xavier Butler, original proof in this file, blob 12cf3b7c1339cb920262b6d1bbed86a6c7d5f7d5.
private lemma lineGraph_neighborFinset_sum {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) (f : G.edgeSet → ℤ) :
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

private lemma wedge {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (((univ.filter (fun e : G.lineGraph.edgeSet => G.lineGraph.lineGraph.degree e = 12)).card : ℤ)) =
    ∑ u, ∑ v ∈ G.neighborFinset u, ∑ w ∈ (G.neighborFinset u).erase v,
      if 2*(G.degree u : ℤ) + G.degree v + G.degree w = 18 then (1:ℤ) else 0 := by
  let f (a b : G.edgeSet) : ℤ :=
    if (G.lineGraph.degree a : ℤ) + G.lineGraph.degree b = 14 then 1 else 0
  have side (u v : V) (huv : G.Adj u v) :
      (∑ w ∈ (G.neighborFinset u).erase v, if hw : G.Adj u w then
        f ⟨s(u,v),huv⟩ ⟨s(u,w),hw⟩ else 0) =
      ∑ w ∈ (G.neighborFinset u).erase v,
        if 2*(G.degree u : ℤ) + G.degree v + G.degree w = 18 then (1:ℤ) else 0 := by
    refine Finset.sum_congr rfl fun w hw => ?_
    have huw := (G.mem_neighborFinset u w).mp (mem_of_mem_erase hw)
    rw [dif_pos huw]
    unfold f
    rw [lineDeg G huv, lineDeg G huw]
    split_ifs <;> omega
  calc
    _ = ∑ e : G.lineGraph.edgeSet,
          if G.lineGraph.lineGraph.degree e = 12 then (2:ℤ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ a : G.edgeSet, ∑ b ∈ G.lineGraph.neighborFinset a, f a b := by
      apply edgeSum G.lineGraph
      intro a b hab
      have hd := lineDeg G.lineGraph hab
      unfold f
      split_ifs <;> omega
    _ = _ := by
      apply edgeSum G
      intro u v huv
      rw [lineGraph_neighborFinset_sum G huv]
      refine congrArg₂ (· + ·) (side u v huv) ?_
      have flip : (⟨s(u,v),huv⟩ : G.edgeSet) = ⟨s(v,u),huv.symm⟩ := Subtype.ext Sym2.eq_swap
      rw [flip]
      exact side v u huv.symm

private lemma wedge_value {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cap : ∀ v, G.degree v ≤ 5) (u : V)
    (top : G.degree u = 5 →
      (∀ v, G.Adj u v → 3 ≤ G.degree v) ∧
      ((G.neighborFinset u).filter (fun v => G.degree v = 5)).card = 3 ∧
      ∃ v, G.Adj u v ∧ G.degree v = 4) :
    (∑ v ∈ G.neighborFinset u, ∑ w ∈ (G.neighborFinset u).erase v,
      if 2*(G.degree u : ℤ) + G.degree v + G.degree w = 18 then (1:ℤ) else 0) +
    4 * (∑ v ∈ G.neighborFinset u,
      if G.degree u = 5 ∧ G.degree v = 4 then (1:ℤ) else 0) =
    if G.degree u = 5 then (10:ℤ) else if G.degree u = 4 then
      let p : ℤ := ((G.neighborFinset u).filter (fun v => G.degree v = 5)).card
      p * (p-1)
    else 0 := by
  let S := G.neighborFinset u
  let f (d : ℕ) (v : V) : ℤ := if G.degree v = d then 1 else 0
  let n (d : ℕ) := ∑ v ∈ S, f d v
  let q (v w : V) : ℤ :=
    if 2*(G.degree u : ℤ) + G.degree v + G.degree w = 18 then 1 else 0
  have count (d : ℕ) : n d = ((S.filter (fun v => G.degree v = d)).card : ℤ) := by
    simp [n, f, Finset.sum_boole]
  have pairs (a b : ℕ) :
      (∑ v ∈ S, ∑ w ∈ S.erase v, f a v * f b w) =
      n a * n b - (if a = b then n a else 0) := by
    have diag : (∑ v ∈ S, f a v * f b v) = if a = b then n a else 0 := by
      by_cases hab : a = b
      · subst b
        rw [if_pos rfl]
        refine sum_congr rfl fun v _ => ?_
        by_cases h : G.degree v = a <;> simp [f, h]
      · rw [if_neg hab]
        refine sum_eq_zero fun v _ => ?_
        by_cases h : G.degree v = a <;> simp [f, h, hab]
    rw [← diag]
    unfold n
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun v hv => ?_
    rw [← mul_sum, ← mul_sub, ← add_sum_erase S (f b) hv]
    ring
  change (∑ v ∈ S, ∑ w ∈ S.erase v, q v w) +
    4 * (∑ v ∈ S, if G.degree u = 5 ∧ G.degree v = 4 then (1:ℤ) else 0) = _
  by_cases hu : G.degree u = 5
  · obtain ⟨floor3, c5, a, hua, ha⟩ := top hu
    have types (v : V) (hv : v ∈ S) :
        G.degree v = 3 ∨ G.degree v = 4 ∨ G.degree v = 5 := by
      have := floor3 v ((G.mem_neighborFinset _ _).mp hv)
      have := cap v
      omega
    have h5 : n 5 = 3 := by rw [count]; exact_mod_cast c5
    have h4 : 0 < n 4 := by
      rw [count]
      have hp : 0 < (S.filter (fun v => G.degree v = 4)).card :=
        card_pos.mpr ⟨a, mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hua, ha⟩⟩
      exact_mod_cast hp
    have h3 : 0 ≤ n 3 := by rw [count]; positivity
    have total : n 3 + n 4 + n 5 = 5 := by
      unfold n
      rw [← sum_add_distrib, ← sum_add_distrib]
      calc
        _ = ∑ _v ∈ S, (1 : ℤ) := by
          refine sum_congr rfl fun v hv => ?_
          rcases types v hv with h | h | h <;> norm_num [f, h]
        _ = 5 := by simp [S, G.card_neighborFinset_eq_degree, hu]
    have decomp : (∑ v ∈ S, ∑ w ∈ S.erase v, q v w) =
        ∑ v ∈ S, ∑ w ∈ S.erase v,
          (f 3 v * f 5 w + f 5 v * f 3 w + f 4 v * f 4 w) := by
      refine sum_congr rfl fun v hv => sum_congr rfl fun w hw => ?_
      rcases types v hv with h | h | h <;>
        rcases types w (mem_of_mem_erase hw) with h' | h' | h' <;>
        norm_num [q, f, hu, h, h']
    have extra : (∑ v ∈ S, if G.degree u = 5 ∧ G.degree v = 4 then (1:ℤ) else 0) = n 4 := by
      simp [n, f, hu]
    rw [decomp, extra, if_pos hu]
    simp only [sum_add_distrib, pairs]
    rcases (show n 4 = 1 ∨ n 4 = 2 by omega) with h | h <;>
      norm_num [h, h5] <;> omega
  simp only [hu, false_and, if_false, sum_const_zero, mul_zero, add_zero]
  by_cases hu' : G.degree u = 4
  · have decomp : (∑ v ∈ S, ∑ w ∈ S.erase v, q v w) =
        ∑ v ∈ S, ∑ w ∈ S.erase v, f 5 v * f 5 w := by
      refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
      have hv := cap v
      have hw := cap w
      by_cases h : G.degree v = 5
      · by_cases h' : G.degree w = 5
        · norm_num [q, f, hu', h, h']
        · unfold q
          rw [if_neg (by omega)]
          simp [f, h']
      · unfold q
        rw [if_neg (by omega)]
        simp [f, h]
    rw [decomp, pairs, if_pos rfl, if_pos hu']
    change n 5 * n 5 - n 5 = ((S.filter (fun v => G.degree v = 5)).card : ℤ) *
      (((S.filter (fun v => G.degree v = 5)).card : ℤ) - 1)
    rw [← count]
    ring
  rw [if_neg hu']
  refine sum_eq_zero fun v _ => sum_eq_zero fun w _ => ?_
  have := cap u
  have := cap v
  have := cap w
  exact if_neg (by omega)

private lemma global_count {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cap : ∀ v, G.degree v ≤ 5)
    (top : ∀ u, G.degree u = 5 →
      (∀ v, G.Adj u v → 3 ≤ G.degree v) ∧
      ((G.neighborFinset u).filter (fun v => G.degree v = 5)).card = 3 ∧
      ∃ v, G.Adj u v ∧ G.degree v = 4) :
    2 * ((univ.filter (fun e : G.lineGraph.edgeSet => G.lineGraph.lineGraph.degree e = 12)).card : ℤ) +
    4 * ((univ.filter (fun e : G.edgeSet => G.lineGraph.degree e = 7)).card : ℤ) =
    ∑ u, if G.degree u = 5 then (10:ℤ) else if G.degree u = 4 then
      let p : ℤ := ((G.neighborFinset u).filter (fun v => G.degree v = 5)).card
      p * (p-1)
    else 0 := by
  have seven : ((univ.filter (fun e : G.edgeSet => G.lineGraph.degree e = 7)).card : ℤ) =
      ∑ u, ∑ v ∈ G.neighborFinset u, if G.degree u = 5 ∧ G.degree v = 4 then (1:ℤ) else 0 := by
    calc
      _ = ∑ e : G.edgeSet, if G.lineGraph.degree e = 7 then (1:ℤ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = _ := by
        apply edgeSum G
        intro u v huv
        have hu := cap u
        have hv := cap v
        have hd := lineDeg G huv
        split_ifs <;> omega
  rw [wedge G, seven, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => wedge_value G cap u (top u)

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (e : V)
  (he : G.degree e = 4) (ho : ∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3)
  (ha : ∀ x, G.Adj e x → G.degree x = 3)

include he ho ha in
private lemma five_iff {u v} (h : G.Adj u v) :
    G.lineGraph.degree ⟨s(u,v),h⟩ = 5 ↔ u = e ∨ v = e := by
  have d := lineDeg G h
  by_cases a : u = e
  · subst u; have := ha v h; simp only [eq_self, true_or,iff_true]; omega
  by_cases b : v = e
  · subst v; have := ha u h.symm; simp only [eq_self, or_true,iff_true]; omega
  have := ho u a
  have := ho v b
  simp only [a,b,or_self,iff_false]
  omega

include he ho ha in
private lemma five_count {u v} (h : G.Adj u v) :
    (((G.lineGraph.neighborFinset ⟨s(u,v),h⟩).filter
        (fun w => G.lineGraph.degree w = 5)).card : ℤ) =
      (if u = e then 3 else if v = e then 0 else if G.Adj e u then 1 else 0) +
      (if v = e then 3 else if u = e then 0 else if G.Adj e v then 1 else 0) := by
  let f : G.edgeSet → ℤ := fun w => if G.lineGraph.degree w = 5 then 1 else 0
  have one {x y} (a : G.Adj x y) :
      (∑ w ∈ (G.neighborFinset x).erase y,
        if g : G.Adj x w then f ⟨s(x,w),g⟩ else 0) =
      if x = e then 3 else if y = e then 0 else if G.Adj e x then 1 else 0 := by
    trans ∑ w ∈ (G.neighborFinset x).erase y, if x = e ∨ w = e then (1:ℤ) else 0
    · refine sum_congr rfl fun w hw => ?_
      have g := (G.mem_neighborFinset _ _).mp (mem_of_mem_erase hw)
      rw [dif_pos g]
      simp only [f, five_iff G e he ho ha g]
    by_cases b : x = e
    · subst x
      have hy := (G.mem_neighborFinset e y).mpr a
      simp [card_erase_of_mem hy,G.card_neighborFinset_eq_degree,he]
    rw [if_neg b]
    simp only [b, false_or, sum_ite_eq', mem_erase, mem_neighborFinset]
    by_cases c : y = e
    · subst y; simp
    · rw [if_neg c]
      simp [Ne.symm c, adj_comm]
  have hl := lineGraph_neighborFinset_sum G h f
  rw [one h,one h.symm] at hl
  simpa only [f, Finset.sum_boole] using hl

include he ho ha in
private lemma local_data (hc : ∀ x, G.Adj e x → ∃ y, G.Adj x y ∧ G.degree y = 3) :
    (∀ u, G.lineGraph.degree u ≤ 5) ∧
    (∀ u, G.lineGraph.degree u = 5 →
      (∀ v, G.lineGraph.Adj u v → 3 ≤ G.lineGraph.degree v) ∧
      ((G.lineGraph.neighborFinset u).filter (fun v => G.lineGraph.degree v = 5)).card = 3 ∧
      ∃ v, G.lineGraph.Adj u v ∧ G.lineGraph.degree v = 4) := by
  constructor
  · rintro ⟨⟨u,v⟩,a⟩
    change G.Adj u v at a
    change G.lineGraph.degree ⟨s(u,v),a⟩ ≤ _
    have := lineDeg G a
    by_cases b : u = e
    · subst u; have := ha v a; omega
    by_cases c : v = e
    · subst v; have := ha u a.symm; omega
    have := ho u b
    have := ho v c
    omega
  intro p hp
  have rep : ∃ x, ∃ a : G.Adj e x, p = (⟨s(e,x),a⟩ : G.edgeSet) := by
    obtain ⟨⟨u,v⟩,a⟩ := p
    change G.Adj u v at a
    rcases (five_iff G e he ho ha a).mp hp with rfl|rfl
    · exact ⟨_,a,rfl⟩
    · exact ⟨_,a.symm,Subtype.ext Sym2.eq_swap⟩
  obtain ⟨x,ax,rfl⟩ := rep
  have dx := ha x ax
  refine ⟨?_,?_,?_⟩
  · rintro ⟨⟨u,v⟩,a⟩ h
    change G.Adj u v at a
    have low (w) : 2 ≤ G.degree w := by
      by_cases b : w = e
      · rw [b,he]; decide
      have := ho w b
      omega
    have := low u
    have := low v
    have := lineDeg G a
    change 3 ≤ G.lineGraph.degree ⟨s(u,v),a⟩
    obtain ⟨_,w,hw,hw'⟩ := lineGraph_adj_iff_exists.mp h
    have h₁ : w = e ∨ w = x := Sym2.mem_iff.mp hw
    have h₂ : w = u ∨ w = v := Sym2.mem_iff.mp hw'
    have dw : 3 ≤ G.degree w := by rcases h₁ with b|b <;> rw [b] <;> omega
    rcases h₂ with b|b <;> rw [b] at dw <;> omega
  · have t := five_count G e he ho ha ax
    simp [ax.ne.symm] at t
    exact_mod_cast t
  · obtain ⟨y,ay,dy⟩ := hc x ax
    have ne : e ≠ y := by rintro rfl; omega
    have h := rayLink ax.symm ay ne
    rw [show (⟨s(e,x),ax⟩ : G.edgeSet) = ⟨s(x,e),ax.symm⟩ from Subtype.ext Sym2.eq_swap]
    exact ⟨_,h,by have := lineDeg G ay; omega⟩

-- With c7 counting degree seven in L²(G) and c12 counting degree
-- twelve in L³(G), we obtain c12 + 2 c7 = 20 + |E(G[N(e)])|.
-- Count ordered wedges so both sides are doubled. A degree-five
-- center contributes 10 after correction. A degree-four center with
-- p maximum neighbors contributes p(p-1), detecting a shared neighbor.
include he ho ha in
private lemma collision_identity (hc : ∀ x, G.Adj e x → ∃ y, G.Adj x y ∧ G.degree y = 3) :
    2 * ((univ.filter (fun w : G.lineGraph.lineGraph.edgeSet => G.lineGraph.lineGraph.lineGraph.degree w = 12)).card : ℤ) +
    4 * ((univ.filter (fun w : G.lineGraph.edgeSet => G.lineGraph.lineGraph.degree w = 7)).card : ℤ) =
    40 + ∑ x ∈ G.neighborFinset e, ∑ y ∈ G.neighborFinset x, if G.Adj e y then (1:ℤ) else 0 := by
  obtain ⟨cap,top⟩ := local_data G e he ho ha hc
  rw [global_count G.lineGraph cap top]
  let f (u v : V) : ℤ := (if u = e then 10 else 0) +
    (if G.Adj e u then if G.Adj e v then 1 else 0 else 0)
  let g (w : G.edgeSet) : ℤ :=
    if G.lineGraph.degree w = 5 then 10 else if G.lineGraph.degree w = 4 then
      let p : ℤ := ((G.lineGraph.neighborFinset w).filter (fun v => G.lineGraph.degree v = 5)).card
      p * (p-1)
    else 0
  have split_edge : ∀ u v (h : G.Adj u v), g ⟨s(u,v),h⟩ = f u v + f v u := by
    intro u v h
    unfold g f
    have dh := five_iff G e he ho ha h
    by_cases b : u = e
    · subst u
      rw [if_pos (dh.mpr (.inl rfl))]
      simp [h.ne.symm]
    by_cases c : v = e
    · subst v
      rw [if_pos (dh.mpr (.inr rfl))]
      simp [h.ne]
    have d := five_count G e he ho ha h
    rw [if_neg (mt dh.mp (not_or.mpr ⟨b,c⟩))]
    by_cases a : G.Adj e u <;> by_cases t : G.Adj e v
    · have d4 : G.lineGraph.degree ⟨s(u,v),h⟩ = 4 := by
        have := lineDeg G h
        have := ha u a
        have := ha v t
        omega
      norm_num [d4,b,c,a,t] at d ⊢
      rw [d]
      norm_num
    all_goals
      rw [d]
      norm_num [b,c,a,t]
  change ∑ w, g w = _
  rw [edgeSum G g f split_edge]
  unfold f
  simp only [sum_add_distrib, Finset.sum_ite_irrel, sum_const_zero]
  congr 1
  · simp [sum_const,card_neighborFinset_eq_degree,he]
  · rw [← sum_filter]
    have a : univ.filter (fun u => G.Adj e u) = G.neighborFinset e := by ext; simp
    rw [a]
end

private lemma beyond {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (h : G.Adj u v) (hwv : G.Adj w v) (hg : G.IsTree)
    (hu : G.degree u = 4) (hw : G.degree w = 3)
    (pair : G.neighborFinset v = {u,w})
    (leaf : ∀ a, G.Adj u a → a ≠ v → G.degree a = 1)
    (hn : 8 < Fintype.card V) :
    ∃ a, G.Adj w a ∧ a ≠ v ∧ G.degree a ≠ 1 := by
  by_contra hstop
  have leaf' (a) (ha : G.Adj w a) (hne : a ≠ v) : G.degree a = 1 := by
    by_contra hx
    exact hstop ⟨a, ha, hne, hx⟩
  have unique {a b c} (hab : G.Adj a b) (hca : G.Adj c a)
      (hd : G.degree a = 1) : b = c := by
    have hs : {c} = G.neighborFinset a := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr hca.symm)
      · rw [G.card_neighborFinset_eq_degree, hd, card_singleton]
    have hb := (G.mem_neighborFinset _ _).mpr hab
    rwa [← hs, mem_singleton] at hb
  let S := ({u,w} : Finset V) ∪ (G.neighborFinset u ∪ G.neighborFinset w)
  have us : u ∈ S := mem_union_left _ (mem_insert_self _ _)
  have ws : w ∈ S := mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
  have vs (b) (hb : G.Adj v b) : b ∈ S := by
    have hm := (G.mem_neighborFinset _ _).mpr hb
    rw [pair, mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact us
    · exact ws
  have step (a b : V) (ha : a ∈ S) (hab : G.Adj a b) : b ∈ S := by
    by_cases hav : a = v
    · exact vs b (hav ▸ hab)
    simp only [S, mem_union, mem_insert, mem_singleton, G.mem_neighborFinset] at ha
    rcases ha with hau | haw
    · rcases hau with e | e
      · rw [e] at hab
        exact mem_union_right _ (mem_union_left _ ((G.mem_neighborFinset _ _).mpr hab))
      · rw [e] at hab
        exact mem_union_right _ (mem_union_right _ ((G.mem_neighborFinset _ _).mpr hab))
    · rcases haw with hau | haw
      · rw [unique hab hau (leaf a hau hav)]
        exact us
      · rw [unique hab haw (leaf' a haw hav)]
        exact ws
  have hsub : (univ : Finset V) ⊆ S :=
    fun a _ => propagate G hg.connected (fun x => x ∈ S) u us step a
  have hu' := Finset.card_le_card hsub
  rw [card_univ] at hu'
  have his : 0 < (G.neighborFinset u ∩ G.neighborFinset w).card :=
    card_pos.mpr ⟨v, mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,
      (G.mem_neighborFinset _ _).mpr hwv⟩⟩
  have hcap := card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset w)
  rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, hu, hw] at hcap
  have huw : u ≠ w := by intro e; rw [e, hw] at hu; contradiction
  have hsz : S.card ≤ 2 + (G.neighborFinset u ∪ G.neighborFinset w).card := by
    have hc := Finset.card_union_le ({u,w} : Finset V) (G.neighborFinset u ∪ G.neighborFinset w)
    rw [card_pair huw] at hc
    exact hc
  omega

private lemma rooted {V : Type} [Fintype V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (h : G.Adj u v) (hg : G.IsTree)
    (hu : G.degree u = 4) (hv : G.degree v = 2)
    (he : G.lineGraph.degree ⟨s(u,v),h⟩ = 4)
    (ho : ∀ x, x ≠ (⟨s(u,v),h⟩ : G.edgeSet) → G.lineGraph.degree x = 2 ∨ G.lineGraph.degree x = 3)
    (ha : ∀ x, G.lineGraph.Adj ⟨s(u,v),h⟩ x → G.lineGraph.degree x = 3)
    (hn : 8 < Fintype.card V) :
    (∃ x, G.lineGraph.Adj ⟨s(u,v),h⟩ x ∧
      ∀ y, G.lineGraph.Adj x y → ¬ G.lineGraph.Adj ⟨s(u,v),h⟩ y) ∧
    ∀ x, G.lineGraph.Adj ⟨s(u,v),h⟩ x →
      ∃ y z, G.lineGraph.Adj x y ∧ G.lineGraph.Adj x z ∧ G.lineGraph.Adj y z ∧
        y ≠ (⟨s(u,v),h⟩ : G.edgeSet) ∧ z ≠ (⟨s(u,v),h⟩ : G.edgeSet) ∧
        G.lineGraph.degree y = 3 := by
  have hvu := (G.mem_neighborFinset v u).mpr h.symm
  have hv' : 0 < ((G.neighborFinset v).erase u).card := by
    rw [card_erase_of_mem hvu, G.card_neighborFinset_eq_degree, hv]
    decide
  obtain ⟨w, hw'⟩ := card_pos.mp hv'
  obtain ⟨hwu, hwmem⟩ := mem_erase.mp hw'
  have hvw := (G.mem_neighborFinset _ _).mp hwmem
  have pair : G.neighborFinset v = {u,w} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro a ha'
      rcases mem_insert.mp ha' with rfl | ha'
      · exact hvu
      · rwa [mem_singleton.mp ha']
    · rw [G.card_neighborFinset_eq_degree, hv, card_pair hwu.symm]
  have swap : (⟨s(u,v),h⟩ : G.edgeSet) = ⟨s(v,u),h.symm⟩ :=
    Subtype.ext Sym2.eq_swap
  have adj : G.lineGraph.Adj ⟨s(u,v),h⟩ ⟨s(v,w),hvw⟩ := by
    rw [swap]
    exact rayLink h.symm hvw hwu.symm
  have hw : G.degree w = 3 := by
    have := lineDeg G hvw
    have := ha _ adj
    omega
  have leaf (a : V) (hua : G.Adj u a) (hav : a ≠ v) : G.degree a = 1 := by
    have := lineDeg G hua
    have := ha _ (rayLink h hua hav.symm)
    omega
  have classify (x : G.edgeSet) (hx : G.lineGraph.Adj ⟨s(u,v),h⟩ x) :
      (∃ a, ∃ hua : G.Adj u a, a ≠ v ∧ x = ⟨s(u,a),hua⟩) ∨ x = ⟨s(v,w),hvw⟩ := by
    obtain ⟨hne, b, hb, hb'⟩ := lineGraph_adj_iff_exists.mp hx
    rcases x with ⟨e, he'⟩
    rcases Sym2.mem_iff.mp hb with hu' | hv'
    · rw [hu'] at hb'
      obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hb'
      refine Or.inl ⟨a, he', ?_, rfl⟩
      intro e
      subst a
      exact hne rfl
    · rw [hv'] at hb'
      obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hb'
      have hm := (G.mem_neighborFinset v a).mpr he'
      rw [pair, mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact (hne swap).elim
      · exact Or.inr rfl
  constructor
  · refine ⟨⟨s(v,w),hvw⟩, adj, ?_⟩
    intro y hy hey
    rcases classify y hey with ⟨a, hua, hav, rfl⟩ | rfl
    · have haw : a ≠ w := by
        have h1 := leaf a hua hav
        intro e
        rw [e, hw] at h1
        contradiction
      obtain ⟨_, b, hb, hb'⟩ := lineGraph_adj_iff_exists.mp hy
      rcases Sym2.mem_iff.mp hb with eb | eb <;>
        rcases Sym2.mem_iff.mp hb' with eb' | eb'
      · exact h.ne (eb'.symm.trans eb)
      · exact hav (eb'.symm.trans eb)
      · exact hwu (eb.symm.trans eb')
      · exact haw (eb'.symm.trans eb)
    · exact hy.ne rfl
  intro x hx
  have distinct (a : G.edgeSet) (hd : G.lineGraph.degree a = 3) :
      a ≠ (⟨s(u,v),h⟩ : G.edgeSet) := by
    intro e
    rw [e, he] at hd
    contradiction
  rcases classify x hx with ⟨a, hua, hav, rfl⟩ | rfl
  · let S := ((G.neighborFinset u).erase v).erase a
    have ha' : a ∈ (G.neighborFinset u).erase v :=
      mem_erase.mpr ⟨hav, (G.mem_neighborFinset _ _).mpr hua⟩
    have hsz : 1 < S.card := by
      unfold S
      rw [card_erase_of_mem ha', card_erase_of_mem ((G.mem_neighborFinset _ _).mpr h),
        G.card_neighborFinset_eq_degree, hu]
      decide
    obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp hsz
    obtain ⟨hba, hb'⟩ := mem_erase.mp hb
    obtain ⟨hbv, hb''⟩ := mem_erase.mp hb'
    obtain ⟨hca, hc'⟩ := mem_erase.mp hc
    obtain ⟨hcv, hc''⟩ := mem_erase.mp hc'
    have hub := (G.mem_neighborFinset _ _).mp hb''
    have huc := (G.mem_neighborFinset _ _).mp hc''
    have db := ha _ (rayLink h hub hbv.symm)
    have dc := ha _ (rayLink h huc hcv.symm)
    exact ⟨_, _, rayLink hua hub hba.symm, rayLink hua huc hca.symm,
      rayLink hub huc hbc, distinct _ db, distinct _ dc, db⟩
  · obtain ⟨a, hwa, hav, hda⟩ := beyond G h hvw.symm hg hu hw pair leaf hn
    have ha' : a ∈ (G.neighborFinset w).erase v :=
      mem_erase.mpr ⟨hav, (G.mem_neighborFinset _ _).mpr hwa⟩
    have hsz : 0 < (((G.neighborFinset w).erase v).erase a).card := by
      rw [card_erase_of_mem ha', card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hvw.symm),
        G.card_neighborFinset_eq_degree, hw]
      decide
    obtain ⟨b, hb⟩ := card_pos.mp hsz
    obtain ⟨hba, hb'⟩ := mem_erase.mp hb
    obtain ⟨hbv, hb''⟩ := mem_erase.mp hb'
    have hwb := (G.mem_neighborFinset _ _).mp hb''
    have far (c : V) (hc : G.Adj w c) : (⟨s(w,c),hc⟩ : G.edgeSet) ≠ ⟨s(u,v),h⟩ := by
      intro e
      have e' : s(w,c) = s(u,v) := congrArg Subtype.val e
      rcases Sym2.eq_iff.mp e' with eq | eq
      · exact hwu eq.1
      · exact hvw.ne eq.1.symm
    have da : G.lineGraph.degree ⟨s(w,a),hwa⟩ = 3 := by
      have := lineDeg G hwa
      have := ho _ (far a hwa)
      omega
    have flip : (⟨s(v,w),hvw⟩ : G.edgeSet) = ⟨s(w,v),hvw.symm⟩ :=
      Subtype.ext Sym2.eq_swap
    rw [flip]
    exact ⟨_, _, rayLink hvw.symm hwa hav.symm, rayLink hvw.symm hwb hbv.symm,
      rayLink hwa hwb hba.symm, far a hwa, far b hwb, da⟩

private lemma matching {V : Type} [Fintype V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (h : G.Adj u v) (hg : G.IsTree)
    (hu : G.degree u = 3) (hv : G.degree v = 3)
    (ha : ∀ x, G.lineGraph.Adj ⟨s(u,v),h⟩ x → G.lineGraph.degree x = 3) :
    8 < Fintype.card V ∧
    ∀ x, G.lineGraph.Adj ⟨s(u,v),h⟩ x →
      ∃! y, G.lineGraph.Adj ⟨s(u,v),h⟩ y ∧ G.lineGraph.Adj x y := by
  let e : G.edgeSet := ⟨s(u,v),h⟩
  have noTri {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False :=
    hg.dist_ne_of_adj a hbc ((dist_eq_one_iff_adj.mpr hab).trans (dist_eq_one_iff_adj.mpr hac).symm)
  constructor
  · have side {a b : V} (hab : G.Adj a b) (da : G.degree a = 3) (db : G.degree b = 3)
        (he : (⟨s(a,b),hab⟩ : G.edgeSet) = e) :
        ∑ t ∈ G.neighborFinset a, (G.degree t - 1) = 4 := by
      have hm := (G.mem_neighborFinset a b).mpr hab
      have hs : (∑ t ∈ (G.neighborFinset a).erase b, (G.degree t - 1)) =
          ∑ _t ∈ (G.neighborFinset a).erase b, (1 : ℕ) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        obtain ⟨hne,htm⟩ := mem_erase.mp ht
        have hat := (G.mem_neighborFinset a t).mp htm
        have hx := rayLink hab hat hne.symm
        rw [he] at hx
        have hline := ha _ hx
        have hdeg := lineDeg G hat
        omega
      rw [← Finset.sum_erase_add _ (fun t => G.degree t - 1) hm, hs, sum_const,
        nsmul_eq_mul, mul_one, Nat.cast_id, card_erase_of_mem hm, G.card_neighborFinset_eq_degree,
        da, db]
    have hd : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro w hwu hwv
      exact noTri h ((G.mem_neighborFinset u w).mp hwu) ((G.mem_neighborFinset v w).mp hwv)
    have hlow : (∑ t ∈ G.neighborFinset u ∪ G.neighborFinset v, (G.degree t - 1)) ≤
        ∑ t, (G.degree t - 1) := Finset.sum_le_sum_of_subset (subset_univ _)
    rw [Finset.sum_union hd, side h hu hv rfl, side h.symm hv hu (Subtype.ext Sym2.eq_swap)] at hlow
    have hsum : (∑ t, G.degree t) = ∑ t, ((G.degree t - 1) + 1) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      exact (Nat.sub_add_cancel (positive G hg.connected t)).symm
    rw [G.sum_degrees_eq_twice_card_edges, sum_add_distrib, sum_const, nsmul_eq_mul,
      mul_one, Nat.cast_id, card_univ] at hsum
    have hn := hg.card_edgeFinset
    omega
  · intro x hx
    obtain ⟨hne,t,hte,htx⟩ := lineGraph_adj_iff_exists.mp hx
    have dt : G.degree t = 3 := by
      rcases Sym2.mem_iff.mp hte with rfl|rfl
      · exact hu
      · exact hv
    have inc (q : G.edgeSet) (htq : t ∈ q.val) : q.val ∈ G.incidenceFinset t := by
      rw [G.incidenceFinset_eq_filter, mem_filter, mem_edgeFinset]
      exact ⟨q.property,htq⟩
    have hxmem : x.val ∈ (G.incidenceFinset t).erase e.val :=
      mem_erase.mpr ⟨fun eq => hne (Subtype.ext eq.symm),inc x htx⟩
    have hc : (((G.incidenceFinset t).erase e.val).erase x.val).card = 1 := by
      rw [card_erase_of_mem hxmem, card_erase_of_mem (inc e hte), G.card_incidenceFinset_eq_degree, dt]
    obtain ⟨w,hw,hwuniq⟩ := Finset.card_eq_one_iff_existsUnique.mp hc
    rw [mem_erase, mem_erase, G.incidenceFinset_eq_filter, mem_filter, mem_edgeFinset] at hw
    let y : G.edgeSet := ⟨w,hw.2.2.1⟩
    have hey : G.lineGraph.Adj e y := lineGraph_adj_iff_exists.mpr
      ⟨fun eq => hw.2.1 (congrArg Subtype.val eq.symm),t,hte,hw.2.2.2⟩
    have hxy : G.lineGraph.Adj x y := lineGraph_adj_iff_exists.mpr
      ⟨fun eq => hw.1 (congrArg Subtype.val eq.symm),t,htx,hw.2.2.2⟩
    refine ⟨y,⟨hey,hxy⟩,?_⟩
    rintro z ⟨hez,hxz⟩
    apply Subtype.ext
    apply hwuniq
    rw [mem_erase,mem_erase]
    refine ⟨fun eq => hxz.ne (Subtype.ext eq.symm), fun eq => hez.ne (Subtype.ext eq.symm), inc z ?_⟩
    by_contra htz
    have outer (q : G.edgeSet) (htq : t ∈ q.val) (hqz : G.lineGraph.Adj q z) :
        ∃ b, q.val = s(t,b) ∧ G.Adj t b ∧ b ∈ z.val := by
      obtain ⟨b,hb⟩ := Sym2.mem_iff_exists.mp htq
      obtain ⟨_,r,hrq,hrz⟩ := lineGraph_adj_iff_exists.mp hqz
      rw [hb] at hrq
      have hadj : G.Adj t b := G.mem_edgeSet.mp (hb ▸ q.property)
      rcases Sym2.mem_iff.mp hrq with hrt|hrb
      · exact (htz (hrt ▸ hrz)).elim
      · exact ⟨b,hb,hadj,hrb ▸ hrz⟩
    obtain ⟨b,hb,htb,hbz⟩ := outer e hte hez
    obtain ⟨c,hc,htc,hcz⟩ := outer x htx hxz
    have hbc : b ≠ c := by
      rintro rfl
      exact hne (Subtype.ext (hb.trans hc.symm))
    have hz := (Sym2.mem_and_mem_iff hbc).mp ⟨hbz,hcz⟩
    exact noTri htb htc (G.mem_edgeSet.mp (hz ▸ z.property))

private lemma root_count {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (h : G.Adj u v) (hu : G.degree u = 4)
    (he : G.lineGraph.degree ⟨s(u,v),h⟩ = 4)
    (ha : ∀ x, G.lineGraph.Adj ⟨s(u,v),h⟩ x → G.lineGraph.degree x = 3)
    (hi : ∃ x, G.lineGraph.Adj ⟨s(u,v),h⟩ x ∧
      ∀ y, G.lineGraph.Adj x y → ¬ G.lineGraph.Adj ⟨s(u,v),h⟩ y) :
    let e : G.edgeSet := ⟨s(u,v),h⟩
    (∑ x ∈ G.lineGraph.neighborFinset e, ∑ y ∈ G.lineGraph.neighborFinset x,
      if G.lineGraph.Adj e y then (1:ℤ) else 0) = 6 := by
  let e : G.edgeSet := ⟨s(u,v),h⟩
  let f (x : G.edgeSet) := ∑ y ∈ G.lineGraph.neighborFinset x,
    if G.lineGraph.Adj e y then (1:ℤ) else 0
  change ∑ x ∈ G.lineGraph.neighborFinset e, f x = 6
  have two {a b c : G.edgeSet} (hea : G.lineGraph.Adj e a)
      (heb : G.lineGraph.Adj e b) (hec : G.lineGraph.Adj e c)
      (hab : G.lineGraph.Adj a b) (hac : G.lineGraph.Adj a c)
      (hbc : G.lineGraph.Adj b c) : f a = 2 := by
    have hn : G.lineGraph.neighborFinset a = {e,b,c} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro i hi
        rw [G.lineGraph.mem_neighborFinset]
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl|rfl|rfl
        · exact hea.symm
        · exact hab
        · exact hac
      · rw [G.lineGraph.card_neighborFinset_eq_degree, ha a hea,
          card_insert_of_notMem (by simp [heb.ne,hec.ne]), card_pair hbc.ne]
    unfold f
    rw [hn, sum_insert (by simp [heb.ne,hec.ne]), sum_insert (by simpa using hbc.ne), sum_singleton]
    norm_num [heb,hec]
  have ht : 2 < ((G.neighborFinset u).erase v).card := by
    rw [card_erase_of_mem ((G.mem_neighborFinset u v).mpr h), G.card_neighborFinset_eq_degree, hu]
    decide
  obtain ⟨a,b,c,ma,mb,mc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp ht
  have ha' := (G.mem_neighborFinset u a).mp (mem_of_mem_erase ma)
  have hb' := (G.mem_neighborFinset u b).mp (mem_of_mem_erase mb)
  have hc' := (G.mem_neighborFinset u c).mp (mem_of_mem_erase mc)
  let x : G.edgeSet := ⟨s(u,a),ha'⟩
  let y : G.edgeSet := ⟨s(u,b),hb'⟩
  let z : G.edgeSet := ⟨s(u,c),hc'⟩
  have hex : G.lineGraph.Adj e x := rayLink h ha' (mem_erase.mp ma).1.symm
  have hey : G.lineGraph.Adj e y := rayLink h hb' (mem_erase.mp mb).1.symm
  have hez : G.lineGraph.Adj e z := rayLink h hc' (mem_erase.mp mc).1.symm
  have hxy : G.lineGraph.Adj x y := rayLink ha' hb' hab
  have hxz : G.lineGraph.Adj x z := rayLink ha' hc' hac
  have hyz : G.lineGraph.Adj y z := rayLink hb' hc' hbc
  obtain ⟨w,hew,hw⟩ := hi
  have hw0 : f w = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    exact if_neg (hw t ((G.lineGraph.mem_neighborFinset w t).mp ht))
  have hxw : x ≠ w := fun eq => hw y (eq ▸ hxy) hey
  have hyw : y ≠ w := fun eq => hw z (eq ▸ hyz) hez
  have hzw : z ≠ w := fun eq => hw x (eq ▸ hxz.symm) hex
  have hn : G.lineGraph.neighborFinset e = {x,y,z,w} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      rw [G.lineGraph.mem_neighborFinset]
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> assumption
    · rw [G.lineGraph.card_neighborFinset_eq_degree, show G.lineGraph.degree e = 4 from he,
        card_insert_of_notMem (by simp [hxy.ne,hxz.ne,hxw]),
        card_insert_of_notMem (by simp [hyz.ne,hyw]), card_pair hzw]
  rw [hn, sum_insert (by simp [hxy.ne,hxz.ne,hxw]), sum_insert (by simp [hyz.ne,hyw]),
    sum_insert (by simpa using hzw), sum_singleton, two hex hey hez hxy hxz hyz,
    two hey hex hez hxy.symm hyz hxz, two hez hex hey hxz.symm hyz.symm hxy, hw0]
  norm_num

private lemma match_count {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V) (he : G.degree e = 4)
    (hm : ∀ x, G.Adj e x → ∃! y, G.Adj e y ∧ G.Adj x y) :
    (∑ x ∈ G.neighborFinset e, ∑ y ∈ G.neighborFinset x, if G.Adj e y then (1:ℤ) else 0) = 4 := by
  have one : ∀ x ∈ G.neighborFinset e,
      (∑ y ∈ G.neighborFinset x, if G.Adj e y then (1:ℤ) else 0) = 1 := by
    intro x hx
    obtain ⟨y,hy,hyuniq⟩ := hm x ((G.mem_neighborFinset e x).mp hx)
    rw [Finset.sum_eq_single_of_mem y ((G.mem_neighborFinset x y).mpr hy.2), if_pos hy.1]
    exact fun z hz hne => if_neg fun h => hne (hyuniq z ⟨h,(G.mem_neighborFinset x z).mp hz⟩)
  rw [Finset.sum_congr rfl one, sum_const, nsmul_eq_mul, mul_one,
    G.card_neighborFinset_eq_degree, he]
  norm_num

private lemma compare_orders (lead : H1) (tail : H2)
    {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (e : V) (f : W)
    (he : G.degree e = 4) (ho : ∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3)
    (ha : ∀ x, G.Adj e x → G.degree x = 3)
    (hf : J.degree f = 4) (hp : ∀ x, x ≠ f → J.degree x = 2 ∨ J.degree x = 3)
    (hb : ∀ x, J.Adj f x → J.degree x = 3)
    (gt : ∀ x, G.Adj e x →
      ∃ y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ y ≠ e ∧ z ≠ e ∧ G.degree y = 3)
    (jt : ∀ x, J.Adj f x → ∃! y, J.Adj f y ∧ J.Adj x y)
    (six : (∑ x ∈ G.neighborFinset e, ∑ y ∈ G.neighborFinset x, if G.Adj e y then (1:ℤ) else 0) = 6)
    (eq : ∀ k, lineSeq ⟨V,G⟩ k = lineSeq ⟨W,J⟩ k) : False := by
  have hg : ∀ x, G.Adj e x → ∃ y, G.Adj x y ∧ G.degree y = 3 := by
    intro x hx
    obtain ⟨y,_,a,_,_,_,_,d⟩ := gt x hx
    exact ⟨y,a,d⟩
  have hj : ∀ x, J.Adj f x → ∃ y, J.Adj x y ∧ J.degree y = 3 := by
    intro x hx
    obtain ⟨y,⟨a,b⟩,_⟩ := jt x hx
    exact ⟨y,b,hb _ a⟩
  have dG := collision_identity G e he ho ha hg
  have dJ := collision_identity J f hf hp hb hj
  rw [six] at dG
  rw [match_count J f hf jt] at dJ
  have seven := lead V W G J e f he ho ha hf hp hb hg hj eq
  have twelve : ((univ.filter (fun w : J.lineGraph.lineGraph.edgeSet => J.lineGraph.lineGraph.lineGraph.degree w = 12)).card : ℤ) <
      ((univ.filter (fun w : G.lineGraph.lineGraph.edgeSet => G.lineGraph.lineGraph.lineGraph.degree w = 12)).card : ℤ) := by omega
  obtain ⟨N,hN⟩ := tail V W G J e f he ho ha hf hp hb gt jt seven twelve
  exact (ne_of_lt (hN N le_rfl)) (eq N).symm

theorem main : H1 → H2 → OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1.H3 := by
  intro lead tail V W _ _ _ _ G J _ _ u v p q h l hg hj hu hv hq hp e f he ho _ hf hr _ ha hb
  by_contra hn
  have eq : ∀ k, lineSeq ⟨V,G⟩ k = lineSeq ⟨W,J⟩ k :=
    fun k => Classical.byContradiction fun hne => hn ⟨k,hne⟩
  obtain ⟨large,pairs⟩ := matching J p q l hj hq hp hb
  have same : Fintype.card V = Fintype.card W := by
    simpa only [Nat.card_eq_fintype_card] using (show Nat.card V = Nat.card W from eq 0)
  obtain ⟨isolated,tri⟩ := rooted G u v h hg hu hv he ho ha (same.symm ▸ large)
  have six := root_count G u v h hu he ha isolated
  exact compare_orders lead tail G.lineGraph J.lineGraph e f he ho ha hf hr hb tri pairs six
    (fun k => eq (k+1))

end OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1
