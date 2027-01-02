import OMAReductions.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1

-- Reduction opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H3.R1 of step opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H3
-- Credit: @JasonZhu314

namespace OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H3_R1

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction SimpleGraph Finset
open scoped Classical

-- Write E for the sum of squared degree jumps over directed edges, W
-- for the same sum weighted by the sum of the two endpoint degrees.
-- E(LG) + 6 W(G) differs from 16 times the fourth degree moment by
-- a combination of line orders. Its first possible discrepancy is 384.
-- The two costs p and 6z-p are common once the cubic moment is fixed.
-- A discrepancy above degree six costs at least (120,156). If only
-- degrees five and six differ in the tail, the fourth factorial moment
-- forces a trade of five for one, costing at least (120,90).
def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W]
    (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj],
    G.IsTree → J.IsTree →
    (∀ k, lineSeq ⟨V,G⟩ k = lineSeq ⟨W,J⟩ k) →
    let n := lineSeq ⟨V,G⟩
    let S := 2 * (n 1 : ℤ) - n 0
    let Q := 2 * (n 2 : ℤ) - S
    let R := 2 * (n 3 : ℤ) + S
    0 < S^3 - 3*S*Q + 2*R - 2*S^2 + 2*Q →
    ∀ a : ℝ, 0 < a →
    (∃ N : ℕ, ∀ k ≥ N,
      let X := lineStep^[k] ⟨V,G⟩
      let Y := lineStep^[k] ⟨W,J⟩
      (∀ v : X.1, (Nat.card (X.2.neighborSet v) : ℝ) ≤ 2 + 2^k*a) ∧
      (∃ v : X.1, (Nat.card (X.2.neighborSet v) : ℝ) = 2 + 2^k*a) ∧
      (∀ w : Y.1, (Nat.card (Y.2.neighborSet w) : ℝ) ≤ 2 + 2^k*a) ∧
      (∃ w : Y.1, (Nat.card (Y.2.neighborSet w) : ℝ) = 2 + 2^k*a)) →
    let z := (n 3 : ℤ) - 4 * n 2 + 3 * n 1
    7 ≤ z →
    (∑ u, ∑ v ∈ G.neighborFinset u, ((G.degree u : ℤ) - G.degree v)^2) =
      (∑ u, ∑ v ∈ J.neighborFinset u, ((J.degree u : ℤ) - J.degree v)^2) →
    (∑ u, (G.degree u : ℤ)^3) = (∑ v, (J.degree v : ℤ)^3) →
    let p := (∑ u, ((G.degree u : ℤ)-1)*((G.degree u : ℤ)-2)*((G.degree u : ℤ)-3))
    24 ≤ p → 18 ≤ 6*z-p →
    |((∑ e, ∑ t ∈ G.lineGraph.neighborFinset e,
        ((G.lineGraph.degree e : ℤ) - G.lineGraph.degree t)^2) +
       6 * (∑ u, ∑ v ∈ G.neighborFinset u,
         ((G.degree u : ℤ) + G.degree v) * ((G.degree u : ℤ) - G.degree v)^2)) -
     ((∑ e, ∑ t ∈ J.lineGraph.neighborFinset e,
        ((J.lineGraph.degree e : ℤ) - J.lineGraph.degree t)^2) +
       6 * (∑ u, ∑ v ∈ J.neighborFinset u,
         ((J.degree u : ℤ) + J.degree v) * ((J.degree u : ℤ) - J.degree v)^2))| < 384

def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W]
    (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj],
    G.IsTree → J.IsTree →
    (∀ k, lineSeq ⟨V,G⟩ k = lineSeq ⟨W,J⟩ k) →
    let n := lineSeq ⟨V,G⟩
    let S := 2 * (n 1 : ℤ) - n 0
    let Q := 2 * (n 2 : ℤ) - S
    let R := 2 * (n 3 : ℤ) + S
    0 < S^3 - 3*S*Q + 2*R - 2*S^2 + 2*Q →
    ∀ a : ℝ, 0 < a →
    (∃ N : ℕ, ∀ k ≥ N,
      let X := lineStep^[k] ⟨V,G⟩
      let Y := lineStep^[k] ⟨W,J⟩
      (∀ v : X.1, (Nat.card (X.2.neighborSet v) : ℝ) ≤ 2 + 2^k*a) ∧
      (∃ v : X.1, (Nat.card (X.2.neighborSet v) : ℝ) = 2 + 2^k*a) ∧
      (∀ w : Y.1, (Nat.card (Y.2.neighborSet w) : ℝ) ≤ 2 + 2^k*a) ∧
      (∃ w : Y.1, (Nat.card (Y.2.neighborSet w) : ℝ) = 2 + 2^k*a)) →
    let z := (n 3 : ℤ) - 4 * n 2 + 3 * n 1
    7 ≤ z →
    (∑ u, ∑ v ∈ G.neighborFinset u, ((G.degree u : ℤ) - G.degree v)^2) =
      (∑ u, ∑ v ∈ J.neighborFinset u, ((J.degree u : ℤ) - J.degree v)^2) →
    (∑ u, (G.degree u : ℤ)^3) = (∑ v, (J.degree v : ℤ)^3) →
    (∑ u, (G.degree u : ℤ)^4) = (∑ v, (J.degree v : ℤ)^4) →
    let p := (∑ u, ((G.degree u : ℤ)-1)*((G.degree u : ℤ)-2)*((G.degree u : ℤ)-3))
    120 ≤ p → 90 ≤ 6*z-p →
    ∀ d : ℕ, 6 ≤ d →
      ((d:ℤ)-1)*((d:ℤ)-2)*((d:ℤ)-3) ≤ p →
      ((d:ℤ)-3)*((d:ℤ)-4)*(2*(d:ℤ)-1) ≤ 6*z-p →
      (univ.filter fun v => G.degree v = d).card =
      (univ.filter fun w => J.degree w = d).card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.lean
-- Credit: @JasonZhu314. Reuse the parent counting and charge lemmas
-- and separate its charge into two nonnegative parts below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.lean
-- Credit: @JasonZhu314 for the previous reduction, with the incidence identities below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-grahams-conjecture-on-tree-reconstruction.R2.lean
-- Credit: @Deldor14. The following private counting lemmas from the
-- parent reduction convert the first three orders to degree moments.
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

omit [DecidableEq V] in
private theorem handshake :
    (∑ u, (G.degree u : ℤ)) = 2 * (Nat.card G.edgeSet : ℤ) := by
  rw [Nat.card_eq_fintype_card,card_edgeSet]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private theorem two :
    2 * (Nat.card G.lineGraph.edgeSet : ℤ) =
      ∑ u, (G.degree u : ℤ) * (G.degree u - 1 : ℤ) := by
  rw [← handshake G.lineGraph]
  rw [edgeSum G _ (fun u _ => (G.degree u : ℤ)-1) (fun _ _ h => lineDeg G h)]
  simp only [sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul]


private theorem square_sum :
    (∑ v, (G.degree v : ℤ)^2) =
    2 * (lineSeq ⟨V,G⟩ 2 : ℤ) + 2 * (lineSeq ⟨V,G⟩ 1 : ℤ) := by
  change _ = 2 * (Nat.card G.lineGraph.edgeSet : ℤ) + 2 * Nat.card G.edgeSet
  rw [two G, ← handshake G, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  ring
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

section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem costs :
    ∑ e, ((G.lineGraph.degree e : ℤ)-2)*(G.lineGraph.degree e - 3 : ℤ) =
    2*((lineSeq ⟨V,G⟩ 3 : ℤ)-4*lineSeq ⟨V,G⟩ 2 + 3*lineSeq ⟨V,G⟩ 1) := by
  have h := square_sum G.lineGraph
  change (∑ e, (G.lineGraph.degree e : ℤ)^2) =
    2*(lineSeq ⟨V,G⟩ 3 : ℤ) + 2*lineSeq ⟨V,G⟩ 2 at h
  have a := handshake G.lineGraph
  change _ = 2*(lineSeq ⟨V,G⟩ 2 : ℤ) at a
  have c : (∑ _ : G.edgeSet, (1:ℤ)) = lineSeq ⟨V,G⟩ 1 := by
    change _ = (Nat.card G.edgeSet : ℤ)
    simp [Nat.card_eq_fintype_card]
  calc
    _ = (∑ e, (G.lineGraph.degree e : ℤ)^2) - 5 * (∑ e, (G.lineGraph.degree e : ℤ)) +
        6 * (∑ _ : G.edgeSet, (1:ℤ)) := by
      rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      ring
    _ = _ := by rw [h,a,c]; ring

private theorem jumps :
    (∑ u, ∑ v ∈ G.neighborFinset u, ((G.degree u : ℤ) - G.degree v)^2) =
    4 * (∑ v, (G.degree v : ℤ)^3) -
      (4*(lineSeq ⟨V,G⟩ 3 : ℤ) + 20*lineSeq ⟨V,G⟩ 2 + 8*lineSeq ⟨V,G⟩ 1) := by
  have h := square_sum G.lineGraph
  change (∑ e, (G.lineGraph.degree e : ℤ)^2) =
    2*(lineSeq ⟨V,G⟩ 3 : ℤ) + 2*lineSeq ⟨V,G⟩ 2 at h
  have a := handshake G.lineGraph
  change _ = 2*(lineSeq ⟨V,G⟩ 2 : ℤ) at a
  have c : (∑ _ : G.edgeSet, (1:ℤ)) = lineSeq ⟨V,G⟩ 1 := by
    change _ = (Nat.card G.edgeSet : ℤ)
    simp [Nat.card_eq_fintype_card]
  have e := edgeSum G (fun e => 2*((G.lineGraph.degree e : ℤ)+2)^2)
    (fun u v => 4*(G.degree u : ℤ)^2 - ((G.degree u : ℤ)-G.degree v)^2)
    (by intro u v ha; rw [lineDeg G ha]; ring)
  have t : (∑ e, 2*((G.lineGraph.degree e : ℤ)+2)^2) =
      2 * (∑ e, (G.lineGraph.degree e : ℤ)^2) + 8 * (∑ e, (G.lineGraph.degree e : ℤ)) +
      8 * (∑ _ : G.edgeSet, (1:ℤ)) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    ring
  rw [t,h,a,c] at e
  simp only [sum_sub_distrib,sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul] at e
  have t' : (∑ u, (G.degree u : ℤ) * (4 * (G.degree u : ℤ)^2)) =
      4 * (∑ u, (G.degree u : ℤ)^3) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    ring
  rw [t'] at e
  linarith only [e]

private theorem quartic :
    ((∑ e, ∑ t ∈ G.lineGraph.neighborFinset e,
        ((G.lineGraph.degree e : ℤ) - G.lineGraph.degree t)^2) +
       6 * (∑ u, ∑ v ∈ G.neighborFinset u,
         ((G.degree u : ℤ) + G.degree v) * ((G.degree u : ℤ) - G.degree v)^2)) =
    16 * (∑ v, (G.degree v : ℤ)^4) -
      (4*(lineSeq ⟨V,G⟩ 4 : ℤ) + 68*lineSeq ⟨V,G⟩ 3 +
       152*lineSeq ⟨V,G⟩ 2 + 32*lineSeq ⟨V,G⟩ 1) := by
  have h := square_sum G.lineGraph
  change (∑ e, (G.lineGraph.degree e : ℤ)^2) =
    2*(lineSeq ⟨V,G⟩ 3 : ℤ) + 2*lineSeq ⟨V,G⟩ 2 at h
  have a := handshake G.lineGraph
  change _ = 2*(lineSeq ⟨V,G⟩ 2 : ℤ) at a
  have c : (∑ _ : G.edgeSet, (1:ℤ)) = lineSeq ⟨V,G⟩ 1 := by
    change _ = (Nat.card G.edgeSet : ℤ)
    simp [Nat.card_eq_fintype_card]
  have j := jumps G.lineGraph
  change _ = 4 * (∑ e, (G.lineGraph.degree e : ℤ)^3) -
      (4*(lineSeq ⟨V,G⟩ 4 : ℤ) + 20*lineSeq ⟨V,G⟩ 3 + 8*lineSeq ⟨V,G⟩ 2) at j
  have e := edgeSum G (fun e => 4*((G.lineGraph.degree e : ℤ)+2)^3)
    (fun u v => 16*(G.degree u : ℤ)^3 -
      6 * (((G.degree u : ℤ) + G.degree v) * ((G.degree u : ℤ)-G.degree v)^2))
    (by intro u v ha; rw [lineDeg G ha]; ring)
  have t : (∑ e, 4*((G.lineGraph.degree e : ℤ)+2)^3) =
      4 * (∑ e, (G.lineGraph.degree e : ℤ)^3) +
      24 * (∑ e, (G.lineGraph.degree e : ℤ)^2) + 48 * (∑ e, (G.lineGraph.degree e : ℤ)) +
      32 * (∑ _ : G.edgeSet, (1:ℤ)) := by
    rw [mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    ring
  rw [t,h,a,c] at e
  simp only [sum_sub_distrib,sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul] at e
  have t' : (∑ u, (G.degree u : ℤ) * (16 * (G.degree u : ℤ)^3)) =
      16 * (∑ u, (G.degree u : ℤ)^4) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    ring
  rw [t'] at e
  rw [j,show 6 * (∑ u, ∑ v ∈ G.neighborFinset u,
          ((G.degree u : ℤ) + G.degree v) * ((G.degree u : ℤ) - G.degree v)^2) =
      (∑ u, ∑ v ∈ G.neighborFinset u,
          6 * (((G.degree u : ℤ) + G.degree v) * ((G.degree u : ℤ) - G.degree v)^2)) by
        simp only [mul_sum]]
  linarith only [e]

-- A tree with an isolated centre in its internal subgraph is a star.
-- Then all its line degrees are the same and the strict inequality vanishes.
private theorem inner [Nontrivial V] (hg : G.IsTree)
    (gap : let n := lineSeq ⟨V,G⟩
           let S := 2*(n 1 : ℤ)-n 0
           let Q := 2*(n 2 : ℤ)-S
           let R := 2*(n 3 : ℤ)+S
           0 < S^3-3*S*Q+2*R-2*S^2+2*Q)
    (v : V) : ∃ w, G.Adj v w ∧ 2 ≤ G.degree w := by
  by_contra! h
  have allv := propagate G hg.connected (fun x => x = v ∨ G.Adj v x) v (.inl rfl) (by
    rintro a b (rfl | ha) hab
    · exact .inr hab
    · have ho : G.degree a = 1 := by
        have := positive G hg.connected a
        have := h a ha
        omega
      obtain ⟨_,_,un⟩ := degree_eq_one_iff_existsUnique_adj.mp ho
      exact .inl ((un b hab).trans (un v ha.symm).symm))
  have hv : ∀ u, u ≠ v → G.degree u = 1 := by
    intro u hu
    have := positive G hg.connected u
    have := h u ((allv u).resolve_left hu)
    omega
  have cn : (∑ u, (G.degree u : ℤ)) = (G.degree v : ℤ) - 1 + Nat.card V := by
    calc
      _ = ∑ u : V, ((if u = v then (G.degree v : ℤ)-1 else 0) + 1) := by
        apply sum_congr rfl
        intro u _
        by_cases e : u = v
        · subst u; simp
        · simp [e,hv u e]
      _ = _ := by simp [sum_add_distrib,Nat.card_eq_fintype_card]
  have tr := (isTree_iff_connected_and_card.mp hg).2
  rw [handshake G] at cn
  have deg : (G.degree v : ℤ) = Nat.card G.edgeSet := by omega
  have sl (e : G.edgeSet) :
      (G.lineGraph.degree e : ℤ) = (Nat.card G.edgeSet : ℤ)-1 := by
    obtain ⟨⟨a,b⟩,ha⟩ := e
    change G.Adj a b at ha
    rw [lineDeg G ha]
    by_cases he : a = v
    · subst a; rw [hv b ha.ne.symm,deg]; norm_num
    · have ho := degree_eq_one_iff_existsUnique_adj.mp (hv a he)
      obtain ⟨_,_,un⟩ := ho
      have hb : b = v := (un b ha).trans (un v ((allv a).resolve_left he).symm).symm
      subst b; rw [hv a he,deg]; norm_num
  have a := handshake G.lineGraph
  have b := two G.lineGraph
  simp only [sl,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at a b
  dsimp only [lineSeq] at gap
  change 0 < (2*(Nat.card G.edgeSet : ℤ)-Nat.card V)^3 -
    3*(2*(Nat.card G.edgeSet : ℤ)-Nat.card V)*
      (2*(Nat.card G.lineGraph.edgeSet : ℤ)-(2*(Nat.card G.edgeSet : ℤ)-Nat.card V)) +
    2*(2*(Nat.card G.lineGraph.lineGraph.edgeSet : ℤ)+(2*(Nat.card G.edgeSet : ℤ)-Nat.card V)) -
    2*(2*(Nat.card G.edgeSet : ℤ)-Nat.card V)^2 +
    2*(2*(Nat.card G.lineGraph.edgeSet : ℤ)-(2*(Nat.card G.edgeSet : ℤ)-Nat.card V)) at gap
  rw [← tr,Nat.cast_add,Nat.cast_one,← a,b] at gap
  ring_nf at gap
  exact (lt_irrefl _) gap
-- Each endpoint of degree d >= 4 gets a base charge per incident edge
-- and a further 2*(d-3) on an edge to another internal vertex.
private theorem alloc (a b : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (if 4 ≤ a then (a-3)*(a-4) + (if 2 ≤ b then 2*(a-3) else 0) else 0) +
    (if 4 ≤ b then (b-3)*(b-4) + (if 2 ≤ a then 2*(b-3) else 0) else 0) ≤
      (a+b-4)*(a+b-5) := by
  by_cases h : 4 ≤ a
  · rw [if_pos h,if_pos (show 2 ≤ a by omega)]
    by_cases k : 4 ≤ b
    · rw [if_pos k,if_pos (show 2 ≤ b by omega)]
      nlinarith [mul_nonneg (show 0 ≤ a-4 by omega) (show 0 ≤ b-4 by omega)]
    · rw [if_neg k]
      have : b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases this with rfl|rfl|rfl <;> norm_num <;> nlinarith
  · rw [if_neg h]
    by_cases k : 4 ≤ b
    · rw [if_pos k]
      have : a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases this with rfl|rfl|rfl <;> norm_num <;> nlinarith
    · rw [if_neg k,zero_add]
      rcases (show a+b ≤ 4 ∨ 5 ≤ a+b by omega) with hl|hl
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)

private theorem budget [Nontrivial V] (hg : G.IsTree)
    (gap : let n := lineSeq ⟨V,G⟩
           let S := 2*(n 1 : ℤ)-n 0
           let Q := 2*(n 2 : ℤ)-S
           let R := 2*(n 3 : ℤ)+S
           0 < S^3-3*S*Q+2*R-2*S^2+2*Q)
    (d : ℕ) (hd : 4 ≤ d) :
    let p := (∑ u, ((G.degree u : ℤ)-1)*((G.degree u : ℤ)-2)*((G.degree u : ℤ)-3))
    let z := (lineSeq ⟨V,G⟩ 3 : ℤ) - 4*lineSeq ⟨V,G⟩ 2 + 3*lineSeq ⟨V,G⟩ 1
    let m := ((univ.filter fun v => G.degree v = d).card : ℤ)
    m * (((d:ℤ)-1)*((d:ℤ)-2)*((d:ℤ)-3)) ≤ p ∧ m * (((d:ℤ)-3)*((d:ℤ)-4)*(2*(d:ℤ)-1)) ≤ 6*z-p := by
  intro p z m
  let f : V → V → ℤ := fun u v =>
    if 4 ≤ (G.degree u : ℤ) then
      ((G.degree u : ℤ)-3)*(G.degree u-4 : ℤ) +
        (if 2 ≤ (G.degree v : ℤ) then 2*(G.degree u-3 : ℤ) else 0)
    else 0
  have nn (u v : V) : 0 ≤ f u v := by
    unfold f
    split
    · exact add_nonneg (mul_nonneg (by omega) (by omega)) (by split <;> omega)
    · exact le_rfl
  have upper : (∑ u, ∑ v ∈ G.neighborFinset u, f u v) ≤
      ∑ e, ((G.lineGraph.degree e : ℤ)-2)*(G.lineGraph.degree e-3 : ℤ) := by
    let b : G.edgeSet → ℤ := fun e =>
      Sym2.lift ⟨fun u v => f u v + f v u,fun u v => add_comm _ _⟩ e.val
    rw [← edgeSum G b f (by intros; rfl)]
    apply sum_le_sum
    rintro ⟨⟨u,v⟩,h⟩ _
    change G.Adj u v at h
    change f u v + f v u ≤ _
    rw [lineDeg G h]
    have hv := positive G hg.connected v
    have hu := positive G hg.connected u
    convert alloc (G.degree u) (G.degree v) (by omega) (by omega) using 1
    ring
  rw [costs G] at upper
  have lo (u : V) (d : ℕ) (hd : 4 ≤ d) (hu : G.degree u = d) :
      (d-3 : ℤ)*((d:ℤ)^2-4*d+2) ≤ ∑ v ∈ G.neighborFinset u, f u v := by
    obtain ⟨w,hw,dw⟩ := inner G hg gap u
    have e : 2*((d:ℤ)-3) ≤ ∑ v ∈ G.neighborFinset u,
        (if 2 ≤ (G.degree v : ℤ) then 2*((d:ℤ)-3) else 0) := by
      have hh : (2:ℤ) ≤ G.degree w := by omega
      apply le_trans (b := if 2 ≤ (G.degree w : ℤ) then 2*((d:ℤ)-3) else 0)
      · rw [if_pos hh]
      · exact single_le_sum (f := fun v => if 2 ≤ (G.degree v : ℤ) then 2*((d:ℤ)-3) else 0)
          (fun v _ => by split <;> omega) ((G.mem_neighborFinset _ _).mpr hw)
    have h4 : (4:ℤ) ≤ d := by omega
    simp only [f,hu,if_pos h4,sum_add_distrib,sum_const,card_neighborFinset_eq_degree,
      nsmul_eq_mul]
    linarith only [e]
  let P : ℕ → ℤ := fun d => ((d:ℤ)-1)*((d:ℤ)-2)*((d:ℤ)-3)
  let A : ℕ → ℤ := fun d => ((d:ℤ)-3)*((d:ℤ)-4)*(2*(d:ℤ)-1)
  have nnP (n : ℕ) (hn : 0 < n) : 0 ≤ P n ∧ 0 ≤ A n := by
    by_cases h : 4 ≤ n
    · dsimp only [P,A]
      constructor <;> exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    · have h' : n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases h' with rfl | rfl | rfl <;> norm_num [P,A]
  let B (u : V) := 3 * (∑ v ∈ G.neighborFinset u, f u v) - P (G.degree u)
  have base (u : V) (k : ℕ) (hk : 4 ≤ k) (hu : G.degree u = k) : A k ≤ B u := by
    dsimp only [A,B,P]
    rw [hu]
    linarith only [lo u k hk hu]
  have nnB (u : V) : 0 ≤ B u := by
    have h := positive G hg.connected u
    by_cases hu : 4 ≤ G.degree u
    · exact (nnP _ h).2.trans (base u _ hu rfl)
    · have h0 : P (G.degree u) = 0 := by
        have h' : G.degree u = 1 ∨ G.degree u = 2 ∨ G.degree u = 3 := by omega
        rcases h' with h' | h' | h' <;> rw [h'] <;> norm_num [P]
      dsimp only [B]
      rw [h0,sub_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun v _ => nn u v)
  let s := univ.filter fun v => G.degree v = d
  constructor
  · calc
      _ = ∑ _ ∈ s, P d := by rw [sum_const,nsmul_eq_mul]
      _ = ∑ u ∈ s, P (G.degree u) := sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2]
      _ ≤ ∑ u, P (G.degree u) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun u _ _ => (nnP _ (positive G hg.connected u)).1)
  · calc
      _ = ∑ _ ∈ s, A d := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ u ∈ s, B u := sum_le_sum fun u hu => base u d hd (mem_filter.mp hu).2
      _ ≤ ∑ u, B u := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ => nnB u)
      _ ≤ 6*z-p := by
        dsimp only [B]
        rw [sum_sub_distrib,← mul_sum]
        change 3 * (∑ u, ∑ v ∈ G.neighborFinset u, f u v) - p ≤ _
        change _ ≤ 2*z at upper
        linarith only [upper]

end

private lemma six (n : ℕ) : (6:ℤ) ∣ (n:ℤ)^3 - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    have e : ∃ a : ℤ, (n:ℤ) = 2*a ∨ (n:ℤ) = 2*a+1 := by
      refine ⟨(n:ℤ)/2,?_⟩
      omega
    obtain ⟨a,ha|ha⟩ := e
    · refine ⟨z+a*((n:ℤ)+1),?_⟩
      push_cast
      rw [ha] at hz ⊢
      ring_nf at hz ⊢
      linarith only [hz]
    · refine ⟨z+(n:ℤ)*(a+1),?_⟩
      push_cast
      rw [ha] at hz ⊢
      ring_nf at hz ⊢
      linarith only [hz]

private lemma divisible (d : ℕ) : (24:ℤ) ∣ ((d:ℤ)-1)*((d:ℤ)-2)*((d:ℤ)-3)*((d:ℤ)-4) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    by_cases h : 2 ≤ d
    · obtain ⟨k,hk⟩ := six (d-2)
      obtain ⟨r,hr⟩ := ih
      refine ⟨r+k,?_⟩
      rw [Nat.cast_sub h] at hk
      push_cast at hk ⊢
      linarith only [hr,hk]
    · have hh : d = 0 ∨ d = 1 := by omega
      rcases hh with rfl | rfl <;> norm_num

private lemma third_expansion {V : Type} [Fintype V] (f : V → ℕ) :
    (∑ u, ((f u : ℤ)-1)*((f u : ℤ)-2)*((f u : ℤ)-3)) =
    (∑ u, (f u : ℤ)^3) - 6*(∑ u, (f u : ℤ)^2) + 11*(∑ u, (f u : ℤ)) -
      6*(∑ _ : V, (1:ℤ)) := by
  rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  ring

private lemma fourth_expansion {V : Type} [Fintype V] (f : V → ℕ) :
    (∑ u, ((f u : ℤ)-1)*((f u : ℤ)-2)*((f u : ℤ)-3)*((f u : ℤ)-4)) =
    (∑ u, (f u : ℤ)^4) - 10*(∑ u, (f u : ℤ)^3) + 35*(∑ u, (f u : ℤ)^2) -
      50*(∑ u, (f u : ℤ)) + 24*(∑ _ : V, (1:ℤ)) := by
  rw [mul_sum,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib,
      ← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  ring

-- Once the higher fibres agree the fourth factorial moment sees
-- only the fifth and sixth fibres, with coefficients 24 and 120.
private lemma trade {V W : Type} [Fintype V] [Fintype W] (f : V → ℕ) (g : W → ℕ)
    (pf : ∀ v, 0 < f v) (pg : ∀ w, 0 < g w)
    (h4 : (∑ u, ((f u : ℤ)-1)*((f u : ℤ)-2)*((f u : ℤ)-3)*((f u : ℤ)-4)) = ∑ u, ((g u : ℤ)-1)*((g u : ℤ)-2)*((g u : ℤ)-3)*((g u : ℤ)-4))
    (hi : ∀ k : ℕ, 7 ≤ k →
      (univ.filter fun v => f v = k).card = (univ.filter fun w => g w = k).card) :
    (((univ.filter fun v => f v = 5).card : ℤ) - (univ.filter fun w => g w = 5).card) +
      5 * (((univ.filter fun v => f v = 6).card : ℤ) - (univ.filter fun w => g w = 6).card) = 0 := by
  classical
  let small : Finset ℕ := {1, 2, 3, 4, 5, 6}
  let s := small ∪ (univ.image f ∪ univ.image g)
  let a : ℕ → ℤ := fun k => ((univ.filter fun v => f v = k).card : ℤ) -
    ((univ.filter fun w => g w = k).card : ℤ)
  have out (k : ℕ) (hk : k ∉ small) : a k = 0 := by
    by_cases hz : k = 0
    · subst k
      have hf : ∀ v, f v ≠ 0 := fun v => (pf v).ne'
      have hg : ∀ w, g w ≠ 0 := fun w => (pg w).ne'
      simp [a, hf, hg]
    · have h : 7 ≤ k := by simp [small] at hk; omega
      simp [a, hi k h]
  have sf : ∀ v ∈ univ, f v ∈ s := fun v hv =>
    mem_union_right _ (mem_union_left _ (mem_image_of_mem f hv))
  have sg : ∀ w ∈ univ, g w ∈ s := fun w hw =>
    mem_union_right _ (mem_union_right _ (mem_image_of_mem g hw))
  have moment (w : ℕ → ℤ) (he : (∑ v, w (f v)) = ∑ u, w (g u)) :
      (∑ k ∈ small, a k * w k) = 0 := by
    calc
      _ = ∑ k ∈ s, a k * w k := sum_subset subset_union_left
        (fun k _ hk => by rw [out k hk, zero_mul])
      _ = 0 := by
        rw [← sum_fiberwise_of_maps_to' (g := f) sf w,
            ← sum_fiberwise_of_maps_to' (g := g) sg w] at he
        simp only [sum_const, nsmul_eq_mul] at he
        simp only [a, sub_mul, sum_sub_distrib, he, sub_self]
  have h := moment (fun d => ((d:ℤ)-1)*((d:ℤ)-2)*((d:ℤ)-3)*((d:ℤ)-4)) h4
  norm_num [small, sum_insert] at h
  change a 5 + 5 * a 6 = 0
  linarith only [h]

private lemma prices {d : ℕ} (hd : 5 ≤ d) :
    24 ≤ ((d:ℤ)-1)*((d:ℤ)-2)*((d:ℤ)-3) ∧ 18 ≤ ((d:ℤ)-3)*((d:ℤ)-4)*(2*(d:ℤ)-1) := by
  constructor
  · apply le_trans (show (24:ℤ) ≤ 4*3*2 by norm_num)
    exact mul_le_mul (mul_le_mul (by omega) (by omega) (by norm_num) (by omega))
      (by omega) (by norm_num) (mul_nonneg (by omega) (by omega))
  · apply le_trans (show (18:ℤ) ≤ 2*1*9 by norm_num)
    exact mul_le_mul (mul_le_mul (by omega) (by omega) (by norm_num) (by omega))
      (by omega) (by norm_num) (mul_nonneg (by omega) (by omega))

private lemma prices7 {d : ℕ} (hd : 7 ≤ d) :
    120 ≤ ((d:ℤ)-1)*((d:ℤ)-2)*((d:ℤ)-3) ∧ 156 ≤ ((d:ℤ)-3)*((d:ℤ)-4)*(2*(d:ℤ)-1) := by
  constructor
  · apply le_trans (show (120:ℤ) ≤ 6*5*4 by norm_num)
    exact mul_le_mul (mul_le_mul (by omega) (by omega) (by norm_num) (by omega))
      (by omega) (by norm_num) (mul_nonneg (by omega) (by omega))
  · apply le_trans (show (156:ℤ) ≤ 4*3*13 by norm_num)
    exact mul_le_mul (mul_le_mul (by omega) (by omega) (by norm_num) (by omega))
      (by omega) (by norm_num) (mul_nonneg (by omega) (by omega))

-- Keep the divisibility calculation independent of graph instances.
private lemma rigidity (x y c m s l n : ℤ)
    (hx : (24:ℤ) ∣ x - 10*m + 35*s - 50*l + 24*n)
    (hy : (24:ℤ) ∣ y - 10*m + 35*s - 50*l + 24*n)
    (h : |(16*x-c)-(16*y-c)| < 384) : x = y := by
  rw [abs_lt] at h
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  omega

private lemma charge {a b : ℕ} {x y p q : ℤ} (h : a ≠ b)
    (hx : 24 ≤ x) (hy : 18 ≤ y)
    (ha : (a:ℤ)*x ≤ p ∧ (a:ℤ)*y ≤ q)
    (hb : (b:ℤ)*x ≤ p ∧ (b:ℤ)*y ≤ q) :
    x ≤ p ∧ y ≤ q := by
  have f (t : ℕ) (ht : 1 ≤ t) (l : (t:ℤ)*x ≤ p ∧ (t:ℤ)*y ≤ q) : x ≤ p ∧ y ≤ q :=
    ⟨(le_mul_of_one_le_left (show 0 ≤ x by omega) (show 1 ≤ (t:ℤ) by omega)).trans l.1,
     (le_mul_of_one_le_left (show 0 ≤ y by omega) (show 1 ≤ (t:ℤ) by omega)).trans l.2⟩
  rcases (show 1 ≤ a ∨ 1 ≤ b by omega) with h' | h'
  · exact f a h' ha
  · exact f b h' hb

private lemma cross {a b c d : ℕ} {p q : ℤ}
    (eq : ((a:ℤ)-b)+5*((c:ℤ)-d) = 0) (ne : c ≠ d)
    (l : (a:ℤ)*24 ≤ p) (m : (a:ℤ)*18 ≤ q)
    (x : (b:ℤ)*24 ≤ p) (y : (b:ℤ)*18 ≤ q) : 120 ≤ p ∧ 90 ≤ q := by
  omega

private lemma recover (ng nj : ℕ → ℕ) (p z : ℤ)
    (bG : ∀ r : ℕ, 4 ≤ r →
      (ng r : ℤ) * (((r:ℤ)-1)*((r:ℤ)-2)*((r:ℤ)-3)) ≤ p ∧
      (ng r : ℤ) * (((r:ℤ)-3)*((r:ℤ)-4)*(2*(r:ℤ)-1)) ≤ 6*z-p)
    (bJ : ∀ r : ℕ, 4 ≤ r →
      (nj r : ℤ) * (((r:ℤ)-1)*((r:ℤ)-2)*((r:ℤ)-3)) ≤ p ∧
      (nj r : ℤ) * (((r:ℤ)-3)*((r:ℤ)-4)*(2*(r:ℤ)-1)) ≤ 6*z-p)
    (test : 24 ≤ p → 18 ≤ 6*z-p →
      ((∀ k : ℕ, 7 ≤ k → ng k = nj k) →
       ((ng 5 : ℤ) - nj 5) + 5*((ng 6 : ℤ) - nj 6) = 0) ∧
      (120 ≤ p → 90 ≤ 6*z-p → ∀ k : ℕ, 6 ≤ k →
       ((k:ℤ)-1)*((k:ℤ)-2)*((k:ℤ)-3) ≤ p →
       ((k:ℤ)-3)*((k:ℤ)-4)*(2*(k:ℤ)-1) ≤ 6*z-p → ng k = nj k))
    (d : ℕ) (hd : 5 ≤ d) : ng d = nj d := by
  by_contra diff
  have necessary (d : ℕ) (hd : 5 ≤ d) (hne : ng d ≠ nj d) :
      ((d:ℤ)-1)*((d:ℤ)-2)*((d:ℤ)-3) ≤ p ∧ ((d:ℤ)-3)*((d:ℤ)-4)*(2*(d:ℤ)-1) ≤ 6*z-p := by
    obtain ⟨hp',ha'⟩ := prices hd
    exact charge hne hp' ha' (bG d (by omega)) (bJ d (by omega))
  obtain ⟨cp,ca⟩ := necessary d hd diff
  obtain ⟨lp,la⟩ := prices hd
  obtain ⟨tr,high⟩ := test (lp.trans cp) (la.trans ca)
  have big (k : ℕ) (hk : 6 ≤ k) (l : 120 ≤ p) (m : 90 ≤ 6*z-p) : ng k = nj k := by
    by_contra hn
    obtain ⟨x,y⟩ := necessary k (by omega) hn
    exact hn (high l m k hk x y)
  have hi (k : ℕ) (hk : 7 ≤ k) : ng k = nj k := by
    by_contra hn
    obtain ⟨l,m⟩ := necessary k (by omega) hn
    obtain ⟨x,y⟩ := prices7 hk
    exact hn (big k (by omega) (x.trans l) (by omega))
  have rel := tr hi
  have sixeq : ng 6 = nj 6 := by
    by_contra hn
    obtain ⟨l,m⟩ := bG 5 (by decide)
    obtain ⟨x,y⟩ := bJ 5 (by decide)
    norm_num at l m x y
    obtain ⟨i,j⟩ := cross rel hn l m x y
    exact hn (big 6 le_rfl i j)
  rcases (show d = 5 ∨ d = 6 ∨ 7 ≤ d by omega) with rfl|rfl|h
  · omega
  · exact diff sixeq
  · exact diff (hi d h)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1.H3 := by
  intro near tail V W _ _ _ _ G J _ _ hg hj eq _ _ _ _ gap a hp peak z hz he h3 d hd _
  classical
  let ng (r : ℕ) := (univ.filter fun v => G.degree v = r).card
  let nj (r : ℕ) := (univ.filter fun w => J.degree w = r).card
  change ng d = nj d
  have sG := handshake G
  have sJ := handshake J
  have e : Nat.card G.edgeSet = Nat.card J.edgeSet := eq 1
  have one : (∑ v, (G.degree v : ℤ)) = ∑ w, (J.degree w : ℤ) := by rw [sG,sJ,e]
  have sq : (∑ u, (G.degree u : ℤ)^2) = (∑ u, (J.degree u : ℤ)^2) := by
    rw [square_sum G,square_sum J,eq 1,eq 2]
  have zero : (∑ _ : V, (1:ℤ)) = ∑ _ : W, (1:ℤ) := by
    have hn : Nat.card V = Nat.card W := eq 0
    simp only [sum_const,card_univ,← Nat.card_eq_fintype_card,hn]
  let p := (∑ u, ((G.degree u : ℤ)-1)*((G.degree u : ℤ)-2)*((G.degree u : ℤ)-3))
  have common : p = (∑ u, ((J.degree u : ℤ)-1)*((J.degree u : ℤ)-2)*((J.degree u : ℤ)-3)) := by
    dsimp only [p]
    rw [third_expansion (fun v => G.degree v),third_expansion (fun v => J.degree v),h3,sq,one,zero]
  have bG (r : ℕ) (hr : 4 ≤ r) :
      (ng r : ℤ) * (((r:ℤ)-1)*((r:ℤ)-2)*((r:ℤ)-3)) ≤ p ∧
      (ng r : ℤ) * (((r:ℤ)-3)*((r:ℤ)-4)*(2*(r:ℤ)-1)) ≤ 6*z-p :=
    budget G hg gap r hr
  have gj : lineSeq ⟨V,G⟩ = lineSeq ⟨W,J⟩ := funext eq
  have bJ (r : ℕ) (hr : 4 ≤ r) :
      (nj r : ℤ) * (((r:ℤ)-1)*((r:ℤ)-2)*((r:ℤ)-3)) ≤ p ∧
      (nj r : ℤ) * (((r:ℤ)-3)*((r:ℤ)-4)*(2*(r:ℤ)-1)) ≤ 6*z-p := by
    have b := budget J hj (by rw [← gj]; exact gap) r hr
    dsimp only at b
    rw [← gj,← common] at b
    exact b
  refine recover ng nj p z bG bJ ?_ d hd
  intro smallP smallR
  have close := near V W G J hg hj eq gap a hp peak hz he h3 smallP smallR
  rw [quartic G,quartic J,eq 1,eq 2,eq 3,eq 4] at close
  have dg : (24:ℤ) ∣ (∑ u, ((G.degree u : ℤ)-1)*((G.degree u : ℤ)-2)*((G.degree u : ℤ)-3)*((G.degree u : ℤ)-4)) :=
    Finset.dvd_sum fun u _ => divisible (G.degree u)
  have dj : (24:ℤ) ∣ (∑ u, ((J.degree u : ℤ)-1)*((J.degree u : ℤ)-2)*((J.degree u : ℤ)-3)*((J.degree u : ℤ)-4)) :=
    Finset.dvd_sum fun u _ => divisible (J.degree u)
  have h4 : (∑ u, (G.degree u : ℤ)^4) = (∑ u, (J.degree u : ℤ)^4) := by
    rw [fourth_expansion (fun v => G.degree v),h3,sq,one,zero] at dg
    rw [fourth_expansion (fun v => J.degree v)] at dj
    exact rigidity _ _ _ _ _ _ _ dg dj close
  have hf : (∑ u, ((G.degree u : ℤ)-1)*((G.degree u : ℤ)-2)*((G.degree u : ℤ)-3)*((G.degree u : ℤ)-4)) =
      (∑ u, ((J.degree u : ℤ)-1)*((J.degree u : ℤ)-2)*((J.degree u : ℤ)-3)*((J.degree u : ℤ)-4)) := by
    rw [fourth_expansion (fun v => G.degree v),fourth_expansion (fun v => J.degree v),h4,h3,sq,one,zero]
  constructor
  · exact trade (fun v => G.degree v) (fun w => J.degree w) (positive G hg.connected) (positive J hj.connected) hf
  · exact tail V W G J hg hj eq gap a hp peak hz he h3 h4

end OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H3_R1
