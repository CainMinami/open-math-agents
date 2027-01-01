import OMAReductions.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1

-- Reduction opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1 of step opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3
-- Credit: @JasonZhu314

namespace OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction SimpleGraph Finset
open scoped Classical

-- The observable z is half the sum of (s-2)(s-3) over line degrees s.
-- A degree d >= 4 costs at least (d-3)(d^2-4d+2)/2 units of z.
-- At z = 1 a single degree four is the only possible high degree.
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
    z = 1 →
    ((∃ u, G.degree u = 4) ↔ ∃ v, J.degree v = 4)

-- Only approximate the directed sum of squared degree jumps.
-- The quantization in the proof makes this determine the cubic moment.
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
    2 ≤ z →
    |(∑ u, ∑ v ∈ G.neighborFinset u, ((G.degree u : ℤ) - G.degree v)^2) -
      (∑ u, ∑ v ∈ J.neighborFinset u, ((J.degree u : ℤ) - J.degree v)^2)| < 24

-- The remaining fibres start at five and have a cubic budget.
-- Both the cubic moment and the jump sum are now fixed.
def H3 : Prop :=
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
    ∀ d : ℕ, 5 ≤ d →
      ((d : ℤ)-3) * ((d : ℤ)^2 - 4*d + 2) ≤ 2*z →
      (univ.filter fun v => G.degree v = d).card =
      (univ.filter fun w => J.degree w = d).card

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
    ((univ.filter fun v => G.degree v = d).card : ℤ) *
        ((d-3 : ℤ)*((d:ℤ)^2 - 4*d + 2)) ≤
      2*((lineSeq ⟨V,G⟩ 3 : ℤ) - 4*lineSeq ⟨V,G⟩ 2 + 3*lineSeq ⟨V,G⟩ 1) := by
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
  rw [← costs G]
  refine le_trans ?_ upper
  have lo (u : V) (hu : G.degree u = d) :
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
  let s := univ.filter fun v => G.degree v = d
  calc
    _ = ∑ _ ∈ s, (d-3 : ℤ)*((d:ℤ)^2-4*d+2) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ u ∈ s, ∑ v ∈ G.neighborFinset u, f u v :=
      sum_le_sum fun u hu => lo u (mem_filter.mp hu).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun u _ _ => sum_nonneg fun v _ => nn u v)

end

private lemma cube_six {V : Type} [Fintype V] (f : V → ℕ) :
    (6:ℤ) ∣ (∑ u, (f u : ℤ)^3) - ∑ u, (f u : ℤ) := by
  have aux (n : ℕ) : (6:ℤ) ∣ (n:ℤ)^3 - n := by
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
  rw [← sum_sub_distrib]
  exact Finset.dvd_sum fun u _ => aux (f u)

-- Interpolate on the four remaining fibres using the first three moments.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.lean
-- Credit: @JasonZhu314. Extended from low_degrees to the cubic moment.
private lemma fourth {V W : Type} [Fintype V] [Fintype W] (f : V → ℕ) (g : W → ℕ)
    (pf : ∀ v, 0 < f v) (pg : ∀ w, 0 < g w)
    (hc : Fintype.card V = Fintype.card W)
    (h1 : (∑ v, (f v : ℤ)) = ∑ w, (g w : ℤ))
    (h2 : (∑ v, (f v : ℤ)^2) = ∑ w, (g w : ℤ)^2)
    (h3 : (∑ v, (f v : ℤ)^3) = ∑ w, (g w : ℤ)^3)
    (hi : ∀ k : ℕ, 5 ≤ k →
      (univ.filter fun v => f v = k).card = (univ.filter fun w => g w = k).card) :
    (univ.filter fun v => f v = 4).card = (univ.filter fun w => g w = 4).card := by
  classical
  let small : Finset ℕ := {1, 2, 3, 4}
  let s := small ∪ (univ.image f ∪ univ.image g)
  let a : ℕ → ℤ := fun k => ((univ.filter fun v => f v = k).card : ℤ) -
    ((univ.filter fun w => g w = k).card : ℤ)
  have out (k : ℕ) (hk : k ∉ small) : a k = 0 := by
    by_cases hz : k = 0
    · subst k
      have hf : ∀ v, f v ≠ 0 := fun v => (pf v).ne'
      have hg : ∀ w, g w ≠ 0 := fun w => (pg w).ne'
      simp [a, hf, hg]
    · have h : 5 ≤ k := by simp [small] at hk; omega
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
  have h0 := moment (fun _ => 1) (by simp [hc])
  have m1 := moment (fun k => (k : ℤ)) h1
  have m2 := moment (fun k => (k : ℤ)^2) h2
  have m3 := moment (fun k => (k : ℤ)^3) h3
  norm_num [small, sum_insert] at h0 m1 m2 m3
  have ha : a 4 = 0 := by linarith only [h0,m1,m2,m3]
  dsimp [a] at ha
  exact_mod_cast (sub_eq_zero.mp ha)

private lemma large_cost {d : ℕ} (hd : 5 ≤ d) :
    14 ≤ ((d:ℤ)-3)*((d:ℤ)^2-4*d+2) := by
  have h : (5:ℤ) ≤ d := by omega
  have t : (7:ℤ) ≤ (d:ℤ)^2-4*d+2 := by nlinarith
  exact le_trans (show (14:ℤ) ≤ 2*7 by norm_num)
    (mul_le_mul (by omega) t (by norm_num) (by omega))

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1.H3 := by
  intro rare energy tail V W _ _ _ _ G J _ _ hg hj eq _ _ _ _ gap a hp peak d hd _
  classical
  let z : ℤ := (lineSeq ⟨V,G⟩ 3 : ℤ)-4*lineSeq ⟨V,G⟩ 2+3*lineSeq ⟨V,G⟩ 1
  let ng (r : ℕ) := (univ.filter fun v => G.degree v = r).card
  let nj (r : ℕ) := (univ.filter fun w => J.degree w = r).card
  change ng d = nj d
  have bG (r : ℕ) (hr : 4 ≤ r) : (ng r : ℤ) * ((r-3 : ℤ)*((r:ℤ)^2-4*r+2)) ≤ 2*z :=
    budget G hg gap r hr
  have gj : lineSeq ⟨V,G⟩ = lineSeq ⟨W,J⟩ := funext eq
  have bJ (r : ℕ) (hr : 4 ≤ r) : (nj r : ℤ) * ((r-3 : ℤ)*((r:ℤ)^2-4*r+2)) ≤ 2*z := by
    dsimp only [z]
    rw [gj]
    refine budget J hj ?_ r hr
    rw [← gj]
    exact gap
  have outside (r : ℕ) (hr : 5 ≤ r) (hc : 2*z < ((r:ℤ)-3)*((r:ℤ)^2-4*r+2)) :
      ng r = nj r := by
    have h := large_cost hr
    have l := bG r (by omega)
    have m := bJ r (by omega)
    have zero (n : ℕ) (hn : (n:ℤ)*((r-3 : ℤ)*((r:ℤ)^2-4*r+2)) ≤ 2*z) : n = 0 := by
      by_contra h0
      exact (not_le.mpr hc) ((le_mul_of_one_le_left (by omega) (by omega)).trans hn)
    exact (zero _ l).trans (zero _ m).symm
  by_cases small : z ≤ 1
  · by_cases hd5 : 5 ≤ d
    · exact outside d hd5 (by have := large_cost hd5; omega)
    have hd4 : d = 4 := by omega
    subst d
    have l := bG 4 le_rfl
    have m := bJ 4 le_rfl
    norm_num at l m
    by_cases h : z = 1
    · have he := rare V W G J hg hj eq gap a hp peak h
      have hn : 0 < ng 4 ↔ 0 < nj 4 := by
        simp only [ng,nj,card_pos,filter_nonempty_iff,mem_univ,true_and]
        exact he
      omega
    · omega
  have sG := handshake G
  have sJ := handshake J
  have e : Nat.card G.edgeSet = Nat.card J.edgeSet := eq 1
  have one : (∑ v, (G.degree v : ℤ)) = ∑ w, (J.degree w : ℤ) := by rw [sG,sJ,e]
  have hg3 := cube_six (fun v => G.degree v)
  have hj3 := cube_six (fun w => J.degree w)
  have near := energy V W G J hg hj eq gap a hp peak (show 2 ≤ z by omega)
  have en : (∑ u, ∑ v ∈ G.neighborFinset u, ((G.degree u : ℤ) - G.degree v)^2) =
      (∑ u, ∑ v ∈ J.neighborFinset u, ((J.degree u : ℤ) - J.degree v)^2) := by
    rw [jumps G,jumps J,eq 1,eq 2,eq 3]
    rw [jumps G,jumps J,eq 1,eq 2,eq 3,abs_lt] at near
    omega
  have three : (∑ v, (G.degree v : ℤ)^3) = ∑ w, (J.degree w : ℤ)^3 := by
    rw [jumps G,jumps J,eq 1,eq 2,eq 3] at en
    omega
  have hi (r : ℕ) (hr : 5 ≤ r) : ng r = nj r := by
    by_cases hc : ((r:ℤ)-3)*((r:ℤ)^2-4*r+2) ≤ 2*z
    · have h7 : 7 ≤ z := by have := large_cost hr; omega
      exact tail V W G J hg hj eq gap a hp peak h7 en three r hr hc
    exact outside r hr (lt_of_not_ge hc)
  by_cases hl : 5 ≤ d
  · exact hi d hl
  have he : d = 4 := by omega
  subst d
  refine fourth (fun v => G.degree v) (fun w => J.degree w)
    (positive G hg.connected) (positive J hj.connected) ?_ one ?_ three hi
  · have hn : Nat.card V = Nat.card W := eq 0
    simpa only [Nat.card_eq_fintype_card] using hn
  · rw [square_sum G,square_sum J,eq 1,eq 2]

end OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1
