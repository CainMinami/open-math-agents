import OMAReductions.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1

-- Reduction opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1 of step opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1
-- Credit: @JasonZhu314

namespace OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction SimpleGraph Finset
open scoped Classical

-- The degree-five vertices one step later induce K4 versus K3.
-- This comparison no longer requires a tree or the common peak hypothesis.
def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W]
    (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (e : V) (f : W),
    (G.degree e = 4) →
    (∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3) →
    (∀ x, G.Adj e x → G.degree x = 3) →
    (J.degree f = 4) →
    (∀ x, x ≠ f → J.degree x = 2 ∨ J.degree x = 3) →
    (∃ x y z, J.Adj f x ∧ J.Adj f y ∧ J.Adj f z ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ J.degree x = 3 ∧ J.degree y = 3 ∧ J.degree z = 3) →
    ¬ (∀ x, J.Adj f x → J.degree x = 3) →
    ∃ k, lineSeq ⟨V,G⟩ k ≠ lineSeq ⟨W,J⟩ k

-- Both exceptional edges have exactly three neighbors of line degree three.
-- Compare the endpoint types (4,2) and (3,3).
def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W]
    (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (u v : V) (p q : W) (h : G.Adj u v) (l : J.Adj p q),
    G.IsTree → J.IsTree →
    G.degree u = 4 → G.degree v = 2 → J.degree p = 3 → J.degree q = 3 →
    let e : G.edgeSet := ⟨s(u,v),h⟩
    let f : J.edgeSet := ⟨s(p,q),l⟩
    (G.lineGraph.degree e = 4) →
    (∀ x, x ≠ e → G.lineGraph.degree x = 2 ∨ G.lineGraph.degree x = 3) →
    (∃ x y z, G.lineGraph.Adj e x ∧ G.lineGraph.Adj e y ∧ G.lineGraph.Adj e z ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.lineGraph.degree x = 3 ∧ G.lineGraph.degree y = 3 ∧ G.lineGraph.degree z = 3) →
    (J.lineGraph.degree f = 4) →
    (∀ x, x ≠ f → J.lineGraph.degree x = 2 ∨ J.lineGraph.degree x = 3) →
    (∃ x y z, J.lineGraph.Adj f x ∧ J.lineGraph.Adj f y ∧ J.lineGraph.Adj f z ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ J.lineGraph.degree x = 3 ∧ J.lineGraph.degree y = 3 ∧ J.lineGraph.degree z = 3) →
    ¬ (∀ x, G.lineGraph.Adj e x → G.lineGraph.degree x = 3) →
    ¬ (∀ x, J.lineGraph.Adj f x → J.lineGraph.degree x = 3) →
    ∃ k, lineSeq ⟨V,G⟩ k ≠ lineSeq ⟨W,J⟩ k

-- Both exceptional edges have four neighbors of line degree three.
-- Compare the endpoint types (4,2) and (3,3).
def H3 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W]
    (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (u v : V) (p q : W) (h : G.Adj u v) (l : J.Adj p q),
    G.IsTree → J.IsTree →
    G.degree u = 4 → G.degree v = 2 → J.degree p = 3 → J.degree q = 3 →
    let e : G.edgeSet := ⟨s(u,v),h⟩
    let f : J.edgeSet := ⟨s(p,q),l⟩
    (G.lineGraph.degree e = 4) →
    (∀ x, x ≠ e → G.lineGraph.degree x = 2 ∨ G.lineGraph.degree x = 3) →
    (∃ x y z, G.lineGraph.Adj e x ∧ G.lineGraph.Adj e y ∧ G.lineGraph.Adj e z ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.lineGraph.degree x = 3 ∧ G.lineGraph.degree y = 3 ∧ G.lineGraph.degree z = 3) →
    (J.lineGraph.degree f = 4) →
    (∀ x, x ≠ f → J.lineGraph.degree x = 2 ∨ J.lineGraph.degree x = 3) →
    (∃ x y z, J.lineGraph.Adj f x ∧ J.lineGraph.Adj f y ∧ J.lineGraph.Adj f z ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ J.lineGraph.degree x = 3 ∧ J.lineGraph.degree y = 3 ∧ J.lineGraph.degree z = 3) →
    (∀ x, G.lineGraph.Adj e x → G.lineGraph.degree x = 3) →
    (∀ x, J.lineGraph.Adj f x → J.lineGraph.degree x = 3) →
    ∃ k, lineSeq ⟨V,G⟩ k ≠ lineSeq ⟨W,J⟩ k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.lean
-- Credit: @JasonZhu314. The incidence and star calculations from the parent.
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
end

private lemma cardLine {V : Type} [Finite V] (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    Nat.card (G.lineGraph.neighborSet ⟨s(u,v),h⟩) + 2 =
    Nat.card (G.neighborSet u) + Nat.card (G.neighborSet v) := by
  classical
  let _ := Fintype.ofFinite V
  have hv := lineDeg G h
  simp only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  omega

-- The total cost is two, so a four spends the whole budget.
private lemma budget {T : Type} [Fintype T] (f : T → ℕ)
    (hc : ∑ x, ((f x : ℤ)-2)*(f x-3 : ℤ) = 2) :
    (∀ x, f x ≤ 4) ∧
    (∀ e, 4 ≤ f e → f e = 4 ∧ ∀ x, x ≠ e → f x = 2 ∨ f x = 3) := by
  let c (x : T) := ((f x : ℤ)-2)*(f x-3 : ℤ)
  change ∑ x, c x = 2 at hc
  have hn (x) : 0 ≤ c x := by
    by_cases h : f x ≤ 2
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have top (x) : f x ≤ 4 := by
    have u := single_le_sum (f := c) (fun i _ => hn i) (mem_univ x)
    rw [hc] at u
    dsimp only [c] at u
    by_contra! h
    have : (5 : ℤ) ≤ f x := by omega
    nlinarith
  refine ⟨top, fun e h => ?_⟩
  have he := le_antisymm (top e) h
  refine ⟨he, fun x hx => ?_⟩
  have hs := sum_erase_add univ c (mem_univ e)
  have ce : c e = 2 := by norm_num [c,he]
  have hsum : ∑ i ∈ univ.erase e, c i = 0 := by omega
  have u := single_le_sum (f := c) (fun i _ => hn i) (mem_erase.mpr ⟨hx,mem_univ x⟩)
  rw [hsum] at u
  have cz : c x = 0 := le_antisymm u (hn x)
  rcases mul_eq_zero.mp cz with h | h <;> omega

private lemma cap3 (X : Σ V : Type, SimpleGraph V) [Finite X.1] (c : ℕ)
    (h : ∀ x, Nat.card (X.2.neighborSet x) ≤ 2+c) (k : ℕ) :
    ∀ v : (lineStep^[k] X).1, Nat.card ((lineStep^[k] X).2.neighborSet v) ≤ 2+c*2^k := by
  induction k generalizing X c with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply,pow_succ',← mul_assoc]
    let : Finite (lineStep X).1 := inferInstanceAs (Finite X.2.edgeSet)
    apply ih (lineStep X) (c*2)
    change ∀ e : X.2.edgeSet, Nat.card (X.2.lineGraph.neighborSet e) ≤ 2+c*2
    rintro ⟨⟨a,b⟩,hab⟩
    change X.2.Adj a b at hab
    change Nat.card (X.2.lineGraph.neighborSet ⟨s(a,b),hab⟩) ≤ 2+c*2
    have := cardLine X.2 hab
    have ha := h a
    have hb := h b
    omega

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

private lemma persist3Aux (X : Σ V : Type, SimpleGraph V) [Finite X.1] (c : ℕ)
    (x y z : X.1) (hxy : X.2.Adj x y) (hxz : X.2.Adj x z) (hyz : X.2.Adj y z)
    (hx : 2+c ≤ Nat.card (X.2.neighborSet x)) (hy : 2+c ≤ Nat.card (X.2.neighborSet y))
    (hz : 2+c ≤ Nat.card (X.2.neighborSet z)) (k : ℕ) :
    ∃ v : (lineStep^[k] X).1, 2+c*2^k ≤ Nat.card ((lineStep^[k] X).2.neighborSet v) := by
  induction k generalizing X c with
  | zero => exact ⟨x,by simpa using hx⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply,pow_succ',← mul_assoc]
    let : Finite (lineStep X).1 := inferInstanceAs (Finite X.2.edgeSet)
    have flip {u v : X.1} (h : X.2.Adj u v) :
        (⟨s(u,v),h⟩ : X.2.edgeSet) = ⟨s(v,u),h.symm⟩ := Subtype.ext Sym2.eq_swap
    have step {u v : X.1} (h : X.2.Adj u v)
        (a : 2+c ≤ Nat.card (X.2.neighborSet u)) (b : 2+c ≤ Nat.card (X.2.neighborSet v)) :
        2+c*2 ≤ Nat.card (X.2.lineGraph.neighborSet ⟨s(u,v),h⟩) := by
      have := cardLine X.2 h
      omega
    refine ih (lineStep X) (c*2) _ _ _ (rayLink hxy hxz hyz.ne) ?_ ?_
      (step hxy hx hy) (step hxz hx hz) (step hyz hy hz)
    · change X.2.lineGraph.Adj ⟨s(x,y),hxy⟩ ⟨s(y,z),hyz⟩
      rw [flip hxy]
      exact rayLink hxy.symm hyz hxz.ne
    · change X.2.lineGraph.Adj ⟨s(x,z),hxz⟩ ⟨s(y,z),hyz⟩
      rw [flip hxz,flip hyz]
      exact rayLink hxz.symm hyz.symm hxy.ne

private lemma persist3 (X : Σ V : Type, SimpleGraph V) [Finite X.1]
    (x y z : X.1) (hxy : X.2.Adj x y) (hxz : X.2.Adj x z) (hyz : X.2.Adj y z)
    (hx : 5 ≤ Nat.card (X.2.neighborSet x)) (hy : 5 ≤ Nat.card (X.2.neighborSet y))
    (hz : 5 ≤ Nat.card (X.2.neighborSet z)) (k : ℕ) :
    ∃ v : (lineStep^[k] X).1, 2+3*2^k ≤ Nat.card ((lineStep^[k] X).2.neighborSet v) :=
  persist3Aux X 3 x y z hxy hxz hyz hx hy hz k

private lemma highs (X : Σ V : Type, SimpleGraph V) [Finite X.1]
    (h : ∀ x, Nat.card (X.2.neighborSet x) ≤ 5) (v : X.2.lineGraph.edgeSet)
    (hv : 14 ≤ Nat.card (X.2.lineGraph.lineGraph.neighborSet v)) :
    ∃ x y z : X.1, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ 5 ≤ Nat.card (X.2.neighborSet x) ∧
      5 ≤ Nat.card (X.2.neighborSet y) ∧ 5 ≤ Nat.card (X.2.neighborSet z) := by
  obtain ⟨⟨e,f⟩,hef⟩ := v
  change X.2.lineGraph.Adj e f at hef
  change 14 ≤ Nat.card (X.2.lineGraph.lineGraph.neighborSet ⟨s(e,f),hef⟩) at hv
  obtain ⟨hne,x,he,hf⟩ := lineGraph_adj_iff_exists.mp hef
  obtain ⟨y,hey⟩ := Sym2.mem_iff_exists.mp he
  obtain ⟨z,hfz⟩ := Sym2.mem_iff_exists.mp hf
  have hxy : X.2.Adj x y := by
    change s(x,y) ∈ X.2.edgeSet
    rw [← hey]
    exact e.property
  have hxz : X.2.Adj x z := by
    change s(x,z) ∈ X.2.edgeSet
    rw [← hfz]
    exact f.property
  have ee : e = ⟨s(x,y),hxy⟩ := Subtype.ext hey
  have ff : f = ⟨s(x,z),hxz⟩ := Subtype.ext hfz
  subst e f
  have hyz : y ≠ z := by
    intro hyz
    subst z
    exact hne rfl
  have huv := cardLine X.2.lineGraph hef
  have hae := cardLine X.2 hxy
  have haf := cardLine X.2 hxz
  have ha := h x
  have hb := h y
  have hc := h z
  exact ⟨x,y,z,hxy.ne,hxz.ne,hyz,by omega,by omega,by omega⟩

private lemma fromTriple {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V) (he : G.degree e = 4) (hc : ∀ f, f ≠ e → G.degree f ≤ 3)
    (a b c : G.edgeSet) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 5 ≤ Nat.card (G.lineGraph.neighborSet a))
    (hb : 5 ≤ Nat.card (G.lineGraph.neighborSet b))
    (hd : 5 ≤ Nat.card (G.lineGraph.neighborSet c)) :
    ∃ x y z, G.Adj e x ∧ G.Adj e y ∧ G.Adj e z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      G.degree x = 3 ∧ G.degree y = 3 ∧ G.degree z = 3 := by
  have deg (u : V) : Nat.card (G.neighborSet u) = G.degree u := by
    rw [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
  have ends : ∀ d : G.edgeSet, 5 ≤ Nat.card (G.lineGraph.neighborSet d) →
      ∃ x, G.Adj e x ∧ G.degree x = 3 ∧ d.val = s(e,x) := by
    rintro ⟨⟨u,v⟩,h⟩ ht
    change G.Adj u v at h
    have hs := cardLine G h
    rw [deg,deg] at hs
    have hv : 7 ≤ G.degree u + G.degree v := by
      rw [← hs]
      exact Nat.add_le_add_right ht 2
    by_cases hu : u = e
    · subst u
      have := hc v h.ne.symm
      exact ⟨v,h,by omega,rfl⟩
    have hcu := hc u hu
    by_cases hw : v = e
    · subst v
      exact ⟨u,h.symm,by omega,Sym2.eq_swap⟩
    have := hc v hw
    omega
  obtain ⟨x,hx,dx,ex⟩ := ends a ha
  obtain ⟨y,hy,dy,ey⟩ := ends b hb
  obtain ⟨z,hz,dz,ez⟩ := ends c hd
  refine ⟨x,y,z,hx,hy,hz,?_,?_,?_,dx,dy,dz⟩
  · rintro rfl
    exact hab (Subtype.ext (ex.trans ey.symm))
  · rintro rfl
    exact hac (Subtype.ext (ex.trans ez.symm))
  · rintro rfl
    exact hbc (Subtype.ext (ey.trans ez.symm))

private lemma makeTriple {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V) (he : G.degree e = 4)
    (ht : ∃ x y z, G.Adj e x ∧ G.Adj e y ∧ G.Adj e z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      G.degree x = 3 ∧ G.degree y = 3 ∧ G.degree z = 3) :
    ∃ a b c, G.lineGraph.Adj a b ∧ G.lineGraph.Adj a c ∧ G.lineGraph.Adj b c ∧
      5 ≤ Nat.card (G.lineGraph.neighborSet a) ∧ 5 ≤ Nat.card (G.lineGraph.neighborSet b) ∧
      5 ≤ Nat.card (G.lineGraph.neighborSet c) := by
  have high {x : V} (hx : G.Adj e x) (dx : G.degree x = 3) :
      5 ≤ Nat.card (G.lineGraph.neighborSet ⟨s(e,x),hx⟩) := by
    have deg (u : V) : Nat.card (G.neighborSet u) = G.degree u := by
      rw [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
    have hs := cardLine G hx
    rw [deg,deg,he,dx] at hs
    omega
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz,dx,dy,dz⟩ := ht
  exact ⟨_,_,_,rayLink hx hy hxy,rayLink hx hz hxz,rayLink hy hz hyz,high hx dx,high hy dy,high hz dz⟩

-- At the degree-four endpoint the other three edges all have line degree three.
private lemma spokes {V : Type} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hg : G.IsTree) {u v : V} (hu : G.degree u = 4) (h : G.Adj u v)
    (hc : ∀ x, x ≠ (⟨s(u,v),h⟩ : G.edgeSet) → G.lineGraph.degree x = 2 ∨ G.lineGraph.degree x = 3) :
    (∃ x y z, G.lineGraph.Adj ⟨s(u,v),h⟩ x ∧ G.lineGraph.Adj ⟨s(u,v),h⟩ y ∧ G.lineGraph.Adj ⟨s(u,v),h⟩ z ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.lineGraph.degree x = 3 ∧ G.lineGraph.degree y = 3 ∧ G.lineGraph.degree z = 3) := by
  have many : 2 < ((G.neighborFinset u).erase v).card := by
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr h),card_neighborFinset_eq_degree,hu]
    decide
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp many
  simp only [mem_erase,mem_neighborFinset] at hx hy hz
  have spoke {w : V} (a : G.Adj u w) (d : w ≠ v) :
      G.lineGraph.Adj ⟨s(u,v),h⟩ ⟨s(u,w),a⟩ ∧ G.lineGraph.degree ⟨s(u,w),a⟩ = 3 := by
    have l := rayLink h a d.symm
    refine ⟨l,?_⟩
    have := hc _ l.ne.symm
    have := positive G hg.connected w
    have := lineDeg G a
    omega
  obtain ⟨ax,dx⟩ := spoke hx.2 hx.1
  obtain ⟨ay,dy⟩ := spoke hy.2 hy.1
  obtain ⟨az,dz⟩ := spoke hz.2 hz.1
  exact ⟨_,_,_,ax,ay,az,(rayLink hx.2 hy.2 hxy).ne,(rayLink hx.2 hz.2 hxz).ne,(rayLink hy.2 hz.2 hyz).ne,dx,dy,dz⟩

-- At most one four bounds every line degree by five.
private lemma limitFive {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ∀ x, G.degree x ≤ 4)
    (u : ∀ e, 4 ≤ G.degree e → G.degree e = 4 ∧
      ∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3) :
    ∀ a, Nat.card (G.lineGraph.neighborSet a) ≤ 5 := by
  rintro ⟨⟨x,y⟩,h⟩
  change G.Adj x y at h
  change Nat.card (G.lineGraph.neighborSet ⟨s(x,y),h⟩) ≤ 5
  have s := cardLine G h
  have deg (v : V) : Nat.card (G.neighborSet v) = G.degree v := by
    rw [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
  rw [deg,deg] at s
  have := b x
  have := b y
  by_cases t : 4 ≤ G.degree x
  · have := (u x t).2 y h.ne.symm
    omega
  omega

private lemma sourceFour {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : G.edgeSet) (ha : 5 ≤ Nat.card (G.lineGraph.neighborSet a)) :
    ∃ x, 4 ≤ G.degree x := by
  obtain ⟨⟨x,y⟩,h⟩ := a
  change G.Adj x y at h
  change 5 ≤ Nat.card (G.lineGraph.neighborSet ⟨s(x,y),h⟩) at ha
  have s := cardLine G h
  have deg (v : V) : Nat.card (G.neighborSet v) = G.degree v := by
    rw [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
  rw [deg,deg] at s
  by_cases t : 4 ≤ G.degree x
  · exact ⟨x,t⟩
  exact ⟨y,by omega⟩

-- A triangle at the upper bound persists. An equal late peak therefore
-- forces a degree of at least 14 in the other graph two steps later.
private lemma transfer (X Y : Σ V : Type, SimpleGraph V) [Finite X.1] [Finite Y.1]
    (tri : ∃ a b c, X.2.Adj a b ∧ X.2.Adj a c ∧ X.2.Adj b c ∧
      5 ≤ Nat.card (X.2.neighborSet a) ∧ 5 ≤ Nat.card (X.2.neighborSet b) ∧
      5 ≤ Nat.card (X.2.neighborSet c))
    (N : ℕ) (dom : ∀ v : (lineStep^[N+2] X).1, ∃ w : (lineStep^[N+2] Y).1,
      Nat.card ((lineStep^[N+2] X).2.neighborSet v) ≤
      Nat.card ((lineStep^[N+2] Y).2.neighborSet w)) :
    ∃ v, 14 ≤ Nat.card (Y.2.lineGraph.lineGraph.neighborSet v) := by
  obtain ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩ := tri
  obtain ⟨v,hv⟩ := persist3 X a b c ab ac bc ha hb hc (N+2)
  obtain ⟨w,hw⟩ := dom v
  by_contra! h
  have bound : Nat.card ((lineStep^[N+2] Y).2.neighborSet w) ≤ 2+11*2^N :=
    cap3 ⟨_,Y.2.lineGraph.lineGraph⟩ 11 (fun x => Nat.le_of_lt_succ (h x)) N w
  rw [pow_add] at hv
  have : 0 < (2:ℕ)^N := by positivity
  omega

set_option maxHeartbeats 1600000 in
private lemma forceFour (diff : H1) (three : H2) (four : H3)
    {V W : Type} [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W]
    (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (hg : G.IsTree) (hj : J.IsTree)
    (eq : ∀ k, lineSeq ⟨V,G⟩ k = lineSeq ⟨W,J⟩ k)
    (gap : let n := lineSeq ⟨V,G⟩
           let S := 2*(n 1 : ℤ)-n 0
           let Q := 2*(n 2 : ℤ)-S
           let R := 2*(n 3 : ℤ)+S
           0 < S^3-3*S*Q+2*R-2*S^2+2*Q)
    (hz : (lineSeq ⟨V,G⟩ 3 : ℤ)-4*lineSeq ⟨V,G⟩ 2+3*lineSeq ⟨V,G⟩ 1 = 1)
    (N : ℕ) (dom : ∀ v : (lineStep^[N+4] ⟨V,G⟩).1, ∃ w : (lineStep^[N+4] ⟨W,J⟩).1,
      Nat.card ((lineStep^[N+4] ⟨V,G⟩).2.neighborSet v) ≤
      Nat.card ((lineStep^[N+4] ⟨W,J⟩).2.neighborSet w))
    (high : ∃ u, G.degree u = 4) : ∃ w, J.degree w = 4 := by
  classical
  by_contra! low
  have gj : lineSeq ⟨V,G⟩ = lineSeq ⟨W,J⟩ := funext eq
  obtain ⟨_,uniqueG⟩ := budget (fun x => G.lineGraph.degree x) (by rw [costs G,hz]; norm_num)
  obtain ⟨topJ,uniqueJ⟩ := budget (fun x => J.lineGraph.degree x) (by rw [costs J,← gj,hz]; norm_num)
  obtain ⟨u,hu⟩ := high
  obtain ⟨v,h,hv⟩ := inner G hg gap u
  let e : G.edgeSet := ⟨s(u,v),h⟩
  have sumG := lineDeg G h
  have large : 4 ≤ G.lineGraph.degree e := by unfold e; omega
  obtain ⟨he,hc⟩ := uniqueG e large
  have dv : G.degree v = 2 := by unfold e at he; omega
  have tg := spokes G hg hu h hc
  -- Two more line steps recover a short path of three maximizing vertices.
  obtain ⟨w,hw⟩ := transfer ⟨_,G.lineGraph.lineGraph⟩ ⟨_,J.lineGraph.lineGraph⟩
    (makeTriple G.lineGraph e he tg) N dom
  obtain ⟨a,b,c,ab,ac,bc,ha,hb,hd⟩ := highs ⟨_,J.lineGraph.lineGraph⟩
    (limitFive J.lineGraph topJ uniqueJ) w hw
  obtain ⟨⟨⟨p,q⟩,l⟩,big⟩ := sourceFour J.lineGraph a ha
  change J.Adj p q at l
  change 4 ≤ J.lineGraph.degree ⟨s(p,q),l⟩ at big
  let f : J.edgeSet := ⟨s(p,q),l⟩
  obtain ⟨hf,hr⟩ := uniqueJ f big
  have tj := fromTriple J.lineGraph f hf (fun x d => by have := hr x d; omega)
    a b c ab ac bc ha hb hd
  have small (x : W) : J.degree x ≤ 3 := by
    obtain ⟨y,m,hy⟩ := inner J hj (by rw [← gj]; exact gap) x
    have := lineDeg J m
    have := topJ ⟨s(x,y),m⟩
    have := low x
    omega
  have pair : J.degree p = 3 ∧ J.degree q = 3 := by
    have := lineDeg J l
    have := small p
    have := small q
    unfold f at hf
    omega
  have shift (k : ℕ) :
      lineSeq ⟨_,G.lineGraph⟩ k = lineSeq ⟨_,J.lineGraph⟩ k := eq (k+1)
  by_cases ag : ∀ x, G.lineGraph.Adj e x → G.lineGraph.degree x = 3
  · by_cases aj : ∀ x, J.lineGraph.Adj f x → J.lineGraph.degree x = 3
    · obtain ⟨k,ne⟩ := four V W G J u v p q h l hg hj hu dv pair.1 pair.2
        he hc tg hf hr tj ag aj
      exact ne (eq k)
    · obtain ⟨k,ne⟩ := diff _ _ G.lineGraph J.lineGraph e f he hc ag hf hr tj aj
      exact ne (shift k)
  · by_cases aj : ∀ x, J.lineGraph.Adj f x → J.lineGraph.degree x = 3
    · obtain ⟨k,ne⟩ := diff _ _ J.lineGraph G.lineGraph f e hf hr aj he hc tg ag
      exact ne (shift k).symm
    · obtain ⟨k,ne⟩ := three V W G J u v p q h l hg hj hu dv pair.1 pair.2
        he hc tg hf hr tj ag aj
      exact ne (eq k)

theorem main : H1 → H2 → H3 → OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1.H1 := by
  intro diff three four V W _ _ _ _ G J _ _ hg hj eq _ _ _ _ gap a _ peak _ hz
  obtain ⟨N,hN⟩ := peak
  obtain ⟨cg,⟨v,hv⟩,cj,⟨w,hw⟩⟩ := hN (N+4) (by omega)
  have gj : lineSeq ⟨V,G⟩ = lineSeq ⟨W,J⟩ := funext eq
  constructor
  · refine forceFour diff three four G J hg hj eq gap hz N ?_
    intro x
    refine ⟨w,?_⟩
    exact_mod_cast (cg x).trans hw.ge
  · refine forceFour diff three four J G hj hg (fun k => (eq k).symm)
      (by rw [← gj]; exact gap) (by rw [← gj]; exact hz) N ?_
    intro x
    refine ⟨v,?_⟩
    exact_mod_cast (cj x).trans hv.ge


end OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1
