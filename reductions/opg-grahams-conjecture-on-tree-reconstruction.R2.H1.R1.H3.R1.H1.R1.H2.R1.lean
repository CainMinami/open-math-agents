import OMAReductions.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1

-- Reduction opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.H2.R1 of step opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.H2
-- Credit: @JasonZhu314
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fe395e8b05589ed496d57217d107deeb863bb22d/reductions/opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.lean

namespace OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H2_R1

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction SimpleGraph Finset
open scoped Classical

-- At the fourth iterate the three maximum-degree vertices form a triangle.
-- The growth product P removes the contribution of the degree cap. At
-- N = 24 t 2^t, the remaining order is compared to exp(-t) / (t P t).
-- Each maximum has twelve neighbors outside the triangle. On one side
-- all twelve have degree 13. On the other, each maximum has a deficit.

/-
Why this scale? Starting from degree 14, the maximum at stage j is
2 + 12 * 2^j. The zero gaps still induce a triangle and all gaps add
across edges. The proportions of external neighbors of gap one at
the three maxima propagate by pairwise averaging. Their common limit
is 1 in H1 and at most 11/12 in H2.

A route to the estimates is to inspect gaps at j = t + floor(log₂ t).
For a band starting at gap 2^(k-1), mark the three maxima at j-k+1
and their descendants. In the unmarked part, equality at the bottom
of the band comes from k-1 iterations of the subgraph of gap-one
vertices. For excess D above that bottom, tracing an edge to the
endpoint of smaller excess halves D at each step. This bounds the
extra count by a polynomial in D. For the lower bound one can seed
the exact bottom with unit weights and average along edges. For the
upper bound apply convexity to exponential weights. The exponential
rate of the band k = floor(log₂ t) + l is governed by
l log 2 - 2^l ≤ -1, with equality only at l = 0.
-/

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ x, G.degree x ≤ 14) →
    (∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
      ∀ x, G.degree x = 14 ↔ x = a ∨ x = b ∨ x = c) →
    (∀ x, G.degree x = 14 → ∀ y, G.Adj x y → 14 ≤ G.degree y + 1) →
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      let N := 24*t*2^t
      let P : ℕ → ℝ := fun k => ∏ i ∈ Finset.range k, (1 + 6 * (2:ℝ)^i)
      C ≤ (t:ℝ) * Real.exp t * (lineSeq ⟨V,G⟩ N : ℝ) * P t / P N

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ x, G.degree x ≤ 14) →
    (∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
      ∀ x, G.degree x = 14 ↔ x = a ∨ x = b ∨ x = c) →
    (∀ x, G.degree x = 14 → ∃ y, G.Adj x y ∧ G.degree y + 2 ≤ 14) →
    ∀ C : ℝ, 0 < C → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      let N := 24*t*2^t
      let P : ℕ → ℝ := fun k => ∏ i ∈ Finset.range k, (1 + 6 * (2:ℝ)^i)
      (t:ℝ) * Real.exp t * (lineSeq ⟨V,G⟩ N : ℝ) * P t / P N < C

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.lean
-- Credit: @JasonZhu314. The incidence and star calculations from the parent.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-grahams-conjecture-on-tree-reconstruction.R2.lean
-- Credit: @Deldor14. The following private counting lemmas from the
-- parent reduction convert the first three orders to degree moments.
-- Only the degree and connectivity lemmas of that calculation are needed here.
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

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma peak_ends {n : ℕ} (cap : ∀ x, G.degree x ≤ n) {u v} (a : G.Adj u v)
    (h : G.lineGraph.degree ⟨s(u,v),a⟩ = 2*n-2) (hn : 2 ≤ n) :
    G.degree u = n ∧ G.degree v = n := by
  have := lineDeg G a
  have := cap u
  have := cap v
  omega

private lemma triangle_up {n : ℕ} (cap : ∀ x, G.degree x ≤ n) (hn : 2 ≤ n)
    (tri : (∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
      ∀ x, G.degree x = n ↔ x = a ∨ x = b ∨ x = c)) :
    (∀ x, G.lineGraph.degree x ≤ 2*n-2) ∧
    (∃ a b c, G.lineGraph.Adj a b ∧ G.lineGraph.Adj a c ∧ G.lineGraph.Adj b c ∧
      ∀ x, G.lineGraph.degree x = 2*n-2 ↔ x = a ∨ x = b ∨ x = c) := by
  obtain ⟨x,y,z,xy,xz,yz,h⟩ := tri
  have dx := (h x).mpr (.inl rfl)
  have dy := (h y).mpr (.inr (.inl rfl))
  have dz := (h z).mpr (.inr (.inr rfl))
  let a : G.edgeSet := ⟨s(x,y),xy⟩
  let b : G.edgeSet := ⟨s(x,z),xz⟩
  let c : G.edgeSet := ⟨s(y,z),yz⟩
  have ae : a = ⟨s(y,x),xy.symm⟩ := Subtype.ext Sym2.eq_swap
  have be : b = ⟨s(z,x),xz.symm⟩ := Subtype.ext Sym2.eq_swap
  have ce : c = ⟨s(z,y),yz.symm⟩ := Subtype.ext Sym2.eq_swap
  refine ⟨?_,a,b,c,rayLink xy xz yz.ne,?_,?_,?_⟩
  · rintro ⟨⟨u,v⟩,d⟩
    change G.Adj u v at d
    change G.lineGraph.degree ⟨s(u,v),d⟩ ≤ _
    have := lineDeg G d
    have := cap u
    have := cap v
    omega
  · rw [ae]; exact rayLink xy.symm yz xz.ne
  · rw [be,ce]; exact rayLink xz.symm yz.symm xy.ne
  intro w
  constructor
  · obtain ⟨⟨u,v⟩,d⟩ := w
    change G.Adj u v at d
    intro hd
    obtain ⟨du,dv⟩ := peak_ends G cap d hd hn
    have hu := (h u).mp du
    have hv := (h v).mp dv
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl
    · exact (d.ne rfl).elim
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inl (Subtype.ext Sym2.eq_swap)
    · exact (d.ne rfl).elim
    · exact .inr (.inr rfl)
    · exact .inr (.inl (Subtype.ext Sym2.eq_swap))
    · exact .inr (.inr (Subtype.ext Sym2.eq_swap))
    · exact (d.ne rfl).elim
  · rintro (rfl|rfl|rfl)
    · unfold a; have := lineDeg G xy; omega
    · unfold b; have := lineDeg G xz; omega
    · unfold c; have := lineDeg G yz; omega

private lemma full_up {n : ℕ} (cap : ∀ x, G.degree x ≤ n) (hn : 2 ≤ n)
    (ok : ∀ x, G.degree x = n → ∀ y, G.Adj x y → n ≤ G.degree y + 1) :
    ∀ x, G.lineGraph.degree x = 2*n-2 → ∀ y, G.lineGraph.Adj x y →
      2*n-2 ≤ G.lineGraph.degree y + 1 := by
  rintro ⟨⟨u,v⟩,a⟩ ha ⟨⟨p,q⟩,b⟩ h
  change G.Adj u v at a
  change G.Adj p q at b
  obtain ⟨du,dv⟩ := peak_ends G cap a ha hn
  obtain ⟨_,w,hw,hw'⟩ := lineGraph_adj_iff_exists.mp h
  have dw : G.degree w = n := by
    rcases Sym2.mem_iff.mp hw with rfl|rfl <;> assumption
  change 2*n-2 ≤ G.lineGraph.degree ⟨s(p,q),b⟩ + 1
  have := lineDeg G b
  rcases Sym2.mem_iff.mp hw' with rfl|rfl
  · have := ok _ dw _ b; omega
  · have := ok _ dw _ b.symm; omega

private lemma bad_up {n : ℕ} {u v} (a : G.Adj u v) (dv : G.degree v = n)
    (bad : ∃ w, G.Adj u w ∧ G.degree w + 2 ≤ n) (du : G.degree u = n) :
    ∃ y, G.lineGraph.Adj ⟨s(u,v),a⟩ y ∧ G.lineGraph.degree y + 2 ≤ 2*n-2 := by
  obtain ⟨w,hw,dw⟩ := bad
  have ne : v ≠ w := by rintro rfl; omega
  refine ⟨_,rayLink a hw ne,?_⟩
  have := lineDeg G hw
  omega

private lemma defect_twice {n : ℕ} (cap : ∀ x, G.degree x ≤ n) (hn : 2 ≤ n)
    (tri : (∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
      ∀ x, G.degree x = n ↔ x = a ∨ x = b ∨ x = c))
    (bad : ∃ x, G.degree x = n ∧ ∃ y, G.Adj x y ∧ G.degree y + 2 ≤ n) :
    ∀ a, G.lineGraph.lineGraph.degree a = 2*(2*n-2)-2 →
      ∃ b, G.lineGraph.lineGraph.Adj a b ∧ G.lineGraph.lineGraph.degree b + 2 ≤ 2*(2*n-2)-2 := by
  obtain ⟨x,hx,bx⟩ := bad
  obtain ⟨cap1,_⟩ := triangle_up G cap hn tri
  have step : ∀ a : G.edgeSet, G.lineGraph.degree a = 2*n-2 → x ∈ a.val →
      ∃ b, G.lineGraph.Adj a b ∧ G.lineGraph.degree b + 2 ≤ 2*n-2 := by
    rintro ⟨⟨u,v⟩,a⟩ ha h
    change G.Adj u v at a
    obtain ⟨du,dv⟩ := peak_ends G cap a ha hn
    rcases Sym2.mem_iff.mp h with h|h <;> subst x
    · exact bad_up G a dv bx du
    · change ∃ b, G.lineGraph.Adj ⟨s(u,v),a⟩ b ∧ _
      rw [show (⟨s(u,v),a⟩ : G.edgeSet) = ⟨s(v,u),a.symm⟩ from Subtype.ext Sym2.eq_swap]
      exact bad_up G a.symm du bx dv
  have cover (a b : G.edgeSet) (h : G.lineGraph.Adj a b)
      (da : G.lineGraph.degree a = 2*n-2) (db : G.lineGraph.degree b = 2*n-2) :
      x ∈ a.val ∨ x ∈ b.val := by
    obtain ⟨r,r',t,_,_,_,hp⟩ := tri
    have pair : ∃ i j, ∀ u, G.degree u = n → u ≠ x → u = i ∨ u = j := by
      rcases (hp x).mp hx with xr|xs|xt
      · exact ⟨r',t,fun u d ne => ((hp u).mp d).resolve_left (xr ▸ ne)⟩
      · refine ⟨r,t,fun u d ne => ?_⟩
        rcases (hp u).mp d with h|h|h
        · exact .inl h
        · exact (ne (h.trans xs.symm)).elim
        · exact .inr h
      · refine ⟨r,r',fun u d ne => ?_⟩
        rcases (hp u).mp d with h|h|h
        · exact .inl h
        · exact .inr h
        · exact (ne (h.trans xt.symm)).elim
    obtain ⟨i,j,hij⟩ := pair
    have uniq : ∀ e : G.edgeSet, G.lineGraph.degree e = 2*n-2 → x ∉ e.val → e.val = s(i,j) := by
      rintro ⟨⟨u,v⟩,e⟩ de ne
      change G.Adj u v at e
      obtain ⟨du,dv⟩ := peak_ends G cap e de hn
      have nu : u ≠ x := fun hu => ne (Sym2.mem_iff.mpr (.inl hu.symm))
      have nv : v ≠ x := fun hv => ne (Sym2.mem_iff.mpr (.inr hv.symm))
      rcases hij u du nu with ui|uj <;> rcases hij v dv nv with vi|vj
      · exact (e.ne (ui.trans vi.symm)).elim
      · exact Sym2.eq_iff.mpr (.inl ⟨ui,vj⟩)
      · exact Sym2.eq_iff.mpr (.inr ⟨uj,vi⟩)
      · exact (e.ne (uj.trans vj.symm)).elim
    by_contra H
    have H := not_or.mp H
    exact h.ne (Subtype.ext ((uniq a da H.1).trans (uniq b db H.2).symm))
  rintro ⟨⟨u,v⟩,a⟩ ha
  change G.lineGraph.Adj u v at a
  obtain ⟨du,dv⟩ := peak_ends G.lineGraph cap1 a ha (by omega)
  rcases cover u v a du dv with h|h
  · exact bad_up G.lineGraph a dv (step u du h) du
  · change ∃ b, G.lineGraph.lineGraph.Adj ⟨s(u,v),a⟩ b ∧ _
    rw [show (⟨s(u,v),a⟩ : G.lineGraph.edgeSet) = ⟨s(v,u),a.symm⟩ from Subtype.ext Sym2.eq_swap]
    exact bad_up G.lineGraph a.symm du (step v dv h) dv
end


section
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V) (he : G.degree e = 4) (ho : ∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3)

include he ho in
private lemma five_ends (w : G.edgeSet) (hw : 5 ≤ G.lineGraph.degree w) :
    ∃ x, G.Adj e x ∧ G.degree x = 3 ∧ w.val = s(e,x) := by
  obtain ⟨⟨u,v⟩,a⟩ := w
  change G.Adj u v at a
  change 5 ≤ G.lineGraph.degree ⟨s(u,v),a⟩ at hw
  have := lineDeg G a
  by_cases hu : u = e
  · subst u
    have := ho v a.ne.symm
    exact ⟨v,a,by omega,rfl⟩
  have := ho u hu
  by_cases hv : v = e
  · subst v
    exact ⟨u,a.symm,by omega,Sym2.eq_swap⟩
  have := ho v hv
  omega

include he ho in
private lemma initial_triangle
    (ht : ∃ x y z, G.Adj e x ∧ G.Adj e y ∧ G.Adj e z ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.degree x = 3 ∧ G.degree y = 3 ∧ G.degree z = 3)
    (hn : ¬ (∀ x, G.Adj e x → G.degree x = 3)) :
    (∀ x, G.lineGraph.degree x ≤ 5) ∧
    (∃ a b c, G.lineGraph.Adj a b ∧ G.lineGraph.Adj a c ∧ G.lineGraph.Adj b c ∧
      ∀ x, G.lineGraph.degree x = 5 ↔ x = a ∨ x = b ∨ x = c) := by
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz,dx,dy,dz⟩ := ht
  let B := (G.neighborFinset e).filter (fun w => G.degree w = 3)
  have lt : B.card < 4 := by
    rw [← he, ← G.card_neighborFinset_eq_degree]
    apply card_lt_card
    refine ⟨filter_subset _ _, fun h => hn fun u a => ?_⟩
    exact (mem_filter.mp (h ((G.mem_neighborFinset e u).mpr a))).2
  have sub : ({x,y,z} : Finset V) ⊆ B := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [B,hx,hy,hz,dx,dy,dz]
  have eq := eq_of_subset_of_card_le sub (by
    rw [show ({x,y,z} : Finset V).card = 3 by simp [hxy,hxz,hyz]]
    exact Nat.le_of_lt_succ lt)
  refine ⟨?_,⟨s(e,x),hx⟩,⟨s(e,y),hy⟩,⟨s(e,z),hz⟩,
    rayLink hx hy hxy,rayLink hx hz hxz,rayLink hy hz hyz,?_⟩
  · intro w
    by_contra hnot
    have hw := lt_of_not_ge hnot
    obtain ⟨v,h,d,eqv⟩ := five_ends G e he ho w hw.le
    rw [show w = ⟨s(e,v),h⟩ from Subtype.ext eqv] at hw
    have := lineDeg G h
    omega
  · intro w
    constructor
    · intro hw
      obtain ⟨v,h,d,eqv⟩ := five_ends G e he ho w hw.ge
      have hv : v ∈ B := mem_filter.mpr ⟨(G.mem_neighborFinset e v).mpr h,d⟩
      rw [← eq,mem_insert,mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl
      · exact .inl (Subtype.ext eqv)
      · exact .inr (.inl (Subtype.ext eqv))
      · exact .inr (.inr (Subtype.ext eqv))
    · rintro (rfl|rfl|rfl)
      · have := lineDeg G hx; omega
      · have := lineDeg G hy; omega
      · have := lineDeg G hz; omega

include he ho in
private lemma clean_five
    (ok : ∀ x, G.Adj e x → G.degree x = 3 → ∀ y, G.Adj x y → 3 ≤ G.degree y) :
    ∀ a, G.lineGraph.degree a = 5 → ∀ b, G.lineGraph.Adj a b →
      5 ≤ G.lineGraph.degree b + 1 := by
  intro a ha
  obtain ⟨x,ax,dx,eq⟩ := five_ends G e he ho a ha.ge
  have near : ∀ w, w ∈ a.val → ∀ y, G.Adj w y → 6 ≤ G.degree w + G.degree y := by
    intro w hw y wy
    rw [eq] at hw
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · have := ho y wy.ne.symm
      omega
    · have := ok _ ax dx y wy
      omega
  rintro ⟨⟨u,v⟩,b⟩ h
  change G.Adj u v at b
  change 5 ≤ G.lineGraph.degree ⟨s(u,v),b⟩ + 1
  obtain ⟨_,w,hw,hb⟩ := lineGraph_adj_iff_exists.mp h
  have := lineDeg G b
  rcases Sym2.mem_iff.mp hb with rfl|rfl
  · have := near _ hw v b
    omega
  · have := near _ hw u b.symm
    omega

include he in
private lemma deficient_five
    (bad : ∃ x y, G.Adj e x ∧ G.degree x = 3 ∧ G.Adj x y ∧ G.degree y = 2) :
    ∃ a, G.lineGraph.degree a = 5 ∧
      ∃ b, G.lineGraph.Adj a b ∧ G.lineGraph.degree b + 2 ≤ 5 := by
  obtain ⟨x,y,h,d,a,b⟩ := bad
  have ne : e ≠ y := by rintro rfl; omega
  refine ⟨_,?_,_,rayLink h.symm a ne,?_⟩
  · have := lineDeg G h.symm; omega
  · have := lineDeg G a; omega
end

private lemma full {V : Type} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) (h : G.Adj u v) (hg : G.IsTree)
    (hu : G.degree u = 4) (hv : G.degree v = 2)
    (he : G.lineGraph.degree ⟨s(u,v),h⟩ = 4)
    (ho : ∀ x, x ≠ (⟨s(u,v),h⟩ : G.edgeSet) →
      G.lineGraph.degree x = 2 ∨ G.lineGraph.degree x = 3)
    (hn : ¬ (∀ x, G.lineGraph.Adj ⟨s(u,v),h⟩ x → G.lineGraph.degree x = 3)) :
    ∀ x, G.lineGraph.Adj ⟨s(u,v),h⟩ x → G.lineGraph.degree x = 3 →
      ∀ y, G.lineGraph.Adj x y → 3 ≤ G.lineGraph.degree y := by
  have incident (a : V) (e : G.edgeSet) (ha : a ∈ e.val) : e.val ∈ G.incidenceFinset a := by
    rw [G.incidenceFinset_eq_filter, mem_filter, mem_edgeFinset]
    exact ⟨e.property, ha⟩
  have spoke (e : G.edgeSet) (ha : u ∈ e.val) : 3 ≤ G.lineGraph.degree e := by
    rcases e with ⟨e, han⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp ha
    have hw := positive G hg.connected w
    have hd := lineDeg G (show G.Adj u w from han)
    omega
  have other (e : G.edgeSet) (ha : G.lineGraph.Adj ⟨s(u,v),h⟩ e)
      (hb : u ∉ e.val) : v ∈ e.val := by
    obtain ⟨_, a, hua, hea⟩ := lineGraph_adj_iff_exists.mp ha
    rcases Sym2.mem_iff.mp hua with rfl | rfl
    · exact (hb hea).elim
    · exact hea
  intro x hx hd
  have hxu : u ∈ x.val := by
    by_contra hxu
    have hxv := other x hx hxu
    have hne : s(u,v) ≠ x.val := by
      intro e
      have eq : (⟨s(u,v),h⟩ : G.edgeSet) = x := Subtype.ext e
      rw [eq, hd] at he
      contradiction
    have pair : {s(u,v), x.val} = G.incidenceFinset v := by
      apply Finset.eq_of_subset_of_card_le
      · intro e ha
        rcases Finset.mem_insert.mp ha with rfl | hax
        · exact incident v ⟨s(u,v),h⟩ (Sym2.mem_iff.mpr (.inr rfl))
        · rw [Finset.mem_singleton.mp hax]
          exact incident v x hxv
      · rw [G.card_incidenceFinset_eq_degree, hv, Finset.card_pair hne]
    apply hn
    intro z hz
    by_cases hzu : u ∈ z.val
    · have hlow := spoke z hzu
      have hupp := ho z hz.ne.symm
      omega
    have hm := incident v z (other z hz hzu)
    rw [← pair, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with e | e
    · exact (hz.ne.symm (Subtype.ext e)).elim
    · exact (Subtype.ext e : z = x) ▸ hd
  rcases x with ⟨e, ha⟩
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hxu
  have hw : G.degree w = 1 := by
    have := lineDeg G (show G.Adj u w from ha)
    omega
  have single : {s(u,w)} = G.incidenceFinset w := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.singleton_subset_iff.mpr
        (incident w ⟨s(u,w),ha⟩ (Sym2.mem_iff.mpr (.inr rfl)))
    · rw [G.card_incidenceFinset_eq_degree, hw, Finset.card_singleton]
  intro y hy
  obtain ⟨hne, a, hau, hay⟩ := lineGraph_adj_iff_exists.mp hy
  rcases Sym2.mem_iff.mp hau with hau | haw
  · rw [hau] at hay
    exact spoke y hay
  · rw [haw] at hay
    have hm := incident w y hay
    rw [← single, Finset.mem_singleton] at hm
    exact (hne.symm (Subtype.ext hm)).elim

private lemma deficient {V : Type} [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) (h : G.Adj u v) (hu : G.degree u = 3)
    (hv : G.degree v = 3) (he : G.lineGraph.degree ⟨s(u,v),h⟩ = 4)
    (ho : ∀ x, x ≠ (⟨s(u,v),h⟩ : G.edgeSet) →
      G.lineGraph.degree x = 2 ∨ G.lineGraph.degree x = 3)
    (ht : ∃ x y z, G.lineGraph.Adj ⟨s(u,v),h⟩ x ∧ G.lineGraph.Adj ⟨s(u,v),h⟩ y ∧
      G.lineGraph.Adj ⟨s(u,v),h⟩ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      G.lineGraph.degree x = 3 ∧ G.lineGraph.degree y = 3 ∧ G.lineGraph.degree z = 3)
    (hn : ¬ (∀ x, G.lineGraph.Adj ⟨s(u,v),h⟩ x → G.lineGraph.degree x = 3)) :
    ∃ x y, G.lineGraph.Adj ⟨s(u,v),h⟩ x ∧ G.lineGraph.degree x = 3 ∧
      G.lineGraph.Adj x y ∧ G.lineGraph.degree y = 2 := by
  let e : G.edgeSet := ⟨s(u,v),h⟩
  obtain ⟨w,hw⟩ := not_forall.mp hn
  obtain ⟨hew,hw3⟩ := Classical.not_imp.mp hw
  have hw2 := (ho w hew.ne.symm).resolve_right hw3
  obtain ⟨_,t,hte,htw⟩ := lineGraph_adj_iff_exists.mp hew
  have ht3 : G.degree t = 3 := by
    rcases Sym2.mem_iff.mp hte with rfl|rfl
    · exact hu
    · exact hv
  have hew' : e.val ≠ w.val := fun eq => hew.ne (Subtype.ext eq)
  have hlt : ({e.val,w.val} : Finset (Sym2 V)).card < (G.incidenceFinset t).card := by
    rw [G.card_incidenceFinset_eq_degree, ht3, card_insert_of_notMem (by simpa using hew'),
      card_singleton]
    decide
  obtain ⟨z,hz,hnz⟩ := exists_mem_notMem_of_card_lt_card hlt
  rw [G.incidenceFinset_eq_filter, mem_filter, mem_edgeFinset] at hz
  let x : G.edgeSet := ⟨z,hz.1⟩
  have hxe : x ≠ e := fun eq => hnz (mem_insert.mpr (.inl (congrArg Subtype.val eq)))
  have hxw : x ≠ w := fun eq =>
    hnz (mem_insert.mpr (.inr (mem_singleton.mpr (congrArg Subtype.val eq))))
  have hex : G.lineGraph.Adj e x :=
    lineGraph_adj_iff_exists.mpr ⟨hxe.symm,t,hte,hz.2⟩
  refine ⟨x,w,hex,?_,lineGraph_adj_iff_exists.mpr ⟨hxw,t,hz.2,htw⟩,hw2⟩
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc,da,db,dc⟩ := ht
  have away (i : G.edgeSet) (hi : G.lineGraph.degree i = 3) : i ≠ w :=
    fun eq => hw3 (eq ▸ hi)
  have hall : ({a,b,c,w} : Finset G.edgeSet) = G.lineGraph.neighborFinset e := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      rw [G.lineGraph.mem_neighborFinset]
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> assumption
    · rw [G.lineGraph.card_neighborFinset_eq_degree, show G.lineGraph.degree e = 4 from he,
        card_insert_of_notMem (by simp [hab,hac,away a da]),
        card_insert_of_notMem (by simp [hbc,away b db]),
        card_insert_of_notMem (by simpa using away c dc), card_singleton]
  have hx := (G.lineGraph.mem_neighborFinset e x).mpr hex
  rw [← hall] at hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with eq|eq|eq|eq
  · exact eq.symm ▸ da
  · exact eq.symm ▸ db
  · exact eq.symm ▸ dc
  · exact (hxw eq).elim

private lemma compare_triangles (lo : H1) (hi : H2)
    {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (cg : ∀ x, G.degree x ≤ 5) (tg : (∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
      ∀ x, G.degree x = 5 ↔ x = a ∨ x = b ∨ x = c))
    (cj : ∀ x, J.degree x ≤ 5) (tj : (∃ a b c, J.Adj a b ∧ J.Adj a c ∧ J.Adj b c ∧
      ∀ x, J.degree x = 5 ↔ x = a ∨ x = b ∨ x = c))
    (ok : ∀ a, G.degree a = 5 → ∀ b, G.Adj a b → 5 ≤ G.degree b + 1)
    (bad : ∃ a, J.degree a = 5 ∧ ∃ b, J.Adj a b ∧ J.degree b + 2 ≤ 5) :
    ∃ k, lineSeq ⟨V,G⟩ k ≠ lineSeq ⟨W,J⟩ k := by
  obtain ⟨cg',tg'⟩ := triangle_up G cg (by decide) tg
  obtain ⟨cg'',tg''⟩ := triangle_up G.lineGraph cg' (by decide) tg'
  obtain ⟨cj',tj'⟩ := triangle_up J cj (by decide) tj
  obtain ⟨cj'',tj''⟩ := triangle_up J.lineGraph cj' (by decide) tj'
  have good := full_up G.lineGraph cg' (by decide) (full_up G cg (by decide) ok)
  have poor := defect_twice J cj (by decide) tj bad
  obtain ⟨C,hC,T,hT⟩ := lo _ G.lineGraph.lineGraph cg'' tg'' good
  obtain ⟨S,hS⟩ := hi _ J.lineGraph.lineGraph cj'' tj'' poor C hC
  let t := max T S
  have a := hT t (le_max_left _ _)
  have b := hS t (le_max_right _ _)
  let N := 24*t*2^t
  refine ⟨N+2,fun eq => ?_⟩
  change lineSeq ⟨_,G.lineGraph.lineGraph⟩ N = lineSeq ⟨_,J.lineGraph.lineGraph⟩ N at eq
  dsimp only at a b
  rw [show lineSeq ⟨_,G.lineGraph.lineGraph⟩ (24*t*2^t) = lineSeq ⟨_,J.lineGraph.lineGraph⟩ (24*t*2^t) from eq] at a
  exact (not_lt_of_ge a) b

theorem main : H1 → H2 → OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1.H2 := by
  intro lo hi V W _ _ _ _ G J _ _ u v p q h l hg _ hu hv hp hq e f he ho ht hf hr hs hn hm
  obtain ⟨cg,tg⟩ := initial_triangle G.lineGraph e he ho ht hn
  obtain ⟨cj,tj⟩ := initial_triangle J.lineGraph f hf hr hs hm
  have good := clean_five G.lineGraph e he ho (full G u v h hg hu hv he ho hn)
  have bad := deficient_five J.lineGraph f hf (deficient J p q l hp hq hf hr hs hm)
  obtain ⟨k,ne⟩ := compare_triangles lo hi G.lineGraph.lineGraph J.lineGraph.lineGraph
    cg tg cj tj good bad
  exact ⟨k+2,ne⟩

end OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H2_R1
