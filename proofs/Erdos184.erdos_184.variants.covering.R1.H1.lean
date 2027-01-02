import OMAReductions.R_Erdos184_erdos_184_variants_covering_R1
import Mathlib

-- Step Erdos184.erdos_184.variants.covering.R1.H1: hypothesis H1 of reduction Erdos184.erdos_184.variants.covering.R1
-- Credit: @ivillar

/-!
# Contraction step for Pyber's covering theorem

Let `v w` be adjacent vertices of `G` with at most one common neighbour, and let `G'` be `G` with
the edge `vw` contracted into `v`. Every edge `e` of `G'` lifts to an edge `f e` of `G`: an edge
`vb` lifts to `tb`, where the end `t` is `w` if `w b` is an edge and `v` otherwise. A cycle of `G'`
through `v` lifts to a cycle of `G` containing the lifts of its edges, closed up through `vw` if
needed. One more piece (the triangle on `v`, `w` and the common neighbour, or the edge `vw`) covers
the rest, and `G'` has one more connected component than `G`, which pays for it.
-/

section
open SimpleGraph

/-- Close a path from `y` to `x` into a cycle through the edges `a y` and `x b`. -/
lemma close_path {V : Type} {G : SimpleGraph V} {a b y x : V} (r : G.Walk y x) (hr : r.IsPath)
    (hxy : x ≠ y) (ha : a ∉ r.support) (hb : b ∉ r.support) (hay : G.Adj a y) (hxb : G.Adj x b)
    (hab : a = b ∨ G.Adj b a) :
    ∃ c : G.Walk a a, c.IsCycle ∧ ∀ e, e = s(a, y) ∨ e = s(x, b) ∨ e ∈ r.edges → e ∈ c.edges := by
  rcases hab with rfl | hba
  · have : r.length ≠ 0 := fun h => hxy (Walk.eq_of_length_eq_zero h).symm
    refine ⟨.cons hay (r.concat hxb), Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simpa using hr.concat ha hxb, by simp; omega⟩, fun e h => ?_⟩
    simp [Walk.edges_concat]
    tauto
  · refine ⟨.cons hay ((r.concat hxb).concat hba), Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simpa using (hr.concat hb hxb).concat (by simp [ha, hba.ne']) hba, by simp⟩,
      fun e h => ?_⟩
    simp [Walk.edges_concat]
    tauto

theorem OMA.solution : OMA.R_Erdos184_erdos_184_variants_covering_R1.H1 :=
  by
  classical
  intro V _ _ G G' v w hvw hcom hG' ⟨S', hS', hcov', hcard'⟩
  have hw : ∀ a b, G'.Adj a b → a ≠ w := fun a b h => ((hG' a b).mp h).2.1
  let t b := if G.Adj w b then w else v
  have hatt : ∀ b, G'.Adj v b → G.Adj (t b) b := fun b h => by
    have := (hG' v b).mp h
    simp only [t]
    split_ifs <;> grind
  have hf : ∀ e : Sym2 V, ∃ e', (e ∈ G'.edgeSet → e' ∈ G.edgeSet) ∧ (v ∉ e → e' = e) ∧
      ∀ b, e = s(v, b) → e' = s(t b, b) := fun e => by
    by_cases hv : v ∈ e
    · obtain ⟨c, rfl⟩ := hv
      exact ⟨s(t c, c), hatt c, fun h => absurd (Sym2.mem_mk_left v c) h,
        fun d h => by rw [Sym2.congr_right.mp h]⟩
    refine ⟨e, fun h => ?_, fun _ => rfl, fun c h => absurd (h ▸ Sym2.mem_mk_left v c) hv⟩
    induction e using Sym2.ind with
    | h a b =>
      have := (hG' a b).mp h
      simp at hv ⊢
      grind
  choose f hf1 hf2 hf3 using hf
  have hg : ∀ s ∈ S', ∃ s' : Finset (Sym2 V),
      ((∃ e ∈ G.edgeSet, s' = {e}) ∨
        ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ s' = p.edges.toFinset) ∧
      ∀ e ∈ s, f e ∈ s' := by
    intro s hs
    rcases hS' s hs with ⟨e, he, rfl⟩ | ⟨u, p, hp, rfl⟩
    · exact ⟨{f e}, .inl ⟨_, hf1 e he, rfl⟩, by simp⟩
    suffices ∃ (u' : V) (p' : G.Walk u' u'), p'.IsCycle ∧ ∀ e ∈ p.edges, f e ∈ p'.edges by
      obtain ⟨u', p', hp', h⟩ := this
      exact ⟨_, .inr ⟨u', p', hp', rfl⟩, by simpa⟩
    have htr : ∀ {a b} (q : G'.Walk a b), v ∉ q.support → ∀ e ∈ q.edges, e ∈ G.edgeSet :=
      fun q h e he => hf2 e (fun hv => h (Walk.mem_support_of_mem_edges he hv)) ▸
        hf1 e (q.edges_subset_edgeSet he)
    by_cases hv : v ∈ p.support
    swap
    · exact ⟨u, _, hp.transfer (htr p hv), fun e he => by
        rwa [hf2 e fun h => hv (Walk.mem_support_of_mem_edges he h), Walk.edges_transfer]⟩
    have hc := hp.rotate hv
    have hce : ∀ e ∈ p.edges, e ∈ (p.rotate v hv).edges := fun e =>
      (p.rotate_edges v hv).mem_iff.mpr
    generalize p.rotate v hv = c at hc hce
    obtain - | @⟨_, x, _, h, q⟩ := c
    · exact (hc.ne_nil rfl).elim
    rw [Walk.cons_isCycle_iff] at hc
    obtain ⟨y, h', r, hq⟩ := Walk.exists_eq_cons_of_ne h.ne q.reverse
    have hqr := hc.1.reverse
    rw [hq, Walk.cons_isPath_iff] at hqr
    have hqe : ∀ e, e ∈ q.edges ↔ e = s(v, y) ∨ e ∈ r.edges := fun e => by
      rw [← List.mem_reverse, ← Walk.edges_reverse, hq, Walk.edges_cons, List.mem_cons]
    have hxy : x ≠ y := fun e => hc.2 ((hqe _).mpr (.inl (e ▸ rfl)))
    have hxw : x ≠ w := hw x v h.symm
    have hsup : ∀ b, t b ∉ r.support := fun b => by
      simp only [t]
      split_ifs
      · exact fun h => hw _ _ ((r.dropUntil w h).adj_snd (Walk.not_nil_of_ne hxw.symm)) rfl
      · exact hqr.2
    obtain ⟨c, hc', hsub⟩ := close_path (a := t y) (b := t x) (r.transfer G (htr r hqr.2))
      (hqr.1.transfer _) hxy (by simpa using hsup y) (by simpa using hsup x) (hatt y h')
      (hatt x h).symm (by simp only [t]; split_ifs <;> simp [hvw, hvw.symm])
    refine ⟨_, c, hc', fun e he => hsub _ ?_⟩
    rw [Walk.edges_transfer]
    rcases List.mem_cons.mp (Walk.edges_cons h q ▸ hce e he) with rfl | he'
    · rw [hf3 _ x rfl, Sym2.eq_swap]
      exact .inr (.inl rfl)
    rcases (hqe e).mp he' with rfl | hr
    · exact .inl (hf3 _ y rfl)
    · rw [hf2 e fun h => hqr.2 (Walk.mem_support_of_mem_edges hr h)]
      exact .inr (.inr hr)
  choose! g hg using hg
  obtain ⟨X, hX, hXvw, hXz⟩ : ∃ X : Finset (Sym2 V),
      ((∃ e ∈ G.edgeSet, X = {e}) ∨
        ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ X = p.edges.toFinset) ∧
      s(v, w) ∈ X ∧ ∀ z, G.Adj v z → G.Adj w z → s(v, z) ∈ X := by
    by_cases hz : ∃ z, G.Adj v z ∧ G.Adj w z
    · obtain ⟨z, hvz, hwz⟩ := hz
      have hc : (Walk.cons hvw (.cons hwz (.cons hvz.symm .nil))).IsCycle := by
        simp [Walk.cons_isCycle_iff, hvw.ne, hvz.ne, hwz.ne, hvw.ne', hvz.ne']
      refine ⟨_, .inr ⟨v, _, hc, rfl⟩, by simp, fun z' h1 h2 => ?_⟩
      obtain rfl := hcom z' z h1 h2 hvz hwz
      simp [Sym2.eq_swap]
    · exact ⟨_, .inl ⟨s(v, w), hvw, rfl⟩, by simp, fun z h1 h2 => absurd ⟨z, h1, h2⟩ hz⟩
  have C : ∀ a b, a = v ∨ a = w → G.Adj a b → ¬(b = v ∨ b = w) →
      ∃ s ∈ insert X (S'.image g), s(a, b) ∈ s := fun a b ha hab hb => by
    by_cases h : a = v ∧ G.Adj w b
    · exact ⟨X, Finset.mem_insert_self _ _, h.1 ▸ hXz b (h.1 ▸ hab) h.2⟩
    have hta : t b = a := by
      simp only [t]
      split_ifs <;> grind
    obtain ⟨s, hs, hes⟩ := hcov' s(v, b) ((hG' v b).mpr ⟨fun e => hb (.inl e.symm), hvw.ne,
      fun e => hb (.inr e), by rcases ha with rfl | rfl <;> simp [hab]⟩)
    exact ⟨g s, Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hs),
      hta ▸ hf3 _ b rfl ▸ (hg s hs).2 _ hes⟩
  refine ⟨insert X (S'.image g), Finset.forall_mem_insert .. |>.mpr
    ⟨hX, Finset.forall_mem_image.mpr fun s hs => (hg s hs).1⟩, ?_, ?_⟩
  · refine Sym2.ind fun a b (hab : G.Adj a b) => ?_
    by_cases ha : a = v ∨ a = w
    · by_cases hb : b = v ∨ b = w
      · refine ⟨X, Finset.mem_insert_self _ _, ?_⟩
        have := hab.ne
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [Sym2.eq_swap]
      · exact C a b ha hab hb
    by_cases hb : b = v ∨ b = w
    · rw [Sym2.eq_swap]
      exact C b a hb hab.symm ha
    obtain ⟨s, hs, hes⟩ := hcov' s(a, b) ((hG' a b).mpr
      ⟨hab.ne, fun h => ha (.inr h), fun h => hb (.inr h), .inl hab⟩)
    refine ⟨g s, Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hs), ?_⟩
    rw [← hf2 s(a, b) (by rw [Sym2.mem_iff]; grind)]
    exact (hg s hs).2 _ hes
  · have hR : ∀ a b, G'.Reachable a b → G.Reachable a b := by
      rintro a b ⟨p⟩
      induction p with
      | nil => rfl
      | cons h _ ih =>
        refine .trans ?_ ih
        rcases ((hG' _ _).mp h).2.2.2 with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact h.reachable
        · exact hvw.reachable.trans h.reachable
        · exact h.symm.reachable.trans hvw.symm.reachable
    have : Nat.card G.ConnectedComponent < Nat.card G'.ConnectedComponent := by
      simp only [Nat.card_eq_fintype_card]
      refine Fintype.card_lt_of_surjective_not_injective (Quot.map id hR)
        (Quot.ind fun a => ⟨Quot.mk _ a, rfl⟩) fun hi => ?_
      obtain ⟨p⟩ := (ConnectedComponent.exact (hi (a₁ := G'.connectedComponentMk v)
        (a₂ := G'.connectedComponentMk w) (Quot.sound hvw.reachable))).symm
      exact hw _ _ (p.adj_snd (Walk.not_nil_of_ne hvw.ne')) rfl
    have := Finset.card_insert_le X (S'.image g)
    have := Finset.card_image_le (s := S') (f := g)
    omega

end
