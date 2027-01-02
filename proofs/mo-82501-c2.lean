import OMAStatements.S_mo_82501_c2
section
open OMA.S_mo_82501_c2 Polynomial SimpleGraph
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree) {A : Finset (Sym2 (Fin n))}
  {e f : Sym2 (Fin n)} {x y : Fin n}

def covers (G : SimpleGraph (Fin n)) (A : Finset (Sym2 (Fin n))) (x y : Fin n) : Prop :=
  ∀ f ∈ A, ¬ (G.deleteEdges {f}).Reachable x y

lemma path_cut : f ∈ pathEdges h (x,y) ↔ ¬ (G.deleteEdges {f}).Reachable x y := by
  have hp := (h.existsUnique_path x y).exists.choose_spec
  simp only [pathEdges, List.mem_toFinset]
  refine ⟨fun hm r => ?_, Walk.mem_edges_of_not_reachable_deleteEdges _⟩
  induction f
  obtain ⟨q,hq⟩ := reachable_deleteEdges_iff_exists_walk.mp r
  rw [(h.existsUnique_path x y).unique hp q.toPath.2] at hm
  exact hq (q.edges_toPath_subset_edges hm)

lemma across (hx : x ∈ side G e) (hy : y ∉ side G e) : ¬ (G.deleteEdges {e}).Reachable x y := by
  simp [side] at hx hy
  exact fun r => hy (hx.trans r)

include h in
lemma same (hs : x ∈ side G e ↔ y ∈ side G e) : (G.deleteEdges {e}).Reachable x y := by
  simp [side] at hs
  by_cases hx : (G.deleteEdges {e}).Reachable e.out.1 x
  · exact hx.symm.trans (hs.mp hx)
  obtain ⟨p,hp,-⟩ := h.existsUnique_path x y
  refine by_contra fun hn => hp.isTrail.not_mem_edges_of_not_reachable (x := e.out.2) (y := e.out.1) ?_ ?_ ?_
  <;> rw [Sym2.eq_swap, Sym2.mk, e.out_eq]
  exacts [fun r => hx r.symm, fun r => mt hs.mpr hx r.symm, p.mem_edges_of_not_reachable_deleteEdges hn]

include h in
lemma internal (hs : x ∈ side G e ↔ y ∈ side G e) (hn : ¬ (G.deleteEdges {f}).Reachable x y) :
    f.out.1 ∈ side G e ↔ x ∈ side G e := by
  obtain ⟨q⟩ := same h hs
  have hf := (q.mapLe (deleteEdges_le _)).mem_edges_of_not_reachable_deleteEdges hn
  rw [Walk.edges_mapLe_eq_edges] at hf
  have r := (q.takeUntil _ (Walk.mem_support_of_mem_edges hf f.out_fst_mem)).reachable
  simp [side]
  exact ⟨fun t => t.trans r.symm, fun t => t.trans r⟩

include h in
lemma rectangle (he : e ∈ A) :
    (x,y) ∈ bank G A (side G e) ×ˢ bank G A (side G e)ᶜ ↔ x ∈ side G e ∧ covers G A x y := by
  simp only [Finset.mem_product, bank, Finset.mem_filter, compl_compl, Finset.mem_compl]
  constructor
  · rintro ⟨⟨hx,hL⟩,hy,hR⟩
    refine ⟨hx, fun f hf r => ?_⟩
    by_cases t : f.out.1 ∈ side G e
    · exact hL f hf (fun u hu v hv => by_contra fun hn => hu ((internal h (iff_of_false hu hv) hn).mp t)) y hy r
    · exact hR f hf (fun u hu v hv => by_contra fun hn => t ((internal h (iff_of_true hu hv) hn).mpr hu)) x hx r.symm
  · rintro ⟨hx,hc⟩
    have hy : y ∉ side G e := fun hy => hc e he (same h (iff_of_true hx hy))
    exact ⟨⟨hx, fun f hf m z hz r => hc f hf (r.trans (m z hz y hy))⟩, hy,
      fun f hf m z hz r => hc f hf (r.trans (m z hz x hx)).symm⟩

lemma single (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) : cutCount G {e} = singleCount G e := by
  have key : bank G {e} (side G e) = side G e ∧ bank G {e} (side G e)ᶜ = (side G e)ᶜ := by
    simp only [bank, Finset.filter_eq_self, Finset.mem_singleton, forall_eq, Finset.mem_compl, compl_compl]
    exact ⟨fun x hx _ y hy => across hx hy, fun x hx _ y hy r => across hy hx r.symm⟩
  have hn := Finset.singleton_nonempty e
  rw [cutCount, dif_pos hn]
  simp [Finset.mem_singleton.mp hn.choose_spec, key.1, key.2, Finset.card_compl, singleCount]

include h in
lemma adjacent_count (he : e ∈ A) (hg : e ∈ G.edgeFinset) :
    ((bank G A (side G e) ×ˢ bank G A (side G e)ᶜ).filter fun t => G.Adj t.1 t.2).card =
      if A.card = 1 then 1 else 0 := by
  have edge {x y} (hc : covers G A x y) (ha : G.Adj x y) : A = {s(x,y)} := by
    have sub : ∀ f ∈ A, f = s(x,y) := fun f hf =>
      by_contra fun hn => hc f hf (deleteEdges_adj.mpr ⟨ha, fun t => hn t.symm⟩).reachable
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨sub e he ▸ he, sub⟩
  have oe : s(e.out.1,e.out.2) = e := e.out_eq
  split_ifs with one
  · have eq : A = {e} := (Finset.eq_of_subset_of_card_le (by simpa using he) one.le).symm
    have adj : G.Adj e.out.1 e.out.2 := by
      rw [← mem_edgeSet, oe]
      simpa using hg
    have hl : e.out.1 ∈ side G e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩
    have hr : e.out.2 ∉ side G e := by
      simpa [side, oe] using isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp h.isAcyclic adj)
    refine Finset.card_eq_one.mpr ⟨(e.out.1,e.out.2), Finset.ext fun ⟨x,y⟩ => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton, rectangle h he]
    constructor
    · rintro ⟨⟨hx,hc⟩,ha⟩
      have es : s(x,y) = e := Finset.singleton_inj.mp ((edge hc ha).symm.trans eq)
      rw [← oe, Sym2.eq_iff] at es
      rcases es with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact (hr hx).elim
    · rintro ⟨⟩
      exact ⟨⟨hl, fun f hf => by simp [eq] at hf; rw [hf]; exact across hl hr⟩, adj⟩
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun ⟨x,y⟩ hm ha => one ?_)
    rw [edge ((rectangle h he).mp hm).2 ha, Finset.card_singleton]

include h in
lemma reduction (ha : A ⊆ G.edgeFinset) :
    ((chords G).filter fun c => A ⊆ pathEdges h c).card = cutCount G A := by
  by_cases hn : A.Nonempty
  · have he := hn.choose_spec
    simp only [cutCount, dif_pos hn]
    generalize hn.choose = e at he ⊢
    have size := Finset.card_filter_add_card_filter_not
      (s := bank G A (side G e) ×ˢ bank G A (side G e)ᶜ) (fun t => G.Adj t.1 t.2)
    rw [adjacent_count h he (ha he), Finset.card_product] at size
    rw [← size, Nat.add_sub_cancel_left]
    have mem (x y : Fin n) : (x,y) ∈ (chords G).filter (fun c => A ⊆ pathEdges h c) ↔
        (x < y ∧ ¬G.Adj x y) ∧ covers G A x y := by
      simp [chords, Finset.subset_iff, path_cut, covers]
    have mq (x y : Fin n) : (x,y) ∈ (bank G A (side G e) ×ˢ bank G A (side G e)ᶜ).filter
        (fun t => ¬ G.Adj t.1 t.2) ↔ (x ∈ side G e ∧ covers G A x y) ∧ ¬G.Adj x y :=
      Finset.mem_filter.trans (and_congr_left' (rectangle h he))
    have opp {x y} (hc : covers G A x y) : ¬ (x ∈ side G e ↔ y ∈ side G e) :=
      fun hs => hc e he (same h hs)
    have rev {x y} (hc : covers G A x y) : covers G A y x := fun f hf r => hc f hf r.symm
    refine Finset.card_nbij' (fun t => if t.1 ∈ side G e then t else t.swap)
      (fun t => if t.1 < t.2 then t else t.swap) ?_ ?_ ?_ ?_
    all_goals rintro ⟨x,y⟩ ht
    · obtain ⟨⟨_,had⟩,hc⟩ := (mem x y).mp ht
      dsimp only
      split_ifs with hx
      · exact (mq x y).mpr ⟨⟨hx,hc⟩,had⟩
      · exact (mq y x).mpr ⟨⟨by_contra fun hy => opp hc (iff_of_false hx hy), rev hc⟩, mt Adj.symm had⟩
    · obtain ⟨⟨hx,hc⟩,had⟩ := (mq x y).mp ht
      dsimp only
      split_ifs with lt
      · exact (mem x y).mpr ⟨⟨lt,had⟩,hc⟩
      · exact (mem y x).mpr ⟨⟨(not_lt.mp lt).lt_of_ne fun r => opp hc (r ▸ Iff.rfl), mt Adj.symm had⟩, rev hc⟩
    · obtain ⟨⟨lt,_⟩,_⟩ := (mem x y).mp ht
      by_cases hx : x ∈ side G e <;> simp [hx, lt, lt.asymm]
    · obtain ⟨⟨hx,hc⟩,_⟩ := (mq x y).mp ht
      have hy : y ∉ side G e := fun hy => opp hc (iff_of_true hx hy)
      by_cases lt : x < y <;> simp [hx, hy, lt]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn, cutCount]

theorem OMA.solution : type_of% @OMA.S_mo_82501_c2.main := by
  intro n G h p _ _ Ω _
  let E := G.edgeFinset
  have count A (ha : A ⊆ E) : (Ω.filter (fun B => A ⊆ common h B)).card = (cutCount G A).choose p := by
    rw [← reduction h ha, ← Finset.card_powersetCard]
    congr 1
    ext B
    simp only [Ω, common, Finset.subset_iff, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨hb,hn⟩,hall⟩ => ⟨fun c hc => ⟨hb hc, fun u hu => (hall hu).2 c hc⟩, hn⟩,
      fun ⟨hb,hn⟩ => ⟨⟨fun c hc => (hb hc).1, hn⟩, fun u hu => ⟨ha hu, fun c hc => (hb hc).2 hu⟩⟩⟩
  have expand (B : Finset (Chord n)) : (X : Polynomial ℚ) ^ (common h B).card =
      ∑ A ∈ E.powerset, if A ⊆ common h B then (X - 1) ^ A.card else 0 := by
    have hs : E.powerset.filter (fun A => A ⊆ common h B) = (common h B).powerset := by
      ext
      simpa using fun ha => ha.trans (Finset.filter_subset _ _)
    rw [← Finset.sum_filter, hs]
    simpa using Finset.prod_add_one (f := fun _ => (X : Polynomial ℚ) - 1) (common h B)
  have gen : (∑ B ∈ Ω, (X : Polynomial ℚ) ^ (common h B).card) =
      ∑ A ∈ E.powerset, C ((cutCount G A).choose p : ℚ) * (X - 1) ^ A.card := by
    simp_rw [expand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A ha => ?_
    simp [← Finset.sum_filter, count A (Finset.mem_powerset.mp ha)]
  constructor
  · intro k
    congr 1
    simpa [finsetSum_coeff, coeff_X_pow, eq_comm] using congrArg (coeff · k) gen
  · congr 1
    have hs (B : Finset (Chord n)) : ((common h B).card : ℚ) =
        ∑ u ∈ E, if {u} ⊆ common h B then 1 else 0 := by
      have : common h B ⊆ E := Finset.filter_subset _ _
      simp [Finset.inter_eq_right.mpr this]
    simp_rw [hs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_boole, count {u} (Finset.singleton_subset_iff.mpr hu), single]
end
