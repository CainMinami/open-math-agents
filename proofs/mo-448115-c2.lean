import OMAStatements.S_mo_448115_c2
import Mathlib

namespace Subdiv448115

open SimpleGraph OMA.S_mo_448115_c2

variable {V : Type}

/-- Bijective choices of an incident edge at every vertex. -/
def Choice (G : SimpleGraph V) : Type :=
  {ψ : V → G.edgeSet // Function.Bijective ψ ∧ ∀ v, v ∈ (ψ v : Sym2 V)}

/-- The subgraph of the subdivision given by a choice. -/
def toSub (G : SimpleGraph V) (ψ : Choice G) : (subdivision G).Subgraph where
  verts := Set.univ
  Adj a b := match a, b with
    | Sum.inl v, Sum.inr e => ψ.1 v = e
    | Sum.inr e, Sum.inl v => ψ.1 v = e
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  adj_sub := by
    rintro (v | e) (w | f) h
    · exact h.elim
    · change ψ.1 v = f at h
      change v ∈ (f : Sym2 V)
      rw [← h]; exact ψ.2.2 v
    · change ψ.1 w = e at h
      change w ∈ (e : Sym2 V)
      rw [← h]; exact ψ.2.2 w
    · exact h.elim
  edge_vert := fun _ => Set.mem_univ _
  symm := ⟨by rintro (v | e) (w | f) h <;> exact h⟩

lemma toSub_perfect (G : SimpleGraph V) (ψ : Choice G) : (toSub G ψ).IsPerfectMatching := by
  refine ⟨?_, fun _ => Set.mem_univ _⟩
  rintro (v | e) -
  · refine ⟨Sum.inr (ψ.1 v), rfl, ?_⟩
    rintro (w | f) h
    · exact h.elim
    · change ψ.1 v = f at h
      rw [h]
  · obtain ⟨v, hv⟩ := ψ.2.1.2 e
    refine ⟨Sum.inl v, hv, ?_⟩
    rintro (w | f) h
    · change ψ.1 w = e at h
      rw [ψ.2.1.1 (h.trans hv.symm)]
    · exact h.elim

lemma exists_choice (G : SimpleGraph V) (M : (subdivision G).Subgraph)
    (hM : M.IsPerfectMatching) : ∃ ψ : Choice G, toSub G ψ = M := by
  have hsp : ∀ x, x ∈ M.verts := hM.2
  have h1 : ∀ v : V, ∃ e : G.edgeSet, M.Adj (Sum.inl v) (Sum.inr e) := by
    intro v
    obtain ⟨(w | e), hw, -⟩ := hM.1 (hsp (Sum.inl v))
    · exact (M.adj_sub hw).elim
    · exact ⟨e, hw⟩
  choose ψ hψ using h1
  have hu : ∀ v e, M.Adj (Sum.inl v) (Sum.inr e) → ψ v = e := by
    intro v e h
    have := (hM.1 (hsp (Sum.inl v))).unique (hψ v) h
    exact Sum.inr.inj this
  refine ⟨⟨ψ, ⟨?_, ?_⟩, fun v => M.adj_sub (hψ v)⟩, ?_⟩
  · intro v w h
    have h2 := (hψ v).symm
    have h3 := (hψ w).symm
    rw [← h] at h3
    exact Sum.inl.inj ((hM.1 (hsp _)).unique h2 h3)
  · intro e
    obtain ⟨(w | f), hw, -⟩ := hM.1 (hsp (Sum.inr e))
    · exact ⟨w, hu w e hw.symm⟩
    · exact (M.adj_sub hw).elim
  · refine Subgraph.ext ?_ ?_
    · ext x
      exact ⟨fun _ => hsp x, fun _ => Set.mem_univ _⟩
    · funext a b
      apply propext
      rcases a with v | e <;> rcases b with w | f
      · exact ⟨fun h => h.elim, fun h => (M.adj_sub h).elim⟩
      · exact ⟨fun h => by change ψ v = f at h; rw [← h]; exact hψ v, fun h => hu v f h⟩
      · exact ⟨fun h => by change ψ w = e at h; rw [← h]; exact (hψ w).symm,
          fun h => hu w e h.symm⟩
      · exact ⟨fun h => h.elim, fun h => (M.adj_sub h).elim⟩

lemma toSub_injective (G : SimpleGraph V) : Function.Injective (toSub G) := by
  intro ψ χ h
  apply Subtype.ext
  funext v
  have h1 : (toSub G ψ).Adj (Sum.inl v) (Sum.inr (ψ.1 v)) := rfl
  rw [h] at h1
  exact Eq.symm h1

lemma count_eq (G : SimpleGraph V) :
    numPerfectMatchings (subdivision G) = Nat.card (Choice G) := by
  have h : {M : (subdivision G).Subgraph | M.IsPerfectMatching} = Set.range (toSub G) := by
    ext M
    constructor
    · exact fun hM => exists_choice G M hM
    · rintro ⟨ψ, rfl⟩
      exact toSub_perfect G ψ
  rw [numPerfectMatchings, h, ← Set.image_univ, Set.ncard_image_of_injective _ (toSub_injective G),
    Set.ncard_univ]

lemma edge_component (G : SimpleGraph V) {e : Sym2 V} (he : e ∈ G.edgeSet) {v : V} (hv : v ∈ e) :
    e ∈ componentEdges G (G.connectedComponentMk v) := by
  refine ⟨he, ?_⟩
  intro w hw
  induction e with
  | h a b =>
    have hab : G.Adj a b := he
    have hc := ConnectedComponent.connectedComponentMk_eq_of_adj hab
    rw [ConnectedComponent.mem_supp_iff]
    rcases Sym2.mem_iff.1 hv with rfl | rfl <;> rcases Sym2.mem_iff.1 hw with rfl | rfl <;>
      simp [hc]

lemma mem_componentEdges (G : SimpleGraph V) {e : Sym2 V} {c : G.ConnectedComponent} {v : V}
    (he : e ∈ componentEdges G c) (hv : v ∈ e) : G.connectedComponentMk v = c :=
  he.2 v hv

/-- A choice maps the vertices of a component onto its edges. -/
lemma balanced_of_choice (G : SimpleGraph V) (ψ : Choice G) : Balanced G := by
  intro c
  have h : componentEdges G c = (fun v => (ψ.1 v : Sym2 V)) '' c.supp := by
    ext e
    constructor
    · intro he
      obtain ⟨v, hv⟩ := ψ.2.1.2 ⟨e, he.1⟩
      have h2 : (ψ.1 v : Sym2 V) = e := by rw [hv]
      exact ⟨v, he.2 v (h2 ▸ ψ.2.2 v), h2⟩
    · rintro ⟨v, hv, rfl⟩
      have := edge_component G (ψ.1 v).2 (ψ.2.2 v)
      rwa [(ConnectedComponent.mem_supp_iff _ _).1 hv] at this
  rw [h]
  exact Set.ncard_image_of_injective _ (Subtype.val_injective.comp ψ.2.1.1)

/-- Levels and parents for the subgraph `H` with one root in each component of `G`. -/
lemma exists_levels (G H : SimpleGraph V) (r : G.ConnectedComponent → V)
    (hr : ∀ v, H.Reachable v (r (G.connectedComponentMk v))) (hHG : H ≤ G) :
    ∃ (d : V → ℕ) (p : V → V), (∀ v, d v = 0 ↔ v = r (G.connectedComponentMk v)) ∧
      ∀ v, d v ≠ 0 → H.Adj v (p v) ∧ d (p v) + 1 = d v := by
  have key : ∀ v, ∃ q, H.dist v (r (G.connectedComponentMk v)) ≠ 0 →
      H.Adj v q ∧ H.dist q (r (G.connectedComponentMk q)) + 1 =
        H.dist v (r (G.connectedComponentMk v)) := by
    intro v
    by_cases h0 : H.dist v (r (G.connectedComponentMk v)) = 0
    · exact ⟨v, fun h => (h h0).elim⟩
    obtain ⟨w, hw⟩ := (hr v).exists_walk_length_eq_dist
    generalize ht : r (G.connectedComponentMk v) = t at w hw h0 ⊢
    cases w with
    | nil => exact (h0 dist_self).elim
    | @cons _ q _ hq w' =>
      refine ⟨q, fun _ => ⟨hq, ?_⟩⟩
      have hc : G.connectedComponentMk q = G.connectedComponentMk v :=
        (ConnectedComponent.connectedComponentMk_eq_of_adj (hHG hq)).symm
      rw [hc, ht]
      have h1 := dist_le w'
      obtain ⟨w2, hw2⟩ := w'.reachable.exists_walk_length_eq_dist
      have h2 := dist_le (Walk.cons hq w2)
      rw [Walk.length_cons] at hw h2
      omega
  choose p hp using key
  refine ⟨fun v => H.dist v (r (G.connectedComponentMk v)), p, ?_, hp⟩
  intro v
  exact (hr v).dist_eq_zero_iff

lemma parent_edge_inj {d : V → ℕ} {p : V → V}
    (hp : ∀ v, d v ≠ 0 → d (p v) + 1 = d v) {v w : V} (hv : d v ≠ 0) (hw : d w ≠ 0)
    (h : s(v, p v) = s(w, p w)) : v = w := by
  rcases Sym2.eq_iff.1 h with h | ⟨h1, h2⟩
  · exact h.1
  · have h3 := hp v hv
    have h4 := hp w hw
    rw [h2] at h3
    rw [← h1] at h4
    omega

/-- A choice that is rooted at the roots must send every other vertex to its parent edge. -/
lemma choice_forced (G : SimpleGraph V) {d : V → ℕ} {p : V → V}
    (hp : ∀ v, d v ≠ 0 → G.Adj v (p v) ∧ d (p v) + 1 = d v) (ψ : Choice G)
    (h0 : ∀ v w, d v = 0 → d w ≠ 0 → (ψ.1 v : Sym2 V) ≠ s(w, p w)) :
    ∀ n v, d v = n → n ≠ 0 → (ψ.1 v : Sym2 V) = s(v, p v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv hn
    have hv0 : d v ≠ 0 := by omega
    obtain ⟨ha, hd⟩ := hp v hv0
    obtain ⟨u, hu⟩ := ψ.2.1.2 ⟨s(v, p v), ha⟩
    have hu' : (ψ.1 u : Sym2 V) = s(v, p v) := by rw [hu]
    have hmem := ψ.2.2 u
    rw [hu'] at hmem
    rcases Sym2.mem_iff.1 hmem with h | h
    · rw [← h] at hu' ⊢
      rw [hu', h]
    · exfalso
      by_cases hz : d u = 0
      · exact h0 u v hz hv0 hu'
      · have h5 := ih (d u) (by rw [h]; omega) u rfl hz
        have h6 := parent_edge_inj (fun v h => (hp v h).2) hz hv0 (h5.symm.trans hu')
        rw [h6] at h
        rw [← h] at hd
        omega

/-- One extra edge in each component; the other edges connect each component. -/
lemma exists_extra [Finite V] (G : SimpleGraph V) (hb : Balanced G) :
    ∃ (x : G.ConnectedComponent → Sym2 V) (H : SimpleGraph V), H ≤ G ∧
      (∀ c, x c ∈ componentEdges G c) ∧ (∀ c, x c ∉ H.edgeSet) ∧
      (∀ u v, G.Reachable u v → H.Reachable u v) := by
  classical
  obtain ⟨d, p, h0, hp⟩ := exists_levels G G (fun c => c.out)
    (fun v => ConnectedComponent.exact (Quot.out_eq _).symm) le_rfl
  have hinj := fun v w => parent_edge_inj (v := v) (w := w) (fun v h => (hp v h).2)
  have hx : ∀ c : G.ConnectedComponent, ∃ e ∈ componentEdges G c,
      ∀ v, d v ≠ 0 → e ≠ s(v, p v) := by
    intro c
    by_contra hcon
    push Not at hcon
    have hsub : componentEdges G c ⊆ (fun v => s(v, p v)) '' (c.supp \ {c.out}) := by
      intro e he
      obtain ⟨v, hv, rfl⟩ := hcon e he
      have hvc := he.2 v (Sym2.mem_mk_left _ _)
      refine ⟨v, ⟨hvc, ?_⟩, rfl⟩
      intro hvo
      apply hv
      rw [h0, (ConnectedComponent.mem_supp_iff _ _).1 hvc]
      exact hvo
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 := Set.ncard_image_le (f := fun v => s(v, p v)) (Set.toFinite (c.supp \ {c.out}))
    have h3 : (c.supp \ {c.out}).ncard < c.supp.ncard := by
      apply Set.ncard_lt_ncard _ (Set.toFinite _)
      refine ⟨Set.sdiff_subset, fun h => ?_⟩
      have hm : c.out ∈ c.supp := Quot.out_eq c
      exact (h hm).2 rfl
    have h4 := hb c
    omega
  choose x hx1 hx2 using hx
  let H : SimpleGraph V := fromEdgeSet {e | ∃ v, d v ≠ 0 ∧ e = s(v, p v)}
  have hHp : ∀ v, d v ≠ 0 → H.Adj v (p v) := by
    intro v hv
    rw [fromEdgeSet_adj]
    exact ⟨⟨v, hv, rfl⟩, (hp v hv).1.ne⟩
  have hHG : H ≤ G := by
    intro a b hab
    rw [fromEdgeSet_adj] at hab
    obtain ⟨⟨v, hv, h⟩, -⟩ := hab
    have := (hp v hv).1
    rw [← mem_edgeSet] at this ⊢
    rwa [h]
  have hroot : ∀ n v, d v = n → H.Reachable v (G.connectedComponentMk v).out := by
    intro n
    induction n with
    | zero =>
      intro v hv
      have := (h0 v).1 hv
      exact this ▸ Reachable.refl _
    | succ n ih =>
      intro v hv
      have hv0 : d v ≠ 0 := by omega
      have h1 := ih (p v) (by have := (hp v hv0).2; omega)
      rw [← ConnectedComponent.connectedComponentMk_eq_of_adj (hp v hv0).1] at h1
      exact (hHp v hv0).reachable.trans h1
  refine ⟨x, H, hHG, hx1, ?_, ?_⟩
  · intro c hc
    rw [edgeSet_fromEdgeSet] at hc
    obtain ⟨⟨v, hv, h⟩, -⟩ := hc
    exact hx2 c v hv h
  · intro u v h
    have h1 := hroot _ u rfl
    have h2 := hroot _ v rfl
    rw [ConnectedComponent.sound h] at h1
    exact h1.trans h2.symm

lemma card_mem_edge (G : SimpleGraph V) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Nat.card {v // v ∈ e} = 2 := by
  induction e with
  | h a b =>
    have hab : a ≠ b := G.ne_of_adj he
    have : {v | v ∈ s(a, b)} = {a, b} := by ext v; simp
    change Nat.card ({v | v ∈ s(a, b)} : Set V) = 2
    rw [this, Nat.card_coe_set_eq, Set.ncard_pair hab]

/-- In the balanced case the total numbers of vertices and edges agree. -/
lemma card_edge_eq [Finite V] (G : SimpleGraph V) (hb : Balanced G) :
    Nat.card G.edgeSet = Nat.card V := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite G.ConnectedComponent
  have e1 : V ≃ Σ c : G.ConnectedComponent, c.supp :=
    (Equiv.sigmaFiberEquiv G.connectedComponentMk).symm
  let k : G.edgeSet → G.ConnectedComponent := fun e => G.connectedComponentMk (e : Sym2 V).out.1
  have hk : ∀ c, Nat.card {e // k e = c} = (componentEdges G c).ncard := by
    intro c
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_congr ⟨fun e => ⟨e.1.1, ?_⟩, fun e => ⟨⟨e.1, e.2.1⟩, ?_⟩, ?_, ?_⟩
    · have := edge_component G e.1.2 (Sym2.out_fst_mem _)
      have h2 := e.2
      change G.connectedComponentMk _ = c at h2
      rwa [h2] at this
    · exact e.2.2 _ (Sym2.out_fst_mem _)
    · intro e; rfl
    · intro e; rfl
  rw [Nat.card_congr e1, Nat.card_congr (Equiv.sigmaFiberEquiv k).symm, Nat.card_sigma,
    Nat.card_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hk, hb c, Nat.card_coe_set_eq]

lemma card_choice [Finite V] (G : SimpleGraph V) (hb : Balanced G) :
    Nat.card (Choice G) = 2 ^ Nat.card G.ConnectedComponent := by
  classical
  obtain ⟨x, H, hHG, hx, hxH, hH⟩ := exists_extra G hb
  have hxc : ∀ c v, v ∈ x c → G.connectedComponentMk v = c := fun c v h => (hx c).2 v h
  have hlev : ∀ r : (c : G.ConnectedComponent) → {v // v ∈ x c},
      ∃ (d : V → ℕ) (p : V → V), (∀ v, d v = 0 ↔ v = (r (G.connectedComponentMk v)).1) ∧
      ∀ v, d v ≠ 0 → H.Adj v (p v) ∧ d (p v) + 1 = d v := by
    intro r
    refine exists_levels G H (fun c => (r c).1) (fun v => hH _ _ ?_) hHG
    exact ConnectedComponent.exact (hxc _ _ (r _).2).symm
  have hsurj : ∀ (ψ : Choice G) (c : G.ConnectedComponent),
      ∃ v : {v // v ∈ x c}, (ψ.1 v.1 : Sym2 V) = x c := by
    intro ψ c
    obtain ⟨v, hv⟩ := ψ.2.1.2 ⟨x c, (hx c).1⟩
    have h : (ψ.1 v : Sym2 V) = x c := by rw [hv]
    exact ⟨⟨v, h ▸ ψ.2.2 v⟩, h⟩
  choose F hF using hsurj
  have hbij : Function.Bijective F := by
    constructor
    · intro ψ χ h
      obtain ⟨d, p, h0, hp⟩ := hlev (F ψ)
      have hpG : ∀ v, d v ≠ 0 → G.Adj v (p v) ∧ d (p v) + 1 = d v :=
        fun v hv => ⟨hHG (hp v hv).1, (hp v hv).2⟩
      have hz : ∀ ω : Choice G, F ω = F ψ → ∀ v, d v = 0 →
          (ω.1 v : Sym2 V) = x (G.connectedComponentMk v) := by
        intro ω hω v hv
        have h1 := hF ω (G.connectedComponentMk v)
        rw [hω, ← (h0 v).1 hv] at h1
        exact h1
      have hf : ∀ ω : Choice G, F ω = F ψ → ∀ v, d v ≠ 0 →
          (ω.1 v : Sym2 V) = s(v, p v) := by
        intro ω hω v hv
        refine choice_forced G hpG ω ?_ _ v rfl hv
        intro a b ha hb' he
        rw [hz ω hω a ha] at he
        exact hxH _ (he.symm ▸ (mem_edgeSet H).2 (hp b hb').1)
      apply Subtype.ext
      funext v
      apply Subtype.ext
      by_cases hv : d v = 0
      · rw [hz ψ rfl v hv, hz χ h.symm v hv]
      · rw [hf ψ rfl v hv, hf χ h.symm v hv]
    · intro r
      obtain ⟨d, p, h0, hp⟩ := hlev r
      let ψ : V → G.edgeSet := fun v =>
        if hv : d v = 0 then ⟨x (G.connectedComponentMk v), (hx _).1⟩
        else ⟨s(v, p v), hHG (hp v hv).1⟩
      have hz : ∀ v, d v = 0 → (ψ v : Sym2 V) = x (G.connectedComponentMk v) := by
        intro v hv; simp only [ψ, dif_pos hv]
      have hf : ∀ v, d v ≠ 0 → (ψ v : Sym2 V) = s(v, p v) := by
        intro v hv; simp only [ψ, dif_neg hv]
      have hmem : ∀ v, v ∈ (ψ v : Sym2 V) := by
        intro v
        by_cases hv : d v = 0
        · rw [hz v hv]
          have h1 := (r (G.connectedComponentMk v)).2
          rwa [← (h0 v).1 hv] at h1
        · rw [hf v hv]; exact Sym2.mem_mk_left _ _
      have hinj : Function.Injective ψ := by
        intro v w h
        have h' : (ψ v : Sym2 V) = ψ w := by rw [h]
        by_cases hv : d v = 0 <;> by_cases hw : d w = 0
        · rw [hz v hv, hz w hw] at h'
          have hc : G.connectedComponentMk v = G.connectedComponentMk w := by
            have h1 := hx (G.connectedComponentMk v)
            rw [h'] at h1
            have h2 := hmem w
            rw [hz w hw] at h2
            exact (h1.2 w h2).symm
          rw [(h0 v).1 hv, (h0 w).1 hw, hc]
        · rw [hz v hv, hf w hw] at h'
          exact (hxH _ (h'.symm ▸ (mem_edgeSet H).2 (hp w hw).1)).elim
        · rw [hf v hv, hz w hw] at h'
          exact (hxH _ (h' ▸ (mem_edgeSet H).2 (hp v hv).1)).elim
        · rw [hf v hv, hf w hw] at h'
          exact parent_edge_inj (fun v h => (hp v h).2) hv hw h'
      have hbijψ : Function.Bijective ψ :=
        (Nat.bijective_iff_injective_and_card ψ).2 ⟨hinj, (card_edge_eq G hb).symm⟩
      refine ⟨⟨ψ, hbijψ, hmem⟩, ?_⟩
      funext c
      apply Subtype.ext
      apply hinj
      apply Subtype.ext
      have h1 := hF ⟨ψ, hbijψ, hmem⟩ c
      have hrc := hxc c _ (r c).2
      have h2 := hz (r c).1 ((h0 _).2 (by rw [hrc]))
      rw [hrc] at h2
      exact h1.trans h2.symm
  have := Fintype.ofFinite G.ConnectedComponent
  rw [Nat.card_eq_of_bijective F hbij, Nat.card_pi,
    Finset.prod_congr rfl (fun c _ => card_mem_edge G (hx c).1), Finset.prod_const,
    Finset.card_univ, Nat.card_eq_fintype_card]

end Subdiv448115

theorem OMA.solution : type_of% @OMA.S_mo_448115_c2.main := by
  intro V _ G
  rw [Subdiv448115.count_eq]
  refine ⟨Subdiv448115.card_choice G, fun h => ?_⟩
  have : IsEmpty (Subdiv448115.Choice G) :=
    ⟨fun ψ => h (Subdiv448115.balanced_of_choice G ψ)⟩
  exact Nat.card_of_isEmpty
