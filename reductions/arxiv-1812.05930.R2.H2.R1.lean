import OMAReductions.R_arxiv_1812_05930_R2

-- Reduction arxiv-1812.05930.R2.H2.R1 of step arxiv-1812.05930.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_arxiv_1812_05930_R2_H2_R1

open OMA.S_arxiv_1812_05930
open Finset

/- The fractional part. Work at a fixed integer capacity. It suffices to
find one nonempty selection whose deleted weight fits the budget. We only
need the case where every edge touches a tight block, no singleton or pair
works, and deleting the conflicts of some matching leaves an expensive
set of pairwise conflicting edges. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (edges G).Nonempty →
      let d := degreeBound G
      let q := 4 * d * d
      let C := fun S : Finset (Sym2 (Fin n)) => (S.biUnion (incidentBlock G)).biUnion (incidentBlock G)
      ∀ y : Sym2 (Fin n) → ℕ,
        (∀ b ∈ edges G, ∑ f ∈ incidentBlock G b, y f ≤ q) →
        (∀ e ∈ edges G, ∃ b ∈ incidentBlock G e, ∑ f ∈ incidentBlock G b, y f = q) →
        (∀ S, inducedMatching G S → S.Nonempty → S.card ≤ 2 →
          (5 * d + 8 * k) * q * S.card < 8 * ∑ f ∈ C S, y f) →
        (∃ T, inducedMatching G T ∧
          let P := edges G \ C T
          P.Nonempty ∧ ∀ e ∈ P, P ⊆ C {e} ∧
            (5 * d + 8 * k) * q < 4 * ((∑ f ∈ C {e}, y f) + ∑ f ∈ P, y f)) →
        ∃ S, inducedMatching G S ∧ S.Nonempty ∧
          8 * ∑ f ∈ C S, y f ≤ (5 * d + 8 * k) * q * S.card

/- Find a maximal induced matching with no short improving exchange among
edges meeting at most two connectors to its endpoints. Each candidate has
at most two blockers in L. A compatible pool thus gives a multigraph on L,
with loops for single blockers. A component with more edges than vertices
allows a swap. One approach is to isolate short witnesses from their
conflicts by a separating family and test the resulting components. -/
def H2 : Prop :=
  ∃ a : List Bool → List Bool, Nonempty (Turing.TM2ComputableInPolyTime id id a) ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ∃ L, inducedMatching G L ∧ a (graphBits G) = matchingBits L ∧
        let B := L.biUnion (incidentBlock G)
        let A := fun f => (incidentBlock G f ∩ B).biUnion fun w => incidentBlock G w ∩ L
        edges G ⊆ B.biUnion (incidentBlock G) ∧
        ∀ Q, inducedMatching G Q → Disjoint Q B →
          (∀ f ∈ Q, (incidentBlock G f ∩ B).card ≤ 2) →
          Q.card ≤ 4 * (Nat.log (4 + degreeBound G / 32) L.card + 1) + 2 →
          Q.card ≤ (Q.biUnion A).card

/- A separate polynomial routine. For each attainable cardinality find a
minimum-cost ordinary matching away from the reference endpoints. In its
conflict graph repeatedly choose a vertex of minimum closed degree and
remove its closed neighborhood. Each batch of size t consumes vertices of
original closed degree at least t, giving the displayed bound by Cauchy
Schwarz. Keep the largest result, including L as a candidate. -/
def H3 : Prop :=
  ∀ a : List Bool → List Bool, Nonempty (Turing.TM2ComputableInPolyTime id id a) →
    ∃ b : List Bool → List Bool, Nonempty (Turing.TM2ComputableInPolyTime id id b) ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (L : Finset (Sym2 (Fin n))),
      inducedMatching G L → a (graphBits G) = matchingBits L →
      ∃ M, inducedMatching G M ∧ b (graphBits G) = matchingBits M ∧ L.card ≤ M.card ∧
        let B := L.biUnion (incidentBlock G)
        let ordinary := fun P : Finset (Sym2 (Fin n)) =>
          P ⊆ edges G \ B ∧ ∀ a : Fin n, (P.filter fun f => a ∈ f).card ≤ 1
        let cost := fun P : Finset (Sym2 (Fin n)) =>
          ∑ f ∈ P, ((incidentBlock G f \ B) ∩ ((B \ incidentBlock G f).biUnion (incidentBlock G))).card
        ∀ R, ordinary R → ∃ P, ordinary P ∧ R.card = P.card ∧ cost P ≤ cost R ∧
          P.card * P.card ≤ M.card *
            ∑ f ∈ P, (((incidentBlock G f).biUnion (incidentBlock G)) ∩ P).card

lemma mem_edges_iff {n : ℕ} {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ edges G ↔ e ∈ G.edgeSet := by
  classical
  exact SimpleGraph.mem_edgeFinset

lemma block_self {n : ℕ} {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)}
    (he : e ∈ edges G) : e ∈ incidentBlock G e := by
  refine mem_filter.mpr ⟨he, ?_⟩
  induction e using Sym2.inductionOn with
  | _ a b => simp [Sym2.toFinset_mk_eq]

lemma block_sym {n : ℕ} {G : SimpleGraph (Fin n)} {e f : Sym2 (Fin n)}
    (he : e ∈ edges G) (h : f ∈ incidentBlock G e) : e ∈ incidentBlock G f := by
  exact mem_filter.mpr ⟨he, by rw [inter_comm]; exact (mem_filter.mp h).2⟩

lemma block_card {n : ℕ} {G : SimpleGraph (Fin n)} (u v : Fin n) [DecidableRel G.Adj] :
    (incidentBlock G s(u,v)).card ≤ G.degree u + G.degree v := by
  classical
  rw [← G.card_incidenceFinset_eq_degree u, ← G.card_incidenceFinset_eq_degree v]
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro e he
  obtain ⟨hf, hi⟩ := mem_filter.mp he
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hi
  obtain ⟨h₁, h₂⟩ := mem_inter.mp ha
  rw [Sym2.toFinset_mk_eq, mem_insert, mem_singleton] at h₁
  rw [mem_union, SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceFinset]
  rcases h₁ with rfl|rfl
  · exact .inl ⟨mem_edges_iff.mp hf, Sym2.mem_toFinset.mp h₂⟩
  · exact .inr ⟨mem_edges_iff.mp hf, Sym2.mem_toFinset.mp h₂⟩

lemma block_mem_iff {n : ℕ} {G : SimpleGraph (Fin n)} {e f : Sym2 (Fin n)} :
    f ∈ incidentBlock G e ↔ f ∈ edges G ∧ ∃ a ∈ e, a ∈ f := by
  simp only [incidentBlock, mem_filter, ← Finset.nonempty_iff_ne_empty, Finset.Nonempty,
    mem_inter, Sym2.mem_toFinset]

lemma match_sep {n : ℕ} {G : SimpleGraph (Fin n)} {M : Finset (Sym2 (Fin n))}
    (h : inducedMatching G M) {e f : Sym2 (Fin n)} (he : e ∈ M) (hf : f ∈ M)
    {a : Fin n} (ha : a ∈ e) (hb : a ∈ f) : e = f :=
  Finset.card_le_one.mp (h.2 e (h.1 he)) _ (mem_inter.mpr ⟨block_self (h.1 he), he⟩) _
    (mem_inter.mpr ⟨block_mem_iff.mpr ⟨h.1 hf, a, ha, hb⟩, hf⟩)

lemma edges_subgraph {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Sym2 (Fin n))}
    (hs : S ⊆ edges G) :
    edges (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 (Fin n)))) = S := by
  ext e
  rw [mem_edges_iff, SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨fun h => h.1, fun h => ⟨h, G.not_isDiag_of_mem_edgeSet (mem_edges_iff.mp (hs h))⟩⟩

lemma subgraph_le {n : ℕ} {G H : SimpleGraph (Fin n)} (h : edges H ⊆ edges G) :
    H ≤ G := by
  exact SimpleGraph.edgeSet_subset_edgeSet.mp fun _ he => mem_edges_iff.mp (h (mem_edges_iff.mpr he))

lemma feasible_subgraph {n : ℕ} {G H : SimpleGraph (Fin n)} {x : Sym2 (Fin n) → ℝ}
    (hs : edges H ⊆ edges G) (h : feasible G x) : feasible H x := by
  refine ⟨fun e he => h.1 e (hs he), fun e he => le_trans ?_ (h.2 e (hs he))⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact fun _ hf => mem_filter.mpr ⟨hs (mem_filter.mp hf).1, (mem_filter.mp hf).2⟩
  · exact fun f hf _ => h.1 f (mem_filter.mp hf).1

-- A deleted connector has an endpoint unavailable to the surviving matching.
lemma block_avoid {n : ℕ} {G H : SimpleGraph (Fin n)} {M : Finset (Sym2 (Fin n))}
    (h : inducedMatching H M) {b : Sym2 (Fin n)} {a : Fin n} (ha : a ∈ b)
    (avoid : ∀ f ∈ M, a ∉ f) : (incidentBlock G b ∩ M).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro e he f hf
  obtain ⟨he₁, he₂⟩ := mem_inter.mp he
  obtain ⟨hf₁, hf₂⟩ := mem_inter.mp hf
  obtain ⟨u, hu, hue⟩ := (block_mem_iff.mp he₁).2
  obtain ⟨v, hv, hvf⟩ := (block_mem_iff.mp hf₁).2
  have hua : u ≠ a := fun h' => avoid e he₂ (h' ▸ hue)
  have hva : v ≠ a := fun h' => avoid f hf₂ (h' ▸ hvf)
  have huv : u = v := by
    induction b using Sym2.inductionOn with
    | _ p q =>
      simp only [Sym2.mem_iff] at ha hu hv
      grind
  exact match_sep h he₂ hf₂ hue (huv.symm ▸ hvf)

-- Incidence counting for the reference matching and its competitors.
lemma block_edges {n : ℕ} {G : SimpleGraph (Fin n)} {e f : Sym2 (Fin n)}
    (h : f ∈ incidentBlock G e) : f ∈ edges G := (mem_filter.mp h).1

lemma around_edges {n : ℕ} {G : SimpleGraph (Fin n)} {L : Finset (Sym2 (Fin n))} :
    L.biUnion (incidentBlock G) ⊆ edges G := by
  intro b hb
  obtain ⟨_, _, h⟩ := mem_biUnion.mp hb
  exact block_edges h

lemma around_card {n : ℕ} (G : SimpleGraph (Fin n)) (L : Finset (Sym2 (Fin n))) :
    (L.biUnion (incidentBlock G)).card ≤ 2 * degreeBound G * L.card := by
  classical
  rw [mul_comm _ L.card]
  apply le_trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ _e ∈ L, 2 * degreeBound G := by
      apply Finset.sum_le_sum
      intro e _
      induction e using Sym2.inductionOn with
      | _ u v =>
        rw [two_mul]
        exact (block_card (G := G) u v).trans
          (add_le_add (G.degree_le_maxDegree u) (G.degree_le_maxDegree v))
    _ = _ := by simp

lemma count_hits {n : ℕ} {G : SimpleGraph (Fin n)} {R : Finset (Sym2 (Fin n))}
    (hR : inducedMatching G R) (T : Finset (Sym2 (Fin n))) :
    ∑ f ∈ R, (incidentBlock G f ∩ T).card = (R.biUnion (incidentBlock G) ∩ T).card := by
  rw [Finset.biUnion_inter, Finset.card_biUnion]
  intro f hf g hg hne
  apply Finset.disjoint_left.mpr
  intro b hb hc
  have hbf := (mem_inter.mp hb).1
  have hbg := (mem_inter.mp hc).1
  exact hne (Finset.card_le_one.mp (hR.2 b (block_edges hbf)) f
    (mem_inter.mpr ⟨block_sym (hR.1 hf) hbf, hf⟩) g (mem_inter.mpr ⟨block_sym (hR.1 hg) hbg, hg⟩))

lemma hit_eq {n : ℕ} {G : SimpleGraph (Fin n)} {L R : Finset (Sym2 (Fin n))}
    (hL : L ⊆ edges G) (hR : R ⊆ edges G) :
    ∑ f ∈ R, (incidentBlock G f ∩ L).card = ∑ b ∈ L, (incidentBlock G b ∩ R).card := by
  classical
  let rel := fun f b => b ∈ incidentBlock G f
  calc
    _ = ∑ f ∈ R, (Finset.bipartiteAbove rel L f).card := by
      apply Finset.sum_congr rfl
      intro f _
      congr 1
      ext b
      simp [Finset.bipartiteAbove, rel, and_comm]
    _ = ∑ b ∈ L, (Finset.bipartiteBelow rel R b).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b hb
      congr 1
      ext f
      simp only [Finset.bipartiteBelow, rel, Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun h => ⟨block_sym (hR h.1) h.2, h.1⟩, fun h => ⟨h.2, block_sym (hL hb) h.1⟩⟩

lemma free_endpoint {n : ℕ} {G : SimpleGraph (Fin n)} {L : Finset (Sym2 (Fin n))}
    {w : Sym2 (Fin n)} (hw : w ∈ L.biUnion (incidentBlock G)) :
    ∃ a : Fin n, ∀ b ∈ incidentBlock G w \ L.biUnion (incidentBlock G), a ∈ b := by
  obtain ⟨e, he, hew⟩ := mem_biUnion.mp hw
  obtain ⟨u, hu, huw⟩ := (block_mem_iff.mp hew).2
  have hx : ∃ a : Fin n, ∀ v ∈ w, v ≠ u → v = a := by
    clear hew
    induction w using Sym2.inductionOn with
    | _ p q =>
      simp only [Sym2.mem_iff] at huw ⊢
      rcases huw with rfl | rfl
      · exact ⟨q, by grind⟩
      · exact ⟨p, by grind⟩
  obtain ⟨a, ha⟩ := hx
  refine ⟨a, fun b hb => ?_⟩
  obtain ⟨hb₁, hb₂⟩ := mem_sdiff.mp hb
  obtain ⟨hb₃, v, hv, hvb⟩ := block_mem_iff.mp hb₁
  have hne : v ≠ u := fun hvu => hb₂ (mem_biUnion.mpr
    ⟨e, he, block_mem_iff.mpr ⟨hb₃, u, hu, hvu ▸ hvb⟩⟩)
  exact ha v hv hne ▸ hvb

-- B consists of edges incident to the reference matching. Each edge in B
-- meets at most one member of the competing induced matching R.
lemma unused_budget {n : ℕ} {G : SimpleGraph (Fin n)} {L R : Finset (Sym2 (Fin n))}
    (hR : inducedMatching G R) :
    let B := L.biUnion (incidentBlock G)
    (B \ R.biUnion (incidentBlock G)).card + 3 * R.card ≤
      2 * degreeBound G * L.card + ∑ f ∈ R, (3 - (incidentBlock G f ∩ B).card) := by
  intro B
  have hi : 3 * R.card ≤ ∑ f ∈ R, ((incidentBlock G f ∩ B).card +
      (3 - (incidentBlock G f ∩ B).card)) := by
    calc
      _ = ∑ _f ∈ R, 3 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun _ _ => by omega
  rw [Finset.sum_add_distrib, count_hits hR, Finset.inter_comm] at hi
  have hu := Finset.card_sdiff_add_card_inter B (R.biUnion (incidentBlock G))
  have hv : B.card ≤ 2 * degreeBound G * L.card := around_card G L
  omega

lemma cost_budget {n : ℕ} {G : SimpleGraph (Fin n)} {L R : Finset (Sym2 (Fin n))}
    (hR : inducedMatching G R) (hdis : Disjoint R (L.biUnion (incidentBlock G))) :
    let B := L.biUnion (incidentBlock G)
    let W := B \ R.biUnion (incidentBlock G)
    (∑ f ∈ R, ((incidentBlock G f \ B) ∩
        ((B \ incidentBlock G f).biUnion (incidentBlock G))).card) ≤ degreeBound G * W.card := by
  classical
  intro B W
  let U := W.biUnion fun w => incidentBlock G w \ B
  have hs : ∀ f ∈ R, (incidentBlock G f \ B) ∩
      ((B \ incidentBlock G f).biUnion (incidentBlock G)) ⊆ incidentBlock G f ∩ U := by
    intro f hf b hb
    obtain ⟨hb₁, hb₂⟩ := mem_inter.mp hb
    obtain ⟨hbf, hbn⟩ := mem_sdiff.mp hb₁
    obtain ⟨w, hw, hbw⟩ := mem_biUnion.mp hb₂
    obtain ⟨hwt, hwn⟩ := mem_sdiff.mp hw
    refine mem_inter.mpr ⟨hbf, mem_biUnion.mpr ⟨w, mem_sdiff.mpr ⟨hwt, ?_⟩, mem_sdiff.mpr ⟨hbw, hbn⟩⟩⟩
    intro hwR
    obtain ⟨g, hg, hwg⟩ := mem_biUnion.mp hwR
    obtain ⟨a, ha⟩ := free_endpoint (G := G) (L := L) hwt
    have hab := ha b (mem_sdiff.mpr ⟨hbw, hbn⟩)
    have hag := ha g (mem_sdiff.mpr ⟨block_sym (hR.1 hg) hwg, Finset.disjoint_left.mp hdis hg⟩)
    have hfg := Finset.card_le_one.mp (hR.2 b (block_edges hbf)) f
      (mem_inter.mpr ⟨block_sym (hR.1 hf) hbf, hf⟩) g
      (mem_inter.mpr ⟨block_mem_iff.mpr ⟨hR.1 hg, a, hab, hag⟩, hg⟩)
    exact hwn (hfg.symm ▸ hwg)
  calc
    _ ≤ ∑ f ∈ R, (incidentBlock G f ∩ U).card := Finset.sum_le_sum fun f hf => card_le_card (hs f hf)
    _ ≤ U.card := by rw [count_hits hR]; exact card_le_card inter_subset_right
    _ ≤ ∑ w ∈ W, (incidentBlock G w \ B).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ W, degreeBound G := by
      apply Finset.sum_le_sum
      intro w hw
      obtain ⟨a, ha⟩ := free_endpoint (G := G) (L := L) (mem_sdiff.mp hw).1
      apply le_trans _ (G.degree_le_maxDegree a)
      rw [← G.card_incidenceFinset_eq_degree]
      exact card_le_card fun b hb => (G.mem_incidenceFinset a b).mpr
        ⟨mem_edges_iff.mp (block_edges (mem_sdiff.mp hb).1), ha b hb⟩
    _ = _ := by simp [mul_comm]

-- In contrast, a connector can meet two members of an ordinary matching.
lemma ordinary_two {n : ℕ} {G : SimpleGraph (Fin n)} {P : Finset (Sym2 (Fin n))}
    (hp : ∀ a : Fin n, (P.filter fun f => a ∈ f).card ≤ 1)
    (b : Sym2 (Fin n)) : (incidentBlock G b ∩ P).card ≤ 2 := by
  induction b using Sym2.inductionOn with
  | _ u v =>
    refine le_trans (card_le_card ?_) ((Finset.card_union_le _ _).trans (add_le_add (hp u) (hp v)))
    intro f hf
    obtain ⟨hfb, hfp⟩ := mem_inter.mp hf
    obtain ⟨a, ha, haf⟩ := (block_mem_iff.mp hfb).2
    rcases Sym2.mem_iff.mp ha with rfl | rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨hfp, haf⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hfp, haf⟩)

lemma ordinary_of_induced {n : ℕ} {G : SimpleGraph (Fin n)} {P : Finset (Sym2 (Fin n))}
    (hp : inducedMatching G P) (a : Fin n) : (P.filter fun f => a ∈ f).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro e he f hf
  exact match_sep hp (mem_filter.mp he).1 (mem_filter.mp hf).1 (mem_filter.mp he).2 (mem_filter.mp hf).2

lemma ordinary_charge {n : ℕ} {G : SimpleGraph (Fin n)} {P L : Finset (Sym2 (Fin n))}
    (hcover : edges G ⊆ (L.biUnion (incidentBlock G)).biUnion (incidentBlock G))
    (hs : P ⊆ edges G \ L.biUnion (incidentBlock G))
    (hp : ∀ a : Fin n, (P.filter fun f => a ∈ f).card ≤ 1) :
    let B := L.biUnion (incidentBlock G)
    let cost := fun f => (incidentBlock G f \ B) ∩ ((B \ incidentBlock G f).biUnion (incidentBlock G))
    (∑ f ∈ P, (((incidentBlock G f).biUnion (incidentBlock G)) ∩ P).card) ≤
      P.card + 2 * ∑ f ∈ P, (cost f).card := by
  intro B cost
  let U := P.biUnion cost
  have hu : U ⊆ edges G := by
    intro b hb
    obtain ⟨_, _, hb'⟩ := mem_biUnion.mp hb
    exact block_edges (mem_sdiff.mp (mem_inter.mp hb').1).1
  have he : P ⊆ edges G := fun _ h => (mem_sdiff.mp (hs h)).1
  have charge : ∀ f ∈ P, ∀ g ∈ P, f ≠ g → ∀ b ∈ incidentBlock G f, g ∈ incidentBlock G b → b ∈ U := by
    intro f hf g hg hfg b hbf hgb
    have hfb := block_sym (he hf) hbf
    have hbg := block_sym (block_edges hbf) hgb
    have hnb : b ∉ B := by
      intro hb
      obtain ⟨a, ha⟩ := free_endpoint (G := G) (L := L) hb
      exact hfg (Finset.card_le_one.mp (hp a) _
        (mem_filter.mpr ⟨hf, ha f (mem_sdiff.mpr ⟨hfb, (mem_sdiff.mp (hs hf)).2⟩)⟩) _
        (mem_filter.mpr ⟨hg, ha g (mem_sdiff.mpr ⟨hgb, (mem_sdiff.mp (hs hg)).2⟩)⟩))
    obtain ⟨w, hw, hbw⟩ := mem_biUnion.mp (hcover (block_edges hbf))
    by_cases hwf : w ∈ incidentBlock G f
    · have hwg : w ∉ incidentBlock G g := by
        intro hwg
        obtain ⟨a, ha⟩ := free_endpoint (G := G) (L := L) hw
        exact hfg (Finset.card_le_one.mp (hp a) _
          (mem_filter.mpr ⟨hf, ha f (mem_sdiff.mpr ⟨block_sym (he hf) hwf, (mem_sdiff.mp (hs hf)).2⟩)⟩) _
          (mem_filter.mpr ⟨hg, ha g (mem_sdiff.mpr ⟨block_sym (he hg) hwg, (mem_sdiff.mp (hs hg)).2⟩)⟩))
      exact mem_biUnion.mpr ⟨g, hg, mem_inter.mpr ⟨mem_sdiff.mpr ⟨hbg, hnb⟩,
        mem_biUnion.mpr ⟨w, mem_sdiff.mpr ⟨hw, hwg⟩, hbw⟩⟩⟩
    · exact mem_biUnion.mpr ⟨f, hf, mem_inter.mpr ⟨mem_sdiff.mpr ⟨hbf, hnb⟩,
        mem_biUnion.mpr ⟨w, mem_sdiff.mpr ⟨hw, hwf⟩, hbw⟩⟩⟩
  have local_bound : ∀ f ∈ P, (((incidentBlock G f).biUnion (incidentBlock G)) ∩ P).card ≤
      1 + (incidentBlock G f ∩ U).card := by
    intro f hf
    let T := incidentBlock G f ∩ U
    let D := fun b => (incidentBlock G b ∩ P).erase f
    have ht : (incidentBlock G f).biUnion (incidentBlock G) ∩ P ⊆ insert f (T.biUnion D) := by
      intro g hg
      obtain ⟨hg₁, hg₂⟩ := mem_inter.mp hg
      obtain ⟨b, hb, hgb⟩ := mem_biUnion.mp hg₁
      by_cases hgf : g = f
      · exact mem_insert.mpr (.inl hgf)
      · exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨b, mem_inter.mpr
          ⟨hb, charge f hf g hg₂ (Ne.symm hgf) b hb hgb⟩, mem_erase.mpr
          ⟨hgf, mem_inter.mpr ⟨hgb, hg₂⟩⟩⟩))
    have hd : (T.biUnion D).card ≤ T.card := by
      apply le_trans Finset.card_biUnion_le
      calc
        _ ≤ ∑ _b ∈ T, 1 := by
          apply Finset.sum_le_sum
          intro b hb
          have hm : f ∈ incidentBlock G b ∩ P := mem_inter.mpr
            ⟨block_sym (he hf) (mem_inter.mp hb).1, hf⟩
          simp only [D, Finset.card_erase_of_mem hm]
          have htwo := ordinary_two (G := G) hp b
          omega
        _ = _ := by simp
    rw [add_comm]
    exact (card_le_card ht).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hd 1))
  calc
    _ ≤ ∑ f ∈ P, (1 + (incidentBlock G f ∩ U).card) := Finset.sum_le_sum local_bound
    _ = P.card + ∑ b ∈ U, (incidentBlock G b ∩ P).card := by
      rw [Finset.sum_add_distrib, hit_eq hu he]
      simp
    _ ≤ P.card + ∑ _b ∈ U, 2 := Nat.add_le_add_left (Finset.sum_le_sum fun b _ => ordinary_two hp b) _
    _ = P.card + 2 * U.card := by simp [mul_comm]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ Finset.card_biUnion_le) _

-- A shortage of three distinct contacts is possible only in the subfamily
-- controlled by the short exchanges.
lemma induced_subset {n : ℕ} {G : SimpleGraph (Fin n)} {P Q : Finset (Sym2 (Fin n))}
    (hp : inducedMatching G P) (h : Q ⊆ P) : inducedMatching G Q := by
  exact ⟨h.trans hp.1, fun e he => le_trans (card_le_card fun _ hf =>
    mem_inter.mpr ⟨(mem_inter.mp hf).1, h (mem_inter.mp hf).2⟩) (hp.2 e he)⟩

lemma low_budget {n : ℕ} {G : SimpleGraph (Fin n)} {L R : Finset (Sym2 (Fin n))}
    (hcover : edges G ⊆ (L.biUnion (incidentBlock G)).biUnion (incidentBlock G))
    (hR : inducedMatching G R) (hdis : Disjoint R (L.biUnion (incidentBlock G)))
    (hlow : ∀ Q, inducedMatching G Q → Disjoint Q (L.biUnion (incidentBlock G)) →
      (∀ f ∈ Q, (incidentBlock G f ∩ L.biUnion (incidentBlock G)).card ≤ 2) →
      32 * Q.card ≤ (degreeBound G + 128) * L.card) :
    let B := L.biUnion (incidentBlock G)
    let W := B \ R.biUnion (incidentBlock G)
    16 * W.card + 48 * R.card ≤ (33 * degreeBound G + 128) * L.card := by
  intro B W
  let p := fun f => (incidentBlock G f ∩ B).card ≤ 2
  let Q := R.filter p
  have hq : Q ⊆ R := Finset.filter_subset _ _
  have hqc := hlow Q (induced_subset hR hq) (Disjoint.mono_left hq hdis)
    (fun _ hf => (mem_filter.mp hf).2)
  have deficit : ∑ f ∈ R, (3 - (incidentBlock G f ∩ B).card) ≤ 2 * Q.card := by
    calc
      _ ≤ ∑ f ∈ R, (if p f then 2 else 0) := by
        apply Finset.sum_le_sum
        intro f hf
        obtain ⟨w, hw, hwf⟩ := mem_biUnion.mp (hcover (hR.1 hf))
        have hpos : 0 < (incidentBlock G f ∩ B).card := card_pos.mpr
          ⟨w, mem_inter.mpr ⟨block_sym (around_edges hw) hwf, hw⟩⟩
        dsimp only [p]
        split <;> omega
      _ = _ := by rw [← Finset.sum_filter]; simp [Q, mul_comm]
  have hb := unused_budget (L := L) hR
  change W.card + 3 * R.card ≤ 2 * degreeBound G * L.card +
      ∑ f ∈ R, (3 - (incidentBlock G f ∩ B).card) at hb
  linarith

lemma quadratic_bound (d m r w : ℕ)
    (hw : 16 * w + 48 * r ≤ (33 * d + 128) * m)
    (hr : r * r ≤ m * (r + 2 * d * w)) :
    (r : ℝ) ≤ ((5 / 8 : ℝ) * d + 3) * m := by
  have hw' : (16:ℝ) * w + 48 * r ≤ (33 * d + 128) * m := by exact_mod_cast hw
  have hr' : (r:ℝ) * r ≤ m * ((r:ℝ) + 2 * d * w) := by exact_mod_cast hr
  by_contra! h
  have ht := mul_lt_mul_of_pos_left h
    (show 0 < (r:ℝ) + ((5/8:ℝ) * d + 3) * m + (6 * d - 1 : ℝ) * m by
      have hd : 0 ≤ (d:ℝ) * m := by positivity
      have hm : 0 ≤ (m:ℝ) := by positivity
      linarith)
  have hmul := mul_le_mul_of_nonneg_left hw' (show (0:ℝ) ≤ (d:ℝ) * m by positivity)
  linarith only [ht, hmul, hr', sq_nonneg ((d:ℝ) * m), sq_nonneg (m:ℝ),
    show (0:ℝ) ≤ (d:ℝ) * m ^ 2 by positivity]

-- The next four lemmas prove a finite expansion bound for sets of size at
-- most two. Different labels may have the same set, including a singleton.
lemma small_cover {α β : Type} [DecidableEq α] [DecidableEq β] (A : α → Finset β)
    (E : Finset α) (X : Finset β) (h : X ⊆ E.biUnion A) :
    ∃ T ⊆ E, T.card ≤ X.card ∧ X ⊆ T.biUnion A := by
  induction X using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert x X hx ih =>
    obtain ⟨hx', hX⟩ := Finset.insert_subset_iff.mp h
    obtain ⟨e, he, he'⟩ := mem_biUnion.mp hx'
    obtain ⟨T, ht, ht', ht''⟩ := ih hX
    refine ⟨insert e T, Finset.insert_subset_iff.mpr ⟨he, ht⟩, ?_, ?_⟩
    · rw [card_insert_of_notMem hx]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right ht' 1)
    · rw [biUnion_insert]
      exact Finset.insert_subset_iff.mpr ⟨mem_union_left _ he', ht''.trans subset_union_right⟩

lemma next_layer {α β : Type} [DecidableEq α] [DecidableEq β] (A : α → Finset β)
    (E T : Finset α) (X : Finset β) (i : ℕ)
    (ht : T.biUnion A ⊆ X) (htc : T.card < X.card)
    (hp : ∀ Y ⊆ X, ∃ P ⊆ T, P.card ≤ i * Y.card ∧ (P.biUnion A ∪ Y).card ≤ P.card + 1)
    (he : ∀ e ∈ E, (A e ∩ X).Nonempty ∧ (A e).card ≤ 2) :
    let Z := X ∪ E.biUnion A
    ∃ U ⊆ T ∪ E, U.biUnion A ⊆ Z ∧ U.card < Z.card ∧
      ∀ Y ⊆ Z, ∃ P ⊆ U, P.card ≤ (i+1) * Y.card ∧ (P.biUnion A ∪ Y).card ≤ P.card + 1 := by
  intro Z
  have hXZ : X ⊆ Z := subset_union_left
  let F := E.filter fun e => ¬ A e ⊆ X
  have hF : Z \ X ⊆ F.biUnion A := by
    intro v hv
    obtain ⟨hv', hvx⟩ := mem_sdiff.mp hv
    obtain ⟨e, he', he''⟩ := mem_biUnion.mp ((mem_union.mp hv').resolve_left hvx)
    exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he', fun h => hvx (h he'')⟩, he''⟩
  obtain ⟨K, hk, hkc, hkz⟩ := small_cover A F _ hF
  have hkE : K ⊆ E := hk.trans (filter_subset _ _)
  have htk : Disjoint T K := by
    apply Finset.disjoint_left.mpr
    intro e het hek
    exact (mem_filter.mp (hk hek)).2 ((Finset.biUnion_subset.mp ht) e het)
  refine ⟨T ∪ K, Finset.union_subset_union (Finset.Subset.refl _) hkE, ?_, ?_, ?_⟩
  · rw [Finset.union_biUnion]
    exact Finset.union_subset_union ht (Finset.biUnion_subset.mpr fun e he' v hv =>
      mem_biUnion.mpr ⟨e, hkE he', hv⟩)
  · rw [card_union_of_disjoint htk]
    have h := Finset.card_sdiff_add_card_eq_card hXZ
    omega
  intro Y hy
  obtain ⟨J, hj, hjc, hjz⟩ := small_cover A K (Y \ X)
    (fun v hv => hkz (mem_sdiff.mpr ⟨hy (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩))
  have hsize (e) (he' : e ∈ J) : (A e ∩ X).card ≤ 1 ∧ (A e \ X).card ≤ 1 := by
    have h1 := card_pos.mpr (he e (hkE (hj he'))).1
    have h2 := (he e (hkE (hj he'))).2
    have h3 := card_pos.mpr (sdiff_nonempty.mpr (mem_filter.mp (hk (hj he'))).2)
    have h4 := Finset.card_sdiff_add_card_inter (A e) X
    omega
  let V := (Y ∩ X) ∪ (J.biUnion A ∩ X)
  have hV : V.card ≤ Y.card := by
    have h3 : (J.biUnion A ∩ X).card ≤ J.card := by
      rw [Finset.biUnion_inter]
      simpa using Finset.card_biUnion_le_card_mul J (fun e => A e ∩ X) 1 (fun e he' => (hsize e he').1)
    have h4 := Finset.card_sdiff_add_card_inter Y X
    exact (card_union_le _ _).trans (by omega)
  obtain ⟨P, hpt, hpc, hpv⟩ := hp V (Finset.union_subset inter_subset_right inter_subset_right)
  have hpj := Disjoint.mono hpt hj htk
  refine ⟨P ∪ J, Finset.union_subset_union hpt hj, ?_, ?_⟩
  · rw [card_union_of_disjoint hpj, add_mul, one_mul]
    exact Nat.add_le_add (hpc.trans (Nat.mul_le_mul_left i hV)) (hjc.trans (card_le_card sdiff_subset))
  · let W := J.biUnion fun e => A e \ X
    have hw : W.card ≤ J.card := by
      simpa [W] using Finset.card_biUnion_le_card_mul J (fun e => A e \ X) 1 (fun e he' => (hsize e he').2)
    have hJ : ∀ v ∈ J.biUnion A, v ∉ X → v ∈ W := by
      intro v hv hvx
      obtain ⟨e, he', hev⟩ := mem_biUnion.mp hv
      exact mem_biUnion.mpr ⟨e, he', mem_sdiff.mpr ⟨hev, hvx⟩⟩
    have hsub : (P ∪ J).biUnion A ∪ Y ⊆ (P.biUnion A ∪ V) ∪ W := by
      rw [Finset.union_biUnion]
      intro v hv
      rcases mem_union.mp hv with h | h
      · rcases mem_union.mp h with h' | h'
        · exact mem_union_left _ (mem_union_left _ h')
        by_cases hq : v ∈ X
        · exact mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨h', hq⟩)))
        · exact mem_union_right _ (hJ v h' hq)
      · by_cases hq : v ∈ X
        · exact mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨h, hq⟩)))
        · exact mem_union_right _ (hJ v (hjz (mem_sdiff.mpr ⟨h, hq⟩)) hq)
    rw [Finset.card_union_of_disjoint hpj]
    exact (card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

-- After each expansion, T connects the explored vertices. Paths to any
-- four vertices require at most four times the current depth in labels.
-- Two further labels would then violate the local cardinality bound.
lemma layer_growth {α β : Type} [DecidableEq α] [DecidableEq β] (A : α → Finset β)
    (F : Finset α) (S : Finset β) (b h : ℕ) (hs : S.Nonempty)
    (ha : ∀ e ∈ F, A e ⊆ S ∧ (A e).card ≤ 2)
    (hd : ∀ X ⊆ S, b * X.card ≤ (F.filter fun e => (A e ∩ X).Nonempty).card)
    (hl : ∀ P ⊆ F, P.card ≤ 4 * h + 2 → P.card ≤ (P.biUnion A).card) :
    b ^ h ≤ S.card := by
  have grow (i : ℕ) (hi : i ≤ h) :
      ∃ X ⊆ S, b ^ i ≤ X.card ∧ ∃ T ⊆ F, T.biUnion A ⊆ X ∧ T.card < X.card ∧
        ∀ Y ⊆ X, ∃ P ⊆ T, P.card ≤ i * Y.card ∧ (P.biUnion A ∪ Y).card ≤ P.card + 1 := by
    induction i with
    | zero =>
      obtain ⟨x, hx⟩ := hs
      refine ⟨{x}, singleton_subset_iff.mpr hx, by simp, ∅, by simp, by simp, by simp, ?_⟩
      intro Y hy
      exact ⟨∅, by simp, by simp, by simpa using card_le_card hy⟩
    | succ i ih =>
      obtain ⟨X, hxs, hx, T, htf, ht, htc, hp⟩ := ih (by omega)
      let E := F.filter fun e => (A e ∩ X).Nonempty
      have hef : E ⊆ F := filter_subset _ _
      let Z := X ∪ E.biUnion A
      have hzs : Z ⊆ S := Finset.union_subset hxs (biUnion_subset.mpr fun e he => (ha e (hef he)).1)
      obtain ⟨U, hu, huz, huc, hpath⟩ := next_layer A E T X i ht htc hp
        (fun e he => ⟨(mem_filter.mp he).2, (ha e (hef he)).2⟩)
      have huf : U ⊆ F := hu.trans (Finset.union_subset htf hef)
      have hshort : (E \ U).card ≤ 1 := by
        by_contra! hc
        obtain ⟨e, he, f, hf, hne⟩ := Finset.one_lt_card.mp hc
        let J := ({e,f} : Finset α)
        have hj : J ⊆ E \ U := insert_subset_iff.mpr ⟨he, singleton_subset_iff.mpr hf⟩
        have hjf := hj.trans (Finset.sdiff_subset.trans hef)
        have hjc : J.card = 2 := card_pair hne
        have hjz : J.biUnion A ⊆ Z := by
          apply biUnion_subset.mpr
          exact fun j hj' v hv => mem_union_right _ (mem_biUnion.mpr ⟨j, (mem_sdiff.mp (hj hj')).1, hv⟩)
        have hj4 : (J.biUnion A).card ≤ 4 :=
          (card_biUnion_le_card_mul J A 2 fun j hj' => (ha j (hjf hj')).2).trans (by rw [hjc])
        obtain ⟨P, hpu, hpc, hpy⟩ := hpath _ hjz
        have hdis : Disjoint P J := Disjoint.mono hpu hj Finset.disjoint_sdiff
        have hc4 := Nat.mul_le_mul_left (i + 1) hj4
        have hh := hl (P ∪ J) (Finset.union_subset (hpu.trans huf) hjf)
          (by rw [card_union_of_disjoint hdis]; omega)
        rw [card_union_of_disjoint hdis, union_biUnion] at hh
        omega
      have hez : E.card ≤ Z.card := by
        have h' := card_sdiff_add_card_inter E U
        have h'' : (E ∩ U).card ≤ U.card := card_le_card inter_subset_right
        change U.card < Z.card at huc
        omega
      refine ⟨Z, hzs, ?_, U, huf, huz, huc, hpath⟩
      rw [pow_succ, mul_comm]
      exact (Nat.mul_le_mul_left b hx).trans ((hd X hxs).trans hez)
  obtain ⟨X, hxs, hx, _⟩ := grow h le_rfl
  exact hx.trans (card_le_card hxs)

-- Maximize the surplus on a subset of vertices. Removing any X shows
-- that at least b times its cardinality in labels must touch X.
lemma local_density {α β : Type} [DecidableEq α] [DecidableEq β] (A : α → Finset β)
    (Q : Finset α) (L : Finset β) (b h : ℕ) (hsize : L.card < b ^ h)
    (ha : ∀ e ∈ Q, A e ⊆ L ∧ (A e).card ≤ 2)
    (hl : ∀ P ⊆ Q, P.card ≤ 4 * h + 2 → P.card ≤ (P.biUnion A).card) :
    Q.card ≤ b * L.card := by
  classical
  by_contra! hc
  let inner := fun Y : Finset β => Q.filter fun e => A e ⊆ Y
  let score := fun Y => ((inner Y).card : ℤ) - (b : ℤ) * Y.card
  obtain ⟨S, hs, hmax⟩ := exists_max_image L.powerset score ⟨L, mem_powerset.mpr (Finset.Subset.refl _)⟩
  have hsl := mem_powerset.mp hs
  have hfull : inner L = Q := filter_true_of_mem (fun e he => (ha e he).1)
  have hpos : b * S.card < (inner S).card := by
    have hi := hmax L (mem_powerset.mpr (Finset.Subset.refl _))
    dsimp only [score] at hi
    rw [hfull] at hi
    have hc' : (b:ℤ) * L.card < Q.card := by exact_mod_cast hc
    have h' : (b:ℤ) * S.card < (inner S).card := by omega
    exact_mod_cast h'
  have hne : S.Nonempty := by
    obtain ⟨e, he⟩ := card_pos.mp (show 0 < (inner S).card by omega)
    have hh := hl {e} (singleton_subset_iff.mpr (mem_filter.mp he).1) (by simp)
    rw [singleton_biUnion, card_singleton] at hh
    exact card_pos.mp (hh.trans (card_le_card (mem_filter.mp he).2))
  have hd (X : Finset β) (hx : X ⊆ S) :
      b * X.card ≤ ((inner S).filter fun e => (A e ∩ X).Nonempty).card := by
    have hi := hmax (S \ X) (mem_powerset.mpr (sdiff_subset.trans hsl))
    have hsplit : (inner S).filter (fun e => ¬ (A e ∩ X).Nonempty) = inner (S \ X) := by
      ext e
      simp only [inner, mem_filter, Finset.Nonempty, mem_inter, Finset.subset_iff, mem_sdiff]
      grind
    have hcnt := Finset.card_filter_add_card_filter_not (s := inner S) (fun e => (A e ∩ X).Nonempty)
    rw [hsplit] at hcnt
    have hmul : b * (S \ X).card + b * X.card = b * S.card := by
      rw [← mul_add, Finset.card_sdiff_add_card_eq_card hx]
    dsimp only [score] at hi
    rw [← Nat.cast_mul, ← Nat.cast_mul] at hi
    omega
  have hg := layer_growth A (inner S) S b h hne
    (fun e he => ⟨(mem_filter.mp he).2, (ha e (mem_filter.mp he).1).2⟩) hd
    (fun P hp => hl P (hp.trans (filter_subset _ _)))
  exact Nat.not_le.mpr hsize (hg.trans (card_le_card hsl))

-- Apply expansion to the blocker sets in L.
lemma short_to_low {n : ℕ} {G : SimpleGraph (Fin n)} {L : Finset (Sym2 (Fin n))}
    (hL : inducedMatching G L)
    (hex : let B := L.biUnion (incidentBlock G)
        let A := fun f => (incidentBlock G f ∩ B).biUnion fun w => incidentBlock G w ∩ L
        edges G ⊆ B.biUnion (incidentBlock G) ∧
        ∀ Q, inducedMatching G Q → Disjoint Q B →
          (∀ f ∈ Q, (incidentBlock G f ∩ B).card ≤ 2) →
          Q.card ≤ 4 * (Nat.log (4 + degreeBound G / 32) L.card + 1) + 2 →
          Q.card ≤ (Q.biUnion A).card) :
    let B := L.biUnion (incidentBlock G)
    edges G ⊆ B.biUnion (incidentBlock G) ∧
    ∀ Q, inducedMatching G Q → Disjoint Q B →
      (∀ f ∈ Q, (incidentBlock G f ∩ B).card ≤ 2) →
      32 * Q.card ≤ (degreeBound G + 128) * L.card := by
  intro B
  obtain ⟨hc, hx⟩ := hex
  refine ⟨hc, ?_⟩
  intro Q hq hd hh
  let A := fun f => (incidentBlock G f ∩ B).biUnion fun w => incidentBlock G w ∩ L
  let b := 4 + degreeBound G / 32
  have ha : ∀ f ∈ Q, A f ⊆ L ∧ (A f).card ≤ 2 := by
    intro f hf
    refine ⟨Finset.biUnion_subset.mpr fun _ _ => inter_subset_right, ?_⟩
    have hi := card_biUnion_le_card_mul (incidentBlock G f ∩ B)
      (fun w => incidentBlock G w ∩ L) 1 (fun w hw => hL.2 w (block_edges (mem_inter.mp hw).1))
    rw [mul_one] at hi
    exact hi.trans (hh f hf)
  have hh' := local_density A Q L b (Nat.log b L.card + 1)
    (Nat.lt_pow_succ_log_self (show 1 < b by dsimp [b]; omega) _) ha
    (fun P hp => hx P (induced_subset hq hp) (Disjoint.mono_left hp hd)
      (fun f hf => hh f (hp hf)))
  apply le_trans (Nat.mul_le_mul_left 32 hh')
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right L.card (show 32 * b ≤ degreeBound G + 128 by dsimp [b]; omega)

-- The two procedures together imply the required integer comparison.
lemma integer_bound {n : ℕ} {G : SimpleGraph (Fin n)} {L M N : Finset (Sym2 (Fin n))}
    (hL : inducedMatching G L) (hm : L.card ≤ M.card) (hN : inducedMatching G N)
    (hlow : let B := L.biUnion (incidentBlock G)
        edges G ⊆ B.biUnion (incidentBlock G) ∧
        ∀ Q, inducedMatching G Q → Disjoint Q B →
          (∀ f ∈ Q, (incidentBlock G f ∩ B).card ≤ 2) →
          32 * Q.card ≤ (degreeBound G + 128) * L.card)
    (hmin : let B := L.biUnion (incidentBlock G)
        let ordinary := fun P : Finset (Sym2 (Fin n)) =>
          P ⊆ edges G \ B ∧ ∀ a : Fin n, (P.filter fun f => a ∈ f).card ≤ 1
        let cost := fun P : Finset (Sym2 (Fin n)) =>
          ∑ f ∈ P, ((incidentBlock G f \ B) ∩ ((B \ incidentBlock G f).biUnion (incidentBlock G))).card
        ∀ R, ordinary R → ∃ P, ordinary P ∧ R.card = P.card ∧ cost P ≤ cost R ∧
          P.card * P.card ≤ M.card *
            ∑ f ∈ P, (((incidentBlock G f).biUnion (incidentBlock G)) ∩ P).card) :
    (N.card : ℝ) ≤ ((5 / 8 : ℝ) * degreeBound G + 4) * M.card := by
  let B := L.biUnion (incidentBlock G)
  let R := N \ B
  let W := B \ R.biUnion (incidentBlock G)
  have hfirst : (N ∩ B).card ≤ L.card := by
    unfold B
    rw [Finset.inter_biUnion]
    apply le_trans Finset.card_biUnion_le
    calc
      _ ≤ ∑ _f ∈ L, 1 := Finset.sum_le_sum fun f hf => by
        rw [Finset.inter_comm]
        exact hN.2 f (hL.1 hf)
      _ = _ := by simp
  have hR : inducedMatching G R := induced_subset hN Finset.sdiff_subset
  have hd : Disjoint R B := Finset.sdiff_disjoint
  obtain ⟨hc, hl⟩ := hlow
  have hw : 16 * W.card + 48 * R.card ≤ (33 * degreeBound G + 128) * M.card :=
    (low_budget hc hR hd hl).trans (Nat.mul_le_mul_left _ hm)
  obtain ⟨P, ⟨hps, hp⟩, hrp, hcost, hthin⟩ := hmin R
    ⟨Finset.sdiff_subset_sdiff hN.1 (Finset.Subset.refl _), ordinary_of_induced hR⟩
  have hquad : R.card * R.card ≤ M.card * (R.card + 2 * (degreeBound G * W.card)) := by
    rw [hrp]
    apply hthin.trans
    apply Nat.mul_le_mul_left
    apply (ordinary_charge hc hps hp).trans
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2
      (hcost.trans (cost_budget (L := L) hR hd))) _
  rw [← mul_assoc 2] at hquad
  have hb := quadratic_bound _ _ _ _ hw hquad
  have heq : (N.card : ℝ) = ((N ∩ B).card : ℝ) + (R.card : ℝ) := by
    exact_mod_cast (Finset.card_inter_add_card_sdiff N B).symm
  have hx : ((N ∩ B).card : ℝ) ≤ M.card := by exact_mod_cast hfirst.trans hm
  linarith only [heq, hx, hb]

-- Any nonempty induced selection can be peeled, keeping all vertices
-- and exactly the edges outside its conflict neighborhood.
lemma residual_extend {n : ℕ} {G H : SimpleGraph (Fin n)} {S M : Finset (Sym2 (Fin n))}
    (hs : inducedMatching G S)
    (hed : edges H = edges G \ (S.biUnion (incidentBlock G)).biUnion (incidentBlock G))
    (hm : inducedMatching H M) :
    inducedMatching G (S ∪ M) ∧ Disjoint S M := by
  let B := S.biUnion (incidentBlock G)
  have hsub : edges H ⊆ edges G := hed.symm ▸ Finset.sdiff_subset
  have hav : ∀ e ∈ B, ∀ f ∈ M, f ∉ incidentBlock G e := by
    intro e he f hf hfe
    have ht := hm.1 hf
    rw [hed] at ht
    exact (mem_sdiff.mp ht).2 (mem_biUnion.mpr ⟨e, he, hfe⟩)
  refine ⟨⟨Finset.union_subset hs.1 (hm.1.trans hsub), ?_⟩, ?_⟩
  · intro b hb
    by_cases hbB : b ∈ B
    · apply le_trans _ (hs.2 b hb)
      apply card_le_card
      intro f hf
      obtain ⟨hfb, hfm⟩ := mem_inter.mp hf
      exact mem_inter.mpr ⟨hfb, (mem_union.mp hfm).resolve_right fun hf' => hav b hbB f hf' hfb⟩
    have hkeep : (incidentBlock G b ∩ (S ∪ M)) ⊆ (incidentBlock G b ∩ M) := by
      intro f hf
      obtain ⟨hfb, hfm⟩ := mem_inter.mp hf
      exact mem_inter.mpr ⟨hfb, (mem_union.mp hfm).resolve_left fun hf' =>
        hbB (mem_biUnion.mpr ⟨f, hf', block_sym hb hfb⟩)⟩
    apply le_trans (card_le_card hkeep)
    by_cases hbH : b ∈ edges H
    · apply le_trans _ (hm.2 b hbH)
      apply card_le_card
      intro f hf
      obtain ⟨hfb, hfm⟩ := mem_inter.mp hf
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hm.1 hfm, (mem_filter.mp hfb).2⟩, hfm⟩
    rw [hed] at hbH
    obtain ⟨e, he, hbe⟩ := mem_biUnion.mp
      (show b ∈ B.biUnion (incidentBlock G) from by
        by_contra h
        exact hbH (mem_sdiff.mpr ⟨hb, h⟩))
    obtain ⟨a, hae, hab⟩ := (block_mem_iff.mp hbe).2
    apply block_avoid hm hab
    intro f hf haf
    exact hav e he f hf (block_mem_iff.mpr ⟨hsub (hm.1 hf), a, hae, haf⟩)
  · rw [Finset.disjoint_left]
    intro e he hem
    have heb : e ∈ B := mem_biUnion.mpr ⟨e, he, block_self (hs.1 he)⟩
    exact hav e heb e hem (block_self (hs.1 he))

lemma peel_matching {n : ℕ} {G : SimpleGraph (Fin n)} {x : Sym2 (Fin n) → ℝ}
    (hx : feasible G x) {r : ℝ} {S : Finset (Sym2 (Fin n))} (hs : inducedMatching G S)
    (hne : S.Nonempty)
    (hl : (∑ f ∈ (S.biUnion (incidentBlock G)).biUnion (incidentBlock G), x f) ≤ r * S.card)
    (ih : ∀ H : SimpleGraph (Fin n), edges H ⊂ edges G → feasible H x →
      ∃ M, inducedMatching H M ∧ (∑ f ∈ edges H, x f) ≤ r * M.card) :
    ∃ M, inducedMatching G M ∧ (∑ f ∈ edges G, x f) ≤ r * M.card := by
  let T := (S.biUnion (incidentBlock G)).biUnion (incidentBlock G)
  have ht : T ⊆ edges G := around_edges
  have hn : T.Nonempty := by
    obtain ⟨e, he⟩ := hne
    have he' := block_self (hs.1 he)
    exact ⟨e, mem_biUnion.mpr ⟨e, mem_biUnion.mpr ⟨e, he, he'⟩, he'⟩⟩
  let H := SimpleGraph.fromEdgeSet (↑(edges G \ T) : Set (Sym2 (Fin n)))
  have hed : edges H = edges G \ T := edges_subgraph (G := G) Finset.sdiff_subset
  have hsH : edges H ⊂ edges G := by rw [hed]; exact Finset.sdiff_ssubset ht hn
  obtain ⟨M, hm, hm'⟩ := ih H hsH (feasible_subgraph hsH.1 hx)
  obtain ⟨h, hd⟩ := residual_extend hs hed hm
  refine ⟨S ∪ M, h, ?_⟩
  rw [hed] at hm'
  rw [Finset.card_union_of_disjoint hd, Nat.cast_add, mul_add, ← Finset.sum_sdiff ht, add_comm]
  exact add_le_add hl hm'

-- Each edge is covered twice if private edges receive a second charge.
lemma double_count_cover {α β : Type} [DecidableEq α] [DecidableEq β]
    (E : Finset β) (M : Finset α) (F : α → Finset β) (y : β → ℕ)
    (hF : ∀ e ∈ M, F e ⊆ E) (hc : E ⊆ M.biUnion F) :
    2 * ∑ f ∈ E, y f ≤
      ∑ e ∈ M, ((∑ f ∈ F e, y f) + ∑ f ∈ E \ (M.erase e).biUnion F, y f) := by
  let P := fun e => E \ (M.erase e).biUnion F
  let w := fun e f => (if f ∈ F e then y f else 0) + (if f ∈ P e then y f else 0)
  have hlocal (f) (hf : f ∈ E) : 2 * y f ≤ ∑ e ∈ M, w e f := by
    obtain ⟨e, he, hfe⟩ := mem_biUnion.mp (hc hf)
    rw [← Finset.sum_erase_add _ _ he]
    by_cases hp : f ∈ (M.erase e).biUnion F
    · obtain ⟨g, hg, hfg⟩ := mem_biUnion.mp hp
      have h1 : y f ≤ w g f := by simp [w, hfg]
      have h2 : y f ≤ w e f := by simp [w, hfe]
      have h3 := Finset.single_le_sum (f := fun j => w j f) (fun _ _ => Nat.zero_le _) hg
      omega
    · have hf' : f ∈ P e := mem_sdiff.mpr ⟨hf, hp⟩
      have heq : w e f = y f + y f := by simp [w, hfe, hf']
      omega
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum hlocal)
  rw [Finset.sum_comm]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro e he
  have hp : P e ⊆ E := sdiff_subset
  simp only [w, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hF e he),
    Finset.inter_eq_right.mpr hp, P]

lemma outside_insert {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Sym2 (Fin n))}
    {e : Sym2 (Fin n)} (hs : inducedMatching G S) (he : e ∈ edges G)
    (ho : e ∉ S.biUnion (fun f => (incidentBlock G f).biUnion (incidentBlock G))) :
    inducedMatching G (insert e S) ∧ e ∉ S := by
  have hn (f) (hf : f ∈ S) (b) (hb : b ∈ incidentBlock G f) (heb : e ∈ incidentBlock G b) :
      False := ho (mem_biUnion.mpr ⟨f, hf, mem_biUnion.mpr ⟨b, hb, heb⟩⟩)
  refine ⟨⟨Finset.insert_subset_iff.mpr ⟨he, hs.1⟩, ?_⟩, fun h =>
    hn e h e (block_self he) (block_self he)⟩
  intro b hb
  rw [Finset.card_le_one]
  intro f hf g hg
  obtain ⟨hfb, hfm⟩ := mem_inter.mp hf
  obtain ⟨hgb, hgm⟩ := mem_inter.mp hg
  rcases mem_insert.mp hfm with rfl | hf' <;> rcases mem_insert.mp hgm with rfl | hg'
  · rfl
  · exact (hn g hg' b (block_sym hb hgb) hfb).elim
  · exact (hn f hf' b (block_sym hb hfb) hgb).elim
  · exact Finset.card_le_one.mp (hs.2 b hb) _ (mem_inter.mpr ⟨hfb, hf'⟩) _
      (mem_inter.mpr ⟨hgb, hg'⟩)

-- Among maximum induced matchings, minimize the sum of conflict weights.
-- Private alternatives can replace their sole blocker. They must conflict
-- pairwise, and none can have smaller conflict weight than that blocker.
lemma expensive_clique {n : ℕ} (G : SimpleGraph (Fin n)) (hn : (edges G).Nonempty)
    (y : Sym2 (Fin n) → ℕ) (r : ℕ)
    (hbad : ∀ S, inducedMatching G S → S.Nonempty →
      r * S.card < 8 * ∑ f ∈ (S.biUnion (incidentBlock G)).biUnion (incidentBlock G), y f) :
    ∃ T, inducedMatching G T ∧
      let P := edges G \ (T.biUnion (incidentBlock G)).biUnion (incidentBlock G)
      P.Nonempty ∧ ∀ e ∈ P, P ⊆ (incidentBlock G e).biUnion (incidentBlock G) ∧
        r < 4 * ((∑ f ∈ (incidentBlock G e).biUnion (incidentBlock G), y f) + ∑ f ∈ P, y f) := by
  classical
  let F := fun e => (incidentBlock G e).biUnion (incidentBlock G)
  let wt := fun e => ∑ f ∈ F e, y f
  let mats := (edges G).powerset.filter (inducedMatching G)
  have hmem (S) : S ∈ mats ↔ inducedMatching G S :=
    ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_powerset.mpr h.1, h⟩⟩
  obtain ⟨N, hn', hmax⟩ := mats.exists_max_image Finset.card
    ⟨∅, (hmem _).mpr ⟨empty_subset _, by simp⟩⟩
  obtain ⟨M, hm', hmin⟩ := (mats.filter fun S => S.card = N.card).exists_min_image
    (fun S => ∑ f ∈ S, wt f) ⟨N, mem_filter.mpr ⟨hn', rfl⟩⟩
  obtain ⟨hm'', hcard⟩ := mem_filter.mp hm'
  have hm := (hmem M).mp hm''
  have hmaxM (S) (hs : inducedMatching G S) : S.card ≤ M.card :=
    (hmax S ((hmem _).mpr hs)).trans_eq hcard.symm
  have cov : ∀ S, inducedMatching G S → S.card = M.card → edges G ⊆ S.biUnion F := by
    intro S hs he f hf
    by_contra ht
    obtain ⟨h1,h2⟩ := outside_insert hs hf ht
    have hb := hmaxM _ h1
    rw [card_insert_of_notMem h2, he] at hb
    omega
  have hcov := cov M hm rfl
  have hne : M.Nonempty := by
    obtain ⟨f, hf⟩ := hn
    obtain ⟨e, he, _⟩ := mem_biUnion.mp (hcov hf)
    exact ⟨e, he⟩
  have hwt : r * M.card < 8 * ∑ f ∈ edges G, y f := by
    apply lt_of_lt_of_le (hbad M hm hne)
    exact Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset around_edges)
  have hav := double_count_cover _ _ _ y (fun _ _ => around_edges) hcov
  obtain ⟨e, he, hbig⟩ : ∃ e ∈ M,
      r < 4 * (wt e + ∑ f ∈ edges G \ (M.erase e).biUnion F, y f) := by
    by_contra! h
    have hsum := Finset.sum_le_sum h
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm _ r] at hsum
    dsimp only [wt, F] at hsum
    omega
  let T := M.erase e
  have hT := induced_subset hm (Finset.erase_subset e M)
  have htc : T.card + 1 = M.card := Finset.card_erase_add_one he
  refine ⟨T, hT, ?_⟩
  rw [Finset.biUnion_biUnion]
  let P := edges G \ T.biUnion F
  have hep : e ∈ P := by
    refine mem_sdiff.mpr ⟨hm.1 he, ?_⟩
    intro hh
    obtain ⟨g, hg, heg⟩ := mem_biUnion.mp hh
    obtain ⟨b, hbg, heb⟩ := mem_biUnion.mp heg
    obtain ⟨hne', hgm⟩ := mem_erase.mp hg
    exact hne' (card_le_one.mp (hm.2 b (block_edges hbg)) _
      (mem_inter.mpr ⟨block_sym (hm.1 hgm) hbg, hgm⟩) _ (mem_inter.mpr ⟨heb, he⟩))
  refine ⟨⟨e, hep⟩, ?_⟩
  intro g hg
  obtain ⟨hge, hgn⟩ := mem_sdiff.mp hg
  obtain ⟨hins, hnot⟩ := outside_insert hT hge hgn
  have hgc : (insert g T).card = M.card := by rw [card_insert_of_notMem hnot, htc]
  constructor
  · intro f hf
    have hh := cov _ hins hgc (mem_sdiff.mp hf).1
    rw [biUnion_insert] at hh
    exact (mem_union.mp hh).resolve_right (mem_sdiff.mp hf).2
  · have hle := hmin _ (mem_filter.mpr ⟨(hmem _).mpr hins, hgc.trans hcard⟩)
    change (∑ f ∈ M, wt f) ≤ ∑ f ∈ insert g T, wt f at hle
    rw [Finset.sum_insert hnot, ← Finset.sum_erase_add M wt he] at hle
    have hwt' : wt e ≤ wt g := by
      change (∑ f ∈ M.erase e, wt f) + wt e ≤ wt g + ∑ f ∈ M.erase e, wt f at hle
      omega
    exact hbig.trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right hwt' _))

-- Increase coordinates one by one until every edge meets a tight block.
lemma saturate {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (x : Sym2 (Fin n) → ℕ)
    (h : ∀ b ∈ edges G, ∑ f ∈ incidentBlock G b, x f ≤ q)
    (S : Finset (Sym2 (Fin n))) (hs : S ⊆ edges G) :
    ∃ y : Sym2 (Fin n) → ℕ, (∀ f, x f ≤ y f) ∧
      (∀ b ∈ edges G, ∑ f ∈ incidentBlock G b, y f ≤ q) ∧
      ∀ e ∈ S, ∃ b ∈ incidentBlock G e, ∑ f ∈ incidentBlock G b, y f = q := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x, fun f => le_rfl, h, by simp⟩
  | @insert e S _ ih =>
    obtain ⟨he, hs'⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨y, hy, hf, ht⟩ := ih hs'
    let load := fun b => ∑ f ∈ incidentBlock G b, y f
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (incidentBlock G e) load ⟨e, block_self he⟩
    have hfa : load a ≤ q := hf a (block_edges ha)
    let z := fun f => y f + if f = e then q - load a else 0
    have heq (b) : ∑ f ∈ incidentBlock G b, z f =
        load b + if e ∈ incidentBlock G b then q - load a else 0 := by
      simp only [z, load, Finset.sum_add_distrib, Finset.sum_ite_eq']
    have hz : ∀ b ∈ edges G, ∑ f ∈ incidentBlock G b, z f ≤ q := by
      intro b hb
      rw [heq]
      split
      · rename_i heb
        have hba := hmax b (block_sym hb heb)
        omega
      · simpa [load] using hf b hb
    refine ⟨z, fun f => (hy f).trans (Nat.le_add_right _ _), hz, ?_⟩
    intro b hb
    rcases mem_insert.mp hb with rfl | hb'
    · refine ⟨a, ha, ?_⟩
      rw [heq, if_pos (block_sym he ha)]
      omega
    obtain ⟨w, hw, heq'⟩ := ht b hb'
    refine ⟨w, hw, le_antisymm (hz w (block_edges hw)) ?_⟩
    rw [← heq']
    exact Finset.sum_le_sum fun f _ => Nat.le_add_right _ _

lemma round_mass {n : ℕ} {G : SimpleGraph (Fin n)} {x : Sym2 (Fin n) → ℝ}
    (hx : feasible G x) (q : ℕ) :
    ∃ y : Sym2 (Fin n) → ℕ, (∀ f, q * x f ≤ (y f : ℝ) + 1) ∧
      (∀ b ∈ edges G, ∑ f ∈ incidentBlock G b, y f ≤ q) ∧
      ∀ e ∈ edges G, ∃ b ∈ incidentBlock G e, ∑ f ∈ incidentBlock G b, y f = q := by
  let z := fun f => ⌊q * x f⌋₊
  have hz : ∀ b ∈ edges G, ∑ f ∈ incidentBlock G b, z f ≤ q := by
    intro b hb
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ f ∈ incidentBlock G b, (q:ℝ) * x f := by
        apply Finset.sum_le_sum
        intro f hf
        exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg q) (hx.1 f (block_edges hf)))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx.2 b hb) (Nat.cast_nonneg (α := ℝ) q)
  obtain ⟨y, hy, h1, h2⟩ := saturate G q z hz (edges G) (Finset.Subset.refl _)
  exact ⟨y, fun f => (Nat.lt_floor_add_one ((q:ℝ) * x f)).le.trans
    (add_le_add_left (Nat.cast_le.mpr (hy f)) _), h1, h2⟩

-- A selection of size t deletes at most 4 d² t edges. Rounding down at
-- capacity 4 d² therefore loses at most one unit per selected edge.
lemma select_cheap (k : ℕ)
    (core : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (edges G).Nonempty →
      let d := degreeBound G
      let q := 4 * d * d
      let C := fun S : Finset (Sym2 (Fin n)) => (S.biUnion (incidentBlock G)).biUnion (incidentBlock G)
      ∀ y : Sym2 (Fin n) → ℕ,
        (∀ b ∈ edges G, ∑ f ∈ incidentBlock G b, y f ≤ q) →
        (∀ e ∈ edges G, ∃ b ∈ incidentBlock G e, ∑ f ∈ incidentBlock G b, y f = q) →
        (∀ S, inducedMatching G S → S.Nonempty → S.card ≤ 2 →
          (5 * d + 8 * k) * q * S.card < 8 * ∑ f ∈ C S, y f) →
        (∃ T, inducedMatching G T ∧
          let P := edges G \ C T
          P.Nonempty ∧ ∀ e ∈ P, P ⊆ C {e} ∧
            (5 * d + 8 * k) * q < 4 * ((∑ f ∈ C {e}, y f) + ∑ f ∈ P, y f)) →
        ∃ S, inducedMatching G S ∧ S.Nonempty ∧
          8 * ∑ f ∈ C S, y f ≤ (5 * d + 8 * k) * q * S.card)
    {n : ℕ} {G : SimpleGraph (Fin n)} {x : Sym2 (Fin n) → ℝ}
    (hx : feasible G x) (hn : (edges G).Nonempty) :
    ∃ S, inducedMatching G S ∧ S.Nonempty ∧
      (∑ f ∈ (S.biUnion (incidentBlock G)).biUnion (incidentBlock G), x f) ≤
        ((5/8:ℝ) * degreeBound G + k + 1) * S.card := by
  let d := degreeBound G
  let q := 4 * d * d
  let C := fun S : Finset (Sym2 (Fin n)) => (S.biUnion (incidentBlock G)).biUnion (incidentBlock G)
  have hd : 0 < d := by
    classical
    obtain ⟨e, he⟩ := hn
    induction e using Sym2.inductionOn with
    | _ u v =>
      exact lt_of_lt_of_le ((G.degree_pos_iff_exists_adj u).mpr
        ⟨v, G.mem_edgeSet.mp (mem_edges_iff.mp he)⟩) (G.degree_le_maxDegree u)
  have hq : (0:ℝ) < q := by dsimp [q]; positivity
  obtain ⟨y, hy, hb, ht⟩ := round_mass hx q
  have hs : ∃ S, inducedMatching G S ∧ S.Nonempty ∧
      8 * ∑ f ∈ C S, y f ≤ (5 * d + 8 * k) * q * S.card := by
    by_cases hh : ∀ S, inducedMatching G S → S.Nonempty → S.card ≤ 2 →
        (5 * d + 8 * k) * q * S.card < 8 * ∑ f ∈ C S, y f
    · by_contra! hbad
      have hp := expensive_clique G hn y ((5 * d + 8 * k) * q) hbad
      obtain ⟨S, h1, h2, h3⟩ := core n G hn y hb ht hh (by simpa only [singleton_biUnion] using hp)
      exact Nat.not_le.mpr (hbad S h1 h2) h3
    · push Not at hh
      obtain ⟨S, h1, h2, _, h3⟩ := hh
      exact ⟨S, h1, h2, h3⟩
  obtain ⟨S, h1, h2, h3⟩ := hs
  have hsize : (C S).card ≤ q * S.card := by
    calc
      _ ≤ 2 * d * (S.biUnion (incidentBlock G)).card := around_card G _
      _ ≤ 2 * d * (2 * d * S.card) := Nat.mul_le_mul_left _ (around_card G S)
      _ = _ := by dsimp [q]; ring
  have hl : (q:ℝ) * (∑ f ∈ C S, x f) ≤ (↑(∑ f ∈ C S, y f) : ℝ) + ↑(C S).card := by
    rw [Finset.mul_sum, Nat.cast_sum]
    simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] using
      (Finset.sum_le_sum (s := C S) (fun f _ => hy f))
  have hw : (8:ℝ) * ↑(∑ f ∈ C S, y f) ≤ (5 * (d:ℝ) + 8 * k) * q * S.card := by exact_mod_cast h3
  have hz : ((C S).card : ℝ) ≤ (q:ℝ) * S.card := by exact_mod_cast hsize
  refine ⟨S, h1, h2, ?_⟩
  change (∑ f ∈ C S, x f) ≤ ((5 / 8 : ℝ) * d + k + 1) * S.card
  apply le_of_mul_le_mul_left _ hq
  linarith only [hw, hl, hz]

-- Induct on the edge count. The degree bound cannot increase.
lemma fractional_bound (k : ℕ)
    (core : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (edges G).Nonempty →
      let d := degreeBound G
      let q := 4 * d * d
      let C := fun S : Finset (Sym2 (Fin n)) => (S.biUnion (incidentBlock G)).biUnion (incidentBlock G)
      ∀ y : Sym2 (Fin n) → ℕ,
        (∀ b ∈ edges G, ∑ f ∈ incidentBlock G b, y f ≤ q) →
        (∀ e ∈ edges G, ∃ b ∈ incidentBlock G e, ∑ f ∈ incidentBlock G b, y f = q) →
        (∀ S, inducedMatching G S → S.Nonempty → S.card ≤ 2 →
          (5 * d + 8 * k) * q * S.card < 8 * ∑ f ∈ C S, y f) →
        (∃ T, inducedMatching G T ∧
          let P := edges G \ C T
          P.Nonempty ∧ ∀ e ∈ P, P ⊆ C {e} ∧
            (5 * d + 8 * k) * q < 4 * ((∑ f ∈ C {e}, y f) + ∑ f ∈ P, y f)) →
        ∃ S, inducedMatching G S ∧ S.Nonempty ∧
          8 * ∑ f ∈ C S, y f ≤ (5 * d + 8 * k) * q * S.card)
    {n : ℕ} (G : SimpleGraph (Fin n)) (x : Sym2 (Fin n) → ℝ)
    (hx : feasible G x) :
    ∃ M, inducedMatching G M ∧
      (∑ f ∈ edges G, x f) ≤ ((5/8:ℝ) * degreeBound G + k + 1) * M.card := by
  classical
  induction h : (edges G).card using Nat.strong_induction_on generalizing G with
  | h t ih =>
    by_cases hn : (edges G).Nonempty
    · obtain ⟨S, hs, hs', hl⟩ := select_cheap k core hx hn
      apply peel_matching hx hs hs' hl
      intro H hh hf
      obtain ⟨M, hm, hb⟩ := ih _ (h ▸ Finset.card_lt_card hh) H hf rfl
      refine ⟨M, hm, hb.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
      have hd : degreeBound H ≤ degreeBound G := SimpleGraph.maxDegree_mono (subgraph_le hh.1)
      have hd' : (degreeBound H : ℝ) ≤ degreeBound G := by exact_mod_cast hd
      linarith
    · exact ⟨∅, ⟨Finset.empty_subset _, by simp⟩, by simp [Finset.not_nonempty_iff_eq_empty.mp hn]⟩

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1812_05930_R2.H2 := by
  rintro ⟨k, hcore⟩ ⟨a, ha, hlow⟩ hthin
  obtain ⟨b, hb, hmin⟩ := hthin a ha
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  refine ⟨(k:ℝ) + 4, by linarith, b, by positivity, hb, ?_⟩
  intro n G
  constructor
  · intro x hx
    obtain ⟨N, hn, hmass⟩ := fractional_bound k hcore G x hx
    exact ⟨N, hn, hmass.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))⟩
  · obtain ⟨L, hl, hal, hcov⟩ := hlow n G
    obtain ⟨M, hm, hbm, hsize, hp⟩ := hmin n G L hl hal
    refine ⟨M, hm, hbm, fun N hn => ?_⟩
    exact (integer_bound hl hsize hn (short_to_low hl hcov) hp).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

end OMA.R_arxiv_1812_05930_R2_H2_R1
