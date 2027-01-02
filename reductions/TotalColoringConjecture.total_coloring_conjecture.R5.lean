import FormalConjectures.Wikipedia.TotalColoringConjecture
import Mathlib

-- Reduction TotalColoringConjecture.total_coloring_conjecture.R5
-- of TotalColoringConjecture.total_coloring_conjecture (Behzad 1965, Vizing 1968)

/-
# Connected-Component, Canonical `Fin n`, `Δ ≤ 2`, and Bipartite Reduction for Total Colouring

Reduces `TotalColoringConjecture.total_coloring_conjecture` unconditionally to connected graphs on
`Fin n` with `3 ≤ G.maxDegree`, and splits cleanly into bipartite vs non-bipartite graphs with zero
over-strengthening:
1. **Isomorphism invariance and monotonicity** (`totalColorable_mono`, `totalColorable_iso`,
   `totalChromaticNumber_iso`, `maxDegree_iso`).
2. **Connected-component reduction** (`totalChromaticNumber_le_of_components`): combining total
   colourings across connected components shows it suffices to bound every connected component
   individually, using `(G.induce C.supp).maxDegree ≤ G.maxDegree`.
3. **Canonical `Fin n` reindexing** via `Fintype.equivFin`, eliminating arbitrary `V : Type`.
4. **Unconditional `Δ ≤ 2` elimination** (`totalChromaticNumber_le_of_maxDegree_le_two`):
   - `Δ = 0`: constant colour on vertices, no edges (`≤ 2` colours).
   - `Δ = 1`: connected graphs of maximum degree 1 have `|V| = 2`, total-coloured with 3 colours.
   - `Δ = 2`: a maximum-length simple path visits all `n ≥ 3` vertices with no chords other than
     possibly the closing cycle edge, admitting an explicit 4-total-colouring for every path and
     every cycle (both even and odd `n ≥ 3`).
5. **Bipartite / non-bipartite split**:
   - `H1`: Behzad–Chartrand–Cooper (1967) / König (1916) theorem for connected bipartite graphs on
     `Fin n` with `3 ≤ G.maxDegree`.
   - `H2`: Open core for connected non-bipartite graphs on `Fin n` with `3 ≤ G.maxDegree`
     (strictly implied by `total_coloring_conjecture`, zero over-strengthening).
-/

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_R5

open SimpleGraph Finset
open scoped Classical

/- ### 1. Monotonicity and Isomorphism Invariance -/

lemma totalColorable_mono {V : Type} {G : SimpleGraph V} {m n : ℕ} (hmn : m ≤ n)
    (h : G.TotalColorable m) : G.TotalColorable n := by
  obtain ⟨c, hcV, hcE, hcVE⟩ := h
  refine ⟨fun x => Fin.castLE hmn (c x), ?_, ?_, ?_⟩
  · intro u v huv heq
    exact hcV u v huv (Fin.castLE_injective hmn heq)
  · intro e f hef hinc heq
    exact hcE e f hef hinc (Fin.castLE_injective hmn heq)
  · intro v e hve heq
    exact hcVE v e hve (Fin.castLE_injective hmn heq)

lemma totalColorable_of_totalChromaticNumber_le {V : Type} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (h : G.totalChromaticNumber ≤ n) : G.TotalColorable n := by
  have hmem : G.TotalColorable G.totalChromaticNumber :=
    Nat.sInf_mem (s := {k | G.TotalColorable k}) ⟨_, G.totalColorable_card_add_card⟩
  exact totalColorable_mono h hmem

lemma totalColorable_iso {V₁ V₂ : Type} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {n : ℕ} (h : G₁.TotalColorable n) : G₂.TotalColorable n := by
  obtain ⟨c, hcV, hcE, hcVE⟩ := h
  let mapEdge : G₂.edgeSet → G₁.edgeSet := fun f =>
    ⟨Sym2.map e.symm f.val, by
      rcases f with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ a b =>
        simpa [SimpleGraph.mem_edgeSet] using e.symm.map_rel_iff.mpr hs⟩
  have hmapInj : Function.Injective mapEdge := by
    intro f₁ f₂ hEq
    apply Subtype.ext
    have hval : Sym2.map e.symm f₁.val = Sym2.map e.symm f₂.val := congrArg Subtype.val hEq
    have hcomp := congrArg (Sym2.map e) hval
    simpa [Sym2.map_map, Function.comp_def] using hcomp
  have hmemMap : ∀ (v : V₂) (f : G₂.edgeSet),
      v ∈ (f : Sym2 V₂) → e.symm v ∈ ((mapEdge f : G₁.edgeSet) : Sym2 V₁) := by
    intro v f hv
    exact Sym2.mem_map.mpr ⟨v, hv, rfl⟩
  refine ⟨fun x => match x with
      | Sum.inl v => c (Sum.inl (e.symm v))
      | Sum.inr f => c (Sum.inr (mapEdge f)), ?_, ?_, ?_⟩
  · intro u v huv
    exact hcV (e.symm u) (e.symm v) (e.symm.map_rel_iff.mpr huv)
  · intro f₁ f₂ hf ⟨v, hv₁, hv₂⟩
    exact hcE (mapEdge f₁) (mapEdge f₂) (fun hEq => hf (hmapInj hEq))
      ⟨e.symm v, hmemMap v f₁ hv₁, hmemMap v f₂ hv₂⟩
  · intro v f hv
    exact hcVE (e.symm v) (mapEdge f) (hmemMap v f hv)

lemma totalChromaticNumber_iso {V₁ V₂ : Type} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : G₁.totalChromaticNumber = G₂.totalChromaticNumber := by
  unfold SimpleGraph.totalChromaticNumber
  congr 1
  ext n
  exact ⟨totalColorable_iso e, totalColorable_iso e.symm⟩

lemma maxDegree_iso {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    G₁.maxDegree = G₂.maxDegree := by
  have hdeg : ∀ v : V₁, G₁.degree v = G₂.degree (e v) := fun v => by
    simp only [SimpleGraph.degree]
    refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact e.map_rel_iff.mpr hw
    · intro w₁ _ w₂ _ h; exact e.injective h
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact e.map_rel_iff.mp (by simpa using hu)
  apply le_antisymm
  · refine G₁.maxDegree_le_of_forall_degree_le G₂.maxDegree fun v => ?_
    rw [hdeg v]
    exact G₂.degree_le_maxDegree (e v)
  · refine G₂.maxDegree_le_of_forall_degree_le G₁.maxDegree fun u => ?_
    have hu : G₂.degree u = G₁.degree (e.symm u) := by
      have := hdeg (e.symm u)
      rw [e.apply_symm_apply] at this
      exact this.symm
    rw [hu]
    exact G₁.degree_le_maxDegree (e.symm u)

/- ### 2. Connected-Component Reduction -/

lemma induce_supp_maxDegree_le {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.ConnectedComponent) [Fintype C.supp] [DecidableRel (G.induce C.supp).Adj] :
    (G.induce C.supp).maxDegree ≤ G.maxDegree := by
  refine (G.induce C.supp).maxDegree_le_of_forall_degree_le G.maxDegree fun v => ?_
  have hle : (G.induce C.supp).degree v ≤ G.degree v.val := by
    simp only [SimpleGraph.degree]
    refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hw
    · intro w₁ _ w₂ _ h; exact Subtype.ext h
  exact hle.trans (G.degree_le_maxDegree v.val)

lemma induce_supp_connected {V : Type} (G : SimpleGraph V) (C : G.ConnectedComponent) :
    (G.induce C.supp).Connected := by
  obtain ⟨v₀, hv₀⟩ := C.exists_rep
  refine { preconnected := ?_, nonempty := ⟨⟨v₀, (ConnectedComponent.mem_supp_iff _ _).mpr hv₀⟩⟩ }
  intro ⟨a, ha⟩ ⟨b, hb⟩
  have ha' : G.connectedComponentMk a = C := (ConnectedComponent.mem_supp_iff _ _).mp ha
  have hb' : G.connectedComponentMk b = C := (ConnectedComponent.mem_supp_iff _ _).mp hb
  have hab : G.Reachable a b := ConnectedComponent.exact (ha'.trans hb'.symm)
  obtain ⟨w⟩ := hab
  have hlift : ∀ {x y : V} (p : G.Walk x y) (hx : x ∈ C.supp) (hy : y ∈ C.supp),
      (G.induce C.supp).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y p
    induction p with
    | nil => intro hx hy; exact SimpleGraph.Reachable.refl _
    | @cons x u y hxu q ih =>
      intro hx hy
      have hu : u ∈ C.supp := by
        rw [ConnectedComponent.mem_supp_iff] at hx ⊢
        exact (ConnectedComponent.sound hxu.reachable).symm.trans hx
      have hstep : (G.induce C.supp).Adj ⟨x, hx⟩ ⟨u, hu⟩ := hxu
      exact hstep.reachable.trans (ih hu hy)
  exact hlift w ha hb

/-- Combining total `k`-colourings on each connected component yields a total `k`-colouring of `G`. -/
lemma totalChromaticNumber_le_of_components {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ}
    (hcomp : ∀ C : G.ConnectedComponent, (G.induce C.supp).totalChromaticNumber ≤ k) :
    G.totalChromaticNumber ≤ k := by
  have hcol : ∀ C : G.ConnectedComponent, (G.induce C.supp).TotalColorable k :=
    fun C => totalColorable_of_totalChromaticNumber_le (hcomp C)
  choose c hc using hcol
  -- Map each edge of G to its unique connected component and corresponding induced edge
  have hedge_rep : ∀ e : G.edgeSet, ∃ u v : V, e.val = s(u, v) ∧ G.Adj u v := by
    intro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v => exact ⟨u, v, rfl, hs⟩
  let edgeComp : G.edgeSet → G.ConnectedComponent := fun e =>
    G.connectedComponentMk (Classical.choose (hedge_rep e))
  have hedge_mem_comp : ∀ (e : G.edgeSet) (w : V), w ∈ (e : Sym2 V) →
      w ∈ (edgeComp e).supp := by
    intro e w hw
    let u := Classical.choose (hedge_rep e)
    let hspec := Classical.choose_spec (hedge_rep e)
    let v := Classical.choose hspec
    obtain ⟨heq, huv⟩ := Classical.choose_spec hspec
    have hw' : w ∈ s(u, v) := heq ▸ hw
    rw [Sym2.mem_iff] at hw'
    rw [ConnectedComponent.mem_supp_iff]
    rcases hw' with rfl | rfl
    · rfl
    · exact ConnectedComponent.sound huv.symm.reachable
  let liftEdge : ∀ e : G.edgeSet, (G.induce (edgeComp e).supp).edgeSet := fun e =>
    let u := Classical.choose (hedge_rep e)
    let hspec := Classical.choose_spec (hedge_rep e)
    let v := Classical.choose hspec
    let hpair := Classical.choose_spec hspec
    have hu : u ∈ (edgeComp e).supp := hedge_mem_comp e u (by rw [hpair.1]; exact Sym2.mem_mk_left u v)
    have hv : v ∈ (edgeComp e).supp := hedge_mem_comp e v (by rw [hpair.1]; exact Sym2.mem_mk_right u v)
    ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hpair.2⟩
  have hlift_val : ∀ e : G.edgeSet,
      Sym2.map Subtype.val ((liftEdge e : (G.induce (edgeComp e).supp).edgeSet).val) =
        (e : Sym2 V) := by
    intro e
    dsimp only [liftEdge]
    exact (Classical.choose_spec (Classical.choose_spec (hedge_rep e))).1.symm
  have hself : ∀ v : V, v ∈ (G.connectedComponentMk v).supp := fun v =>
    (ConnectedComponent.mem_supp_iff _ _).mpr rfl
  have hcol_inl_eq : ∀ {C₁ C₂ : G.ConnectedComponent} (_ : C₁ = C₂)
      (x : V) (hx₁ : x ∈ C₁.supp) (hx₂ : x ∈ C₂.supp),
      c C₁ (Sum.inl ⟨x, hx₁⟩) = c C₂ (Sum.inl ⟨x, hx₂⟩) := by
    rintro C _ rfl x hx₁ hx₂; rfl
  have hcol_inr_eq : ∀ {C₁ C₂ : G.ConnectedComponent} (h : C₁ = C₂)
      (f : (G.induce C₁.supp).edgeSet),
      c C₁ (Sum.inr f) = c C₂ (Sum.inr (h ▸ f)) := by
    rintro C _ rfl f; rfl
  have hmap_cast : ∀ {C₁ C₂ : G.ConnectedComponent} (h : C₁ = C₂)
      (f : (G.induce C₁.supp).edgeSet),
      Sym2.map Subtype.val ((h ▸ f : (G.induce C₂.supp).edgeSet).val) =
        Sym2.map Subtype.val f.val := by
    rintro C _ rfl f; rfl
  refine Nat.sInf_le ⟨fun x => match x with
      | Sum.inl v => c (G.connectedComponentMk v) (Sum.inl ⟨v, hself v⟩)
      | Sum.inr e => c (edgeComp e) (Sum.inr (liftEdge e)), ?_, ?_, ?_⟩
  · intro u v huv
    dsimp only
    have hC : G.connectedComponentMk u = G.connectedComponentMk v :=
      ConnectedComponent.sound huv.reachable
    have hvC : v ∈ (G.connectedComponentMk u).supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr hC.symm
    rw [hcol_inl_eq hC.symm v (hself v) hvC]
    exact (hc (G.connectedComponentMk u)).1 ⟨u, hself u⟩ ⟨v, hvC⟩ huv
  · intro e f hef ⟨v, hve, hvf⟩
    dsimp only
    have hvE : v ∈ (edgeComp e).supp := hedge_mem_comp e v hve
    have hvF : v ∈ (edgeComp f).supp := hedge_mem_comp f v hvf
    have hC : edgeComp f = edgeComp e := by
      rw [ConnectedComponent.mem_supp_iff] at hvE hvF
      exact hvF.symm.trans hvE
    let liftF_in_E : (G.induce (edgeComp e).supp).edgeSet := hC ▸ liftEdge f
    rw [hcol_inr_eq hC (liftEdge f)]
    have h2 : Sym2.map Subtype.val liftF_in_E.val = (f : Sym2 V) :=
      (hmap_cast hC (liftEdge f)).trans (hlift_val f)
    have hne_lift : liftEdge e ≠ liftF_in_E := by
      intro hEq
      apply hef
      apply Subtype.ext
      rw [← hlift_val e, ← h2, hEq]
    have hv_in_e : (⟨v, hvE⟩ : (edgeComp e).supp) ∈ (liftEdge e).val := by
      have := hlift_val e
      rw [← this, Sym2.mem_map] at hve
      obtain ⟨w, hw, hwv⟩ := hve
      have : w = ⟨v, hvE⟩ := Subtype.ext hwv
      exact this ▸ hw
    have hv_in_f : (⟨v, hvE⟩ : (edgeComp e).supp) ∈ liftF_in_E.val := by
      rw [← h2, Sym2.mem_map] at hvf
      obtain ⟨w, hw, hwv⟩ := hvf
      have : w = ⟨v, hvE⟩ := Subtype.ext hwv
      exact this ▸ hw
    exact (hc (edgeComp e)).2.1 (liftEdge e) liftF_in_E hne_lift ⟨⟨v, hvE⟩, hv_in_e, hv_in_f⟩
  · intro v e hve
    dsimp only
    have hvE : v ∈ (edgeComp e).supp := hedge_mem_comp e v hve
    have hC : G.connectedComponentMk v = edgeComp e :=
      (ConnectedComponent.mem_supp_iff _ _).mp hvE
    rw [hcol_inl_eq hC v (hself v) hvE]
    have hv_in_e : (⟨v, hvE⟩ : (edgeComp e).supp) ∈ (liftEdge e).val := by
      have := hlift_val e
      rw [← this, Sym2.mem_map] at hve
      obtain ⟨w, hw, hwv⟩ := hve
      have : w = ⟨v, hvE⟩ := Subtype.ext hwv
      exact this ▸ hw
    exact (hc (edgeComp e)).2.2 ⟨v, hvE⟩ (liftEdge e) hv_in_e

/- ### 3. Unconditional Elimination of `Δ ≤ 2` -/

/-- Any connected graph on `Fin n` with maximum degree at most 2 has total chromatic number
at most `G.maxDegree + 2`. -/
lemma totalChromaticNumber_le_of_maxDegree_le_two {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) (hΔ : G.maxDegree ≤ 2) :
    G.totalChromaticNumber ≤ G.maxDegree + 2 := by
  have : Nonempty (Fin n) := hconn.nonempty
  have hn1 : 1 ≤ n := by
    have hpos : 0 < Fintype.card (Fin n) := Fintype.card_pos
    simp only [Fintype.card_fin] at hpos
    omega
  -- Case Δ = 0
  by_cases hΔ0 : G.maxDegree = 0
  · rw [hΔ0]
    refine Nat.sInf_le ⟨fun _ => ⟨0, by omega⟩, ?_, ?_, ?_⟩
    · intro u v huv
      have hdeg := G.degree_le_maxDegree u
      have hpos : 0 < G.degree u := by
        rw [SimpleGraph.degree, Finset.card_pos]
        exact ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr huv⟩
      omega
    · intro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := he
        have hdeg := G.degree_le_maxDegree u
        have hpos : 0 < G.degree u := by
          rw [SimpleGraph.degree, Finset.card_pos]
          exact ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr huv⟩
        omega
    · intro _ ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := he
        have hdeg := G.degree_le_maxDegree u
        have hpos : 0 < G.degree u := by
          rw [SimpleGraph.degree, Finset.card_pos]
          exact ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr huv⟩
        omega
  -- Case Δ = 1: connected with max degree 1 implies n = 2 (a single edge)
  by_cases hΔ1 : G.maxDegree = 1
  · rw [hΔ1]
    have hdeg1 : ∀ v : Fin n, G.degree v ≤ 1 := fun v => (G.degree_le_maxDegree v).trans hΔ1.le
    have huniq_adj : ∀ u a b : Fin n, G.Adj u a → G.Adj u b → a = b := by
      intro u a b ha hb
      by_contra hne
      have h2 : 1 < (G.neighborFinset u).card :=
        Finset.one_lt_card.mpr ⟨a, (SimpleGraph.mem_neighborFinset G u a).mpr ha,
          b, (SimpleGraph.mem_neighborFinset G u b).mpr hb, hne⟩
      have := hdeg1 u
      rw [SimpleGraph.degree] at this; omega
    -- There exists at least one edge since maxDegree = 1
    have hedge : ∃ u v : Fin n, G.Adj u v := by
      obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
      have hpos : 0 < (G.neighborFinset u).card := by
        rw [← SimpleGraph.degree, ← hu, hΔ1]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      exact ⟨u, v, (SimpleGraph.mem_neighborFinset G u v).mp hv⟩
    obtain ⟨u₀, v₀, huv₀⟩ := hedge
    have huv₀_ne : u₀ ≠ v₀ := G.ne_of_adj huv₀
    have hall : ∀ w : Fin n, w = u₀ ∨ w = v₀ := by
      intro w
      obtain ⟨p⟩ := hconn u₀ w
      have hstay : ∀ {x y : Fin n} (q : G.Walk x y), (x = u₀ ∨ x = v₀) → y = u₀ ∨ y = v₀ := by
        intro x y q
        induction q with
        | nil => exact id
        | @cons a b z hab q ih =>
          intro ha
          apply ih
          rcases ha with rfl | rfl
          · right; exact huniq_adj a b v₀ hab huv₀
          · left; exact huniq_adj a b u₀ hab huv₀.symm
      exact hstay p (Or.inl rfl)
    refine Nat.sInf_le ⟨fun x => match x with
        | Sum.inl w => if w = u₀ then ⟨0, by omega⟩ else ⟨1, by omega⟩
        | Sum.inr _ => ⟨2, by omega⟩, ?_, ?_, ?_⟩
    · intro a b hab
      rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
      · exact (G.loopless.irrefl _ hab).elim
      · simp [huv₀_ne.symm]
      · simp [huv₀_ne.symm]
      · exact (G.loopless.irrefl _ hab).elim
    · intro ⟨e, he⟩ ⟨f, hf⟩ hef _
      exfalso; apply hef; apply Subtype.ext
      induction e using Sym2.ind with
      | _ a b =>
        induction f using Sym2.ind with
        | _ c d =>
          have hab : G.Adj a b := he
          have hcd : G.Adj c d := hf
          have he_eq : s(a, b) = s(u₀, v₀) := by
            rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
            · exact (G.loopless.irrefl _ hab).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (G.loopless.irrefl _ hab).elim
          have hf_eq : s(c, d) = s(u₀, v₀) := by
            rcases hall c with rfl | rfl <;> rcases hall d with rfl | rfl
            · exact (G.loopless.irrefl _ hcd).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (G.loopless.irrefl _ hcd).elim
          exact he_eq.trans hf_eq.symm
    · intro w _ _
      dsimp only
      split_ifs <;> simp
  -- Case Δ = 2: connected graph on Fin n with maxDegree = 2 (so n ≥ 3)
  have hΔ2 : G.maxDegree = 2 := by omega
  rw [hΔ2]
  have hdeg2 : ∀ v a b c : Fin n, G.Adj v a → G.Adj v b → G.Adj v c →
      a = b ∨ a = c ∨ b = c := by
    intro v a b c ha hb hc
    by_contra hnot
    push Not at hnot
    obtain ⟨hab, hac, hbc⟩ := hnot
    have hsub : ({a, b, c} : Finset (Fin n)) ⊆ G.neighborFinset v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [SimpleGraph.mem_neighborFinset]
      rcases hx with rfl | rfl | rfl <;> assumption
    have h3 : 3 ≤ (G.neighborFinset v).card := by
      have hc3 : ({a, b, c} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
          Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
      rw [← hc3]; exact Finset.card_le_card hsub
    have hle := G.degree_le_maxDegree v
    rw [SimpleGraph.degree] at hle
    omega
  have hn3 : 3 ≤ n := by
    obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
    have hcard : (G.neighborFinset u).card = 2 := by rw [← SimpleGraph.degree, ← hu, hΔ2]
    have hsub : insert u (G.neighborFinset u) ⊆ Finset.univ := Finset.subset_univ _
    have hu_not : u ∉ G.neighborFinset u := by
      rw [SimpleGraph.mem_neighborFinset]; exact G.loopless.irrefl u
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hu_not, hcard, Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  -- Find a maximum-length Nodup chain in G; it must visit all n vertices
  let good (l : List (Fin n)) : Prop := l.Nodup ∧ l.IsChain G.Adj
  have hbdd : ∀ k, (∃ l : List (Fin n), good l ∧ l.length = k) → k ≤ n := by
    rintro k ⟨l, ⟨hnd, _⟩, rfl⟩
    simpa [Fintype.card_fin] using hnd.length_le_card
  let P : ℕ → Prop := fun k => ∃ l : List (Fin n), good l ∧ l.length = k
  let M := Nat.findGreatest P n
  have hex1 : P 1 := ⟨[(⟨0, by omega⟩ : Fin n)], ⟨by simp, by simp⟩, rfl⟩
  have hMspec : P M := Nat.findGreatest_spec (P := P) hn1 hex1
  obtain ⟨l, ⟨hl_nd, hl_ch⟩, hl_len⟩ := hMspec
  have hMmax : ∀ l' : List (Fin n), good l' → l'.length ≤ l.length := by
    intro l' hl'
    rw [hl_len]
    exact Nat.le_findGreatest (hbdd l'.length ⟨l', hl', rfl⟩) ⟨l', hl', rfl⟩
  have hl_ne : l ≠ [] := by
    intro h; subst h
    have := hMmax [⟨0, by omega⟩] ⟨by simp, by simp⟩
    simp at this
  have hl_mem : ∀ w : Fin n, w ∈ l := by
    intro w
    by_contra hw
    obtain ⟨p⟩ := hconn (l.head hl_ne) w
    have hexit_aux : ∀ {a b : Fin n} (q : G.Walk a b), a ∈ l → b ∉ l →
        ∃ x y : Fin n, x ∈ l ∧ y ∉ l ∧ G.Adj x y := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact (hb ha).elim
      | @cons u v z huv q ih =>
        intro hu hz
        by_cases hv : v ∈ l
        · exact ih hv hz
        · exact ⟨u, v, hu, hv, huv⟩
    obtain ⟨x, y, hxl, hyl, hxy⟩ := hexit_aux p (List.head_mem hl_ne) hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxl
    by_cases hi0 : i = 0
    · subst hi0
      have hch' : (y :: l).IsChain G.Adj := by
        cases l with
        | nil => exact (hl_ne rfl).elim
        | cons a tl =>
          simp only [List.getElem_cons_zero] at hxy
          exact List.isChain_cons_cons.mpr ⟨hxy.symm, hl_ch⟩
      have := hMmax (y :: l) ⟨List.nodup_cons.mpr ⟨hyl, hl_nd⟩, hch'⟩
      simp at this
    · by_cases hilast : i + 1 = l.length
      · have hch' : (l ++ [y]).IsChain G.Adj := by
          rw [List.isChain_append]
          refine ⟨hl_ch, List.isChain_singleton _, ?_⟩
          intro a ha b hb
          simp only [List.head?_cons, Option.mem_some_iff] at hb; subst hb
          have ha_eq : a = l[i] := by
            rw [List.getLast?_eq_getElem?] at ha
            have : l.length - 1 = i := by omega
            rw [this, List.getElem?_eq_getElem hi, Option.mem_some_iff] at ha
            exact ha.symm
          rw [ha_eq]; exact hxy
        have hnd' : (l ++ [y]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hl_nd, List.nodup_singleton y, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb; subst hb
          exact fun heq => hyl (heq ▸ ha)
        have := hMmax (l ++ [y]) ⟨hnd', hch'⟩
        simp at this
      · have hi1 : i - 1 < l.length := by omega
        have hi2 : i + 1 < l.length := by omega
        have hadj1 : G.Adj l[i] l[i - 1] := by
          have := List.isChain_iff_getElem.mp hl_ch (i - 1) (by omega)
          have heq : i - 1 + 1 = i := by omega
          simpa only [heq] using this.symm
        have hadj2 : G.Adj l[i] l[i + 1] := List.isChain_iff_getElem.mp hl_ch i hi2
        rcases hdeg2 l[i] l[i - 1] l[i + 1] y hadj1 hadj2 hxy with h1 | h2 | h3
        · have := (List.Nodup.getElem_inj_iff hl_nd).mp h1; omega
        · exact hyl (h2 ▸ List.getElem_mem hi1)
        · exact hyl (h3 ▸ List.getElem_mem hi2)
  have hl_card : l.length = n := by
    have hsub : l.toFinset = Finset.univ := by ext w; simp [hl_mem w]
    have := List.toFinset_card_of_nodup hl_nd
    rw [hsub, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  let e : Fin n ≃ Fin n :=
    Equiv.ofBijective (fun i => l[i.val]'(by omega))
      ⟨fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hl_nd).mp h),
       fun w => by
         obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hl_mem w)
         exact ⟨⟨i, by omega⟩, rfl⟩⟩
  -- Every edge of G in e-coordinates is either consecutive (|i - j| = 1) or the wrap edge {0, n - 1}
  have hedge_class : ∀ i j : Fin n, G.Adj (e i) (e j) →
      (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val = n - 1) ∨ (j.val = 0 ∧ i.val = n - 1)) := by
    intro i j hij
    have hne : i.val ≠ j.val := fun h => G.ne_of_adj hij (congrArg e (Fin.ext h))
    by_contra hnot
    push Not at hnot
    obtain ⟨h1, h2, h3, h4⟩ := hnot
    -- Either i or j is an interior vertex (0 < k ∧ k + 1 < n), so has 3 distinct neighbors
    have hinterior : ∀ a b : Fin n, G.Adj (e a) (e b) →
        0 < a.val → a.val + 1 < n → b.val + 1 ≠ a.val → a.val + 1 ≠ b.val → False := by
      intro a b hab ha0 ha1 hba hab'
      have hadj_l : G.Adj (e a) (e ⟨a.val - 1, by omega⟩) := by
        have h1 : G.Adj l[a.val - 1] l[a.val - 1 + 1] :=
          List.isChain_iff_getElem.mp hl_ch (a.val - 1) (by omega)
        have heq : a.val - 1 + 1 = a.val := by omega
        have h2 : G.Adj l[a.val - 1] l[a.val] := by simpa only [heq] using h1
        exact h2.symm
      have hadj_r : G.Adj (e a) (e ⟨a.val + 1, by omega⟩) :=
        List.isChain_iff_getElem.mp hl_ch a.val (by omega)
      rcases hdeg2 (e a) (e ⟨a.val - 1, by omega⟩) (e ⟨a.val + 1, by omega⟩) (e b)
          hadj_l hadj_r hab with heq | heq | heq
      · have hval := congrArg Fin.val (e.injective heq); dsimp at hval; omega
      · have hval := congrArg Fin.val (e.injective heq); dsimp at hval; omega
      · have hval := congrArg Fin.val (e.injective heq); dsimp at hval; omega
    by_cases hi : 0 < i.val ∧ i.val + 1 < n
    · exact hinterior i j hij hi.1 hi.2 h2 h1
    · by_cases hj : 0 < j.val ∧ j.val + 1 < n
      · exact hinterior j i hij.symm hj.1 hj.2 h1 h2
      · omega
  -- Explicit 4-total-colouring in e-coordinates (works for both paths and cycles, even and odd n ≥ 3)
  let cVVal : ℕ → ℕ := fun i =>
    if i = n - 1 then (if n % 2 = 0 then 1 else 2) else i % 2
  have hcVVal_lt : ∀ i, cVVal i < 4 := fun i => by dsimp [cVVal]; split_ifs <;> omega
  let cV : Fin n → Fin 4 := fun i => ⟨cVVal i.val, hcVVal_lt i.val⟩
  let cEVal : ℕ → ℕ → ℕ := fun i j =>
    let a := min i j
    let b := max i j
    if a = 0 ∧ b = n - 1 then (if n % 2 = 0 then 3 else 1)
    else if a = n - 2 then (if n % 2 = 0 then 2 else 3)
    else if a % 2 = 0 then 2 else 3
  have hcEVal_lt : ∀ i j, cEVal i j < 4 := fun i j => by dsimp [cEVal]; split_ifs <;> omega
  have hcEVal_symm : ∀ i j, cEVal i j = cEVal j i := fun i j => by
    dsimp only [cEVal]; rw [min_comm, max_comm]
  let cEdgeIdx : Fin n → Fin n → Fin 4 := fun i j => ⟨cEVal i.val j.val, hcEVal_lt i.val j.val⟩
  have hcEdge_symm : ∀ i j : Fin n, cEdgeIdx i j = cEdgeIdx j i := fun i j =>
    Fin.ext (hcEVal_symm i.val j.val)
  let cE : G.edgeSet → Fin 4 := fun f =>
    Sym2.lift ⟨fun u v => cEdgeIdx (e.symm u) (e.symm v),
      fun u v => hcEdge_symm (e.symm u) (e.symm v)⟩ f.val
  have hcls_ord : ∀ i j : Fin n, G.Adj (e i) (e j) →
      let a := min i.val j.val
      let b := max i.val j.val
      b < n ∧ (b = a + 1 ∨ (a = 0 ∧ b = n - 1)) := by
    intro i j hij
    have hcls := hedge_class i j hij
    dsimp only
    refine ⟨max_lt i.isLt j.isLt, ?_⟩
    rcases hcls with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; omega
    · left; omega
    · right; omega
    · right; omega
  have hcEVal_succ : ∀ a : ℕ, a + 1 < n →
      cEVal a (a + 1) = if a = n - 2 then (if n % 2 = 0 then 2 else 3)
        else if a % 2 = 0 then 2 else 3 := by
    intro a ha
    have hmin : min a (a + 1) = a := by omega
    have hmax : max a (a + 1) = a + 1 := by omega
    have hnotwrap : ¬ (a = 0 ∧ a + 1 = n - 1) := by omega
    dsimp only [cEVal]; rw [hmin, hmax, if_neg hnotwrap]
  have hcEVal_wrap : cEVal 0 (n - 1) = if n % 2 = 0 then 3 else 1 := by
    have hmin : min 0 (n - 1) = 0 := by omega
    have hmax : max 0 (n - 1) = n - 1 := by omega
    dsimp only [cEVal]; rw [hmin, hmax, if_pos ⟨rfl, rfl⟩]
  refine Nat.sInf_le ⟨fun x => match x with
      | Sum.inl u => cV (e.symm u)
      | Sum.inr f => cE f, ?_, ?_, ?_⟩
  · -- Adjacent vertices have distinct colours
    intro u v huv hEq
    have hval : cVVal (e.symm u).val = cVVal (e.symm v).val := congrArg Fin.val hEq
    obtain ⟨hb, hcase⟩ := hcls_ord (e.symm u) (e.symm v) (by simpa using huv)
    set a := min (e.symm u).val (e.symm v).val
    set b := max (e.symm u).val (e.symm v).val
    have hab_eq : cVVal a = cVVal b := by
      rcases le_total (e.symm u).val (e.symm v).val with h | h
      · have ha : a = (e.symm u).val := min_eq_left h
        have hb' : b = (e.symm v).val := max_eq_right h
        rw [ha, hb']; exact hval
      · have ha : a = (e.symm v).val := min_eq_right h
        have hb' : b = (e.symm u).val := max_eq_left h
        rw [ha, hb']; exact hval.symm
    dsimp only [cVVal] at hab_eq
    rcases hcase with hba | ⟨ha0, hbn⟩
    · rw [hba] at hab_eq; split_ifs at hab_eq <;> omega
    · rw [ha0, hbn] at hab_eq; split_ifs at hab_eq <;> omega
  · -- Incident distinct edges have distinct colours
    intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hne ⟨w, hw₁, hw₂⟩ hEq
    induction f₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction f₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hval : cEVal (e.symm u₁).val (e.symm v₁).val =
            cEVal (e.symm u₂).val (e.symm v₂).val := congrArg Fin.val hEq
        obtain ⟨hb₁, hcase₁⟩ := hcls_ord (e.symm u₁) (e.symm v₁) (by simpa using hf₁)
        obtain ⟨hb₂, hcase₂⟩ := hcls_ord (e.symm u₂) (e.symm v₂) (by simpa using hf₂)
        set a₁ := min (e.symm u₁).val (e.symm v₁).val
        set b₁ := max (e.symm u₁).val (e.symm v₁).val
        set a₂ := min (e.symm u₂).val (e.symm v₂).val
        set b₂ := max (e.symm u₂).val (e.symm v₂).val
        have hE₁ : cEVal (e.symm u₁).val (e.symm v₁).val = cEVal a₁ b₁ := by
          rcases le_total (e.symm u₁).val (e.symm v₁).val with h | h
          · rw [show a₁ = (e.symm u₁).val from min_eq_left h,
                show b₁ = (e.symm v₁).val from max_eq_right h]
          · rw [show a₁ = (e.symm v₁).val from min_eq_right h,
                show b₁ = (e.symm u₁).val from max_eq_left h, hcEVal_symm]
        have hE₂ : cEVal (e.symm u₂).val (e.symm v₂).val = cEVal a₂ b₂ := by
          rcases le_total (e.symm u₂).val (e.symm v₂).val with h | h
          · rw [show a₂ = (e.symm u₂).val from min_eq_left h,
                show b₂ = (e.symm v₂).val from max_eq_right h]
          · rw [show a₂ = (e.symm v₂).val from min_eq_right h,
                show b₂ = (e.symm u₂).val from max_eq_left h, hcEVal_symm]
        rw [hE₁, hE₂] at hval
        have hne_s : s(u₁, v₁) ≠ s(u₂, v₂) := fun h => hne (Subtype.ext h)
        have hne_ab : ¬ (a₁ = a₂ ∧ b₁ = b₂) := by
          rintro ⟨ha, hb⟩
          apply hne_s
          have hset : s(e.symm u₁, e.symm v₁) = s(e.symm u₂, e.symm v₂) := by
            have h1 : (e.symm u₁).val = (e.symm u₂).val ∧ (e.symm v₁).val = (e.symm v₂).val ∨
                (e.symm u₁).val = (e.symm v₂).val ∧ (e.symm v₁).val = (e.symm u₂).val := by omega
            rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
            · rw [Fin.ext h1a, Fin.ext h1b]
            · rw [Fin.ext h1a, Fin.ext h1b, Sym2.eq_swap]
          have := congrArg (Sym2.map e) hset
          simpa [Sym2.map_mk] using this
        have hk₁ : (e.symm w).val = a₁ ∨ (e.symm w).val = b₁ := by
          rw [Sym2.mem_iff] at hw₁; rcases hw₁ with rfl | rfl <;> omega
        have hk₂ : (e.symm w).val = a₂ ∨ (e.symm w).val = b₂ := by
          rw [Sym2.mem_iff] at hw₂; rcases hw₂ with rfl | rfl <;> omega
        rcases hcase₁ with hba₁ | ⟨ha₁0, hb₁n⟩ <;> rcases hcase₂ with hba₂ | ⟨ha₂0, hb₂n⟩
        · rw [hba₁, hba₂, hcEVal_succ a₁ (hba₁ ▸ hb₁), hcEVal_succ a₂ (hba₂ ▸ hb₂)] at hval
          split_ifs at hval <;> omega
        · rw [hba₁, ha₂0, hb₂n, hcEVal_succ a₁ (hba₁ ▸ hb₁), hcEVal_wrap] at hval
          split_ifs at hval <;> omega
        · rw [ha₁0, hb₁n, hba₂, hcEVal_wrap, hcEVal_succ a₂ (hba₂ ▸ hb₂)] at hval
          split_ifs at hval <;> omega
        · exact hne_ab ⟨ha₁0.trans ha₂0.symm, hb₁n.trans hb₂n.symm⟩
  · -- Incident vertex and edge have distinct colours
    intro w ⟨f, hf⟩ hwf hEq
    induction f using Sym2.ind with
    | _ u v =>
      have hval : cVVal (e.symm w).val = cEVal (e.symm u).val (e.symm v).val := congrArg Fin.val hEq
      obtain ⟨hb, hcase⟩ := hcls_ord (e.symm u) (e.symm v) (by simpa using hf)
      set a := min (e.symm u).val (e.symm v).val
      set b := max (e.symm u).val (e.symm v).val
      have hE : cEVal (e.symm u).val (e.symm v).val = cEVal a b := by
        rcases le_total (e.symm u).val (e.symm v).val with h | h
        · rw [show a = (e.symm u).val from min_eq_left h,
              show b = (e.symm v).val from max_eq_right h]
        · rw [show a = (e.symm v).val from min_eq_right h,
              show b = (e.symm u).val from max_eq_left h, hcEVal_symm]
      rw [hE] at hval
      have hk : (e.symm w).val = a ∨ (e.symm w).val = b := by
        rw [Sym2.mem_iff] at hwf; rcases hwf with rfl | rfl <;> omega
      rcases hcase with hba | ⟨ha0, hbn⟩
      · rw [hba, hcEVal_succ a (hba ▸ hb)] at hval
        dsimp only [cVVal] at hval
        split_ifs at hval <;> omega
      · rw [ha0, hbn, hcEVal_wrap] at hval
        dsimp only [cVVal] at hval
        split_ifs at hval <;> omega

private lemma bound_of_connected
    (h1 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → 3 ≤ G.maxDegree →
      (∃ f : Fin n → Bool, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) →
      G.totalChromaticNumber ≤ G.maxDegree + 2)
    (h2 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.Connected → 3 ≤ G.maxDegree →
      (¬ ∃ f : Fin n → Bool, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) →
      G.totalChromaticNumber ≤ G.maxDegree + 2)
    {W : Type} [Fintype W] (H₀ : SimpleGraph W) [DecidableRel H₀.Adj] (hH₀_conn : H₀.Connected) :
    H₀.totalChromaticNumber ≤ H₀.maxDegree + 2 := by
  let eFin : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H : SimpleGraph (Fin (Fintype.card W)) := H₀.comap eFin.symm
  have hiso : H₀ ≃g H :=
    { toEquiv := eFin
      map_rel_iff' := by
        intro a b
        change H₀.Adj (eFin.symm (eFin a)) (eFin.symm (eFin b)) ↔ H₀.Adj a b
        simp }
  have hH_conn : H.Connected := hiso.connected_iff.mp hH₀_conn
  have hH_deg : H.maxDegree = H₀.maxDegree := (maxDegree_iso hiso).symm
  have hH_chi : H₀.totalChromaticNumber = H.totalChromaticNumber := totalChromaticNumber_iso hiso
  rw [hH_chi, ← hH_deg]
  by_cases hle2 : H.maxDegree ≤ 2
  · exact totalChromaticNumber_le_of_maxDegree_le_two H hH_conn hle2
  · have hge3 : 3 ≤ H.maxDegree := by omega
    by_cases hbip : ∃ f : Fin (Fintype.card W) → Bool,
        ∀ u v : Fin (Fintype.card W), H.Adj u v → f u ≠ f v
    · exact h1 (Fintype.card W) H hH_conn hge3 hbip
    · exact h2 (Fintype.card W) H hH_conn hge3 hbip

/- ### 4. Reduction Subgoals and Main Theorem -/

/-- Behzad–Chartrand–Cooper (1967) / König (1916): every finite connected bipartite graph on
`Fin n` with maximum degree at least 3 satisfies `χ''(G) ≤ Δ(G) + 2`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → 3 ≤ G.maxDegree →
    (∃ f : Fin n → Bool, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) →
    G.totalChromaticNumber ≤ G.maxDegree + 2

/-- Open core for connected non-bipartite graphs on `Fin n` with `3 ≤ G.maxDegree`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → 3 ≤ G.maxDegree →
    (¬ ∃ f : Fin n → Bool, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) →
    G.totalChromaticNumber ≤ G.maxDegree + 2

theorem main : H1 → H2 → type_of% @TotalColoringConjecture.total_coloring_conjecture := by
  intro h1 h2 V _ _ G _
  refine totalChromaticNumber_le_of_components G fun C => ?_
  let _ : Fintype C.supp := Fintype.ofFinite C.supp
  let _ : DecidableRel (G.induce C.supp).Adj := Classical.decRel _
  have hdeg : (G.induce C.supp).maxDegree ≤ G.maxDegree := induce_supp_maxDegree_le G C
  have hconn : (G.induce C.supp).Connected := induce_supp_connected G C
  have hbound : (G.induce C.supp).totalChromaticNumber ≤ (G.induce C.supp).maxDegree + 2 :=
    bound_of_connected h1 h2 (G.induce C.supp) hconn
  exact hbound.trans (Nat.add_le_add_right hdeg 2)

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_R5
