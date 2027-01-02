import FormalConjectures.Wikipedia.BergeFulkersonConjecture

/-
Reduction `BergeFulkersonConjecture.berge_fulkerson_conjecture.R4` of the Berge-Fulkerson
conjecture (Fulkerson 1971): every finite bridgeless cubic graph has six perfect matchings
covering every edge exactly twice.

Unconditionally proves in `main`:
1. **Connected-component decomposition**: reduces to connected finite bridgeless cubic graphs by
   proving every connected component `G.induce C.supp` inherits `IsCubic`, `IsBridgeless`, and
   `Connected`, and gluing component-wise 6-perfect-matching double covers back to `G`.
2. **Concrete `Fin n` canonicalization & handshaking parity**: transfers `IsCubic`, `IsBridgeless`,
   `Connected`, and `IsPerfectMatchingCover G 6 2` across `Fintype.equivFin`, proving `Even n`
   and `4 ≤ n`.
3. **Unconditional Class-1 (3-edge-colorable) closure** (`cover_of_three_matchings`): any cubic
   graph admitting three pairwise edge-disjoint perfect matchings automatically covers every edge
   and yields a 6-perfect-matching double cover by doubling each matching.
4. **Unconditional `n = 4` (`K_4`) closure** (`cover_fin4`): every cubic simple graph on `Fin 4`
   is complete and explicitly decomposes into three pairwise edge-disjoint perfect matchings.

Splits the remaining connected bridgeless cubic graphs of even order `6 ≤ n` with zero
over-strengthening into:
- `H1`: Bipartite cubic graphs (Konig 1916).
- `H2`: Hamiltonian cubic graphs (Tait 1880).
- `H3`: Open core (non-bipartite, non-Hamiltonian, non-3-edge-colorable connected bridgeless
  cubic graphs of even order `6 ≤ n`).
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R4

open SimpleGraph Finset BergeFulkersonConjecture
open scoped Classical

/-- Any three pairwise edge-disjoint perfect matchings of a cubic graph cover every edge exactly
once, so taking each matching twice produces a Berge-Fulkerson 6-perfect-matching double cover. -/
theorem cover_of_three_matchings {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G)
    (P : Fin 3 → G.Subgraph)
    (hpm : ∀ k, (P k).IsPerfectMatching)
    (hdisj : ∀ j k, j ≠ k → ∀ u v, ¬ ((P j).Adj u v ∧ (P k).Adj u v)) :
    ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M := by
  classical
  let M : Fin 6 → G.Subgraph := fun i => P ⟨i.val / 2, by omega⟩
  refine ⟨M, fun i => hpm ⟨i.val / 2, by omega⟩, fun e he => ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := he
    have hex : ∃! k : Fin 3, (P k).Adj u v := by
      have hmate : ∀ k : Fin 3, ∃! w : V, (P k).Adj u w := fun k =>
        SimpleGraph.Subgraph.isPerfectMatching_iff.mp (hpm k) u
      let w : Fin 3 → V := fun k => (hmate k).choose
      have hw_adj : ∀ k : Fin 3, (P k).Adj u (w k) := fun k => (hmate k).choose_spec.1
      have hw_mem : ∀ k : Fin 3, w k ∈ G.neighborFinset u := fun k =>
        (G.mem_neighborFinset u (w k)).mpr ((P k).adj_sub (hw_adj k))
      have hw_inj : Function.Injective w := by
        intro j k hjk
        by_contra hne
        exact hdisj j k hne u (w j) ⟨hw_adj j, hjk ▸ hw_adj k⟩
      have hsub : (Finset.univ.image w : Finset V) ⊆ G.neighborFinset u := by
        intro x hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact hw_mem k
      have hcard_eq : (G.neighborFinset u).card ≤ (Finset.univ.image w : Finset V).card := by
        rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin]
        change G.degree u ≤ 3
        rw [hcub u]
      have himg_eq : Finset.univ.image w = G.neighborFinset u :=
        Finset.eq_of_subset_of_card_le hsub hcard_eq
      have hv_mem : v ∈ Finset.univ.image w := by
        rw [himg_eq, G.mem_neighborFinset]
        exact huv
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hv_mem
      refine ⟨k, hk ▸ hw_adj k, fun j hj => ?_⟩
      by_contra hne
      exact hdisj j k hne u v ⟨hj, hk ▸ hw_adj k⟩
    obtain ⟨k, hk_adj, hk_uniq⟩ := hex
    have hfilt : (Finset.univ.filter fun i : Fin 6 => s(u, v) ∈ (M i).edgeSet) =
        ({⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩} : Finset (Fin 6)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subgraph.mem_edgeSet, M]
      constructor
      · intro hi
        have hkeq : (⟨i.val / 2, by omega⟩ : Fin 3) = k := hk_uniq _ hi
        have hval : i.val / 2 = k.val := congrArg Fin.val hkeq
        have hcases : i.val = 2 * k.val ∨ i.val = 2 * k.val + 1 := by omega
        rcases hcases with h0 | h1
        · left; exact Fin.ext h0
        · right; exact Fin.ext h1
      · rintro (rfl | rfl)
        · have hidx : (⟨(2 * k.val) / 2, by omega⟩ : Fin 3) = k := Fin.ext (by dsimp only; omega)
          simpa only [hidx] using hk_adj
        · have hidx : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin 3) = k := Fin.ext (by dsimp only; omega)
          simpa only [hidx] using hk_adj
    rw [hfilt, Finset.card_pair]
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    omega

/-- Unconditional closure of `n = 4`: every cubic simple graph on `Fin 4` is complete (`K_4`) and
decomposes into three explicit pairwise edge-disjoint perfect matchings. -/
theorem cover_fin4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] (hcub : IsCubic G) :
    ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M := by
  have hadj_ne : ∀ u v : Fin 4, u ≠ v → G.Adj u v := by
    intro u v huv
    have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
      intro w hw
      rw [Finset.mem_erase]
      exact ⟨((G.mem_neighborFinset u w).mp hw).ne', Finset.mem_univ w⟩
    have hcard : (Finset.univ.erase u : Finset (Fin 4)).card ≤ (G.neighborFinset u).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      change 3 ≤ G.degree u
      rw [hcub u]
    have heq : G.neighborFinset u = Finset.univ.erase u :=
      Finset.eq_of_subset_of_card_le hsub hcard
    have hv : v ∈ G.neighborFinset u := by
      rw [heq, Finset.mem_erase]
      exact ⟨huv.symm, Finset.mem_univ v⟩
    exact (G.mem_neighborFinset u v).mp hv
  let f : Fin 3 → Fin 4 → Fin 4
    | ⟨0, _⟩ => ![1, 0, 3, 2]
    | ⟨1, _⟩ => ![2, 3, 0, 1]
    | ⟨2, _⟩ => ![3, 2, 1, 0]
  have hf_invol : ∀ k : Fin 3, ∀ u : Fin 4, f k (f k u) = u := by decide
  have hf_ne : ∀ k : Fin 3, ∀ u : Fin 4, f k u ≠ u := by decide
  have hf_disj : ∀ j k : Fin 3, j ≠ k → ∀ u : Fin 4, f j u ≠ f k u := by decide
  let P : Fin 3 → G.Subgraph := fun k =>
    { verts := Set.univ
      Adj := fun u v => v = f k u
      adj_sub := fun {u v} h => hadj_ne u v (h ▸ (hf_ne k u).symm)
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun u v h => by rw [h, hf_invol k u]⟩ }
  refine cover_of_three_matchings G hcub P ?_ ?_
  · intro k
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro u
    exact ⟨f k u, rfl, fun w hw => hw⟩
  · intro j k hjk u v ⟨hj, hk⟩
    exact hf_disj j k hjk u (Eq.trans (Eq.symm hj) hk)

/-- Connected-component cubic property: every connected component inherits `IsCubic`. -/
lemma isCubic_induce_supp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcub : IsCubic G)
    (C : G.ConnectedComponent) :
    IsCubic (G.induce C.supp) := by
  classical
  intro u
  have hcard : ((G.induce C.supp).neighborFinset u).card = (G.neighborFinset u.1).card := by
    refine Finset.card_bij (fun (w : C.supp) _ => w.1) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hw
    · intro w1 _ w2 _ h
      exact Subtype.ext h
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hwC : w ∈ C.supp := SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp C u.2 hw
      refine ⟨⟨w, hwC⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hw
  change ((G.induce C.supp).neighborFinset u).card = 3
  rw [hcard]
  exact hcub u.1

/-- Connected-component connectivity: every connected component induced graph is `Connected`. -/
lemma connected_induce_supp {V : Type} (G : SimpleGraph V) (C : G.ConnectedComponent) :
    (G.induce C.supp).Connected := by
  have hne : Nonempty C.supp := by
    induction C using Quot.ind with
    | _ v => exact ⟨⟨v, rfl⟩⟩
  refine ⟨fun u v => ?_⟩
  have hreach : G.Reachable u.1 v.1 := by
    have hu : G.connectedComponentMk u.1 = C := u.2
    have hv : G.connectedComponentMk v.1 = C := v.2
    exact SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
  obtain ⟨p⟩ := hreach
  have hlift : ∀ {a b : V} (q : G.Walk a b) (ha : a ∈ C.supp) (hb : b ∈ C.supp),
      (G.induce C.supp).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy q ih =>
      intro hx hz
      have hy : y ∈ C.supp := SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp C hx hxy
      exact (SimpleGraph.Adj.reachable (show (G.induce C.supp).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)).trans
        (ih hy hz)
  exact hlift p u.2 v.2

/-- Connected-component bridgelessness: every connected component inherits `IsBridgeless`. -/
lemma isBridgeless_induce_supp {V : Type} (G : SimpleGraph V) (hbr : G.IsBridgeless)
    (C : G.ConnectedComponent) :
    (G.induce C.supp).IsBridgeless := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.isBridge_iff, not_not]
    have huv : G.Adj u.1 v.1 := he
    have hnotbr : ¬ G.IsBridge s(u.1, v.1) := hbr s(u.1, v.1) huv
    rw [SimpleGraph.isBridge_iff, not_not] at hnotbr
    obtain ⟨p⟩ := hnotbr
    have hlift : ∀ {a b : V} (q : (G.deleteEdges {s(u.1, v.1)}).Walk a b)
        (ha : a ∈ C.supp) (hb : b ∈ C.supp),
        ((G.induce C.supp).deleteEdges {s(u, v)}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy q ih =>
        intro hx hz
        rw [SimpleGraph.deleteEdges_adj] at hxy
        have hGxy : G.Adj x y := hxy.1
        have hne : s(x, y) ≠ s(u.1, v.1) := by
          intro h
          exact hxy.2 (Set.mem_singleton_iff.mpr h)
        have hy : y ∈ C.supp := SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp C hx hGxy
        have hstep : ((G.induce C.supp).deleteEdges {s(u, v)}).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨hGxy, ?_⟩
          intro hmem
          have heq : s((⟨x, hx⟩ : C.supp), (⟨y, hy⟩ : C.supp)) = s(u, v) :=
            Set.mem_singleton_iff.mp hmem
          apply hne
          simpa only [Sym2.map_mk] using congrArg (Sym2.map Subtype.val) heq
        exact (SimpleGraph.Adj.reachable hstep).trans (ih hy hz)
    exact hlift p u.2 v.2

/-- Transfer of `IsPerfectMatchingCover` along any graph isomorphism `e : G ≃g H`. -/
lemma cover_of_iso {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hH : ∃ M : Fin 6 → H.Subgraph, IsPerfectMatchingCover H 6 2 M) :
    ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M := by
  classical
  obtain ⟨MH, hMH_pm, hMH_cov⟩ := hH
  let MG : Fin 6 → G.Subgraph := fun i =>
    { verts := Set.univ
      Adj := fun u v => (MH i).Adj (e u) (e v)
      adj_sub := fun {u v} h => e.map_rel_iff.mp ((MH i).adj_sub h)
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun _ _ h => (MH i).symm.symm _ _ h⟩ }
  refine ⟨MG, ?_, ?_⟩
  · intro i
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro u
    obtain ⟨w, hw, hw_uniq⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp (hMH_pm i) (e u)
    refine ⟨e.symm w, ?_, fun v hv => ?_⟩
    · show (MH i).Adj (e u) (e (e.symm w))
      simpa using hw
    · have hveq : e v = w := hw_uniq (e v) hv
      exact e.injective (by simpa using hveq)
  · intro ed hed
    induction ed using Sym2.ind with
    | _ u v =>
      have huvH : s(e u, e v) ∈ H.edgeSet := e.map_rel_iff.mpr hed
      have hfilt : (Finset.univ.filter fun i : Fin 6 => s(u, v) ∈ (MG i).edgeSet) =
          (Finset.univ.filter fun i : Fin 6 => s(e u, e v) ∈ (MH i).edgeSet) := by
        ext i
        simp [MG]
      rw [hfilt]
      exact hMH_cov s(e u, e v) huvH

/-- Even order and `4 ≤ n` for any nonempty cubic graph on `Fin n`. -/
lemma even_and_four_le_of_cubic {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hcub : IsCubic G) (hne : Nonempty (Fin n)) :
    Even n ∧ 4 ≤ n := by
  have hsum : ∑ v : Fin n, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hlhs : ∑ v : Fin n, G.degree v = 3 * n := by
    simp only [show ∀ v, G.degree v = 3 from hcub, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
  have heven : Even n := by
    have h2 : 2 ∣ 3 * n := ⟨G.edgeFinset.card, by omega⟩
    obtain ⟨k, hk⟩ := h2
    exact ⟨n / 2, by omega⟩
  obtain ⟨v⟩ := hne
  have hsub : insert v (G.neighborFinset v) ⊆ Finset.univ := Finset.subset_univ _
  have hv_not : v ∉ G.neighborFinset v := fun h => G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h)
  have h4 : 4 ≤ n := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_univ, Fintype.card_fin] at hle
    change G.degree v + 1 ≤ n at hle
    rw [hcub v] at hle
    omega
  exact ⟨heven, h4⟩

/-- **Hypothesis 1 (Konig 1916 — Bipartite cubic graphs):**
Every connected bridgeless bipartite cubic graph of even order `6 ≤ n` admits a Berge-Fulkerson
6-perfect-matching double cover. -/
def H1 : Prop :=
  ∀ (n : ℕ), 6 ≤ n → Even n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsCubic G → G.IsBridgeless → G.Connected →
      (∃ c : Fin n → Bool, ∀ u v, G.Adj u v → c u ≠ c v) →
      ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M

/-- **Hypothesis 2 (Tait 1880 — Hamiltonian cubic graphs):**
Every connected bridgeless Hamiltonian cubic graph of even order `6 ≤ n` admits a Berge-Fulkerson
6-perfect-matching double cover. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn6 : 6 ≤ n), Even n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsCubic G → G.IsBridgeless → G.Connected →
      (∃ e : Fin n ≃ Fin n, ∀ i : Fin n,
        G.Adj (e i) (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) →
      ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M

/-- **Hypothesis 3 (Open core — Non-bipartite, non-Hamiltonian, non-3-edge-colorable snarks):**
Every connected bridgeless cubic graph of even order `6 ≤ n` that is neither bipartite, nor
Hamiltonian, nor decomposable into three pairwise edge-disjoint perfect matchings admits a
Berge-Fulkerson 6-perfect-matching double cover. -/
def H3 : Prop :=
  ∀ (n : ℕ) (hn6 : 6 ≤ n), Even n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsCubic G → G.IsBridgeless → G.Connected →
      (¬ ∃ c : Fin n → Bool, ∀ u v, G.Adj u v → c u ≠ c v) →
      (¬ ∃ e : Fin n ≃ Fin n, ∀ i : Fin n,
        G.Adj (e i) (e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) →
      (¬ ∃ P : Fin 3 → G.Subgraph,
        (∀ k, (P k).IsPerfectMatching) ∧
        (∀ j k, j ≠ k → ∀ u v, ¬ ((P j).Adj u v ∧ (P k).Adj u v))) →
      ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M

theorem main : H1 → H2 → H3 → type_of% @BergeFulkersonConjecture.berge_fulkerson_conjecture := by
  classical
  intro h1 h2 h3 V _ _ G _ hcub hbr
  have hfin_conn : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      IsCubic H → H.IsBridgeless → H.Connected →
      ∃ MH : Fin 6 → H.Subgraph, IsPerfectMatchingCover H 6 2 MH := by
    intro m H _ hH_cub hH_br hH_conn
    obtain ⟨heven, h4⟩ := even_and_four_le_of_cubic H hH_cub hH_conn.nonempty
    by_cases hm4 : m = 4
    · subst hm4
      exact cover_fin4 H hH_cub
    · have h6 : 6 ≤ m := by
        obtain ⟨k, hk⟩ := heven
        omega
      by_cases hbip : ∃ c : Fin m → Bool, ∀ u v, H.Adj u v → c u ≠ c v
      · exact h1 m h6 heven H hH_cub hH_br hH_conn hbip
      · by_cases hham : ∃ f : Fin m ≃ Fin m, ∀ i : Fin m,
            H.Adj (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)
        · exact h2 m h6 heven H hH_cub hH_br hH_conn hham
        · by_cases h3m : ∃ P : Fin 3 → H.Subgraph,
              (∀ k, (P k).IsPerfectMatching) ∧
              (∀ j k, j ≠ k → ∀ u v, ¬ ((P j).Adj u v ∧ (P k).Adj u v))
          · obtain ⟨P, hP_pm, hP_disj⟩ := h3m
            exact cover_of_three_matchings H hH_cub P hP_pm hP_disj
          · exact h3 m h6 heven H hH_cub hH_br hH_conn hbip hham h3m
  have hcomp : ∀ C : G.ConnectedComponent,
      ∃ MC : Fin 6 → (G.induce C.supp).Subgraph,
        IsPerfectMatchingCover (G.induce C.supp) 6 2 MC := by
    intro C
    have hC_cub : IsCubic (G.induce C.supp) := isCubic_induce_supp G hcub C
    have hC_br : (G.induce C.supp).IsBridgeless := isBridgeless_induce_supp G hbr C
    have hC_conn : (G.induce C.supp).Connected := connected_induce_supp G C
    let n : ℕ := Fintype.card C.supp
    let e : C.supp ≃ Fin n := Fintype.equivFin C.supp
    let H : SimpleGraph (Fin n) := SimpleGraph.comap e.symm (G.induce C.supp)
    let iso : (G.induce C.supp) ≃g H :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          simp only [H, SimpleGraph.comap_adj, Equiv.symm_apply_apply] }
    have hH_cub : IsCubic H := by
      intro v
      have hdeg := iso.symm.degree_eq v
      change H.degree v = 3
      rw [← hdeg]
      exact hC_cub (iso.symm v)
    have hH_br : H.IsBridgeless := by
      intro ed hed
      induction ed using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.isBridge_iff, not_not]
        have huv : (G.induce C.supp).Adj (iso.symm u) (iso.symm v) := iso.symm.map_rel_iff.mpr hed
        have hnotbr : ¬ (G.induce C.supp).IsBridge s(iso.symm u, iso.symm v) :=
          hC_br s(iso.symm u, iso.symm v) huv
        rw [SimpleGraph.isBridge_iff, not_not] at hnotbr
        obtain ⟨p⟩ := hnotbr
        have hlift : ∀ {a b : C.supp}
            (q : ((G.induce C.supp).deleteEdges {s(iso.symm u, iso.symm v)}).Walk a b),
            (H.deleteEdges {s(u, v)}).Reachable (iso a) (iso b) := by
          intro a b q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y z hxy q ih =>
            rw [SimpleGraph.deleteEdges_adj] at hxy
            have hstep : (H.deleteEdges {s(u, v)}).Adj (iso x) (iso y) := by
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨iso.map_rel_iff.mpr hxy.1, ?_⟩
              intro hmem
              have heq : s(iso x, iso y) = s(u, v) := Set.mem_singleton_iff.mp hmem
              apply hxy.2
              rw [Set.mem_singleton_iff]
              have hmap := congrArg (Sym2.map iso.symm) heq
              simpa only [Sym2.map_mk, RelIso.symm_apply_apply] using hmap
            exact (SimpleGraph.Adj.reachable hstep).trans ih
        have hr := hlift p
        simpa only [RelIso.apply_symm_apply] using hr
    have : Nonempty (Fin n) := ⟨iso hC_conn.nonempty.some⟩
    have hH_conn : H.Connected := by
      refine ⟨fun u v => ?_⟩
      obtain ⟨p⟩ := hC_conn (iso.symm u) (iso.symm v)
      have hreach : H.Reachable (iso (iso.symm u)) (iso (iso.symm v)) := ⟨p.map iso.toHom⟩
      simpa only [RelIso.apply_symm_apply] using hreach
    exact cover_of_iso iso (hfin_conn n H hH_cub hH_br hH_conn)
  choose MC hMC_pm hMC_cov using hcomp
  let M : Fin 6 → G.Subgraph := fun i =>
    { verts := Set.univ
      Adj := fun u v =>
        ∃ h : G.connectedComponentMk u = G.connectedComponentMk v,
          (MC (G.connectedComponentMk u) i).Adj ⟨u, rfl⟩ ⟨v, h.symm⟩
      adj_sub := fun {u v} ⟨_, hadj⟩ => (MC (G.connectedComponentMk u) i).adj_sub hadj
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun u v ⟨h, hadj⟩ => by
        refine ⟨h.symm, ?_⟩
        have hsym := (MC (G.connectedComponentMk u) i).symm.symm _ _ hadj
        have hcast : ∀ {C1 C2 : G.ConnectedComponent} (heq : C1 = C2)
            (hu1 : u ∈ C1.supp) (hv1 : v ∈ C1.supp) (hu2 : u ∈ C2.supp) (hv2 : v ∈ C2.supp),
            (MC C1 i).Adj ⟨v, hv1⟩ ⟨u, hu1⟩ → (MC C2 i).Adj ⟨v, hv2⟩ ⟨u, hu2⟩ := by
          intro C1 C2 heq
          subst heq
          intro _ _ _ _ h'
          exact h'
        exact hcast h rfl h.symm h rfl hsym⟩ }
  refine ⟨M, ?_, ?_⟩
  · intro i
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro u
    let C := G.connectedComponentMk u
    obtain ⟨w, hw, hw_uniq⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp (hMC_pm C i) ⟨u, rfl⟩
    refine ⟨w.1, ⟨w.2.symm, hw⟩, ?_⟩
    rintro v ⟨hv_eq, hv_adj⟩
    have hvC : (⟨v, hv_eq.symm⟩ : C.supp) = w := hw_uniq ⟨v, hv_eq.symm⟩ hv_adj
    exact congrArg Subtype.val hvC
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      let C := G.connectedComponentMk u
      have huv : G.Adj u v := he
      have hC_eq : G.connectedComponentMk u = G.connectedComponentMk v :=
        SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv
      have heC : s((⟨u, rfl⟩ : C.supp), (⟨v, hC_eq.symm⟩ : C.supp)) ∈ (G.induce C.supp).edgeSet := huv
      have hfilt : (Finset.univ.filter fun i : Fin 6 => s(u, v) ∈ (M i).edgeSet) =
          (Finset.univ.filter fun i : Fin 6 =>
            s((⟨u, rfl⟩ : C.supp), (⟨v, hC_eq.symm⟩ : C.supp)) ∈ (MC C i).edgeSet) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subgraph.mem_edgeSet, M]
        constructor
        · rintro ⟨h, hadj⟩
          exact hadj
        · intro hadj
          exact ⟨hC_eq, hadj⟩
      rw [hfilt]
      exact hMC_cov C _ heC

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R4
