import OMAReductions.R_erdos_84_R3

-- Proof of erdos-84.R3.H1 (Verstraete 2004 / Nenadov 2025):
-- The number f(n) of distinct cycle sets of n-vertex simple graphs satisfies f(n) / 2^n -> 0.

namespace OMA.Erdos84R3H1

open Filter Topology Finset SimpleGraph OMA.S_erdos_84

/- ============================================================================
   SECTION 1: Relabelling Invariance and Ring-Cycle Construction
   ============================================================================ -/

private lemma walk_map_isCycle {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (f : G₁ →g G₂)
    (hf : Function.Injective f) {v : Fin n} (c : G₁.Walk v v) (hc : c.IsCycle) :
    (c.map f).IsCycle := by
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · rw [Walk.edges_map]
    exact hc.edges_nodup.map (Sym2.map.injective hf)
  · intro hnil
    exact hc.ne_nil (by cases c with | nil => rfl | cons _ _ => cases hnil)
  · rw [Walk.support_map, ← List.map_tail]
    exact hc.support_nodup.map hf

private lemma cycleSet_comap_equiv {n : ℕ} (G : SimpleGraph (Fin n)) (e : Fin n ≃ Fin n) :
    cycleSet (G.comap e) = cycleSet G := by
  classical
  ext l
  simp only [cycleSet, Finset.mem_filter, Finset.mem_Icc]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨v, c, hc, rfl⟩
    let f : G.comap e →g G := ⟨e, fun h => h⟩
    exact ⟨e v, c.map f, walk_map_isCycle f e.injective c hc, Walk.length_map f c⟩
  · rintro ⟨v, c, hc, rfl⟩
    let g : G →g G.comap e := ⟨e.symm, fun h => by simpa [SimpleGraph.comap_adj] using h⟩
    exact ⟨e.symm v, c.map g, walk_map_isCycle g e.symm.injective c hc, Walk.length_map g c⟩

private def AdjChain {n : ℕ} (G : SimpleGraph (Fin n)) : Fin n → List (Fin n) → Prop
  | _, [] => True
  | a, b :: t => G.Adj a b ∧ AdjChain G b t

private def lastOf {α : Type*} : α → List α → α
  | a, [] => a
  | _, b :: t => lastOf b t

private lemma lastOf_eq_getElem {α : Type*} :
    ∀ (a : α) (t : List α), lastOf a t = (a :: t)[t.length]'(by simp)
  | _, [] => rfl
  | _, b :: t => by simpa [lastOf] using lastOf_eq_getElem b t

private def walkOfChain {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (a : Fin n) (t : List (Fin n)), AdjChain G a t → G.Walk a (lastOf a t)
  | _, [], _ => Walk.nil
  | _, b :: t, h => Walk.cons h.1 (walkOfChain b t h.2)

private lemma walkOfChain_length {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (a : Fin n) (t : List (Fin n)) (h : AdjChain G a t),
      (walkOfChain a t h).length = t.length
  | _, [], _ => rfl
  | _, b :: t, h => by
    change (walkOfChain b t h.2).length + 1 = t.length + 1
    rw [walkOfChain_length b t h.2]

private lemma walkOfChain_support {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (a : Fin n) (t : List (Fin n)) (h : AdjChain G a t),
      (walkOfChain a t h).support = a :: t
  | _, [], _ => rfl
  | a, b :: t, h => by
    change a :: (walkOfChain b t h.2).support = a :: b :: t
    rw [walkOfChain_support b t h.2]

private lemma walkOfChain_edges {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (a : Fin n) (t : List (Fin n)) (h : AdjChain G a t),
      (walkOfChain a t h).edges =
        (List.range t.length).map (fun i =>
          s((a :: t)[i]?.getD a, (a :: t)[i + 1]?.getD a))
  | _, [], _ => rfl
  | a, b :: t, h => by
    change s(a, b) :: (walkOfChain b t h.2).edges = _
    rw [walkOfChain_edges b t h.2]
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hit : i < t.length := List.mem_range.mp hi
    have h1 : (b :: t)[i]? = some ((b :: t)[i]'(by simp; omega)) :=
      List.getElem?_eq_getElem (by simp; omega)
    have h2 : (b :: t)[i + 1]? = some ((b :: t)[i + 1]'(by simp; omega)) :=
      List.getElem?_eq_getElem (by simp; omega)
    simp only [Function.comp_apply, List.getElem?_cons_succ, h1, h2, Option.getD_some]

private lemma adjChain_of_getElem {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ (a : Fin n) (t : List (Fin n)),
      (∀ i (hi : i + 1 < (a :: t).length), G.Adj (a :: t)[i] (a :: t)[i + 1]) →
      AdjChain G a t
  | _, [], _ => trivial
  | a, b :: t, hadj => by
    refine ⟨hadj 0 (by simp), adjChain_of_getElem b t fun i hi => ?_⟩
    exact hadj (i + 1) (by simpa using hi)

private lemma mem_cycleSet_of_nodup_ring {n : ℕ} {G : SimpleGraph (Fin n)} (vs : List (Fin n))
    (h3 : 3 ≤ vs.length) (hnd : vs.Nodup)
    (hadj : ∀ i (hi : i + 1 < vs.length), G.Adj vs[i] vs[i + 1])
    (hwrap : G.Adj vs[vs.length - 1] vs[0]) :
    vs.length ∈ cycleSet G := by
  classical
  cases vs with
  | nil => simp at h3
  | cons a t =>
    have hlen_le : (a :: t).length ≤ n := by
      have hcard := List.Nodup.length_le_card hnd
      simpa using hcard
    rw [cycleSet, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨h3, hlen_le⟩, ?_⟩
    have hlast_eq : lastOf a t = (a :: t)[(a :: t).length - 1] := by
      simpa [List.length_cons] using lastOf_eq_getElem a t
    have hwrap' : G.Adj (lastOf a t) a := by
      rw [hlast_eq]; exact hwrap
    have hchain := adjChain_of_getElem a t hadj
    let c : G.Walk (lastOf a t) (lastOf a t) := Walk.cons hwrap' (walkOfChain a t hchain)
    refine ⟨lastOf a t, c, ?_, ?_⟩
    · refine ⟨⟨⟨?_⟩, fun h => by dsimp only [c] at h; cases h⟩, ?_⟩
      · let L := (a :: t).length
        let edgeAt : ℕ → Sym2 (Fin n) := fun i =>
          s((a :: t)[i % L]?.getD a, (a :: t)[(i + 1) % L]?.getD a)
        have hedges_eq : c.edges =
            ((L - 1) :: List.range t.length).map edgeAt := by
          change s(lastOf a t, a) :: (walkOfChain a t hchain).edges = _
          rw [walkOfChain_edges a t hchain, List.map_cons]
          congr 1
          · simp only [edgeAt, L, List.length_cons, Nat.add_sub_cancel]
            have h1 : t.length % (t.length + 1) = t.length := Nat.mod_eq_of_lt (by omega)
            have h2 : (t.length + 1) % (t.length + 1) = 0 := Nat.mod_self _
            rw [h1, h2, hlast_eq]
            simp
          · apply List.map_congr_left
            intro i hi
            have hit : i < t.length := List.mem_range.mp hi
            simp only [edgeAt, L, List.length_cons]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hedges_eq]
        have hidx_nd : ((L - 1) :: List.range t.length).Nodup := by
          rw [List.nodup_cons]
          refine ⟨fun h => ?_, List.nodup_range⟩
          have := List.mem_range.mp h
          simp only [L, List.length_cons] at this
          omega
        rw [List.nodup_map_iff_inj_on hidx_nd]
        intro i hi j hj hij
        have hiL : i < L := by
          simp only [List.mem_cons, List.mem_range] at hi
          rcases hi with rfl | hi <;> simp only [L, List.length_cons] at * <;> omega
        have hjL : j < L := by
          simp only [List.mem_cons, List.mem_range] at hj
          rcases hj with rfl | hj <;> simp only [L, List.length_cons] at * <;> omega
        have hge : ∀ k (hk : k < L), (a :: t)[k % L]?.getD a = (a :: t)[k]'hk := by
          intro k hk
          rw [Nat.mod_eq_of_lt hk, List.getElem?_eq_getElem hk]
          rfl
        have hge' : ∀ k < L,
            (a :: t)[(k + 1) % L]?.getD a = (a :: t)[(k + 1) % L]'(Nat.mod_lt _ (by omega)) := by
          intro k _
          rw [List.getElem?_eq_getElem (Nat.mod_lt _ (by omega))]
          rfl
        simp only [edgeAt, hge i hiL, hge j hjL, hge' i hiL, hge' j hjL] at hij
        rw [Sym2.eq_iff] at hij
        rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact (List.Nodup.getElem_inj_iff hnd).mp h1
        · have e1 : i = (j + 1) % L := (List.Nodup.getElem_inj_iff hnd).mp h1
          have e2 : (i + 1) % L = j := (List.Nodup.getElem_inj_iff hnd).mp h2
          have hL3 : 3 ≤ L := h3
          have : (j + 2) % L = j := by
            calc (j + 2) % L = ((j + 1) % L + 1) % L := by
                  symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              _ = (i + 1) % L := by rw [← e1]
              _ = j := e2
          rcases lt_or_ge (j + 2) L with hlt | hge2
          · rw [Nat.mod_eq_of_lt hlt] at this; omega
          · have hsub : (j + 2) % L = j + 2 - L := by
              rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at this; omega
      · simp only [c, Walk.support_cons, walkOfChain_support, List.tail_cons]
        exact hnd
    · simp only [c, Walk.length_cons, walkOfChain_length, List.length_cons]

/- ============================================================================
   SECTION 2: Canonical Cycles and Graph Relabelling
   ============================================================================ -/

private def HasCanonCycle {n : ℕ} (G : SimpleGraph (Fin n)) (ℓ : ℕ) : Prop :=
  3 ≤ ℓ ∧ ℓ ≤ n ∧
  (∀ i (_hi : i + 1 < ℓ) (h1 : i < n) (h2 : i + 1 < n), G.Adj ⟨i, h1⟩ ⟨i + 1, h2⟩) ∧
  (∀ h0 : 0 < n, ∀ h1 : ℓ - 1 < n, G.Adj ⟨ℓ - 1, h1⟩ ⟨0, h0⟩)

private lemma walk_getVert_adj {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {u w : Fin n} (p : G.Walk u w) (i : ℕ), i < p.length →
      G.Adj (p.getVert i) (p.getVert (i + 1))
  | _, _, Walk.nil, _, hi => by simp at hi
  | _, _, Walk.cons hab _, 0, _ => by simpa [Walk.getVert] using hab
  | _, _, Walk.cons _ p, i + 1, hi => by
    simp only [Walk.getVert_cons_succ]
    exact walk_getVert_adj p i (by simpa using hi)

private lemma walk_support_getElem_eq_getVert {n : ℕ} {G : SimpleGraph (Fin n)} :
    ∀ {u w : Fin n} (p : G.Walk u w) (i : ℕ) (hi : i < p.support.length),
      p.support[i] = p.getVert i
  | _, _, Walk.nil, 0, _ => rfl
  | _, _, Walk.nil, i + 1, hi => by simp at hi
  | _, _, Walk.cons _ _, 0, _ => rfl
  | _, _, Walk.cons _ p, i + 1, hi => by
    simp only [Walk.support_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
    exact walk_support_getElem_eq_getVert p i (by simpa using hi)

private lemma exists_equiv_hasCanonCycle {n : ℕ} (G : SimpleGraph (Fin n)) {ℓ : ℕ}
    (hℓ : ℓ ∈ cycleSet G) :
    ∃ e : Fin n ≃ Fin n, HasCanonCycle (G.comap e) ℓ := by
  classical
  rw [cycleSet, Finset.mem_filter, Finset.mem_Icc] at hℓ
  obtain ⟨⟨h3, hℓn⟩, v, c, hc, hclen⟩ := hℓ
  have htail_len : c.support.tail.length = ℓ := by
    rw [List.length_tail, Walk.length_support, hclen]; omega
  have htail_nd : c.support.tail.Nodup := hc.support_nodup
  let f : Fin ℓ → Fin n := fun i => c.support.tail[i.1]'(by omega)
  have hfinj : Function.Injective f := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff htail_nd).mp hij)
  let S_dom : Finset (Fin n) := Finset.univ.filter (fun x => x.1 < ℓ)
  let S_img : Finset (Fin n) := Finset.univ.image f
  have hcard_dom : S_dom.card = ℓ := by
    have hbij : S_dom = Finset.univ.image (fun i : Fin ℓ => (⟨i.1, by omega⟩ : Fin n)) := by
      ext x
      simp only [S_dom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hx => ⟨⟨x.1, hx⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)),
      Finset.card_fin]
  have hcard_img : S_img.card = ℓ := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
  have hcompl_card : (Finset.univ \ S_dom).card = (Finset.univ \ S_img).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard_dom, hcard_img]
  have hcompl_eq : Nonempty (↥(Finset.univ \ S_dom) ≃ ↥(Finset.univ \ S_img)) := by
    rw [← Fintype.card_eq, Fintype.card_coe, Fintype.card_coe]
    exact hcompl_card
  obtain ⟨g⟩ := hcompl_eq
  let eFun : Fin n → Fin n := fun x =>
    if hx : x.1 < ℓ then f ⟨x.1, hx⟩
    else (g ⟨x, by simp [S_dom, hx]⟩).1
  have heinj : Function.Injective eFun := by
    intro x y hxy
    by_cases hx : x.1 < ℓ <;> by_cases hy : y.1 < ℓ
    · simp only [eFun, dif_pos hx, dif_pos hy] at hxy
      have := hfinj hxy
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · simp only [eFun, dif_pos hx, dif_neg hy] at hxy
      have hmem := (g ⟨y, by simp [S_dom, hy]⟩).2
      rw [← hxy] at hmem
      simp [S_img] at hmem
    · simp only [eFun, dif_neg hx, dif_pos hy] at hxy
      have hmem := (g ⟨x, by simp [S_dom, hx]⟩).2
      rw [hxy] at hmem
      simp [S_img] at hmem
    · simp only [eFun, dif_neg hx, dif_neg hy] at hxy
      have := g.injective (Subtype.ext hxy)
      exact congrArg Subtype.val this
  let e : Fin n ≃ Fin n := Equiv.ofBijective eFun (Finite.injective_iff_bijective.mp heinj)
  have hsup_eq : ∀ k (hk : k < ℓ), f ⟨k, hk⟩ = c.getVert (k + 1) := by
    intro k hk
    have h1 : k + 1 < c.support.length := by rw [Walk.length_support, hclen]; omega
    calc f ⟨k, hk⟩ = c.support.tail[k]'(by omega) := rfl
      _ = c.support[k + 1]'h1 := by rw [List.getElem_tail]
      _ = c.getVert (k + 1) := walk_support_getElem_eq_getVert c (k + 1) h1
  refine ⟨e, h3, hℓn, ?_, ?_⟩
  · intro i hi h1 h2
    change G.Adj (eFun ⟨i, h1⟩) (eFun ⟨i + 1, h2⟩)
    simp only [eFun, dif_pos (show i < ℓ by omega), dif_pos hi, hsup_eq]
    exact walk_getVert_adj c (i + 1) (by omega)
  · intro h0 h1
    change G.Adj (eFun ⟨ℓ - 1, h1⟩) (eFun ⟨0, h0⟩)
    simp only [eFun, dif_pos (show ℓ - 1 < ℓ by omega), dif_pos (show 0 < ℓ by omega), hsup_eq]
    have hlast_vert : c.getVert (ℓ - 1 + 1) = v := by
      rw [show ℓ - 1 + 1 = c.length by omega]
      exact Walk.getVert_length c
    have hstep0 : G.Adj (c.getVert 0) (c.getVert 1) := walk_getVert_adj c 0 (by omega)
    rw [Walk.getVert_zero c] at hstep0
    rw [hlast_vert]
    exact hstep0

private lemma rotate_canonCycle {n : ℕ} (G : SimpleGraph (Fin n)) {ℓ : ℕ}
    (hC : HasCanonCycle G ℓ) (s : ℕ) (hs : s < ℓ) :
    ∃ e : Fin n ≃ Fin n,
      HasCanonCycle (G.comap e) ℓ ∧
      e ⟨0, by have := hC.1; have := hC.2.1; omega⟩ = ⟨s, by have := hC.2.1; omega⟩ ∧
      ∀ i (hi : i < ℓ),
        e ⟨i, by have := hC.2.1; omega⟩ =
          ⟨(i + s) % ℓ, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hC.2.1⟩ := by
  have h3 := hC.1
  have hℓn := hC.2.1
  let eFun : Fin n → Fin n := fun x =>
    if hx : x.1 < ℓ then ⟨(x.1 + s) % ℓ, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hℓn⟩ else x
  let eInv : Fin n → Fin n := fun x =>
    if hx : x.1 < ℓ then ⟨(x.1 + (ℓ - s)) % ℓ, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hℓn⟩ else x
  have hLI : Function.LeftInverse eInv eFun := by
    intro x
    by_cases hx : x.1 < ℓ
    · simp only [eFun, eInv, dif_pos hx, Nat.mod_lt _ (show 0 < ℓ by omega), ↓reduceDIte]
      apply Fin.ext
      dsimp only
      have : ((x.1 + s) % ℓ + (ℓ - s)) % ℓ = (x.1 + ℓ) % ℓ := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · simp only [eFun, eInv, dif_neg hx]
  have hRI : Function.RightInverse eInv eFun := by
    intro x
    by_cases hx : x.1 < ℓ
    · simp only [eFun, eInv, dif_pos hx, Nat.mod_lt _ (show 0 < ℓ by omega), ↓reduceDIte]
      apply Fin.ext
      dsimp only
      have : ((x.1 + (ℓ - s)) % ℓ + s) % ℓ = (x.1 + ℓ) % ℓ := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · simp only [eFun, eInv, dif_neg hx]
  let e : Fin n ≃ Fin n := ⟨eFun, eInv, hLI, hRI⟩
  have hadj_mod : ∀ a (ha : a < ℓ),
      G.Adj ⟨a, by omega⟩ ⟨(a + 1) % ℓ, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hℓn⟩ := by
    intro a ha
    by_cases hlast : a + 1 < ℓ
    · have hfin : (⟨(a + 1) % ℓ, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hℓn⟩ : Fin n) =
          ⟨a + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt hlast)
      rw [hfin]
      exact hC.2.2.1 a hlast (by omega) (by omega)
    · have haeq : a = ℓ - 1 := by omega
      subst haeq
      have hfin : (⟨(ℓ - 1 + 1) % ℓ, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hℓn⟩ : Fin n) =
          ⟨0, by omega⟩ := by
        apply Fin.ext; dsimp only
        rw [show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
      rw [hfin]
      exact hC.2.2.2 (by omega) (by omega)
  refine ⟨e, ⟨h3, hℓn, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi h1 h2
    change G.Adj (eFun ⟨i, h1⟩) (eFun ⟨i + 1, h2⟩)
    simp only [eFun, dif_pos (show i < ℓ by omega), dif_pos hi]
    have hstep : (⟨(i + 1 + s) % ℓ, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hℓn⟩ : Fin n) =
        ⟨((i + s) % ℓ + 1) % ℓ, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hℓn⟩ := by
      apply Fin.ext; dsimp only; symm
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [hstep]
    exact hadj_mod ((i + s) % ℓ) (Nat.mod_lt _ (by omega))
  · intro h0 h1
    change G.Adj (eFun ⟨ℓ - 1, h1⟩) (eFun ⟨0, h0⟩)
    simp only [eFun, dif_pos (show ℓ - 1 < ℓ by omega), dif_pos (show 0 < ℓ by omega)]
    have hstep : (⟨(0 + s) % ℓ, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hℓn⟩ : Fin n) =
        ⟨((ℓ - 1 + s) % ℓ + 1) % ℓ, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hℓn⟩ := by
      apply Fin.ext; dsimp only; symm
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : ℓ - 1 + s + 1 = s + ℓ := by omega
      rw [this, Nat.add_mod_right, zero_add]
    rw [hstep]
    exact hadj_mod ((ℓ - 1 + s) % ℓ) (Nat.mod_lt _ (by omega))
  · change eFun ⟨0, _⟩ = ⟨s, _⟩
    simp only [eFun, dif_pos (show 0 < ℓ by omega), zero_add, Nat.mod_eq_of_lt hs]
  · intro i hi
    change eFun ⟨i, _⟩ = _
    simp only [eFun, dif_pos hi]

/- ============================================================================
   SECTION 3: Pure Combinatorial Engines
   ============================================================================ -/

-- Engine A: Greedy Difference-Fingerprint Lemma

private def dist2 (x y : ℕ) : ℕ :=
  (if y < x then x - y else y - x) + 2

private lemma dist2_comm (x y : ℕ) : dist2 x y = dist2 y x := by
  unfold dist2
  split_ifs <;> omega

private def diffSet (F : Finset ℕ) : Finset ℕ :=
  ((F ×ˢ F).filter (fun p => p.1 < p.2)).image (fun p => p.2 - p.1 + 2)

private lemma mem_diffSet_iff {F : Finset ℕ} {d : ℕ} :
    d ∈ diffSet F ↔ ∃ a ∈ F, ∃ b ∈ F, a < b ∧ b - a + 2 = d := by
  simp only [diffSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, hd⟩ => ⟨a, ha, b, hb, hab, hd⟩,
    fun ⟨a, ha, b, hb, hab, hd⟩ => ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, hd⟩⟩

private lemma diffSet_mono {F₁ F₂ : Finset ℕ} (h : F₁ ⊆ F₂) : diffSet F₁ ⊆ diffSet F₂ := by
  intro d hd
  rw [mem_diffSet_iff] at hd ⊢
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := hd
  exact ⟨a, h ha, b, h hb, hab, rfl⟩

private lemma dist2_mem_diffSet {F : Finset ℕ} {x y : ℕ} (hx : x ∈ F) (hy : y ∈ F) (hne : x ≠ y) :
    dist2 x y ∈ diffSet F := by
  rw [mem_diffSet_iff]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨x, hx, y, hy, hlt, ?_⟩
    unfold dist2; rw [if_neg (not_lt.mpr (le_of_lt hlt))]
  · refine ⟨y, hy, x, hx, hgt, ?_⟩
    unfold dist2; rw [if_pos hgt]

private lemma card_filter_dist2_eq_le_two (S : Finset ℕ) (y d : ℕ) :
    (S.filter (fun x => dist2 x y = d)).card ≤ 2 := by
  classical
  have hsub : S.filter (fun x => dist2 x y = d) ⊆ {y + (d - 2), y - (d - 2)} := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hd := hx.2
    unfold dist2 at hd
    split_ifs at hd with h
    · left; omega
    · right; omega
  calc (S.filter (fun x => dist2 x y = d)).card
      ≤ ({y + (d - 2), y - (d - 2)} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

private lemma card_filter_dist2_mem_le (S D : Finset ℕ) (y : ℕ) :
    (S.filter (fun x => dist2 x y ∈ D)).card ≤ 2 * D.card := by
  classical
  have hsub : S.filter (fun x => dist2 x y ∈ D) ⊆
      D.biUnion (fun d => S.filter (fun x => dist2 x y = d)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hx ⊢
    exact ⟨dist2 x y, hx.2, hx.1, rfl⟩
  calc (S.filter (fun x => dist2 x y ∈ D)).card
      ≤ (D.biUnion (fun d => S.filter (fun x => dist2 x y = d))).card := Finset.card_le_card hsub
    _ ≤ ∑ d ∈ D, (S.filter (fun x => dist2 x y = d)).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ D, 2 := Finset.sum_le_sum fun d _ => card_filter_dist2_eq_le_two S y d
    _ = 2 * D.card := by simp [mul_comm]

private lemma greedy_diff_fingerprint_aux (M : ℕ) (hM : 3 ≤ M) (A : Finset ℕ)
    (hA : 10 * M ^ 2 ≤ A.card) :
    ∀ t : ℕ, t ≤ 2 * M →
      ∀ F : Finset ℕ, F ⊆ A → F.card = 4 * M + t → t * M ≤ (diffSet F).card →
        ∃ F' ⊆ A, F'.card ≤ 6 * M ∧ 2 * M ^ 2 ≤ (diffSet F').card := by
  classical
  intro t
  suffices h : ∀ rem t : ℕ, t + rem = 2 * M →
      ∀ F : Finset ℕ, F ⊆ A → F.card = 4 * M + t → t * M ≤ (diffSet F).card →
        ∃ F' ⊆ A, F'.card ≤ 6 * M ∧ 2 * M ^ 2 ≤ (diffSet F').card by
    intro ht F hFA hFcard hdiff
    exact h (2 * M - t) t (by omega) F hFA hFcard hdiff
  intro rem
  induction rem with
  | zero =>
    intro t ht F hFA hFcard hdiff
    refine ⟨F, hFA, by omega, ?_⟩
    have : 2 * M ^ 2 = t * M := by
      have : t = 2 * M := by omega
      subst this; ring
    omega
  | succ r ih =>
    intro t ht F hFA hFcard hdiff
    by_cases hex : ∃ x ∈ A \ F, M ≤ (diffSet (insert x F) \ diffSet F).card
    · obtain ⟨x, hx, hgain⟩ := hex
      have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
      have hxF : x ∉ F := (Finset.mem_sdiff.mp hx).2
      refine ih (t + 1) (by omega) (insert x F) (Finset.insert_subset hxA hFA) ?_ ?_
      · rw [Finset.card_insert_of_notMem hxF, hFcard]; omega
      · have hsub : diffSet F ⊆ diffSet (insert x F) := diffSet_mono (Finset.subset_insert x F)
        have hcard : (diffSet (insert x F) \ diffSet F).card + (diffSet F).card =
            (diffSet (insert x F)).card := Finset.card_sdiff_add_card_eq_card hsub
        have : (t + 1) * M = t * M + M := by ring
        omega
    · refine ⟨F, hFA, by omega, ?_⟩
      let R := A \ F
      let P := (R ×ˢ F).filter (fun p => dist2 p.1 p.2 ∈ diffSet F)
      have hrow : ∀ x ∈ R, F.card ≤ 2 * (F.filter (fun y => dist2 x y ∈ diffSet F)).card := by
        intro x hx
        have hlt : (diffSet (insert x F) \ diffSet F).card < M := by
          by_contra hge
          exact hex ⟨x, hx, le_of_not_gt hge⟩
        have hxF : x ∉ F := (Finset.mem_sdiff.mp hx).2
        let newD := diffSet (insert x F) \ diffSet F
        have hbad_sub : F.filter (fun y => dist2 x y ∉ diffSet F) ⊆
            F.filter (fun y => dist2 x y ∈ newD) := by
          intro y hy
          simp only [Finset.mem_filter] at hy ⊢
          refine ⟨hy.1, Finset.mem_sdiff.mpr ⟨?_, hy.2⟩⟩
          exact dist2_mem_diffSet (Finset.mem_insert_self x F)
            (Finset.mem_insert_of_mem hy.1) (fun heq => hxF (heq ▸ hy.1))
        have hbad_card : (F.filter (fun y => dist2 x y ∉ diffSet F)).card ≤ 2 * newD.card := by
          calc (F.filter (fun y => dist2 x y ∉ diffSet F)).card
              ≤ (F.filter (fun y => dist2 x y ∈ newD)).card := Finset.card_le_card hbad_sub
            _ = (F.filter (fun y => dist2 y x ∈ newD)).card := by
                congr 1; ext y; simp [dist2_comm]
            _ ≤ 2 * newD.card := card_filter_dist2_mem_le F newD x
        have hsplit := Finset.card_filter_add_card_filter_not (s := F)
          (fun y => dist2 x y ∈ diffSet F)
        have hnewD_lt : newD.card < M := hlt
        omega
      have hP_lo : R.card * F.card ≤ 2 * P.card := by
        have hP_rows : P.card = ∑ x ∈ R, (F.filter (fun y => dist2 x y ∈ diffSet F)).card := by
          rw [← Finset.card_sigma]
          refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
          · intro p hp
            simp only [P, Finset.mem_filter, Finset.mem_product] at hp
            simp only [Finset.mem_sigma, Finset.mem_filter]
            exact ⟨hp.1.1, hp.1.2, hp.2⟩
          · intro p₁ _ p₂ _ heq
            exact Prod.ext (congrArg Sigma.fst heq) (congrArg Sigma.snd heq)
          · intro ⟨x, y⟩ hxy
            simp only [Finset.mem_sigma, Finset.mem_filter] at hxy
            exact ⟨(x, y), by simp [P, hxy.1, hxy.2.1, hxy.2.2], rfl⟩
        rw [hP_rows, Finset.mul_sum]
        calc R.card * F.card = ∑ _x ∈ R, F.card := by simp
          _ ≤ ∑ x ∈ R, 2 * (F.filter (fun y => dist2 x y ∈ diffSet F)).card :=
              Finset.sum_le_sum hrow
      have hP_hi : P.card ≤ 2 * F.card * (diffSet F).card := by
        have hP_cols : P.card = ∑ y ∈ F, (R.filter (fun x => dist2 x y ∈ diffSet F)).card := by
          rw [← Finset.card_sigma]
          refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
          · intro p hp
            simp only [P, Finset.mem_filter, Finset.mem_product] at hp
            simp only [Finset.mem_sigma, Finset.mem_filter]
            exact ⟨hp.1.2, hp.1.1, hp.2⟩
          · intro p₁ _ p₂ _ heq
            exact Prod.ext (congrArg Sigma.snd heq) (congrArg Sigma.fst heq)
          · intro ⟨y, x⟩ hyx
            simp only [Finset.mem_sigma, Finset.mem_filter] at hyx
            exact ⟨(x, y), by simp [P, hyx.1, hyx.2.1, hyx.2.2], rfl⟩
        rw [hP_cols]
        calc ∑ y ∈ F, (R.filter (fun x => dist2 x y ∈ diffSet F)).card
            ≤ ∑ _y ∈ F, 2 * (diffSet F).card :=
              Finset.sum_le_sum fun y _ => card_filter_dist2_mem_le R (diffSet F) y
          _ = F.card * (2 * (diffSet F).card) := by simp
          _ = 2 * F.card * (diffSet F).card := by ring
      have hFpos : 0 < F.card := by omega
      have hR_le : R.card ≤ 4 * (diffSet F).card := by
        have h1 : R.card * F.card ≤ (4 * (diffSet F).card) * F.card := by linarith
        exact Nat.le_of_mul_le_mul_right h1 hFpos
      have hR_card : R.card + F.card = A.card := Finset.card_sdiff_add_card_eq_card hFA
      have h6M : 6 * M ≤ 2 * M ^ 2 := by nlinarith
      have hF_le : F.card ≤ 6 * M := by omega
      omega

private lemma greedy_diff_fingerprint (M : ℕ) (hM : 3 ≤ M) (A : Finset ℕ)
    (hA : 10 * M ^ 2 ≤ A.card) :
    ∃ F ⊆ A, F.card ≤ 6 * M ∧ 2 * M ^ 2 ≤ (diffSet F).card := by
  have h4M : 4 * M ≤ A.card := by nlinarith
  obtain ⟨F₀, hF₀A, hF₀c⟩ := Finset.exists_subset_card_eq h4M
  exact greedy_diff_fingerprint_aux M hM A hA 0 (by omega) F₀ hF₀A (by omega) (by simp)

-- Engine B: Subset-Sum Quadratic Lower Bound

private def subsetSums (U : Finset ℕ) : Finset ℕ :=
  U.powerset.image (fun S => S.sum id)

private lemma card_subsetSums_ge (U : Finset ℕ) (hpos : ∀ u ∈ U, 0 < u) :
    U.card * (U.card + 1) ≤ 2 * (subsetSums U).card := by
  classical
  induction hU : U.card generalizing U with
  | zero => simp
  | succ k ih =>
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    let m := U.max' hne
    have hmU : m ∈ U := Finset.max'_mem U hne
    have hmpos : 0 < m := hpos m hmU
    let U' := U.erase m
    have hU'card : U'.card = k := by
      rw [Finset.card_erase_of_mem hmU, hU]; omega
    have hU'pos : ∀ u ∈ U', 0 < u := fun u hu => hpos u (Finset.mem_of_mem_erase hu)
    have hIH := ih U' hU'pos hU'card
    let M' := U'.sum id
    have hsub_old : subsetSums U' ⊆ subsetSums U := by
      intro s hs
      simp only [subsetSums, Finset.mem_image, Finset.mem_powerset] at hs ⊢
      obtain ⟨S, hSU', rfl⟩ := hs
      exact ⟨S, hSU'.trans (Finset.erase_subset m U), rfl⟩
    let T : Finset ℕ := insert (M' + m) (U'.image (fun u => M' - u + m))
    have hT_sub : T ⊆ subsetSums U := by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_image] at hx
      simp only [subsetSums, Finset.mem_image, Finset.mem_powerset]
      rcases hx with rfl | ⟨u, hu, rfl⟩
      · refine ⟨insert m U', Finset.insert_subset hmU (Finset.erase_subset m U), ?_⟩
        rw [Finset.sum_insert (Finset.notMem_erase m U)]
        change m + M' = M' + m
        omega
      · have hm' : m ∉ U'.erase u := fun h =>
          (Finset.notMem_erase m U) (Finset.mem_of_mem_erase h)
        refine ⟨insert m (U'.erase u),
          Finset.insert_subset hmU ((Finset.erase_subset u U').trans (Finset.erase_subset m U)), ?_⟩
        rw [Finset.sum_insert hm']
        have hsum_er : (U'.erase u).sum id + u = M' := Finset.sum_erase_add U' id hu
        change m + (U'.erase u).sum id = M' - u + m
        omega
    have hT_disj : Disjoint (subsetSums U') T := by
      rw [Finset.disjoint_left]
      intro x hx hxT
      simp only [subsetSums, Finset.mem_image, Finset.mem_powerset] at hx
      obtain ⟨S, hSU', rfl⟩ := hx
      have hxle : S.sum id ≤ M' := Finset.sum_le_sum_of_subset hSU'
      simp only [T, Finset.mem_insert, Finset.mem_image] at hxT
      rcases hxT with heq | ⟨u, hu, heq⟩
      · omega
      · have hu_le_M' : u ≤ M' :=
          Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hu
        have hu_lt_m : u < m := lt_of_le_of_ne (Finset.le_max' U u (Finset.mem_of_mem_erase hu))
          (Finset.mem_erase.mp hu).1
        omega
    have hT_card : T.card = k + 1 := by
      have hnotmem : M' + m ∉ U'.image (fun u => M' - u + m) := by
        intro hmem
        simp only [Finset.mem_image] at hmem
        obtain ⟨u, hu, heq⟩ := hmem
        have hupos : 0 < u := hU'pos u hu
        have hu_le : u ≤ M' := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hu
        omega
      have hinj : Set.InjOn (fun u => M' - u + m) (U' : Set ℕ) := by
        intro u₁ hu₁ u₂ hu₂ heq
        dsimp only at heq
        have h1 : u₁ ≤ M' := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hu₁
        have h2 : u₂ ≤ M' := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hu₂
        omega
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinj, hU'card]
    have hcard_ge : (subsetSums U').card + T.card ≤ (subsetSums U).card := by
      rw [← Finset.card_union_of_disjoint hT_disj]
      exact Finset.card_le_card (Finset.union_subset hsub_old hT_sub)
    nlinarith

-- Engine C: Interval Piercing Lemma

private lemma interval_piercing_or_disjoint :
    ∀ (m : ℕ) (E : Finset (ℕ × ℕ)), (∀ p ∈ E, p.1 ≤ p.2) →
      (∃ I ⊆ E, I.card = m ∧ ∀ p ∈ I, ∀ q ∈ I, p ≠ q → p.2 < q.1 ∨ q.2 < p.1) ∨
      (∃ P : Finset ℕ, P.card < m ∧ ∀ p ∈ E, ∃ x ∈ P, p.1 ≤ x ∧ x ≤ p.2) := by
  classical
  intro m
  induction m with
  | zero =>
    intro E _
    left
    exact ⟨∅, Finset.empty_subset E, rfl, by simp⟩
  | succ k ih =>
    intro E hE
    by_cases hne : E.Nonempty
    · obtain ⟨p₀, hp₀E, hp₀min⟩ := Finset.exists_min_image E Prod.snd hne
      let E' := E.filter (fun q => p₀.2 < q.1)
      have hE' : ∀ q ∈ E', q.1 ≤ q.2 := fun q hq => hE q (Finset.mem_filter.mp hq).1
      rcases ih E' hE' with ⟨I', hI'sub, hI'card, hI'disj⟩ | ⟨P', hP'card, hP'pierce⟩
      · left
        have hp₀not : p₀ ∉ I' := by
          intro h
          have h1 := (Finset.mem_filter.mp (hI'sub h)).2
          have h2 := hE p₀ hp₀E
          omega
        refine ⟨insert p₀ I', Finset.insert_subset hp₀E (hI'sub.trans (Finset.filter_subset _ _)),
          by rw [Finset.card_insert_of_notMem hp₀not, hI'card], ?_⟩
        intro p hp q hq hpq
        simp only [Finset.mem_insert] at hp hq
        rcases hp with rfl | hp <;> rcases hq with rfl | hq
        · exact absurd rfl hpq
        · left; exact (Finset.mem_filter.mp (hI'sub hq)).2
        · right; exact (Finset.mem_filter.mp (hI'sub hp)).2
        · exact hI'disj p hp q hq hpq
      · right
        refine ⟨insert p₀.2 P', ?_, ?_⟩
        · have := Finset.card_insert_le p₀.2 P'; omega
        · intro q hq
          by_cases hgt : p₀.2 < q.1
          · obtain ⟨x, hxP, hx1, hx2⟩ := hP'pierce q (Finset.mem_filter.mpr ⟨hq, hgt⟩)
            exact ⟨x, Finset.mem_insert_of_mem hxP, hx1, hx2⟩
          · exact ⟨p₀.2, Finset.mem_insert_self _ _, le_of_not_gt hgt, hp₀min q hq⟩
    · right
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, by simp, by simp⟩

-- Engine D: Greedy Vertex-Disjoint Matching and Erdos-Szekeres

private lemma greedy_matching (D : ℕ) (_hD : 1 ≤ D) (E : Finset (ℕ × ℕ))
    (hdeg1 : ∀ a : ℕ, (E.filter (fun p => p.1 = a)).card ≤ D)
    (hdeg2 : ∀ b : ℕ, (E.filter (fun p => p.2 = b)).card ≤ D) :
    ∃ M ⊆ E, (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) ∧ E.card ≤ 2 * D * M.card := by
  classical
  induction hcard : E.card using Nat.strong_induction_on generalizing E with
  | _ c ih =>
    by_cases hne : E.Nonempty
    · obtain ⟨p₀, hp₀E⟩ := hne
      let E' := E.filter (fun q => q.1 ≠ p₀.1 ∧ q.2 ≠ p₀.2)
      have hsub : E' ⊆ E := Finset.filter_subset _ _
      have hp₀not : p₀ ∉ E' := by simp [E']
      have hlt : E'.card < c := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq => hp₀not (heq ▸ hp₀E)⟩)
      have hdeg1' : ∀ a, (E'.filter (fun p => p.1 = a)).card ≤ D := fun a =>
        (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hdeg1 a)
      have hdeg2' : ∀ b, (E'.filter (fun p => p.2 = b)).card ≤ D := fun b =>
        (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hdeg2 b)
      obtain ⟨M', hM'E', hM'disj, hM'card⟩ := ih E'.card hlt E' hdeg1' hdeg2' rfl
      have hp₀M' : p₀ ∉ M' := fun h => hp₀not (hM'E' h)
      refine ⟨insert p₀ M', Finset.insert_subset hp₀E (hM'E'.trans hsub), ?_, ?_⟩
      · intro p hp q hq hpq
        simp only [Finset.mem_insert] at hp hq
        rcases hp with rfl | hp <;> rcases hq with rfl | hq
        · exact absurd rfl hpq
        · have h := (Finset.mem_filter.mp (hM'E' hq)).2; exact ⟨h.1.symm, h.2.symm⟩
        · have h := (Finset.mem_filter.mp (hM'E' hp)).2; exact h
        · exact hM'disj p hp q hq hpq
      · have hcover : E \ E' ⊆
            E.filter (fun q => q.1 = p₀.1) ∪ E.filter (fun q => q.2 = p₀.2) := by
          intro q hq
          simp only [E', Finset.mem_sdiff, Finset.mem_filter, not_and, Classical.not_not] at hq
          simp only [Finset.mem_union, Finset.mem_filter]
          by_cases h1 : q.1 = p₀.1
          · left; exact ⟨hq.1, h1⟩
          · right; exact ⟨hq.1, hq.2 hq.1 h1⟩
        have hsdiff_le : (E \ E').card ≤ 2 * D := by
          calc (E \ E').card
              ≤ (E.filter (fun q => q.1 = p₀.1) ∪ E.filter (fun q => q.2 = p₀.2)).card :=
                Finset.card_le_card hcover
            _ ≤ (E.filter (fun q => q.1 = p₀.1)).card + (E.filter (fun q => q.2 = p₀.2)).card :=
                Finset.card_union_le _ _
            _ ≤ D + D := Nat.add_le_add (hdeg1 p₀.1) (hdeg2 p₀.2)
            _ = 2 * D := by ring
        have hsum : (E \ E').card + E'.card = E.card := Finset.card_sdiff_add_card_eq_card hsub
        rw [Finset.card_insert_of_notMem hp₀M']
        nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.empty_subset _, by simp, by simp [← hcard]⟩

private lemma erdos_szekeres_fin {t S : ℕ} (f : Fin t → ℕ) (hf : Function.Injective f)
    (ht : S * S < t) :
    ∃ idx : Fin (S + 1) → Fin t,
      StrictMono idx ∧ (StrictMono (f ∘ idx) ∨ StrictAnti (f ∘ idx)) := by
  classical
  let incChains (i : Fin t) : Finset (Finset (Fin t)) :=
    (Finset.univ : Finset (Fin t)).powerset.filter fun C =>
      i ∈ C ∧ (∀ a ∈ C, a ≤ i) ∧ ∀ a ∈ C, ∀ b ∈ C, a < b → f a < f b
  let decChains (i : Fin t) : Finset (Finset (Fin t)) :=
    (Finset.univ : Finset (Fin t)).powerset.filter fun C =>
      i ∈ C ∧ (∀ a ∈ C, a ≤ i) ∧ ∀ a ∈ C, ∀ b ∈ C, a < b → f b < f a
  have hsingle_inc : ∀ i, ({i} : Finset (Fin t)) ∈ incChains i := fun i => by
    simp only [incChains, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      Finset.mem_singleton, true_and]
    exact ⟨fun a ha => ha ▸ le_rfl, fun a ha b hb h => by rw [ha, hb] at h; exact absurd h (lt_irrefl _)⟩
  have hsingle_dec : ∀ i, ({i} : Finset (Fin t)) ∈ decChains i := fun i => by
    simp only [decChains, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      Finset.mem_singleton, true_and]
    exact ⟨fun a ha => ha ▸ le_rfl, fun a ha b hb h => by rw [ha, hb] at h; exact absurd h (lt_irrefl _)⟩
  let incLen (i : Fin t) : ℕ := (incChains i).sup Finset.card
  let decLen (i : Fin t) : ℕ := (decChains i).sup Finset.card
  have hinc_pos : ∀ i, 1 ≤ incLen i := fun i => Finset.le_sup (f := Finset.card) (hsingle_inc i)
  have hdec_pos : ∀ i, 1 ≤ decLen i := fun i => Finset.le_sup (f := Finset.card) (hsingle_dec i)
  have hinc_step : ∀ i j : Fin t, i < j → f i < f j → incLen i < incLen j := by
    intro i j hij hfij
    obtain ⟨C, hCmem, hCcard⟩ := Finset.exists_max_image (incChains i) Finset.card ⟨{i}, hsingle_inc i⟩
    have hCeq : C.card = incLen i := le_antisymm (Finset.le_sup hCmem)
      (Finset.sup_le fun D hD => hCcard D hD)
    simp only [incChains, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hCmem
    have hjnot : j ∉ C := fun hjC => absurd (hCmem.2.1 j hjC) (not_le.mpr hij)
    have hCj : insert j C ∈ incChains j := by
      simp only [incChains, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        Finset.mem_insert, true_and, true_or]
      refine ⟨fun a ha => by rcases ha with rfl | ha; exact le_rfl; exact le_trans (hCmem.2.1 a ha) (le_of_lt hij),
        fun a ha b hb hab => ?_⟩
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd hab (lt_irrefl _)
      · exact absurd (le_trans (hCmem.2.1 b hb) (le_of_lt hij)) (not_le.mpr hab)
      · have hai : a ≤ i := hCmem.2.1 a ha
        rcases eq_or_lt_of_le hai with rfl | halt
        · exact hfij
        · exact lt_trans (hCmem.2.2 a ha i hCmem.1 halt) hfij
      · exact hCmem.2.2 a ha b hb hab
    have hle := Finset.le_sup (f := Finset.card) hCj
    rw [Finset.card_insert_of_notMem hjnot, hCeq] at hle
    exact Nat.lt_of_succ_le hle
  have hdec_step : ∀ i j : Fin t, i < j → f j < f i → decLen i < decLen j := by
    intro i j hij hfji
    obtain ⟨C, hCmem, hCcard⟩ := Finset.exists_max_image (decChains i) Finset.card ⟨{i}, hsingle_dec i⟩
    have hCeq : C.card = decLen i := le_antisymm (Finset.le_sup hCmem)
      (Finset.sup_le fun D hD => hCcard D hD)
    simp only [decChains, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hCmem
    have hjnot : j ∉ C := fun hjC => absurd (hCmem.2.1 j hjC) (not_le.mpr hij)
    have hCj : insert j C ∈ decChains j := by
      simp only [decChains, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        Finset.mem_insert, true_and, true_or]
      refine ⟨fun a ha => by rcases ha with rfl | ha; exact le_rfl; exact le_trans (hCmem.2.1 a ha) (le_of_lt hij),
        fun a ha b hb hab => ?_⟩
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd hab (lt_irrefl _)
      · exact absurd (le_trans (hCmem.2.1 b hb) (le_of_lt hij)) (not_le.mpr hab)
      · have hai : a ≤ i := hCmem.2.1 a ha
        rcases eq_or_lt_of_le hai with rfl | halt
        · exact hfji
        · exact lt_trans hfji (hCmem.2.2 a ha i hCmem.1 halt)
      · exact hCmem.2.2 a ha b hb hab
    have hle := Finset.le_sup (f := Finset.card) hCj
    rw [Finset.card_insert_of_notMem hjnot, hCeq] at hle
    exact Nat.lt_of_succ_le hle
  have hex : ∃ i : Fin t, S + 1 ≤ incLen i ∨ S + 1 ≤ decLen i := by
    by_contra hall
    have hbd1 : ∀ i : Fin t, incLen i ≤ S := fun i =>
      Nat.le_of_lt_succ (lt_of_not_ge fun h => hall ⟨i, Or.inl h⟩)
    have hbd2 : ∀ i : Fin t, decLen i ≤ S := fun i =>
      Nat.le_of_lt_succ (lt_of_not_ge fun h => hall ⟨i, Or.inr h⟩)
    let pair : Fin t → Fin S × Fin S := fun i =>
      (⟨incLen i - 1, by have := hinc_pos i; have := hbd1 i; omega⟩,
       ⟨decLen i - 1, by have := hdec_pos i; have := hbd2 i; omega⟩)
    have hcard_lt : Fintype.card (Fin S × Fin S) < Fintype.card (Fin t) := by
      simpa [Fintype.card_prod, Fintype.card_fin] using ht
    obtain ⟨i, j, hij, hpair⟩ := Fintype.exists_ne_map_eq_of_card_lt pair hcard_lt
    have hi1 : incLen i = incLen j := by
      have h1 : incLen i - 1 = incLen j - 1 := congrArg (fun p => p.1.1) hpair
      have := hinc_pos i; have := hinc_pos j; omega
    have hi2 : decLen i = decLen j := by
      have h2 : decLen i - 1 = decLen j - 1 := congrArg (fun p => p.2.1) hpair
      have := hdec_pos i; have := hdec_pos j; omega
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rcases lt_or_gt_of_ne (fun h => hij (hf h)) with hfij | hfji
      · exact absurd hi1 (ne_of_lt (hinc_step i j hlt hfij))
      · exact absurd hi2 (ne_of_lt (hdec_step i j hlt hfji))
    · rcases lt_or_gt_of_ne (fun h => hij (hf h).symm) with hfji | hfij
      · exact absurd hi1.symm (ne_of_lt (hinc_step j i hgt hfji))
      · exact absurd hi2.symm (ne_of_lt (hdec_step j i hgt hfij))
  obtain ⟨i, hinc | hdec⟩ := hex
  · obtain ⟨C, hCmem, hCmax⟩ := Finset.exists_max_image (incChains i) Finset.card ⟨{i}, hsingle_inc i⟩
    have hCge : S + 1 ≤ C.card := le_trans hinc (Finset.sup_le fun D hD => hCmax D hD)
    obtain ⟨C', hC'C, hC'card⟩ := Finset.exists_subset_card_eq hCge
    simp only [incChains, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hCmem
    let emb : Fin (S + 1) ↪o Fin t :=
      (C'.orderIsoOfFin hC'card).toOrderEmbedding.trans (OrderEmbedding.subtype _)
    refine ⟨emb, emb.strictMono, Or.inl fun a b hab => ?_⟩
    exact hCmem.2.2 (emb a) (hC'C (C'.orderIsoOfFin hC'card a).2)
      (emb b) (hC'C (C'.orderIsoOfFin hC'card b).2) (emb.strictMono hab)
  · obtain ⟨C, hCmem, hCmax⟩ := Finset.exists_max_image (decChains i) Finset.card ⟨{i}, hsingle_dec i⟩
    have hCge : S + 1 ≤ C.card := le_trans hdec (Finset.sup_le fun D hD => hCmax D hD)
    obtain ⟨C', hC'C, hC'card⟩ := Finset.exists_subset_card_eq hCge
    simp only [decChains, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hCmem
    let emb : Fin (S + 1) ↪o Fin t :=
      (C'.orderIsoOfFin hC'card).toOrderEmbedding.trans (OrderEmbedding.subtype _)
    refine ⟨emb, emb.strictMono, Or.inr fun a b hab => ?_⟩
    exact hCmem.2.2 (emb a) (hC'C (C'.orderIsoOfFin hC'card a).2)
      (emb b) (hC'C (C'.orderIsoOfFin hC'card b).2) (emb.strictMono hab)

/- ============================================================================
   SECTION 4: Cycle Realizations from Stars and Chords
   ============================================================================ -/

private lemma star_on_path_diffSet_subset {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    (hC : HasCanonCycle G ℓ) (v : Fin n) (A : Finset ℕ)
    (hA_lt : ∀ a ∈ A, a < ℓ) (hv_disj : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → ¬ (a ≤ v.1 ∧ v.1 ≤ b))
    (hA_adj : ∀ a (ha : a ∈ A), G.Adj v ⟨a, lt_of_lt_of_le (hA_lt a ha) hC.2.1⟩) :
    diffSet A ⊆ cycleSet G := by
  intro d hd
  rw [mem_diffSet_iff] at hd
  obtain ⟨a, haA, b, hbA, hab, rfl⟩ := hd
  have hbℓ : b < ℓ := hA_lt b hbA
  have hℓn : ℓ ≤ n := hC.2.1
  let vs : List (Fin n) :=
    v :: (List.range (b - a + 1)).map (fun t =>
      if ht : a + t < n then ⟨a + t, ht⟩ else ⟨0, by omega⟩)
  have hlen : vs.length = b - a + 2 := by simp [vs]
  have hvs_succ : ∀ j (hj : j < b - a + 1),
      vs[j + 1]'(by simp [vs]; omega) = ⟨a + j, by omega⟩ := by
    intro j hj
    simp only [vs, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
    rw [dif_pos (by omega)]
  rw [← hlen]
  apply mem_cycleSet_of_nodup_ring vs (by omega)
  · rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      simp only [List.mem_map, List.mem_range] at hmem
      obtain ⟨t, ht, heq⟩ := hmem
      rw [dif_pos (by omega)] at heq
      have hvval : v.1 = a + t := (congrArg Fin.val heq).symm
      exact hv_disj a haA b hbA (le_of_lt hab) ⟨by omega, by omega⟩
    · refine List.Nodup.map_on (fun x hx y hy h => ?_) List.nodup_range
      simp only [List.mem_range] at hx hy
      rw [dif_pos (by omega), dif_pos (by omega)] at h
      have := congrArg Fin.val h; dsimp only at this; omega
  · intro i hi
    rcases i with _ | j
    · simp only [vs, List.getElem_cons_zero]
      rw [hvs_succ 0 (by omega)]
      have hfin : (⟨a + 0, by omega⟩ : Fin n) = ⟨a, lt_of_lt_of_le (hA_lt a haA) hℓn⟩ :=
        Fin.ext (add_zero a)
      rw [hfin]
      exact hA_adj a haA
    · have hj : j + 1 < b - a + 1 := by
        simp only [vs, List.length_cons, List.length_map, List.length_range] at hi; omega
      rw [hvs_succ j (by omega), hvs_succ (j + 1) hj]
      have hfin : (⟨a + (j + 1), by omega⟩ : Fin n) = ⟨(a + j) + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin]
      exact hC.2.2.1 (a + j) (by omega) (by omega) (by omega)
  · have hlast_idx : vs.length - 1 = (b - a) + 1 := by omega
    have h0 : vs[0]'(by omega) = v := rfl
    have hlast : vs[vs.length - 1]'(by omega) = ⟨b, lt_of_lt_of_le hbℓ hℓn⟩ := by
      calc vs[vs.length - 1]'(by omega)
          = vs[(b - a) + 1]'(by omega) := by congr 1
        _ = ⟨a + (b - a), by omega⟩ := hvs_succ (b - a) (by omega)
        _ = ⟨b, lt_of_lt_of_le hbℓ hℓn⟩ := Fin.ext (by dsimp only; omega)
    rw [hlast, h0]
    exact (hA_adj b hbA).symm

private lemma indep_chords_cycleSet {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    (hC : HasCanonCycle G ℓ) (I : Finset (ℕ × ℕ))
    (hI_bounds : ∀ e ∈ I, 1 ≤ e.1 ∧ e.1 + 2 ≤ e.2 ∧ e.2 ≤ ℓ - 2)
    (hI_adj : ∀ e (he : e ∈ I),
      G.Adj ⟨e.1, by have := (hI_bounds e he).2.1; have := (hI_bounds e he).2.2; have := hC.1; have := hC.2.1; omega⟩
            ⟨e.2, by have := (hI_bounds e he).2.2; have := hC.1; have := hC.2.1; omega⟩)
    (hI_disj : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → p.2 < q.1 ∨ q.2 < p.1)
    (J : Finset (ℕ × ℕ)) (hJI : J ⊆ I) :
    ℓ - ∑ e ∈ J, (e.2 - e.1 - 1) ∈ cycleSet G := by
  classical
  have hℓn := hC.2.1
  have h3 := hC.1
  let skipped : Finset ℕ := J.biUnion (fun e => Finset.Ioo e.1 e.2)
  have hdisj_ioo : (J : Set (ℕ × ℕ)).PairwiseDisjoint (fun e => Finset.Ioo e.1 e.2) := by
    intro p hp q hq hpq
    change Disjoint (Finset.Ioo p.1 p.2) (Finset.Ioo q.1 q.2)
    rw [Finset.disjoint_left]
    intro x hxp hxq
    simp only [Finset.mem_Ioo] at hxp hxq
    rcases hI_disj p (hJI hp) q (hJI hq) hpq with h | h <;> omega
  have hskip_sub : skipped ⊆ Finset.range ℓ := by
    intro x hx
    simp only [skipped, Finset.mem_biUnion, Finset.mem_Ioo, Finset.mem_range] at hx ⊢
    obtain ⟨e, heJ, _, hx2⟩ := hx
    have := (hI_bounds e (hJI heJ)).2.2
    omega
  have hskip_card : skipped.card = ∑ e ∈ J, (e.2 - e.1 - 1) := by
    rw [Finset.card_biUnion hdisj_ioo]
    apply Finset.sum_congr rfl
    intro e _
    simp [Nat.card_Ioo]
  let kept : Finset ℕ := Finset.range ℓ \ skipped
  have hkept_card : kept.card = ℓ - ∑ e ∈ J, (e.2 - e.1 - 1) := by
    rw [Finset.card_sdiff_of_subset hskip_sub, Finset.card_range, hskip_card]
  have h0_kept : 0 ∈ kept := by
    simp only [kept, skipped, Finset.mem_sdiff, Finset.mem_range, Finset.mem_biUnion, Finset.mem_Ioo]
    refine ⟨by omega, ?_⟩
    rintro ⟨e, heJ, he1, _⟩
    have := (hI_bounds e (hJI heJ)).1; omega
  have hlast_kept : ℓ - 1 ∈ kept := by
    simp only [kept, skipped, Finset.mem_sdiff, Finset.mem_range, Finset.mem_biUnion, Finset.mem_Ioo]
    refine ⟨by omega, ?_⟩
    rintro ⟨e, heJ, _, he2⟩
    have := (hI_bounds e (hJI heJ)).2.2; omega
  have hkept_ge3 : 3 ≤ kept.card := by
    by_cases hJne : J.Nonempty
    · obtain ⟨e, heJ⟩ := hJne
      have hb := hI_bounds e (hJI heJ)
      have he1_kept : e.1 ∈ kept := by
        simp only [kept, skipped, Finset.mem_sdiff, Finset.mem_range, Finset.mem_biUnion, Finset.mem_Ioo]
        refine ⟨by omega, ?_⟩
        rintro ⟨q, hqJ, hq1, hq2⟩
        by_cases heq : q = e
        · subst heq; omega
        · rcases hI_disj q (hJI hqJ) e (hJI heJ) heq with h | h <;> omega
      have hsub3 : ({0, e.1, ℓ - 1} : Finset ℕ) ⊆ kept := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl; exact h0_kept; exact he1_kept; exact hlast_kept
      have hc3 : ({0, e.1, ℓ - 1} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp; omega
        · simp; omega
      exact hc3 ▸ Finset.card_le_card hsub3
    · rw [Finset.not_nonempty_iff_eq_empty] at hJne
      subst hJne
      simp [hkept_card, h3]
  let l : List ℕ := kept.sort (· ≤ ·)
  have hl_len : l.length = kept.card := Finset.length_sort _
  have hl_nd : l.Nodup := Finset.sort_nodup _ _
  have hl_le : l.Pairwise (· ≤ ·) := Finset.pairwise_sort kept (· ≤ ·)
  have hl_sorted : l.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hle := List.pairwise_iff_getElem.mp hl_le i j hi hj hij
    have hne : l[i] ≠ l[j] := fun h => by
      have := (List.Nodup.getElem_inj_iff hl_nd).mp h
      omega
    exact lt_of_le_of_ne hle hne
  have hl_mem : ∀ x, x ∈ l ↔ x ∈ kept := fun x => Finset.mem_sort _
  have hl_lt : ∀ i (hi : i < l.length), l[i] < ℓ := fun i hi => by
    have hmem : l[i] ∈ kept := (hl_mem _).mp (List.getElem_mem hi)
    exact Finset.mem_range.mp (Finset.mem_sdiff.mp hmem).1
  let vs : List (Fin n) := (List.range l.length).map (fun i =>
    if hi : i < l.length then ⟨l[i], lt_of_lt_of_le (hl_lt i hi) hℓn⟩ else ⟨0, by omega⟩)
  have hvs_len : vs.length = ℓ - ∑ e ∈ J, (e.2 - e.1 - 1) := by
    simp [vs, hl_len, hkept_card]
  have hvs_get : ∀ i (hi : i < vs.length),
      (vs[i]).1 = l[i]'(by simp [vs] at hi; exact hi) := by
    intro i hi
    have hi' : i < l.length := by simp [vs] at hi; exact hi
    simp [vs, hi']
  rw [← hvs_len]
  apply mem_cycleSet_of_nodup_ring vs (by omega)
  · rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.1 < l.length := by have := i.2; simp [vs] at this; exact this
    have hj : j.1 < l.length := by have := j.2; simp [vs] at this; exact this
    have hval := congrArg Fin.val hij
    rw [hvs_get i.1 i.2, hvs_get j.1 j.2] at hval
    exact Fin.ext ((List.Nodup.getElem_inj_iff hl_nd).mp hval)
  · intro i hi
    have hi1 : i + 1 < l.length := by simp [vs] at hi; exact hi
    have hi0 : i < l.length := by omega
    have hlt_step : l[i] < l[i + 1] :=
      List.pairwise_iff_getElem.mp hl_sorted i (i + 1) hi0 hi1 (by omega)
    have hval_i : vs[i] = ⟨l[i], lt_of_lt_of_le (hl_lt i hi0) hℓn⟩ :=
      Fin.ext (hvs_get i (by omega))
    have hval_i1 : vs[i + 1] = ⟨l[i + 1], lt_of_lt_of_le (hl_lt (i + 1) hi1) hℓn⟩ :=
      Fin.ext (hvs_get (i + 1) hi)
    rw [hval_i, hval_i1]
    by_cases hsucc : l[i] + 1 = l[i + 1]
    · have hfin : (⟨l[i + 1], lt_of_lt_of_le (hl_lt (i + 1) hi1) hℓn⟩ : Fin n) =
          ⟨l[i] + 1, by have := hl_lt (i + 1) hi1; omega⟩ := Fin.ext hsucc.symm
      rw [hfin]
      exact hC.2.2.1 l[i] (by have := hl_lt (i + 1) hi1; omega)
        (by have := hl_lt i hi0; omega) (by have := hl_lt (i + 1) hi1; omega)
    · have hnotkept : l[i] + 1 ∉ kept := by
        intro hmem
        obtain ⟨k, hk, hlk⟩ := List.mem_iff_getElem.mp ((hl_mem _).mpr hmem)
        rcases lt_trichotomy k i with hki | rfl | hik
        · have := List.pairwise_iff_getElem.mp hl_sorted k i hk hi0 hki; omega
        · omega
        · rcases lt_trichotomy k (i + 1) with hk1 | rfl | hk1
          · omega
          · omega
          · have := List.pairwise_iff_getElem.mp hl_sorted (i + 1) k hi1 hk hk1; omega
      have hskip : l[i] + 1 ∈ skipped := by
        by_contra hns
        exact hnotkept (Finset.mem_sdiff.mpr
          ⟨Finset.mem_range.mpr (by have := hl_lt (i + 1) hi1; omega), hns⟩)
      simp only [skipped, Finset.mem_biUnion, Finset.mem_Ioo] at hskip
      obtain ⟨e, heJ, he1, he2⟩ := hskip
      have hli_not : l[i] ∉ skipped := (Finset.mem_sdiff.mp ((hl_mem _).mp (List.getElem_mem hi0))).2
      have hli_eq : l[i] = e.1 := by
        by_contra hne
        have : l[i] ∈ skipped :=
          Finset.mem_biUnion.mpr ⟨e, heJ, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩⟩
        exact hli_not this
      have he2_kept : e.2 ∈ kept := by
        refine Finset.mem_sdiff.mpr
          ⟨Finset.mem_range.mpr (by have := (hI_bounds e (hJI heJ)).2.2; omega), ?_⟩
        simp only [skipped, Finset.mem_biUnion, Finset.mem_Ioo]
        rintro ⟨q, hqJ, hq1, hq2⟩
        by_cases heq : q = e
        · subst heq; omega
        · rcases hI_disj q (hJI hqJ) e (hJI heJ) heq with h | h <;> omega
      have hli1_not : l[i + 1] ∉ skipped :=
        (Finset.mem_sdiff.mp ((hl_mem _).mp (List.getElem_mem hi1))).2
      have hli1_ge : e.2 ≤ l[i + 1] := by
        by_contra hlt
        have : l[i + 1] ∈ skipped :=
          Finset.mem_biUnion.mpr ⟨e, heJ, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩⟩
        exact hli1_not this
      have hli1_le : l[i + 1] ≤ e.2 := by
        obtain ⟨k, hk, hlk⟩ := List.mem_iff_getElem.mp ((hl_mem _).mpr he2_kept)
        have hki : i < k := by
          by_contra hle
          rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
          · omega
          · have := List.pairwise_iff_getElem.mp hl_sorted k i hk hi0 hlt; omega
        rcases eq_or_lt_of_le (show i + 1 ≤ k by omega) with rfl | hlt
        · omega
        · exact le_of_lt (hlk ▸ List.pairwise_iff_getElem.mp hl_sorted (i + 1) k hi1 hk hlt)
      have hli1_eq : l[i + 1] = e.2 := le_antisymm hli1_le hli1_ge
      have hb := hI_bounds e (hJI heJ)
      have hf1 : (⟨l[i], lt_of_lt_of_le (hl_lt i hi0) hℓn⟩ : Fin n) = ⟨e.1, by omega⟩ :=
        Fin.ext hli_eq
      have hf2 : (⟨l[i + 1], lt_of_lt_of_le (hl_lt (i + 1) hi1) hℓn⟩ : Fin n) = ⟨e.2, by omega⟩ :=
        Fin.ext hli1_eq
      rw [hf1, hf2]
      exact hI_adj e (hJI heJ)
  · have h0_eq : l[0]'(by omega) = 0 := by
      obtain ⟨k, hk, hlk⟩ := List.mem_iff_getElem.mp ((hl_mem _).mpr h0_kept)
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · exact hlk
      · have := List.pairwise_iff_getElem.mp hl_sorted 0 k (by omega) hk hpos; omega
    have hlast_eq : l[l.length - 1]'(by omega) = ℓ - 1 := by
      obtain ⟨k, hk, hlk⟩ := List.mem_iff_getElem.mp ((hl_mem _).mpr hlast_kept)
      have hle_last : l[l.length - 1]'(by omega) ≤ ℓ - 1 := by
        have := hl_lt (l.length - 1) (by omega); omega
      rcases eq_or_lt_of_le (show k ≤ l.length - 1 by omega) with rfl | hlt
      · exact hlk
      · have := List.pairwise_iff_getElem.mp hl_sorted k (l.length - 1) hk (by omega) hlt; omega
    have hvs0 : vs[0]'(by omega) = ⟨0, by omega⟩ :=
      Fin.ext ((hvs_get 0 (by omega)).trans h0_eq)
    have hvslast : vs[vs.length - 1]'(by omega) = ⟨ℓ - 1, by omega⟩ := by
      have hidx : vs.length - 1 = l.length - 1 := by simp [vs]
      exact Fin.ext ((hvs_get (vs.length - 1) (by omega)).trans (by simp only [hidx]; exact hlast_eq))
    rw [hvslast, hvs0]
    exact hC.2.2.2 (by omega) (by omega)

private lemma nested_chords_cycleSet {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    (hC : HasCanonCycle G ℓ) {a₁ a₂ b₂ b₁ : ℕ}
    (hord : a₁ < a₂ ∧ a₂ < b₂ ∧ b₂ < b₁ ∧ b₁ < ℓ)
    (h1 : G.Adj ⟨a₁, by have := hC.2.1; omega⟩ ⟨b₁, by have := hC.2.1; omega⟩)
    (h2 : G.Adj ⟨a₂, by have := hC.2.1; omega⟩ ⟨b₂, by have := hC.2.1; omega⟩) :
    (b₁ - a₁) - (b₂ - a₂) + 2 ∈ cycleSet G := by
  have hℓn := hC.2.1
  let L1 : List (Fin n) := (List.range (a₂ - a₁ + 1)).map (fun t =>
    if ht : a₁ + t < n then ⟨a₁ + t, ht⟩ else ⟨0, by omega⟩)
  let L2 : List (Fin n) := (List.range (b₁ - b₂ + 1)).map (fun t =>
    if ht : b₂ + t < n then ⟨b₂ + t, ht⟩ else ⟨0, by omega⟩)
  let vs := L1 ++ L2
  have hL1len : L1.length = a₂ - a₁ + 1 := by simp [L1]
  have hL2len : L2.length = b₁ - b₂ + 1 := by simp [L2]
  have hlen : vs.length = (b₁ - a₁) - (b₂ - a₂) + 2 := by
    simp [vs, hL1len, hL2len]; omega
  have hL1get : ∀ t (ht : t < L1.length), L1[t] = ⟨a₁ + t, by omega⟩ := by
    intro t ht
    simp only [L1, List.getElem_map, List.getElem_range]
    rw [dif_pos (by omega)]
  have hL2get : ∀ t (ht : t < L2.length), L2[t] = ⟨b₂ + t, by omega⟩ := by
    intro t ht
    simp only [L2, List.getElem_map, List.getElem_range]
    rw [dif_pos (by omega)]
  rw [← hlen]
  apply mem_cycleSet_of_nodup_ring vs (by omega)
  · rw [List.nodup_append]
    refine ⟨List.Nodup.map_on (fun x hx y hy h => by
        simp only [List.mem_range] at hx hy
        rw [dif_pos (by omega), dif_pos (by omega)] at h
        have := congrArg Fin.val h; dsimp at this; omega) List.nodup_range,
      List.Nodup.map_on (fun x hx y hy h => by
        simp only [List.mem_range] at hx hy
        rw [dif_pos (by omega), dif_pos (by omega)] at h
        have := congrArg Fin.val h; dsimp at this; omega) List.nodup_range, ?_⟩
    intro u hu v hv heq
    simp only [L1, L2, List.mem_map, List.mem_range] at hu hv
    obtain ⟨t₁, ht₁, rfl⟩ := hu
    obtain ⟨t₂, ht₂, rfl⟩ := hv
    rw [dif_pos (by omega), dif_pos (by omega)] at heq
    have := congrArg Fin.val heq; dsimp at this; omega
  · intro i hi
    have hi' : i + 1 < L1.length + L2.length := by simpa [vs] using hi
    rcases lt_trichotomy (i + 1) L1.length with hlt | heq | hgt
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt,
        hL1get i (by omega), hL1get (i + 1) hlt]
      have hfin : (⟨a₁ + (i + 1), by omega⟩ : Fin n) = ⟨(a₁ + i) + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin]
      exact hC.2.2.1 (a₁ + i) (by omega) (by omega) (by omega)
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
        hL1get i (by omega), hL2get (i + 1 - L1.length) (by omega)]
      have hf1 : (⟨a₁ + i, by omega⟩ : Fin n) = ⟨a₂, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hf2 : (⟨b₂ + (i + 1 - L1.length), by omega⟩ : Fin n) = ⟨b₂, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hf1, hf2]
      exact h2
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
        hL2get (i - L1.length) (by omega), hL2get (i + 1 - L1.length) (by omega)]
      have hfin : (⟨b₂ + (i + 1 - L1.length), by omega⟩ : Fin n) =
          ⟨(b₂ + (i - L1.length)) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin]
      exact hC.2.2.1 (b₂ + (i - L1.length)) (by omega) (by omega) (by omega)
  · have hlast_ge : L1.length ≤ vs.length - 1 := by simp only [vs, List.length_append]; omega
    rw [List.getElem_append_right hlast_ge, List.getElem_append_left (by omega),
      hL2get (vs.length - 1 - L1.length) (by simp only [vs, List.length_append]; omega),
      hL1get 0 (by omega)]
    have hf1 : (⟨b₂ + (vs.length - 1 - L1.length), by omega⟩ : Fin n) = ⟨b₁, by omega⟩ :=
      Fin.ext (by dsimp only; simp only [vs, List.length_append]; omega)
    have hf2 : (⟨a₁ + 0, by omega⟩ : Fin n) = ⟨a₁, by omega⟩ := Fin.ext (add_zero a₁)
    rw [hf1, hf2]
    exact h1.symm

private lemma crossing_chords_cycleSet {n ℓ : ℕ} {G : SimpleGraph (Fin n)}
    (hC : HasCanonCycle G ℓ) {a₁ a₂ b₁ b₂ : ℕ}
    (hord : a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂ ∧ b₂ < ℓ)
    (h1 : G.Adj ⟨a₁, by have := hC.2.1; omega⟩ ⟨b₁, by have := hC.2.1; omega⟩)
    (h2 : G.Adj ⟨a₂, by have := hC.2.1; omega⟩ ⟨b₂, by have := hC.2.1; omega⟩) :
    (a₂ + b₂) - (a₁ + b₁) + 2 ∈ cycleSet G := by
  have hℓn := hC.2.1
  let L1 : List (Fin n) := (List.range (a₂ - a₁ + 1)).map (fun t =>
    if ht : a₁ + t < n then ⟨a₁ + t, ht⟩ else ⟨0, by omega⟩)
  let L2 : List (Fin n) := (List.range (b₂ - b₁ + 1)).map (fun t =>
    if ht : b₂ - t < n then ⟨b₂ - t, ht⟩ else ⟨0, by omega⟩)
  let vs := L1 ++ L2
  have hL1len : L1.length = a₂ - a₁ + 1 := by simp [L1]
  have hL2len : L2.length = b₂ - b₁ + 1 := by simp [L2]
  have hlen : vs.length = (a₂ + b₂) - (a₁ + b₁) + 2 := by
    simp [vs, hL1len, hL2len]; omega
  have hL1get : ∀ t (ht : t < L1.length), L1[t] = ⟨a₁ + t, by omega⟩ := by
    intro t ht
    simp only [L1, List.getElem_map, List.getElem_range]
    rw [dif_pos (by omega)]
  have hL2get : ∀ t (ht : t < L2.length), L2[t] = ⟨b₂ - t, by omega⟩ := by
    intro t ht
    simp only [L2, List.getElem_map, List.getElem_range]
    rw [dif_pos (by omega)]
  rw [← hlen]
  apply mem_cycleSet_of_nodup_ring vs (by omega)
  · rw [List.nodup_append]
    refine ⟨List.Nodup.map_on (fun x hx y hy h => by
        simp only [List.mem_range] at hx hy
        rw [dif_pos (by omega), dif_pos (by omega)] at h
        have := congrArg Fin.val h; dsimp at this; omega) List.nodup_range,
      List.Nodup.map_on (fun x hx y hy h => by
        simp only [List.mem_range] at hx hy
        rw [dif_pos (by omega), dif_pos (by omega)] at h
        have := congrArg Fin.val h; dsimp at this; omega) List.nodup_range, ?_⟩
    intro u hu v hv heq
    simp only [L1, L2, List.mem_map, List.mem_range] at hu hv
    obtain ⟨t₁, ht₁, rfl⟩ := hu
    obtain ⟨t₂, ht₂, rfl⟩ := hv
    rw [dif_pos (by omega), dif_pos (by omega)] at heq
    have := congrArg Fin.val heq; dsimp at this; omega
  · intro i hi
    have hi' : i + 1 < L1.length + L2.length := by simpa [vs] using hi
    rcases lt_trichotomy (i + 1) L1.length with hlt | heq | hgt
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt,
        hL1get i (by omega), hL1get (i + 1) hlt]
      have hfin : (⟨a₁ + (i + 1), by omega⟩ : Fin n) = ⟨(a₁ + i) + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin]
      exact hC.2.2.1 (a₁ + i) (by omega) (by omega) (by omega)
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
        hL1get i (by omega), hL2get (i + 1 - L1.length) (by omega)]
      have hf1 : (⟨a₁ + i, by omega⟩ : Fin n) = ⟨a₂, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hf2 : (⟨b₂ - (i + 1 - L1.length), by omega⟩ : Fin n) = ⟨b₂, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hf1, hf2]
      exact h2
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
        hL2get (i - L1.length) (by omega), hL2get (i + 1 - L1.length) (by omega)]
      have hf1 : (⟨b₂ - (i - L1.length), by omega⟩ : Fin n) =
          ⟨(b₂ - (i + 1 - L1.length)) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hf1]
      exact (hC.2.2.1 (b₂ - (i + 1 - L1.length)) (by omega) (by omega) (by omega)).symm
  · have hlast_ge : L1.length ≤ vs.length - 1 := by simp only [vs, List.length_append]; omega
    rw [List.getElem_append_right hlast_ge, List.getElem_append_left (by omega),
      hL2get (vs.length - 1 - L1.length) (by simp only [vs, List.length_append]; omega),
      hL1get 0 (by omega)]
    have hf1 : (⟨b₂ - (vs.length - 1 - L1.length), by omega⟩ : Fin n) = ⟨b₁, by omega⟩ :=
      Fin.ext (by dsimp only; simp only [vs, List.length_append]; omega)
    have hf2 : (⟨a₁ + 0, by omega⟩ : Fin n) = ⟨a₁, by omega⟩ := Fin.ext (add_zero a₁)
    rw [hf1, hf2]
    exact h1.symm

/- ============================================================================
   SECTION 5: Counting Helpers and Modular Case Bounds
   ============================================================================ -/

private lemma card_powerset_filter_superset_le {α : Type*} [DecidableEq α]
    (U C : Finset α) (hCU : C ⊆ U) :
    (U.powerset.filter (fun S => C ⊆ S)).card ≤ 2 ^ (U.card - C.card) := by
  have hcard : (U.powerset.filter (fun S => C ⊆ S)).card ≤ (U \ C).powerset.card := by
    refine Finset.card_le_card_of_injOn (fun S => S \ C) ?_ ?_
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      exact Finset.sdiff_subset_sdiff hS.1 (Finset.Subset.refl C)
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
      have heq' : S₁ \ C = S₂ \ C := heq
      rw [← Finset.union_sdiff_of_subset hS₁.2, ← Finset.union_sdiff_of_subset hS₂.2, heq']
  rw [Finset.card_powerset, Finset.card_sdiff_of_subset hCU] at hcard
  exact hcard

private lemma card_container_family_le {ι : Type*} [DecidableEq ι]
    (n B : ℕ) (𝒜 : Finset (Finset ℕ)) (ℐ : Finset ι) (C : ι → Finset ℕ)
    (h𝒜 : ∀ A ∈ 𝒜, A ⊆ Finset.Icc 3 n)
    (hcover : ∀ A ∈ 𝒜, ∃ i ∈ ℐ, C i ⊆ A ∧ B ≤ (C i).card) :
    𝒜.card ≤ ℐ.card * 2 ^ (n - B) := by
  classical
  let U := Finset.Icc 3 n
  let ℐ' := ℐ.filter (fun i => C i ⊆ U ∧ B ≤ (C i).card)
  have hsub : 𝒜 ⊆ ℐ'.biUnion (fun i => U.powerset.filter (fun S => C i ⊆ S)) := by
    intro A hA
    obtain ⟨i, hiℐ, hCA, hB⟩ := hcover A hA
    exact Finset.mem_biUnion.mpr ⟨i,
      Finset.mem_filter.mpr ⟨hiℐ, hCA.trans (h𝒜 A hA), hB⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (h𝒜 A hA), hCA⟩⟩
  have hUcard : U.card ≤ n := by simp [U]
  calc 𝒜.card
      ≤ (ℐ'.biUnion (fun i => U.powerset.filter (fun S => C i ⊆ S))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ ℐ', (U.powerset.filter (fun S => C i ⊆ S)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ ℐ', 2 ^ (n - B) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := (Finset.mem_filter.mp hi).2
        calc (U.powerset.filter (fun S => C i ⊆ S)).card
            ≤ 2 ^ (U.card - (C i).card) := card_powerset_filter_superset_le U (C i) hi'.1
          _ ≤ 2 ^ (n - B) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = ℐ'.card * 2 ^ (n - B) := by simp
    _ ≤ ℐ.card * 2 ^ (n - B) :=
        Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))

private lemma card_powersetCard_le_pow {α : Type*} (U : Finset α) (k : ℕ) :
    (U.powersetCard k).card ≤ U.card ^ k := by
  rw [Finset.card_powersetCard]
  exact Nat.choose_le_pow U.card k

private lemma card_subsets_card_le {α : Type*} [DecidableEq α] (U : Finset α) (k : ℕ)
    (hU : 1 ≤ U.card) :
    (U.powerset.filter (fun S => S.card ≤ k)).card ≤ (k + 1) * U.card ^ k := by
  have hsub : U.powerset.filter (fun S => S.card ≤ k) ⊆
      (Finset.range (k + 1)).biUnion (fun j => U.powersetCard j) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨hS.1, rfl⟩⟩
  calc (U.powerset.filter (fun S => S.card ≤ k)).card
      ≤ ((Finset.range (k + 1)).biUnion (fun j => U.powersetCard j)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range (k + 1), (U.powersetCard j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range (k + 1), U.card ^ k := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact (card_powersetCard_le_pow U j).trans (Nat.pow_le_pow_right hU hj')
    _ = (k + 1) * U.card ^ k := by simp

private lemma edgePairs_canon_sub {n ℓ : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hC : HasCanonCycle G ℓ) :
    (((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter fun p =>
        (p.1.1 + 1 = p.2.1 ∧ p.2.1 < ℓ) ∨ (p.1.1 = 0 ∧ p.2.1 = ℓ - 1)) ⊆
    (((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter fun p =>
        p.1.1 < p.2.1 ∧ G.Adj p.1 p.2) := by
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
  have h3 := hC.1
  have hℓn := hC.2.1
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨by omega, ?_⟩
    have hf : p.2 = ⟨p.1.1 + 1, by omega⟩ := Fin.ext h1.symm
    rw [hf]
    exact hC.2.2.1 p.1.1 (by omega) p.1.2 (by omega)
  · refine ⟨by omega, ?_⟩
    have hf1 : p.1 = ⟨0, by omega⟩ := Fin.ext h1
    have hf2 : p.2 = ⟨ℓ - 1, by omega⟩ := Fin.ext h2
    rw [hf1, hf2]
    exact (hC.2.2.2 (by omega) (by omega)).symm

private noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact (((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter
    (fun p => p.1.1 < p.2.1 ∧ G.Adj p.1 p.2)).card

private lemma edgeCount_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    edgeCount G = (((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter
      (fun p => p.1.1 < p.2.1 ∧ G.Adj p.1 p.2)).card := by
  unfold edgeCount
  congr 1
  ext p
  simp

private noncomputable def cycleDeg {n : ℕ} (G : SimpleGraph (Fin n)) (ℓ : ℕ) (v : Fin n) : ℕ := by
  classical
  exact ((Finset.range ℓ).filter (fun i => ∃ hi : i < n, G.Adj v ⟨i, hi⟩)).card

private lemma cycleDeg_eq {n : ℕ} (G : SimpleGraph (Fin n)) (ℓ : ℕ) (v : Fin n)
    [DecidablePred (fun i : ℕ => ∃ hi : i < n, G.Adj v ⟨i, hi⟩)] :
    cycleDeg G ℓ v = ((Finset.range ℓ).filter (fun i => ∃ hi : i < n, G.Adj v ⟨i, hi⟩)).card := by
  unfold cycleDeg
  congr 1
  ext i
  simp

private lemma pow_twelve_le_two_pow : ∀ m : ℕ, 80 ≤ m → m ^ 12 ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 12 ≤ 2 * k ^ 12 := by
      have h2 : (80 * (k + 1)) ^ 12 ≤ (81 * k) ^ 12 := Nat.pow_le_pow_left (by omega) 12
      have h3 : (81 : ℕ) ^ 12 ≤ 2 * 80 ^ 12 := by norm_num
      have h4 : 80 ^ 12 * (k + 1) ^ 12 ≤ 80 ^ 12 * (2 * k ^ 12) := by
        calc 80 ^ 12 * (k + 1) ^ 12 = (80 * (k + 1)) ^ 12 := by ring
          _ ≤ (81 * k) ^ 12 := h2
          _ = 81 ^ 12 * k ^ 12 := by ring
          _ ≤ (2 * 80 ^ 12) * k ^ 12 := Nat.mul_le_mul_right _ h3
          _ = 80 ^ 12 * (2 * k ^ 12) := by ring
      exact Nat.le_of_mul_le_mul_left h4 (by positivity)
    calc (k + 1) ^ 12 ≤ 2 * k ^ 12 := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]

/- ============================================================================
   SECTION 6: Modular Case Lemmas (Cases 3, 4a, 4b, and B2)
   ============================================================================ -/

-- Case 3: high degree on canonical cycle -> difference fingerprint container
private lemma case3_fingerprint {n ℓ L : ℕ} (hL : 1 ≤ L) (G : SimpleGraph (Fin n))
    (hC : HasCanonCycle G ℓ) (v : Fin n)
    (hvD : 1000 * L ^ 2 ≤ cycleDeg G ℓ v) :
    ∃ F ∈ (Finset.range (2 * n)).powerset.filter (fun S => S.card ≤ 60 * L),
      200 * L ^ 2 ≤ (diffSet F).card ∧ diffSet F ⊆ cycleSet G := by
  classical
  rw [cycleDeg_eq] at hvD
  have hℓn := hC.2.1
  have h3 := hC.1
  by_cases hvℓ : v.1 < ℓ
  · obtain ⟨er, hCr, her0, her_mod⟩ := rotate_canonCycle G hC v.1 hvℓ
    let G' := G.comap er
    have hG'cs : cycleSet G' = cycleSet G := cycleSet_comap_equiv G er
    let A₀ := (Finset.range ℓ).filter (fun i => ∃ hi : i < n, G'.Adj ⟨0, by omega⟩ ⟨i, hi⟩)
    have hA₀_sub : A₀ ⊆ Finset.range (2 * n) := fun x hx =>
      Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hx).1; omega)
    have h0not : 0 ∉ A₀ := by
      intro hmem
      obtain ⟨_, hi, hadj⟩ := Finset.mem_filter.mp hmem
      exact G'.ne_of_adj hadj rfl
    have hA₀_card : 1000 * L ^ 2 ≤ A₀.card := by
      let B₀ := (Finset.range ℓ).filter (fun i => ∃ hi : i < n, G.Adj v ⟨i, hi⟩)
      have hle : B₀.card ≤ A₀.card := by
        refine Finset.card_le_card_of_injOn (fun j => (j + (ℓ - v.1)) % ℓ) ?_ ?_
        · intro j hj
          simp only [B₀, A₀, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢
          obtain ⟨hjℓ, hjn, hadj⟩ := hj
          refine ⟨Nat.mod_lt _ (by omega), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hℓn, ?_⟩
          change G.Adj (er ⟨0, by omega⟩) (er ⟨(j + (ℓ - v.1)) % ℓ, _⟩)
          rw [her0, her_mod _ (Nat.mod_lt _ (by omega))]
          have hmod : ((j + (ℓ - v.1)) % ℓ + v.1) % ℓ = j := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : j + (ℓ - v.1) + v.1 = j + ℓ := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hjℓ]
          have hfin1 : (⟨v.1, by omega⟩ : Fin n) = v := Fin.ext rfl
          have hfin2 : (⟨((j + (ℓ - v.1)) % ℓ + v.1) % ℓ,
              lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hℓn⟩ : Fin n) = ⟨j, hjn⟩ := Fin.ext hmod
          rw [hfin1, hfin2]
          exact hadj
        · intro j₁ hj₁ j₂ hj₂ heq
          have heq' : (j₁ + (ℓ - v.1)) % ℓ = (j₂ + (ℓ - v.1)) % ℓ := heq
          simp only [B₀, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
          have h1 : ((j₁ + (ℓ - v.1)) % ℓ + v.1) % ℓ = j₁ := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : j₁ + (ℓ - v.1) + v.1 = j₁ + ℓ := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj₁.1]
          have h2 : ((j₂ + (ℓ - v.1)) % ℓ + v.1) % ℓ = j₂ := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : j₂ + (ℓ - v.1) + v.1 = j₂ + ℓ := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj₂.1]
          rw [← h1, ← h2, heq']
      exact le_trans hvD hle
    have hdiff_sub : diffSet A₀ ⊆ cycleSet G := by
      rw [← hG'cs]
      refine star_on_path_diffSet_subset hCr ⟨0, by omega⟩ A₀
        (fun a ha => Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
        (fun a ha _ _ _ ⟨h1, _⟩ => by
          have ha0 : a ≠ 0 := fun h => h0not (h ▸ ha)
          dsimp at h1; omega)
        (fun a ha => (Finset.mem_filter.mp ha).2.2)
    have hA₀_ge : 10 * (10 * L) ^ 2 ≤ A₀.card := by
      have hcalc : 10 * (10 * L) ^ 2 = 1000 * L ^ 2 := by ring
      omega
    obtain ⟨F, hFA₀, hFcard, hFdiff⟩ := greedy_diff_fingerprint (10 * L) (by omega) A₀ hA₀_ge
    exact ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hFA₀.trans hA₀_sub), by omega⟩,
      by have hcalc : 2 * (10 * L) ^ 2 = 200 * L ^ 2 := (by ring); omega,
      (diffSet_mono hFA₀).trans hdiff_sub⟩
  · let A₀ := (Finset.range ℓ).filter (fun i => ∃ hi : i < n, G.Adj v ⟨i, hi⟩)
    have hA₀_sub : A₀ ⊆ Finset.range (2 * n) := fun x hx =>
      Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hx).1; omega)
    have hdiff_sub : diffSet A₀ ⊆ cycleSet G :=
      star_on_path_diffSet_subset hC v A₀
        (fun a ha => Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
        (fun _ _ b hb _ ⟨_, h2⟩ => by
          have hbℓ := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
          omega)
        (fun a ha => (Finset.mem_filter.mp ha).2.2)
    have hA₀_ge : 10 * (10 * L) ^ 2 ≤ A₀.card := by
      have hcalc : 10 * (10 * L) ^ 2 = 1000 * L ^ 2 := by ring
      dsimp only [A₀]
      omega
    obtain ⟨F, hFA₀, hFcard, hFdiff⟩ := greedy_diff_fingerprint (10 * L) (by omega) A₀ hA₀_ge
    exact ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hFA₀.trans hA₀_sub), by omega⟩,
      by have hcalc : 2 * (10 * L) ^ 2 = 200 * L ^ 2 := (by ring); omega,
      (diffSet_mono hFA₀).trans hdiff_sub⟩

-- Case 4a: m = 10 * L * T disjoint inner chords -> either AP of size T+1 or subsetSums of 10*L distinct savings
private lemma case4a_chords {n ℓ L T : ℕ} (_hL : 1 ≤ L) (hT : 1 ≤ T) (G : SimpleGraph (Fin n))
    (hC : HasCanonCycle G ℓ) (I : Finset (ℕ × ℕ)) (hIcard : I.card = 10 * L * T)
    (hI_bounds : ∀ e ∈ I, 1 ≤ e.1 ∧ e.1 + 2 ≤ e.2 ∧ e.2 ≤ ℓ - 2)
    (hI_adj : ∀ e (he : e ∈ I),
      G.Adj ⟨e.1, by have := (hI_bounds e he).2.1; have := (hI_bounds e he).2.2; have := hC.1; have := hC.2.1; omega⟩
            ⟨e.2, by have := (hI_bounds e he).2.2; have := hC.1; have := hC.2.1; omega⟩)
    (hIdisj : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → p.2 < q.1 ∨ q.2 < p.1) :
    (∃ ℓ' ∈ Finset.range (n + 1), ∃ s ∈ Finset.range (n + 1),
      0 < s ∧ T * s < ℓ' ∧ ((Finset.range (T + 1)).image (fun j => ℓ' - j * s)) ⊆ cycleSet G) ∨
    (∃ ℓ' ∈ Finset.range (n + 1),
      ∃ U ∈ (Finset.range (n + 1)).powersetCard (10 * L),
        (∀ u ∈ U, 0 < u) ∧ U.sum id < ℓ' ∧
        ((subsetSums U).image (fun σ => ℓ' - σ)) ⊆ cycleSet G) := by
  classical
  have hℓn := hC.2.1
  have h3 := hC.1
  let sav : ℕ × ℕ → ℕ := fun e => e.2 - e.1 - 1
  have hI_sum_lt : ∑ e ∈ I, sav e < ℓ := by
    have hdisj_ioo : (I : Set (ℕ × ℕ)).PairwiseDisjoint (fun e => Finset.Ioo e.1 e.2) := by
      intro p hp q hq hpq
      change Disjoint (Finset.Ioo p.1 p.2) (Finset.Ioo q.1 q.2)
      rw [Finset.disjoint_left]
      intro x hxp hxq
      simp only [Finset.mem_Ioo] at hxp hxq
      rcases hIdisj p hp q hq hpq with h | h <;> omega
    have hbi_sub : I.biUnion (fun e => Finset.Ioo e.1 e.2) ⊆ Finset.Icc 1 (ℓ - 2) := by
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_Ioo, Finset.mem_Icc] at hx ⊢
      obtain ⟨e, heI, h1, h2⟩ := hx
      have hb := hI_bounds e heI
      omega
    have hcard_bi : (I.biUnion (fun e => Finset.Ioo e.1 e.2)).card = ∑ e ∈ I, sav e := by
      rw [Finset.card_biUnion hdisj_ioo]
      exact Finset.sum_congr rfl fun e _ => by simp [sav, Nat.card_Ioo]
    have hle : ∑ e ∈ I, sav e ≤ (Finset.Icc 1 (ℓ - 2)).card :=
      hcard_bi ▸ Finset.card_le_card hbi_sub
    simp only [Nat.card_Icc] at hle
    omega
  by_cases hheavy : ∃ s ∈ I.image sav, T ≤ (I.filter (fun e => sav e = s)).card
  · left
    obtain ⟨s, hsimg, hscard⟩ := hheavy
    obtain ⟨e₀, he₀I, rfl⟩ := Finset.mem_image.mp hsimg
    have hspos : 0 < sav e₀ := by have := hI_bounds e₀ he₀I; dsimp [sav]; omega
    have hsle : sav e₀ ≤ n := by have := hI_bounds e₀ he₀I; dsimp [sav]; omega
    let Is := I.filter (fun e => sav e = sav e₀)
    have hIs_card : T ≤ Is.card := hscard
    have hTs_lt : T * sav e₀ < ℓ := by
      have h1 : T * sav e₀ ≤ Is.card * sav e₀ := Nat.mul_le_mul_right _ hIs_card
      have h2 : Is.card * sav e₀ = ∑ e ∈ Is, sav e := by
        calc Is.card * sav e₀ = ∑ _e ∈ Is, sav e₀ := by simp
          _ = ∑ e ∈ Is, sav e := Finset.sum_congr rfl fun e he => (Finset.mem_filter.mp he).2.symm
      have h3' : ∑ e ∈ Is, sav e ≤ ∑ e ∈ I, sav e :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      omega
    refine ⟨ℓ, Finset.mem_range.mpr (by omega), sav e₀, Finset.mem_range.mpr (by omega),
      hspos, hTs_lt, ?_⟩
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hjle : j ≤ Is.card := by omega
    obtain ⟨J, hJIs, hJcard⟩ := Finset.exists_subset_card_eq hjle
    have hJsum : ∑ e ∈ J, (e.2 - e.1 - 1) = j * sav e₀ := by
      calc ∑ e ∈ J, (e.2 - e.1 - 1) = ∑ _e ∈ J, sav e₀ :=
            Finset.sum_congr rfl fun e he => (Finset.mem_filter.mp (hJIs he)).2
        _ = j * sav e₀ := by simp [hJcard]
    rw [← hJsum]
    exact indep_chords_cycleSet hC I hI_bounds hI_adj hIdisj J
      (hJIs.trans (Finset.filter_subset _ _))
  · right
    have hdistinct : 10 * L ≤ (I.image sav).card := by
      by_contra hlt
      have hle_sum : I.card ≤ ∑ s ∈ I.image sav, (I.filter (fun e => sav e = s)).card := by
        rw [Finset.sum_card_fiberwise_eq_card_filter]
        have : I.filter (fun e => sav e ∈ I.image sav) = I :=
          Finset.filter_true_of_mem fun e he => Finset.mem_image_of_mem sav he
        rw [this]
      have hlt_each : ∀ s ∈ I.image sav, (I.filter (fun e => sav e = s)).card ≤ T - 1 := by
        intro s hs
        by_contra hge
        exact hheavy ⟨s, hs, by omega⟩
      have hbound : I.card ≤ (I.image sav).card * T := by
        calc I.card ≤ ∑ s ∈ I.image sav, (I.filter (fun e => sav e = s)).card := hle_sum
          _ ≤ ∑ _s ∈ I.image sav, T := Finset.sum_le_sum fun s hs => by have := hlt_each s hs; omega
          _ = (I.image sav).card * T := by simp
      have hstrict : (I.image sav).card * T < 10 * L * T :=
        Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hlt) (by omega)
      omega
    obtain ⟨U, hUimg, hUcard⟩ := Finset.exists_subset_card_eq hdistinct
    have hU_sub : U ⊆ Finset.range (n + 1) := by
      intro u hu
      obtain ⟨e, heI, rfl⟩ := Finset.mem_image.mp (hUimg hu)
      have := hI_bounds e heI
      exact Finset.mem_range.mpr (by dsimp [sav]; omega)
    have hU_pos : ∀ u ∈ U, 0 < u := by
      intro u hu
      obtain ⟨e, heI, rfl⟩ := Finset.mem_image.mp (hUimg hu)
      have := hI_bounds e heI; dsimp [sav]; omega
    have hpick : ∀ u : ℕ, u ∈ U → ∃ e ∈ I, sav e = u := fun u hu =>
      Finset.mem_image.mp (hUimg hu)
    let f : ℕ → ℕ × ℕ := fun u =>
      if h : u ∈ U then (hpick u h).choose else (0, 0)
    have hf_mem : ∀ u (hu : u ∈ U), f u ∈ I ∧ sav (f u) = u := by
      intro u hu
      simp only [f, dif_pos hu]
      exact (hpick u hu).choose_spec
    have hf_inj : Set.InjOn f (U : Set ℕ) := by
      intro u₁ hu₁ u₂ hu₂ heq
      rw [← (hf_mem u₁ hu₁).2, ← (hf_mem u₂ hu₂).2, heq]
    have hU_sum_lt : U.sum id < ℓ := by
      have h1 : U.sum id = ∑ e ∈ U.image f, sav e := by
        rw [Finset.sum_image hf_inj]
        exact Finset.sum_congr rfl fun u hu => (hf_mem u hu).2.symm
      have h2 : U.image f ⊆ I := fun e he => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
        exact (hf_mem u hu).1
      calc U.sum id = ∑ e ∈ U.image f, sav e := h1
        _ ≤ ∑ e ∈ I, sav e := Finset.sum_le_sum_of_subset h2
        _ < ℓ := hI_sum_lt
    refine ⟨ℓ, Finset.mem_range.mpr (by omega),
      U, Finset.mem_powersetCard.mpr ⟨hU_sub, hUcard⟩, hU_pos, hU_sum_lt, ?_⟩
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨σ, hσ, rfl⟩ := hx
    simp only [subsetSums, Finset.mem_image, Finset.mem_powerset] at hσ
    obtain ⟨W, hWU, rfl⟩ := hσ
    let J := W.image f
    have hJI : J ⊆ I := fun e he => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
      exact (hf_mem u (hWU hu)).1
    have hJsum : ∑ e ∈ J, (e.2 - e.1 - 1) = W.sum id := by
      rw [Finset.sum_image (hf_inj.mono hWU)]
      exact Finset.sum_congr rfl fun u hu => (hf_mem u (hWU hu)).2
    rw [← hJsum]
    exact indep_chords_cycleSet hC I hI_bounds hI_adj hIdisj J hJI

-- Case 4b: vertex-disjoint crossing/nested matching across cut x -> difference fingerprint container
private lemma case4b_matching_fingerprint {n ℓ L x : ℕ} (hL : 1 ≤ L) (G : SimpleGraph (Fin n))
    (hC : HasCanonCycle G ℓ) (M : Finset (ℕ × ℕ))
    (hM_bounds : ∀ e ∈ M, 1 ≤ e.1 ∧ e.1 < x ∧ x < e.2 ∧ e.2 ≤ ℓ - 2)
    (hM_adj : ∀ e (he : e ∈ M),
      G.Adj ⟨e.1, by have := (hM_bounds e he).2.1; have := (hM_bounds e he).2.2.1; have := (hM_bounds e he).2.2.2; have := hC.1; have := hC.2.1; omega⟩
            ⟨e.2, by have := (hM_bounds e he).2.2.2; have := hC.1; have := hC.2.1; omega⟩)
    (hMdisj : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2)
    (hM_gt : (1000 * L ^ 2) * (1000 * L ^ 2) < M.card) :
    ∃ F ∈ (Finset.range (2 * n)).powerset.filter (fun S => S.card ≤ 60 * L),
      200 * L ^ 2 ≤ (diffSet F).card ∧ diffSet F ⊆ cycleSet G := by
  classical
  have hℓn := hC.2.1
  let S : ℕ := 1000 * L ^ 2
  let lefts : Finset ℕ := M.image Prod.fst
  have hfst_inj : Set.InjOn Prod.fst (M : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    by_contra hne
    exact (hMdisj p hp q hq hne).1 heq
  have hlefts_card : lefts.card = M.card := Finset.card_image_of_injOn hfst_inj
  let embA : Fin M.card ↪o ℕ :=
    (lefts.orderIsoOfFin hlefts_card).toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hpair_ex : ∀ i : Fin M.card, ∃ p ∈ M, p.1 = embA i := fun i =>
    Finset.mem_image.mp (lefts.orderIsoOfFin hlefts_card i).2
  let chordOf : Fin M.card → ℕ × ℕ := fun i => (hpair_ex i).choose
  have hchord_mem : ∀ i, chordOf i ∈ M := fun i => (hpair_ex i).choose_spec.1
  have hchord_fst : ∀ i, (chordOf i).1 = embA i := fun i => (hpair_ex i).choose_spec.2
  let bSeq : Fin M.card → ℕ := fun i => (chordOf i).2
  have hb_inj : Function.Injective bSeq := by
    intro i j hij
    by_contra hne
    have hne_c : chordOf i ≠ chordOf j := fun heq =>
      hne (embA.injective (by rw [← hchord_fst i, ← hchord_fst j, heq]))
    exact (hMdisj _ (hchord_mem i) _ (hchord_mem j) hne_c).2 hij
  obtain ⟨idx, hidx_mono, hmono | hanti⟩ := erdos_szekeres_fin bSeq hb_inj hM_gt
  · let Z : Finset ℕ := (Finset.univ : Finset (Fin (S + 1))).image
      (fun k => (chordOf (idx k)).1 + (chordOf (idx k)).2)
    have hZ_inj : Function.Injective (fun k : Fin (S + 1) =>
        (chordOf (idx k)).1 + (chordOf (idx k)).2) := by
      intro k₁ k₂ heq
      dsimp only at heq
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have ha : (chordOf (idx k₁)).1 < (chordOf (idx k₂)).1 := by
          rw [hchord_fst, hchord_fst]; exact embA.strictMono (hidx_mono hlt)
        have hb : (chordOf (idx k₁)).2 < (chordOf (idx k₂)).2 := hmono hlt
        omega
      · rfl
      · have ha : (chordOf (idx k₂)).1 < (chordOf (idx k₁)).1 := by
          rw [hchord_fst, hchord_fst]; exact embA.strictMono (hidx_mono hgt)
        have hb : (chordOf (idx k₂)).2 < (chordOf (idx k₁)).2 := hmono hgt
        omega
    have hZ_card : Z.card = S + 1 := by
      rw [Finset.card_image_of_injective _ hZ_inj, Finset.card_fin]
    have hZ_sub : Z ⊆ Finset.range (2 * n) := by
      intro z hz
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
      have hbd := hM_bounds _ (hchord_mem (idx k))
      exact Finset.mem_range.mpr (by omega)
    have hZ_diff : diffSet Z ⊆ cycleSet G := by
      intro d hd
      rw [mem_diffSet_iff] at hd
      obtain ⟨z₁, hz₁, z₂, hz₂, hlt, rfl⟩ := hd
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hz₁
      obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hz₂
      have hk12 : k₁ < k₂ := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
        · exact lt_irrefl _ hlt
        · have ha : (chordOf (idx k₂)).1 < (chordOf (idx k₁)).1 := by
            rw [hchord_fst, hchord_fst]; exact embA.strictMono (hidx_mono hgt)
          have hb : (chordOf (idx k₂)).2 < (chordOf (idx k₁)).2 := hmono hgt
          omega
      have ha : (chordOf (idx k₁)).1 < (chordOf (idx k₂)).1 := by
        rw [hchord_fst, hchord_fst]; exact embA.strictMono (hidx_mono hk12)
      have hb : (chordOf (idx k₁)).2 < (chordOf (idx k₂)).2 := hmono hk12
      have h1bd := hM_bounds _ (hchord_mem (idx k₁))
      have h2bd := hM_bounds _ (hchord_mem (idx k₂))
      exact crossing_chords_cycleSet hC
        ⟨ha, lt_trans h2bd.2.1 h1bd.2.2.1, hb, by omega⟩
        (hM_adj _ (hchord_mem (idx k₁))) (hM_adj _ (hchord_mem (idx k₂)))
    have hZ_ge : 10 * (10 * L) ^ 2 ≤ Z.card := by
      have hcalc : 10 * (10 * L) ^ 2 = S := by dsimp [S]; ring
      omega
    obtain ⟨F, hFZ, hFcard, hFdiff⟩ := greedy_diff_fingerprint (10 * L) (by omega) Z hZ_ge
    exact ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hFZ.trans hZ_sub), by omega⟩,
      by have hcalc : 2 * (10 * L) ^ 2 = 200 * L ^ 2 := (by ring); omega,
      (diffSet_mono hFZ).trans hZ_diff⟩
  · let Y : Finset ℕ := (Finset.univ : Finset (Fin (S + 1))).image
      (fun k => (chordOf (idx k)).2 - (chordOf (idx k)).1)
    have hY_inj : Function.Injective (fun k : Fin (S + 1) =>
        (chordOf (idx k)).2 - (chordOf (idx k)).1) := by
      intro k₁ k₂ heq
      dsimp only at heq
      have h1bd := hM_bounds _ (hchord_mem (idx k₁))
      have h2bd := hM_bounds _ (hchord_mem (idx k₂))
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have ha : (chordOf (idx k₁)).1 < (chordOf (idx k₂)).1 := by
          rw [hchord_fst, hchord_fst]; exact embA.strictMono (hidx_mono hlt)
        have hb : (chordOf (idx k₂)).2 < (chordOf (idx k₁)).2 := hanti hlt
        omega
      · rfl
      · have ha : (chordOf (idx k₂)).1 < (chordOf (idx k₁)).1 := by
          rw [hchord_fst, hchord_fst]; exact embA.strictMono (hidx_mono hgt)
        have hb : (chordOf (idx k₁)).2 < (chordOf (idx k₂)).2 := hanti hgt
        omega
    have hY_card : Y.card = S + 1 := by
      rw [Finset.card_image_of_injective _ hY_inj, Finset.card_fin]
    have hY_sub : Y ⊆ Finset.range (2 * n) := by
      intro y hy
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      have hbd := hM_bounds _ (hchord_mem (idx k))
      exact Finset.mem_range.mpr (by omega)
    have hY_diff : diffSet Y ⊆ cycleSet G := by
      intro d hd
      rw [mem_diffSet_iff] at hd
      obtain ⟨y₂, hy₂, y₁, hy₁, hlt, rfl⟩ := hd
      obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hy₂
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hy₁
      have h1bd := hM_bounds _ (hchord_mem (idx k₁))
      have h2bd := hM_bounds _ (hchord_mem (idx k₂))
      have hk12 : k₁ < k₂ := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
        · exact lt_irrefl _ hlt
        · have ha : (chordOf (idx k₂)).1 < (chordOf (idx k₁)).1 := by
            rw [hchord_fst, hchord_fst]; exact embA.strictMono (hidx_mono hgt)
          have hb : (chordOf (idx k₁)).2 < (chordOf (idx k₂)).2 := hanti hgt
          omega
      have ha : (chordOf (idx k₁)).1 < (chordOf (idx k₂)).1 := by
        rw [hchord_fst, hchord_fst]; exact embA.strictMono (hidx_mono hk12)
      have hb : (chordOf (idx k₂)).2 < (chordOf (idx k₁)).2 := hanti hk12
      exact nested_chords_cycleSet hC
        ⟨ha, lt_trans h2bd.2.1 h2bd.2.2.1, hb, by omega⟩
        (hM_adj _ (hchord_mem (idx k₁))) (hM_adj _ (hchord_mem (idx k₂)))
    have hY_ge : 10 * (10 * L) ^ 2 ≤ Y.card := by
      have hcalc : 10 * (10 * L) ^ 2 = S := by dsimp [S]; ring
      omega
    obtain ⟨F, hFY, hFcard, hFdiff⟩ := greedy_diff_fingerprint (10 * L) (by omega) Y hY_ge
    exact ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hFY.trans hY_sub), by omega⟩,
      by have hcalc : 2 * (10 * L) ^ 2 = 200 * L ^ 2 := (by ring); omega,
      (diffSet_mono hFY).trans hY_diff⟩

-- Count bound for sparse graphs containing a canonical cycle (𝒜₂)
private lemma card_sparse_canon_le {n K L E₀ : ℕ}
    (hn2 : 2 ≤ n) (hn_lt : n < 2 ^ L) (hE₀_le : E₀ ≤ n)
    (h2LE₀ : 2 * L * E₀ ≤ n / 4) (h4L : 2 * L + K + 4 ≤ n / 2)
    (𝒜₂ : Finset (Finset ℕ))
    (h𝒜₂ : ∀ A ∈ 𝒜₂, ∃ (ℓ : ℕ) (G : SimpleGraph (Fin n)),
      HasCanonCycle G ℓ ∧ cycleSet G = A ∧ edgeCount G ≤ ℓ + E₀) :
    𝒜₂.card ≤ 2 ^ (n - K - 3) := by
  classical
  let upper : Finset (Fin n × Fin n) := ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter
    (fun p => p.1.1 < p.2.1)
  let specs : Finset (ℕ × Finset (Fin n × Fin n)) :=
    Finset.range (n + 1) ×ˢ (upper.powerset.filter (fun E => E.card ≤ E₀))
  let mkGraph : ℕ × Finset (Fin n × Fin n) → SimpleGraph (Fin n) := fun ⟨ℓ, E⟩ =>
    { Adj := fun u v =>
        (u.1 < v.1 ∧ ((u.1 + 1 = v.1 ∧ v.1 < ℓ) ∨ (u.1 = 0 ∧ v.1 = ℓ - 1) ∨ (u, v) ∈ E)) ∨
        (v.1 < u.1 ∧ ((v.1 + 1 = u.1 ∧ u.1 < ℓ) ∨ (v.1 = 0 ∧ u.1 = ℓ - 1) ∨ (v, u) ∈ E))
      symm := ⟨fun _ _ h => Or.symm h⟩
      loopless := ⟨fun _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h⟩ }
  have hsub : 𝒜₂ ⊆ specs.image (fun s => cycleSet (mkGraph s)) := by
    intro A hA
    obtain ⟨ℓ, G, hC, rfl, hcard⟩ := h𝒜₂ A hA
    rw [edgeCount_eq] at hcard
    let allP := ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter
      (fun p : Fin n × Fin n => p.1.1 < p.2.1 ∧ G.Adj p.1 p.2)
    let canonP := ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter fun p : Fin n × Fin n =>
      (p.1.1 + 1 = p.2.1 ∧ p.2.1 < ℓ) ∨ (p.1.1 = 0 ∧ p.2.1 = ℓ - 1)
    let E := allP \ canonP
    have hcanon_ge : ℓ ≤ canonP.card := by
      let enc : Fin ℓ → Fin n × Fin n := fun i =>
        if hi : i.1 + 1 < ℓ then (⟨i.1, by have := hC.2.1; omega⟩, ⟨i.1 + 1, by have := hC.2.1; omega⟩)
        else (⟨0, by have := hC.1; have := hC.2.1; omega⟩, ⟨ℓ - 1, by have := hC.1; have := hC.2.1; omega⟩)
      have hinj : Function.Injective enc := by
        intro i j heq
        have h3 := hC.1
        by_cases hi : i.1 + 1 < ℓ <;> by_cases hj : j.1 + 1 < ℓ
        · simp only [enc, dif_pos hi, dif_pos hj, Prod.mk.injEq, Fin.mk.injEq] at heq
          exact Fin.ext heq.1
        · simp only [enc, dif_pos hi, dif_neg hj, Prod.mk.injEq, Fin.mk.injEq] at heq; omega
        · simp only [enc, dif_neg hi, dif_pos hj, Prod.mk.injEq, Fin.mk.injEq] at heq; omega
        · exact Fin.ext (by omega)
      have hsub_c : Finset.univ.image enc ⊆ canonP := by
        intro p hp
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        simp only [canonP, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        by_cases hi : i.1 + 1 < ℓ
        · simp only [enc, dif_pos hi]; left; exact ⟨trivial, hi⟩
        · simp only [enc, dif_neg hi]; right; exact ⟨trivial, trivial⟩
      calc ℓ = (Finset.univ : Finset (Fin ℓ)).card := (Finset.card_fin ℓ).symm
        _ = (Finset.univ.image enc).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ canonP.card := Finset.card_le_card hsub_c
    have hE_card : E.card ≤ E₀ := by
      have hsub_ca := edgePairs_canon_sub hC
      have hdiff : E.card = allP.card - canonP.card := Finset.card_sdiff_of_subset hsub_ca
      have hcard' : allP.card ≤ ℓ + E₀ := hcard
      omega
    have hE_sub : E ⊆ upper := fun p hp => by
      have hp1 := (Finset.mem_sdiff.mp hp).1
      simp only [allP, upper, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp1 ⊢
      exact hp1.1
    have hGeq : mkGraph (ℓ, E) = G := by
      ext u v
      have h3 := hC.1
      have hℓn := hC.2.1
      constructor
      · rintro (⟨_, h1 | h2 | h3'⟩ | ⟨_, h1 | h2 | h3'⟩)
        · have hf : v = ⟨u.1 + 1, by omega⟩ := Fin.ext h1.1.symm
          rw [hf]; exact hC.2.2.1 u.1 (by omega) u.2 (by omega)
        · have hf1 : u = ⟨0, by omega⟩ := Fin.ext h2.1
          have hf2 : v = ⟨ℓ - 1, by omega⟩ := Fin.ext h2.2
          rw [hf1, hf2]; exact (hC.2.2.2 (by omega) (by omega)).symm
        · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h3').1).2.2
        · have hf : u = ⟨v.1 + 1, by omega⟩ := Fin.ext h1.1.symm
          rw [hf]; exact (hC.2.2.1 v.1 (by omega) v.2 (by omega)).symm
        · have hf1 : v = ⟨0, by omega⟩ := Fin.ext h2.1
          have hf2 : u = ⟨ℓ - 1, by omega⟩ := Fin.ext h2.2
          rw [hf1, hf2]; exact hC.2.2.2 (by omega) (by omega)
        · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h3').1).2.2.symm
      · intro hadj
        rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with huv | hvu
        · left; refine ⟨huv, ?_⟩
          by_cases hc : (u.1 + 1 = v.1 ∧ v.1 < ℓ) ∨ (u.1 = 0 ∧ v.1 = ℓ - 1)
          · rcases hc with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)
          · right; right
            exact Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, huv, hadj⟩,
                fun hmem => hc (Finset.mem_filter.mp hmem).2⟩
        · right; refine ⟨hvu, ?_⟩
          by_cases hc : (v.1 + 1 = u.1 ∧ u.1 < ℓ) ∨ (v.1 = 0 ∧ u.1 = ℓ - 1)
          · rcases hc with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)
          · right; right
            exact Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hvu, hadj.symm⟩,
                fun hmem => hc (Finset.mem_filter.mp hmem).2⟩
    exact Finset.mem_image.mpr ⟨(ℓ, E),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := hC.2.1; omega),
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE_sub, hE_card⟩⟩,
      by rw [hGeq]⟩
  have hupper_pos : 1 ≤ upper.card :=
    Finset.card_pos.mpr ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [upper]⟩
  have hupper_le : upper.card ≤ n ^ 2 := by
    calc upper.card ≤ ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).card := Finset.card_filter_le _ _
      _ = n ^ 2 := by simp [sq]
  have hspecs_card : specs.card ≤ (n + 1) * ((E₀ + 1) * (n ^ 2) ^ E₀) := by
    rw [Finset.card_product, Finset.card_range]
    refine Nat.mul_le_mul_left _ ?_
    exact (card_subsets_card_le upper E₀ hupper_pos).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hupper_le E₀))
  have hpow_bound : (n + 1) * ((E₀ + 1) * (n ^ 2) ^ E₀) ≤ 2 ^ (n - K - 3) := by
    have hn1 : n + 1 ≤ 2 ^ L := by omega
    have hE₀1 : E₀ + 1 ≤ 2 ^ L := by omega
    have hn2' : (n ^ 2) ^ E₀ ≤ 2 ^ (2 * L * E₀) := by
      calc (n ^ 2) ^ E₀ ≤ ((2 ^ L) ^ 2) ^ E₀ :=
            Nat.pow_le_pow_left (Nat.pow_le_pow_left (le_of_lt hn_lt) 2) E₀
        _ = 2 ^ (2 * L * E₀) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    calc (n + 1) * ((E₀ + 1) * (n ^ 2) ^ E₀)
        ≤ 2 ^ L * (2 ^ L * 2 ^ (2 * L * E₀)) :=
          Nat.mul_le_mul hn1 (Nat.mul_le_mul hE₀1 hn2')
      _ = 2 ^ (L + L + 2 * L * E₀) := by rw [← pow_add, ← pow_add, add_assoc]
      _ ≤ 2 ^ (n - K - 3) := Nat.pow_le_pow_right (by omega) (by omega)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hspecs_card.trans hpow_bound))

-- Bound non-inner extra edges in Case 4
private lemma non_inner_extra_le {n ℓ D : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hC : HasCanonCycle G ℓ)
    (hdeg_lt : ∀ v : Fin n, cycleDeg G ℓ v < D) :
    let allPairs := ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter
      (fun p => p.1.1 < p.2.1 ∧ G.Adj p.1 p.2)
    let canonPairs := ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter fun p =>
      (p.1.1 + 1 = p.2.1 ∧ p.2.1 < ℓ) ∨ (p.1.1 = 0 ∧ p.2.1 = ℓ - 1)
    let extraPairs := allPairs \ canonPairs
    let innerPairs := extraPairs.filter (fun p => 1 ≤ p.1.1 ∧ p.2.1 ≤ ℓ - 2)
    (extraPairs \ innerPairs).card ≤ (n - ℓ + 2) * (D + (n - ℓ)) := by
  classical
  intro allPairs canonPairs extraPairs innerPairs
  have h3 := hC.1
  have hℓn := hC.2.1
  let badV : Finset (Fin n) := Finset.univ.filter (fun v => v.1 = 0 ∨ v.1 = ℓ - 1 ∨ ℓ ≤ v.1)
  have hbadV_card : badV.card ≤ n - ℓ + 2 := by
    have hsub : badV ⊆ ({⟨0, by omega⟩, ⟨ℓ - 1, by omega⟩} : Finset (Fin n)) ∪
        (Finset.univ.filter (fun v : Fin n => ℓ ≤ v.1)) := by
      intro v hv
      simp only [badV, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rcases hv with h0 | h1 | h2
      · left; left; exact Fin.ext h0
      · left; right; exact Fin.ext h1
      · right; exact h2
    have hge_card : (Finset.univ.filter (fun v : Fin n => ℓ ≤ v.1)).card ≤ n - ℓ := by
      have hsub2 : Finset.univ.filter (fun v : Fin n => ℓ ≤ v.1) ⊆
          (Finset.Ico ℓ n).image (fun i => if hi : i < n then ⟨i, hi⟩ else ⟨0, by omega⟩) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [Finset.mem_image, Finset.mem_Ico]
        exact ⟨v.1, ⟨hv, v.2⟩, by rw [dif_pos v.2]⟩
      calc (Finset.univ.filter (fun v : Fin n => ℓ ≤ v.1)).card
          ≤ ((Finset.Ico ℓ n).image _).card := Finset.card_le_card hsub2
        _ ≤ (Finset.Ico ℓ n).card := Finset.card_image_le
        _ = n - ℓ := by simp
    calc badV.card ≤ ({⟨0, by omega⟩, ⟨ℓ - 1, by omega⟩} : Finset (Fin n)).card +
          (Finset.univ.filter (fun v : Fin n => ℓ ≤ v.1)).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ ≤ 2 + (n - ℓ) := Nat.add_le_add Finset.card_le_two hge_card
      _ = n - ℓ + 2 := by omega
  have hinc_le : ∀ v : Fin n, (allPairs.filter (fun p => p.1 = v ∨ p.2 = v)).card ≤ D + (n - ℓ) := by
    intro v
    let nbrs := Finset.univ.filter (fun u : Fin n => G.Adj v u)
    have hbij : (allPairs.filter (fun p => p.1 = v ∨ p.2 = v)).card ≤ nbrs.card := by
      refine Finset.card_le_card_of_injOn (fun p => if p.1 = v then p.2 else p.1) ?_ ?_
      · intro p hp
        simp only [allPairs, nbrs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and] at hp ⊢
        rcases hp.2 with rfl | rfl
        · rw [if_pos rfl]; exact hp.1.2
        · rw [if_neg (fun h => by rw [h] at hp; exact lt_irrefl _ hp.1.1)]; exact hp.1.2.symm
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [allPairs, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and] at hp₁ hp₂
        by_cases h1 : p₁.1 = v <;> by_cases h2 : p₂.1 = v
        · simp only [if_pos h1, if_pos h2] at heq
          exact Prod.ext (h1.trans h2.symm) heq
        · have hp₂2 : p₂.2 = v := hp₂.2.resolve_left h2
          simp only [if_pos h1, if_neg h2] at heq
          have : p₂.1.1 < v.1 := hp₂2 ▸ hp₂.1.1
          have : v.1 < p₁.2.1 := h1 ▸ hp₁.1.1
          rw [heq] at *; omega
        · have hp₁2 : p₁.2 = v := hp₁.2.resolve_left h1
          simp only [if_neg h1, if_pos h2] at heq
          have : p₁.1.1 < v.1 := hp₁2 ▸ hp₁.1.1
          have : v.1 < p₂.2.1 := h2 ▸ hp₂.1.1
          rw [← heq] at *; omega
        · have hp₁2 : p₁.2 = v := hp₁.2.resolve_left h1
          have hp₂2 : p₂.2 = v := hp₂.2.resolve_left h2
          simp only [if_neg h1, if_neg h2] at heq
          exact Prod.ext heq (hp₁2.trans hp₂2.symm)
    have hnbr_split : nbrs.card =
        (nbrs.filter (fun u => u.1 < ℓ)).card + (nbrs.filter (fun u => ℓ ≤ u.1)).card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := nbrs) (fun u : Fin n => u.1 < ℓ)
      have hnot : (nbrs.filter (fun u => ¬ u.1 < ℓ)) = nbrs.filter (fun u => ℓ ≤ u.1) := by
        ext u; simp [not_lt]
      rw [hnot] at h1; exact h1.symm
    have hlt_le : (nbrs.filter (fun u => u.1 < ℓ)).card < D := by
      have hle : (nbrs.filter (fun u => u.1 < ℓ)).card ≤
          ((Finset.range ℓ).filter (fun i => ∃ hi : i < n, G.Adj v ⟨i, hi⟩)).card := by
        refine Finset.card_le_card_of_injOn Fin.val ?_ (fun a _ b _ h => Fin.ext h)
        intro u hu
        simp only [nbrs, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range] at hu ⊢
        exact ⟨hu.2, u.2, hu.1⟩
      have hdv := hdeg_lt v
      rw [cycleDeg_eq] at hdv
      exact lt_of_le_of_lt hle hdv
    have hge_le : (nbrs.filter (fun u => ℓ ≤ u.1)).card ≤ n - ℓ := by
      have hsub : nbrs.filter (fun u => ℓ ≤ u.1) ⊆
          (Finset.Ico ℓ n).image (fun i => if hi : i < n then ⟨i, hi⟩ else ⟨0, by omega⟩) := by
        intro u hu
        simp only [Finset.mem_filter] at hu
        simp only [Finset.mem_image, Finset.mem_Ico]
        exact ⟨u.1, ⟨hu.2, u.2⟩, by rw [dif_pos u.2]⟩
      calc (nbrs.filter (fun u => ℓ ≤ u.1)).card
          ≤ ((Finset.Ico ℓ n).image _).card := Finset.card_le_card hsub
        _ ≤ (Finset.Ico ℓ n).card := Finset.card_image_le
        _ = n - ℓ := by simp
    omega
  have hcov : extraPairs \ innerPairs ⊆
      badV.biUnion (fun v => allPairs.filter (fun p => p.1 = v ∨ p.2 = v)) := by
    intro p hp
    simp only [innerPairs, extraPairs, Finset.mem_sdiff, Finset.mem_filter] at hp
    have hp_all : p ∈ allPairs := hp.1.1
    have hfail : ¬ (1 ≤ p.1.1 ∧ p.2.1 ≤ ℓ - 2) := fun h => hp.2 ⟨hp.1, h⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, badV, Finset.mem_univ, true_and]
    by_cases h0 : p.1.1 = 0
    · exact ⟨p.1, Or.inl h0, hp_all, Or.inl rfl⟩
    · by_cases h1 : p.2.1 = ℓ - 1
      · exact ⟨p.2, Or.inr (Or.inl h1), hp_all, Or.inr rfl⟩
      · exact ⟨p.2, Or.inr (Or.inr (by omega)), hp_all, Or.inr rfl⟩
  calc (extraPairs \ innerPairs).card
      ≤ (badV.biUnion (fun v => allPairs.filter (fun p => p.1 = v ∨ p.2 = v))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ v ∈ badV, (allPairs.filter (fun p => p.1 = v ∨ p.2 = v)).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ badV, (D + (n - ℓ)) := Finset.sum_le_sum fun v _ => hinc_le v
    _ = badV.card * (D + (n - ℓ)) := by simp
    _ ≤ (n - ℓ + 2) * (D + (n - ℓ)) := Nat.mul_le_mul_right _ hbadV_card

-- Full Case 4 classification: low degree on canonical cycle + many edges -> 𝒜₃ ∪ 𝒜₄ ∪ 𝒜₅
private lemma case4_classify {n ℓ K L : ℕ}
    (hL_big : 100000 ≤ L) (hK_le_L : K ≤ L) (hL12_le_n : L ^ 12 ≤ n)
    (hℓ_gt : n - K - 4 < ℓ) (G : SimpleGraph (Fin n)) (hC : HasCanonCycle G ℓ)
    (hE_gt : ℓ + n / (8 * L) < edgeCount G)
    (hdeg_lt : ∀ v : Fin n, cycleDeg G ℓ v < 1000 * L ^ 2) :
    let T := 10 * L + K
    (∃ ℓ' ∈ Finset.range (n + 1), ∃ s ∈ Finset.range (n + 1),
      0 < s ∧ T * s < ℓ' ∧ ((Finset.range (T + 1)).image (fun j => ℓ' - j * s)) ⊆ cycleSet G) ∨
    (∃ ℓ' ∈ Finset.range (n + 1),
      ∃ U ∈ (Finset.range (n + 1)).powersetCard (10 * L),
        (∀ u ∈ U, 0 < u) ∧ U.sum id < ℓ' ∧
        ((subsetSums U).image (fun σ => ℓ' - σ)) ⊆ cycleSet G) ∨
    (∃ F ∈ (Finset.range (2 * n)).powerset.filter (fun S => S.card ≤ 60 * L),
      200 * L ^ 2 ≤ (diffSet F).card ∧ diffSet F ⊆ cycleSet G) := by
  classical
  rw [edgeCount_eq] at hE_gt
  intro T
  let D : ℕ := 1000 * L ^ 2
  let E₀ : ℕ := n / (8 * L)
  let m : ℕ := 10 * L * T
  let S : ℕ := 1000 * L ^ 2
  have h3 := hC.1
  have hℓn := hC.2.1
  let allPairs := ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter
    (fun p : Fin n × Fin n => p.1.1 < p.2.1 ∧ G.Adj p.1 p.2)
  let canonPairs := ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter fun p : Fin n × Fin n =>
    (p.1.1 + 1 = p.2.1 ∧ p.2.1 < ℓ) ∨ (p.1.1 = 0 ∧ p.2.1 = ℓ - 1)
  have hcanon_card : canonPairs.card ≤ ℓ := by
    let enc : ℕ → Fin n × Fin n := fun i =>
      if hi : i + 1 < ℓ then (⟨i, by omega⟩, ⟨i + 1, by omega⟩)
      else (⟨0, by omega⟩, ⟨ℓ - 1, by omega⟩)
    have hsub : canonPairs ⊆ (Finset.range ℓ).image enc := by
      intro p hp
      simp only [canonPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_image, Finset.mem_range]
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨p.1.1, by omega, ?_⟩
        simp only [enc, dif_pos (show p.1.1 + 1 < ℓ by omega)]
        exact Prod.ext rfl (Fin.ext h1)
      · refine ⟨ℓ - 1, by omega, ?_⟩
        simp only [enc, dif_neg (show ¬ (ℓ - 1 + 1 < ℓ) by omega)]
        exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)
    calc canonPairs.card ≤ ((Finset.range ℓ).image enc).card := Finset.card_le_card hsub
      _ ≤ (Finset.range ℓ).card := Finset.card_image_le
      _ = ℓ := Finset.card_range ℓ
  let extraPairs := allPairs \ canonPairs
  have hextra_gt : E₀ < extraPairs.card := by
    have hsub := edgePairs_canon_sub hC
    have hdiff : extraPairs.card = allPairs.card - canonPairs.card :=
      Finset.card_sdiff_of_subset hsub
    have hE_gt' : ℓ + E₀ < allPairs.card := hE_gt
    omega
  let innerPairs := extraPairs.filter (fun p => 1 ≤ p.1.1 ∧ p.2.1 ≤ ℓ - 2)
  have hnon_inner : (extraPairs \ innerPairs).card ≤ (n - ℓ + 2) * (D + (n - ℓ)) :=
    non_inner_extra_le G hC hdeg_lt
  let E : Finset (ℕ × ℕ) := innerPairs.image (fun p => (p.1.1, p.2.1))
  have hE_card_eq : E.card = innerPairs.card := by
    refine Finset.card_image_of_injective _ ?_
    intro p₁ p₂ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hE_bounds : ∀ e ∈ E, 1 ≤ e.1 ∧ e.1 + 2 ≤ e.2 ∧ e.2 ≤ ℓ - 2 := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    simp only [innerPairs, extraPairs, allPairs, canonPairs, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_product, Finset.mem_univ, true_and] at hp
    refine ⟨hp.2.1, ?_, hp.2.2⟩
    by_contra hlt
    have heq : p.1.1 + 1 = p.2.1 := by omega
    exact hp.1.2 (Or.inl ⟨heq, by omega⟩)
  have hE_adj : ∀ e (he : e ∈ E),
      G.Adj ⟨e.1, by have := (hE_bounds e he).2.1; have := (hE_bounds e he).2.2; omega⟩
            ⟨e.2, by have := (hE_bounds e he).2.2; omega⟩ := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    simp only [innerPairs, extraPairs, allPairs, Finset.mem_filter, Finset.mem_sdiff] at hp
    exact hp.1.1.2.2
  have hE_card_lo : E₀ - (K + 6) * (D + K + 4) ≤ E.card := by
    have hsub : innerPairs ⊆ extraPairs := Finset.filter_subset _ _
    have hsum : (extraPairs \ innerPairs).card + innerPairs.card = extraPairs.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    have hnl : n - ℓ ≤ K + 4 := by omega
    have hmul : (n - ℓ + 2) * (D + (n - ℓ)) ≤ (K + 6) * (D + K + 4) := by nlinarith
    omega
  rcases interval_piercing_or_disjoint m E (fun e he => by have := hE_bounds e he; omega) with
    ⟨I, hIE, hIcard, hIdisj⟩ | ⟨P, hPcard, hPpierce⟩
  · rcases case4a_chords (by omega) (by dsimp [T]; omega) G hC I hIcard
        (fun e he => hE_bounds e (hIE he)) (fun e he => hE_adj e (hIE he)) hIdisj with h3' | h4'
    · exact Or.inl h3'
    · exact Or.inr (Or.inl h4')
  · right; right
    have hE_big : 64 * m * D * (S * S + 1) ≤ E.card := by
      have hm_le : m ≤ 110 * L ^ 2 := by dsimp [m, T]; nlinarith
      have hterm1 : (K + 6) * (D + K + 4) ≤ 3000 * L ^ 3 := by dsimp [D]; nlinarith
      have hterm2 : 64 * m * D * (S * S + 1) ≤ 2 * 10 ^ 13 * L ^ 8 := by
        have hSS : S * S + 1 ≤ 2 * 10 ^ 6 * L ^ 4 := by dsimp [S]; nlinarith
        have hmD : m * D ≤ 110000 * L ^ 4 := by
          calc m * D ≤ (110 * L ^ 2) * (1000 * L ^ 2) := Nat.mul_le_mul hm_le le_rfl
            _ = 110000 * L ^ 4 := by ring
        calc 64 * m * D * (S * S + 1) = 64 * (m * D) * (S * S + 1) := by ring
          _ ≤ 64 * (110000 * L ^ 4) * (2 * 10 ^ 6 * L ^ 4) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 64 hmD) hSS
          _ = 1408 * 10 ^ 10 * L ^ 8 := by ring
          _ ≤ 2 * 10 ^ 13 * L ^ 8 := Nat.mul_le_mul_right _ (by norm_num)
      have h8L_bound : 8 * L * (2 * 10 ^ 13 * L ^ 8 + 3000 * L ^ 3 + 1) ≤ n := by
        have h1 : 8 * L * (2 * 10 ^ 13 * L ^ 8 + 3000 * L ^ 3 + 1) ≤ L ^ 12 := by
          have hL3 : 100000 ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left hL_big 3
          have hnum : 8 * (2 * 10 ^ 13 + 3001) ≤ 100000 ^ 3 := by norm_num
          have hL38 : L ^ 3 ≤ L ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
          have hL18 : 1 ≤ L ^ 8 := Nat.one_le_pow _ _ (by omega)
          have hinner : 2 * 10 ^ 13 * L ^ 8 + 3000 * L ^ 3 + 1 ≤ (2 * 10 ^ 13 + 3001) * L ^ 8 := by
            calc 2 * 10 ^ 13 * L ^ 8 + 3000 * L ^ 3 + 1
                ≤ 2 * 10 ^ 13 * L ^ 8 + 3000 * L ^ 8 + L ^ 8 := by omega
              _ = (2 * 10 ^ 13 + 3001) * L ^ 8 := by ring
          calc 8 * L * (2 * 10 ^ 13 * L ^ 8 + 3000 * L ^ 3 + 1)
              ≤ 8 * L * ((2 * 10 ^ 13 + 3001) * L ^ 8) := Nat.mul_le_mul_left _ hinner
            _ = (8 * (2 * 10 ^ 13 + 3001)) * (L * L ^ 8) := by ring
            _ ≤ L ^ 3 * (L * L ^ 8) := Nat.mul_le_mul_right _ (hnum.trans hL3)
            _ = L ^ 12 := by ring
        exact h1.trans hL12_le_n
      have hE₀_ge : 2 * 10 ^ 13 * L ^ 8 + 3000 * L ^ 3 + 1 ≤ E₀ :=
        (Nat.le_div_iff_mul_le (by omega : 0 < 8 * L)).mpr (by rw [mul_comm]; exact h8L_bound)
      omega
    have hP_ne : P.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      have hmpos : 0 < m := by dsimp [m, T]; positivity
      have hDpos : 0 < D := by dsimp [D]; positivity
      have hEpos : 0 < 64 * m * D * (S * S + 1) := by positivity
      have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, he⟩ := hEne
      obtain ⟨x, hx, _⟩ := hPpierce e he
      simp at hx
    obtain ⟨x, _, hxmax⟩ := Finset.exists_max_image P
      (fun x => (E.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).card) hP_ne
    have hx_card : E.card ≤ m * (E.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).card := by
      have hsub : E ⊆ P.biUnion (fun y => E.filter (fun p => p.1 ≤ y ∧ y ≤ p.2)) := by
        intro p hp
        obtain ⟨y, hyP, h1, h2⟩ := hPpierce p hp
        exact Finset.mem_biUnion.mpr ⟨y, hyP, Finset.mem_filter.mpr ⟨hp, h1, h2⟩⟩
      calc E.card
          ≤ (P.biUnion (fun y => E.filter (fun p => p.1 ≤ y ∧ y ≤ p.2))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ y ∈ P, (E.filter (fun p => p.1 ≤ y ∧ y ≤ p.2)).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ P, (E.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).card := Finset.sum_le_sum hxmax
        _ = P.card * (E.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).card := by simp
        _ ≤ m * (E.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).card :=
            Nat.mul_le_mul_right _ (le_of_lt hPcard)
    have hE_deg1 : ∀ a : ℕ, (E.filter (fun p => p.1 = a)).card ≤ D := by
      intro a
      by_cases ha : a < n
      · have hle : (E.filter (fun p => p.1 = a)).card ≤
            ((Finset.range ℓ).filter (fun b => ∃ hb : b < n, G.Adj ⟨a, ha⟩ ⟨b, hb⟩)).card := by
          refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
          · intro p hp
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp ⊢
            have hb := hE_bounds p hp.1
            refine ⟨by omega, by omega, ?_⟩
            have hadj := hE_adj p hp.1
            have hfa : (⟨a, ha⟩ : Fin n) = ⟨p.1, by omega⟩ := Fin.ext hp.2.symm
            rw [hfa]; exact hadj
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
            exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
        have hda := hdeg_lt ⟨a, ha⟩
        rw [cycleDeg_eq] at hda
        exact le_of_lt (lt_of_le_of_lt hle hda)
      · have hemp : E.filter (fun p => p.1 = a) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p hp heq
          have hb := hE_bounds p hp; omega
        simp [hemp]
    have hE_deg2 : ∀ b : ℕ, (E.filter (fun p => p.2 = b)).card ≤ D := by
      intro b
      by_cases hb : b < n
      · have hle : (E.filter (fun p => p.2 = b)).card ≤
            ((Finset.range ℓ).filter (fun a => ∃ ha : a < n, G.Adj ⟨b, hb⟩ ⟨a, ha⟩)).card := by
          refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
          · intro p hp
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp ⊢
            have hbd := hE_bounds p hp.1
            refine ⟨by omega, by omega, ?_⟩
            have hadj := (hE_adj p hp.1).symm
            have hfb : (⟨b, hb⟩ : Fin n) = ⟨p.2, by omega⟩ := Fin.ext hp.2.symm
            rw [hfb]; exact hadj
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
            exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
        have hdb := hdeg_lt ⟨b, hb⟩
        rw [cycleDeg_eq] at hdb
        exact le_of_lt (lt_of_le_of_lt hle hdb)
      · have hemp : E.filter (fun p => p.2 = b) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p hp heq
          have hbd := hE_bounds p hp; omega
        simp [hemp]
    let E_x := E.filter (fun p => p.1 < x ∧ x < p.2)
    have hEx_card : 2 * D * (S * S + 1) ≤ E_x.card := by
      have hsub : E.filter (fun p => p.1 ≤ x ∧ x ≤ p.2) ⊆
          E_x ∪ E.filter (fun p => p.1 = x) ∪ E.filter (fun p => p.2 = x) := by
        intro p hp
        simp only [E_x, Finset.mem_union, Finset.mem_filter] at hp ⊢
        rcases eq_or_lt_of_le hp.2.1 with h1 | h1
        · left; right; exact ⟨hp.1, h1⟩
        · rcases eq_or_lt_of_le hp.2.2 with h2 | h2
          · right; exact ⟨hp.1, h2.symm⟩
          · left; left; exact ⟨hp.1, h1, h2⟩
      have hle : (E.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).card ≤ E_x.card + 2 * D := by
        calc (E.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).card
            ≤ (E_x ∪ E.filter (fun p => p.1 = x) ∪ E.filter (fun p => p.2 = x)).card :=
              Finset.card_le_card hsub
          _ ≤ (E_x ∪ E.filter (fun p => p.1 = x)).card + (E.filter (fun p => p.2 = x)).card :=
              Finset.card_union_le _ _
          _ ≤ E_x.card + (E.filter (fun p => p.1 = x)).card + (E.filter (fun p => p.2 = x)).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ E_x.card + D + D := by have := hE_deg1 x; have := hE_deg2 x; omega
          _ = E_x.card + 2 * D := by ring
      have hmpos : 0 < m := by dsimp [m, T]; positivity
      have h1 : 64 * D * (S * S + 1) ≤ E_x.card + 2 * D := by
        have : m * (64 * D * (S * S + 1)) ≤ m * (E_x.card + 2 * D) := by
          calc m * (64 * D * (S * S + 1)) = 64 * m * D * (S * S + 1) := by ring
            _ ≤ E.card := hE_big
            _ ≤ m * (E.filter (fun p => p.1 ≤ x ∧ x ≤ p.2)).card := hx_card
            _ ≤ m * (E_x.card + 2 * D) := Nat.mul_le_mul_left m hle
        exact Nat.le_of_mul_le_mul_left this hmpos
      have hSS : 1 ≤ S * S + 1 := by omega
      nlinarith
    have hEx_deg1 : ∀ a, (E_x.filter (fun p => p.1 = a)).card ≤ D := fun a =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hE_deg1 a)
    have hEx_deg2 : ∀ b, (E_x.filter (fun p => p.2 = b)).card ≤ D := fun b =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hE_deg2 b)
    have hD1 : 1 ≤ D := by dsimp [D]; have : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ (by omega); omega
    obtain ⟨M, hME_x, hMdisj, hMcard⟩ := greedy_matching D hD1 E_x hEx_deg1 hEx_deg2
    have hM_gt : (1000 * L ^ 2) * (1000 * L ^ 2) < M.card := by
      have hDpos : 0 < 2 * D := by dsimp [D]; positivity
      have h1 : 2 * D * (S * S + 1) ≤ 2 * D * M.card := le_trans hEx_card hMcard
      have h2 := Nat.le_of_mul_le_mul_left h1 hDpos
      dsimp [S] at h2; omega
    exact case4b_matching_fingerprint (by omega) G hC M
      (fun e he => by
        have hx' := Finset.mem_filter.mp (hME_x he)
        have hbd := hE_bounds e hx'.1
        exact ⟨hbd.1, hx'.2.1, hx'.2.2, hbd.2.2⟩)
      (fun e he => hE_adj e (Finset.mem_filter.mp (hME_x he)).1)
      hMdisj hM_gt

/- ============================================================================
   SECTION 7: Main Bound f(n) * 2^K ≤ 2^n and Tendsto to 0
   ============================================================================ -/

private lemma eventually_numCycleSets_mul_pow_le (K : ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → numCycleSets n * 2 ^ K ≤ 2 ^ n := by
  classical
  let M₀ : ℕ := max 1000 (K + 20)
  refine ⟨2 ^ (100 * M₀), fun n hn => ?_⟩
  let L : ℕ := Nat.log 2 n + 1
  have hL_ge : 100 * M₀ + 1 ≤ L := by
    have hlog := Nat.le_log_of_pow_le (by omega : 1 < 2) hn
    omega
  have hL_big : 100000 ≤ L := by omega
  have hK_le_L : K ≤ L := by omega
  have hn_lt : n < 2 ^ L := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
  have hn_ge_pow : 2 ^ (L - 1) ≤ n := Nat.pow_log_le_self 2 (by
    have : 1 ≤ 2 ^ (100 * M₀) := Nat.one_le_pow _ _ (by omega)
    omega)
  have hL12_le_n : L ^ 12 ≤ n := by
    have h1' : (L - 2) ^ 12 ≤ 2 ^ (L - 2) := pow_twelve_le_two_pow (L - 2) (by omega)
    have h2' : L ^ 12 ≤ (L - 2) ^ 12 * 2 := by
      have h3 : (1000 * L) ^ 12 ≤ (1001 * (L - 2)) ^ 12 := Nat.pow_le_pow_left (by omega) 12
      have h4 : (1001 : ℕ) ^ 12 ≤ 2 * 1000 ^ 12 := by norm_num
      have h5 : 1000 ^ 12 * L ^ 12 ≤ 1000 ^ 12 * ((L - 2) ^ 12 * 2) := by
        calc 1000 ^ 12 * L ^ 12 = (1000 * L) ^ 12 := by ring
          _ ≤ (1001 * (L - 2)) ^ 12 := h3
          _ = 1001 ^ 12 * (L - 2) ^ 12 := by ring
          _ ≤ (2 * 1000 ^ 12) * (L - 2) ^ 12 := Nat.mul_le_mul_right _ h4
          _ = 1000 ^ 12 * ((L - 2) ^ 12 * 2) := by ring
      exact Nat.le_of_mul_le_mul_left h5 (by positivity)
    have hpow2 : 2 ^ (L - 2) * 2 = 2 ^ (L - 1) := by
      rw [← pow_succ]; congr 1; omega
    calc L ^ 12 ≤ (L - 2) ^ 12 * 2 := h2'
      _ ≤ 2 ^ (L - 2) * 2 := Nat.mul_le_mul_right 2 h1'
      _ = 2 ^ (L - 1) := hpow2
      _ ≤ n := hn_ge_pow
  have hL3_le_n : L ^ 3 ≤ n :=
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 12)).trans hL12_le_n
  have h1000L2_le_n : 1000 * L ^ 2 ≤ n :=
    (by nlinarith : 1000 * L ^ 2 ≤ L ^ 3).trans hL3_le_n
  let E₀ : ℕ := n / (8 * L)
  let T : ℕ := 10 * L + K
  let 𝒜 : Finset (Finset ℕ) := (Finset.univ : Finset (SimpleGraph (Fin n))).image cycleSet
  have hnum_eq : numCycleSets n = 𝒜.card := rfl
  have h𝒜_sub : ∀ A ∈ 𝒜, A ⊆ Finset.Icc 3 n := by
    intro A hA
    obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp hA
    exact Finset.filter_subset _ _
  let 𝒜₁ := 𝒜.filter (fun A => A ⊆ Finset.Icc 3 (n - K - 4))
  let 𝒜₂ := 𝒜.filter (fun A => ∃ (ℓ : ℕ) (G : SimpleGraph (Fin n)),
    HasCanonCycle G ℓ ∧ cycleSet G = A ∧ edgeCount G ≤ ℓ + E₀)
  let 𝒜₃ := 𝒜.filter (fun A => ∃ ℓ ∈ Finset.range (n + 1), ∃ s ∈ Finset.range (n + 1),
    0 < s ∧ T * s < ℓ ∧ ((Finset.range (T + 1)).image (fun j => ℓ - j * s)) ⊆ A)
  let 𝒜₄ := 𝒜.filter (fun A => ∃ ℓ ∈ Finset.range (n + 1),
    ∃ U ∈ (Finset.range (n + 1)).powersetCard (10 * L),
      (∀ u ∈ U, 0 < u) ∧ U.sum id < ℓ ∧
      ((subsetSums U).image (fun σ => ℓ - σ)) ⊆ A)
  let 𝒜₅ := 𝒜.filter (fun A => ∃ F ∈ (Finset.range (2 * n)).powerset.filter (fun S => S.card ≤ 60 * L),
    200 * L ^ 2 ≤ (diffSet F).card ∧ diffSet F ⊆ A)
  have hcover_all : 𝒜 ⊆ 𝒜₁ ∪ 𝒜₂ ∪ 𝒜₃ ∪ 𝒜₄ ∪ 𝒜₅ := by
    intro A hA
    by_cases h1 : A ∈ 𝒜₁
    · simp [h1]
    have hbigℓ : ∃ ℓ ∈ A, n - K - 4 < ℓ := by
      by_contra hno
      apply h1
      refine Finset.mem_filter.mpr ⟨hA, fun x hx => ?_⟩
      have hxIcc := h𝒜_sub A hA hx
      simp only [Finset.mem_Icc] at hxIcc ⊢
      refine ⟨hxIcc.1, ?_⟩
      by_contra hgt
      exact hno ⟨x, hx, by omega⟩
    obtain ⟨ℓ, hℓA, hℓ_gt⟩ := hbigℓ
    obtain ⟨G₀, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨e₀, hC⟩ := exists_equiv_hasCanonCycle G₀ hℓA
    let G := G₀.comap e₀
    have hG_cs : cycleSet G = cycleSet G₀ := cycleSet_comap_equiv G₀ e₀
    by_cases h2 : edgeCount G ≤ ℓ + E₀
    · have hmem2 : cycleSet G₀ ∈ 𝒜₂ := Finset.mem_filter.mpr ⟨hA, ℓ, G, hC, hG_cs, h2⟩
      simp [hmem2]
    by_cases h3deg : ∃ v : Fin n, 1000 * L ^ 2 ≤ cycleDeg G ℓ v
    · obtain ⟨v, hvD⟩ := h3deg
      obtain ⟨F, hF, hFcard, hFsub⟩ := case3_fingerprint (by omega) G hC v hvD
      have hmem5 : cycleSet G₀ ∈ 𝒜₅ := Finset.mem_filter.mpr ⟨hA, F, hF, hFcard, hG_cs ▸ hFsub⟩
      simp [hmem5]
    · have hdeg_lt : ∀ v : Fin n, cycleDeg G ℓ v < 1000 * L ^ 2 :=
        fun v => lt_of_not_ge fun hge => h3deg ⟨v, hge⟩
      rcases case4_classify hL_big hK_le_L hL12_le_n hℓ_gt G hC (lt_of_not_ge h2) hdeg_lt with
        h3' | h4' | h5'
      · have hmem3 : cycleSet G₀ ∈ 𝒜₃ := Finset.mem_filter.mpr ⟨hA, hG_cs ▸ h3'⟩
        simp [hmem3]
      · have hmem4 : cycleSet G₀ ∈ 𝒜₄ := Finset.mem_filter.mpr ⟨hA, hG_cs ▸ h4'⟩
        simp [hmem4]
      · have hmem5 : cycleSet G₀ ∈ 𝒜₅ := Finset.mem_filter.mpr ⟨hA, hG_cs ▸ h5'⟩
        simp [hmem5]
  have hnK3 : K + 4 ≤ n := by
    have : K + 4 ≤ 1000 * L ^ 2 := by nlinarith
    omega
  have hB1 : 𝒜₁.card ≤ 2 ^ (n - K - 3) := by
    have hsub : 𝒜₁ ⊆ (Finset.Icc 3 (n - K - 4)).powerset := fun A hA =>
      Finset.mem_powerset.mpr (Finset.mem_filter.mp hA).2
    calc 𝒜₁.card ≤ (Finset.Icc 3 (n - K - 4)).powerset.card := Finset.card_le_card hsub
      _ = 2 ^ (Finset.Icc 3 (n - K - 4)).card := Finset.card_powerset _
      _ ≤ 2 ^ (n - K - 3) := Nat.pow_le_pow_right (by omega) (by simp; omega)
  have hB2 : 𝒜₂.card ≤ 2 ^ (n - K - 3) := by
    have h2LE₀ : 2 * L * E₀ ≤ n / 4 := by
      have h1 : 8 * L * E₀ ≤ n := Nat.mul_div_le n (8 * L)
      have h2 : 4 * (2 * L * E₀) = 8 * L * E₀ := by ring
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; linarith)
    exact card_sparse_canon_le (by omega) hn_lt (Nat.div_le_self _ _) h2LE₀
      (by have : 4 * L + 2 * K + 8 ≤ 1000 * L ^ 2 := (by nlinarith); omega) 𝒜₂
      (fun A hA => (Finset.mem_filter.mp hA).2)
  have hB3 : 𝒜₃.card ≤ 2 ^ (n - K - 3) := by
    let ℐ₃ := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
    let C₃ : ℕ × ℕ → Finset ℕ := fun p => (Finset.range (T + 1)).image (fun j => p.1 - j * p.2)
    have hcov3 : ∀ A ∈ 𝒜₃, ∃ p ∈ ℐ₃, C₃ p ⊆ A ∧ T + 1 ≤ (C₃ p).card := by
      intro A hA
      obtain ⟨_, ℓ, hℓ, s, hs, hspos, hTslt, hsub⟩ := Finset.mem_filter.mp hA
      refine ⟨(ℓ, s), Finset.mem_product.mpr ⟨hℓ, hs⟩, hsub, ?_⟩
      have hinj : Set.InjOn (fun j => ℓ - j * s) (Finset.range (T + 1) : Set ℕ) := by
        intro j₁ hj₁ j₂ hj₂ heq
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
        have h1 : j₁ * s ≤ T * s := Nat.mul_le_mul_right s (by omega)
        have h2 : j₂ * s ≤ T * s := Nat.mul_le_mul_right s (by omega)
        have hmul : j₁ * s = j₂ * s := by omega
        exact Nat.eq_of_mul_eq_mul_right hspos hmul
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have h1 := card_container_family_le n (T + 1) 𝒜₃ ℐ₃ C₃
      (fun A hA => h𝒜_sub A (Finset.mem_filter.mp hA).1) hcov3
    have hℐ₃ : ℐ₃.card ≤ 2 ^ (2 * L) := by
      simp only [ℐ₃, Finset.card_product, Finset.card_range]
      have hn1 : n + 1 ≤ 2 ^ L := by omega
      calc (n + 1) * (n + 1) ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hn1 hn1
        _ = 2 ^ (2 * L) := by rw [← pow_add]; congr 1; ring
    calc 𝒜₃.card ≤ ℐ₃.card * 2 ^ (n - (T + 1)) := h1
      _ ≤ 2 ^ (2 * L) * 2 ^ (n - (T + 1)) := Nat.mul_le_mul_right _ hℐ₃
      _ = 2 ^ (2 * L + (n - (T + 1))) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (n - K - 3) := Nat.pow_le_pow_right (by omega) (by
          have hT1 : T + 1 ≤ 1000 * L ^ 2 := by dsimp [T]; nlinarith
          dsimp [T]; omega)
  have hB4 : 𝒜₄.card ≤ 2 ^ (n - K - 3) := by
    let ℐ₄ := Finset.range (n + 1) ×ˢ (Finset.range (n + 1)).powersetCard (10 * L)
    let C₄ : ℕ × Finset ℕ → Finset ℕ := fun p => (subsetSums p.2).image (fun σ => p.1 - σ)
    have hcov4 : ∀ A ∈ 𝒜₄, ∃ p ∈ ℐ₄, C₄ p ⊆ A ∧ 50 * L ^ 2 ≤ (C₄ p).card := by
      intro A hA
      obtain ⟨_, ℓ, hℓ, U, hU, hUpos, hUsum, hsub⟩ := Finset.mem_filter.mp hA
      refine ⟨(ℓ, U), Finset.mem_product.mpr ⟨hℓ, hU⟩, hsub, ?_⟩
      have hinj : Set.InjOn (fun σ => ℓ - σ) (subsetSums U : Set ℕ) := by
        intro σ₁ hσ₁ σ₂ hσ₂ heq
        dsimp only at heq
        simp only [subsetSums, Finset.mem_coe, Finset.mem_image, Finset.mem_powerset] at hσ₁ hσ₂
        obtain ⟨W₁, hW₁, rfl⟩ := hσ₁
        obtain ⟨W₂, hW₂, rfl⟩ := hσ₂
        have h1 : W₁.sum id ≤ U.sum id := Finset.sum_le_sum_of_subset hW₁
        have h2 : W₂.sum id ≤ U.sum id := Finset.sum_le_sum_of_subset hW₂
        omega
      rw [Finset.card_image_of_injOn hinj]
      have hss := card_subsetSums_ge U hUpos
      have hUcard : U.card = 10 * L := (Finset.mem_powersetCard.mp hU).2
      rw [hUcard] at hss
      nlinarith
    have h1 := card_container_family_le n (50 * L ^ 2) 𝒜₄ ℐ₄ C₄
      (fun A hA => h𝒜_sub A (Finset.mem_filter.mp hA).1) hcov4
    have hℐ₄ : ℐ₄.card ≤ 2 ^ (10 * L ^ 2 + L) := by
      rw [Finset.card_product, Finset.card_range]
      have hn1 : n + 1 ≤ 2 ^ L := by omega
      have hpc : ((Finset.range (n + 1)).powersetCard (10 * L)).card ≤ 2 ^ (10 * L ^ 2) := by
        calc ((Finset.range (n + 1)).powersetCard (10 * L)).card
            ≤ (Finset.range (n + 1)).card ^ (10 * L) := card_powersetCard_le_pow _ _
          _ = (n + 1) ^ (10 * L) := by rw [Finset.card_range]
          _ ≤ (2 ^ L) ^ (10 * L) := Nat.pow_le_pow_left hn1 _
          _ = 2 ^ (10 * L ^ 2) := by rw [← pow_mul]; congr 1; ring
      calc (n + 1) * ((Finset.range (n + 1)).powersetCard (10 * L)).card
          ≤ 2 ^ L * 2 ^ (10 * L ^ 2) := Nat.mul_le_mul hn1 hpc
        _ = 2 ^ (10 * L ^ 2 + L) := by rw [← pow_add, add_comm]
    calc 𝒜₄.card ≤ ℐ₄.card * 2 ^ (n - 50 * L ^ 2) := h1
      _ ≤ 2 ^ (10 * L ^ 2 + L) * 2 ^ (n - 50 * L ^ 2) := Nat.mul_le_mul_right _ hℐ₄
      _ = 2 ^ (10 * L ^ 2 + L + (n - 50 * L ^ 2)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (n - K - 3) := Nat.pow_le_pow_right (by omega) (by
          have hL2 : L ≤ L ^ 2 := by nlinarith
          omega)
  have hB5 : 𝒜₅.card ≤ 2 ^ (n - K - 3) := by
    let ℐ₅ := (Finset.range (2 * n)).powerset.filter (fun S => S.card ≤ 60 * L)
    have hcov5 : ∀ A ∈ 𝒜₅, ∃ F ∈ ℐ₅, diffSet F ⊆ A ∧ 200 * L ^ 2 ≤ (diffSet F).card := by
      intro A hA
      obtain ⟨_, F, hF, hcard, hsub⟩ := Finset.mem_filter.mp hA
      exact ⟨F, hF, hsub, hcard⟩
    have h1 := card_container_family_le n (200 * L ^ 2) 𝒜₅ ℐ₅ diffSet
      (fun A hA => h𝒜_sub A (Finset.mem_filter.mp hA).1) hcov5
    have hℐ₅ : ℐ₅.card ≤ 2 ^ (60 * L ^ 2 + 61 * L) := by
      have hpos : 1 ≤ (Finset.range (2 * n)).card := by rw [Finset.card_range]; omega
      have h2n : 2 * n ≤ 2 ^ (L + 1) := by rw [pow_succ, mul_comm]; omega
      have h60 : 60 * L + 1 ≤ 2 ^ L := by
        have : 60 * L + 1 ≤ 1000 * L ^ 2 := by nlinarith
        omega
      calc ℐ₅.card ≤ (60 * L + 1) * (Finset.range (2 * n)).card ^ (60 * L) :=
            card_subsets_card_le _ _ hpos
        _ = (60 * L + 1) * (2 * n) ^ (60 * L) := by rw [Finset.card_range]
        _ ≤ 2 ^ L * (2 ^ (L + 1)) ^ (60 * L) := Nat.mul_le_mul h60 (Nat.pow_le_pow_left h2n _)
        _ = 2 ^ L * 2 ^ ((L + 1) * (60 * L)) := by rw [← pow_mul]
        _ = 2 ^ (60 * L ^ 2 + 61 * L) := by rw [← pow_add]; congr 1; ring
    calc 𝒜₅.card ≤ ℐ₅.card * 2 ^ (n - 200 * L ^ 2) := h1
      _ ≤ 2 ^ (60 * L ^ 2 + 61 * L) * 2 ^ (n - 200 * L ^ 2) := Nat.mul_le_mul_right _ hℐ₅
      _ = 2 ^ (60 * L ^ 2 + 61 * L + (n - 200 * L ^ 2)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (n - K - 3) := Nat.pow_le_pow_right (by omega) (by
          have h61 : 61 * L ≤ L ^ 2 := by nlinarith
          omega)
  have h𝒜_le : 𝒜.card ≤ 5 * 2 ^ (n - K - 3) := by
    calc 𝒜.card ≤ (𝒜₁ ∪ 𝒜₂ ∪ 𝒜₃ ∪ 𝒜₄ ∪ 𝒜₅).card := Finset.card_le_card hcover_all
      _ ≤ (𝒜₁ ∪ 𝒜₂ ∪ 𝒜₃ ∪ 𝒜₄).card + 𝒜₅.card := Finset.card_union_le _ _
      _ ≤ (𝒜₁ ∪ 𝒜₂ ∪ 𝒜₃).card + 𝒜₄.card + 𝒜₅.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (𝒜₁ ∪ 𝒜₂).card + 𝒜₃.card + 𝒜₄.card + 𝒜₅.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ ≤ 𝒜₁.card + 𝒜₂.card + 𝒜₃.card + 𝒜₄.card + 𝒜₅.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
      _ ≤ 5 * 2 ^ (n - K - 3) := by omega
  rw [hnum_eq]
  calc 𝒜.card * 2 ^ K
      ≤ (5 * 2 ^ (n - K - 3)) * 2 ^ K := Nat.mul_le_mul_right _ h𝒜_le
    _ ≤ (2 ^ 3 * 2 ^ (n - K - 3)) * 2 ^ K := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    _ = 2 ^ (3 + (n - K - 3) + K) := by rw [← pow_add, ← pow_add]
    _ = 2 ^ n := by congr 1; omega

private lemma h1_main : OMA.R_erdos_84_R3.H1 := by
  unfold OMA.R_erdos_84_R3.H1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨N₀, hN₀⟩ := eventually_numCycleSets_mul_pow_le K
  refine ⟨N₀, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hle : (numCycleSets n : ℝ) * (2 : ℝ) ^ K ≤ (2 : ℝ) ^ n := by
    exact_mod_cast hN₀ n hn
  have hdiv : (numCycleSets n : ℝ) / (2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ K := by
    rw [one_div, inv_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n),
      inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
    exact hle
  exact lt_of_le_of_lt hdiv hK

end OMA.Erdos84R3H1

theorem OMA.solution : OMA.R_erdos_84_R3.H1 :=
  OMA.Erdos84R3H1.h1_main
