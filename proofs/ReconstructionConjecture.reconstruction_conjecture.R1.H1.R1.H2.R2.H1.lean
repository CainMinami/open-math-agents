import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R2
import Mathlib

-- Credit: M. von Rimscha, Reconstructibility and perfect graphs,
-- Discrete Math. 47 (1983), 283-291;
-- C. G. Lekkerkerker and J. Ch. Boland, Representation of a finite graph
-- by a set of intervals on the real line, Fund. Math. 51 (1962), 45-64;
-- G. A. Dirac, On rigid circuit graphs, Abh. Math. Sem. Univ. Hamburg 25 (1961), 71-76.

/-
Von Rimscha (1983): Connected interval graphs without universal vertices are
recognizable from their vertex-deleted deck.

Proof architecture:
- Section 1: Hypomorphism transfer (connectedness, Kelly degree correspondence,
  Kelly triangle count, proper induced subgraphs of H are interval).
- Section 2: Chordality, asteroidal triples (AT), and Interval -> Chordal + AT-free.
- Section 3: H is chordal (any induced C_k with 4 <= k < n lies in a proper card;
  k = n forces H and G to be 2-regular, contradicting interval_has_deg_le_one).
- Section 4: Lekkerkerker-Boland Theorem 1 (finite connected chordal AT-free -> interval)
  via Dirac (1961) simplicial vertices, Component-Clique Lemma, 3-Component Lemma,
  Width-2 Dilworth, and Pinned-End Clique-Path Induction.
- Section 5: Lekkerkerker-Boland Theorem 2 (minimal chordal AT graphs classify into
  exactly four families: T_2, Umbrella, Net_k for k >= 3, and Tent_m for m >= 1).
- Section 6: Excluding all four chordal minimal non-interval families against
  an interval graph G hypomorphic to H.
-/

namespace OMA_VonRimscha_R2_H1

open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

/- ### Section 1: Basic Hypomorphism Transfer & Kelly Lemmas -/

def IsInterval {V : Type*} (K : SimpleGraph V) : Prop :=
  ∃ left right : V → ℝ, (∀ v, left v ≤ right v) ∧
    ∀ x y, K.Adj x y ↔ x ≠ y ∧ left x ≤ right y ∧ left y ≤ right x

private lemma isInterval_iso {V W : Type*} {K1 : SimpleGraph V} {K2 : SimpleGraph W}
    (f : K1 ≃g K2) (h : IsInterval K1) : IsInterval K2 := by
  rcases h with ⟨l, r, hlr, hadj⟩
  refine ⟨fun w => l (f.symm w), fun w => r (f.symm w), fun w => hlr (f.symm w), ?_⟩
  intro x y
  rw [← f.symm.map_rel_iff, hadj]
  constructor
  · rintro ⟨hne, h1, h2⟩
    exact ⟨fun hxy => hne (by rw [hxy]), h1, h2⟩
  · rintro ⟨hne, h1, h2⟩
    exact ⟨f.symm.injective.ne hne, h1, h2⟩

private lemma isInterval_induce {V : Type*} {K : SimpleGraph V} (S : Set V)
    (h : IsInterval K) : IsInterval (K.induce S) := by
  rcases h with ⟨l, r, hlr, hadj⟩
  refine ⟨fun x => l x.1, fun x => r x.1, fun x => hlr x.1, ?_⟩
  intro x y
  change K.Adj x.1 y.1 ↔ _
  rw [hadj]
  constructor
  · rintro ⟨hne, h1, h2⟩
    exact ⟨fun hxy => hne (congrArg Subtype.val hxy), h1, h2⟩
  · rintro ⟨hne, h1, h2⟩
    exact ⟨fun hxy => hne (Subtype.ext hxy), h1, h2⟩

private lemma mem_support_map_induce_val {V : Type*} {K : SimpleGraph V} {S : Set V}
    {a b : S} (w : (K.induce S).Walk a b) {u : V}
    (hu : u ∈ (w.map (SimpleGraph.Embedding.induce S).toHom).support) :
    ∃ z : S, z ∈ w.support ∧ z.1 = u := by
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hu
  exact hu

private lemma mem_support_of_induce {V : Type*} {K : SimpleGraph V} {S : Set V}
    {a b : V} (w : K.Walk a b) (hw : ∀ x ∈ w.support, x ∈ S) {u : S}
    (hu : u ∈ (w.induce S hw).support) : u.1 ∈ w.support := by
  have h1 : u.1 ∈ ((w.induce S hw).map (SimpleGraph.Embedding.induce S).toHom).support := by
    rw [SimpleGraph.Walk.support_map]
    exact List.mem_map.mpr ⟨u, hu, rfl⟩
  rwa [SimpleGraph.Walk.map_induce] at h1

private lemma ncard_dirEdges_iso {X Y : Type*} {K1 : SimpleGraph X} {K2 : SimpleGraph Y}
    (f : K1 ≃g K2) :
    {p : X × X | K1.Adj p.1 p.2}.ncard = {q : Y × Y | K2.Adj q.1 q.2}.ncard := by
  let ef : X × X ≃ Y × Y := Equiv.prodCongr f.toEquiv f.toEquiv
  have himg : ef '' {p : X × X | K1.Adj p.1 p.2} = {q : Y × Y | K2.Adj q.1 q.2} := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact f.map_rel_iff.mpr hp
    · intro hq
      refine ⟨ef.symm q, ?_, ef.apply_symm_apply q⟩
      exact f.symm.map_rel_iff.mpr hq
  rw [← himg, Set.ncard_image_of_injective _ ef.injective]

private lemma kelly_degrees_eq {n : ℕ} (hn : 3 ≤ n) (G H : SimpleGraph (Fin n))
    (σ : Fin n ≃ Fin n)
    (cards : ∀ v : Fin n, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) :
    ∀ v : Fin n, G.degree v = H.degree (σ v) := by
  classical
  let adjF (K : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => K.Adj p.1 p.2)
  let cardDel (K : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    {q : ({v}ᶜ : Set (Fin n)) × ({v}ᶜ : Set (Fin n)) | (K.induce {v}ᶜ).Adj q.1 q.2}.ncard
  have hcardDel_eq : ∀ (K : SimpleGraph (Fin n)) (v : Fin n),
      cardDel K v = ((adjF K).filter (fun p => p.1 ≠ v ∧ p.2 ≠ v)).card := by
    intro K v
    let emb : ({v}ᶜ : Set (Fin n)) × ({v}ᶜ : Set (Fin n)) → Fin n × Fin n :=
      fun q => (q.1.1, q.2.1)
    have hemb_inj : Function.Injective emb := by
      intro q1 q2 hq
      rcases q1 with ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩
      rcases q2 with ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩
      have h1 : a1 = a2 := congrArg Prod.fst hq
      have h2 : b1 = b2 := congrArg Prod.snd hq
      subst h1; subst h2; rfl
    have himg : emb '' {q : ({v}ᶜ : Set (Fin n)) × ({v}ᶜ : Set (Fin n)) |
        (K.induce {v}ᶜ).Adj q.1 q.2} =
        (((adjF K).filter (fun p => p.1 ≠ v ∧ p.2 ≠ v) : Finset (Fin n × Fin n)) :
          Set (Fin n × Fin n)) := by
      ext p
      constructor
      · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, adjF, Finset.mem_univ, true_and]
        exact ⟨hab, ha, hb⟩
      · intro hp
        simp only [Finset.mem_coe, Finset.mem_filter, adjF, Finset.mem_univ, true_and] at hp
        exact ⟨⟨⟨p.1, hp.2.1⟩, ⟨p.2, hp.2.2⟩⟩, hp.1, rfl⟩
    change {q : ({v}ᶜ : Set (Fin n)) × ({v}ᶜ : Set (Fin n)) | (K.induce {v}ᶜ).Adj q.1 q.2}.ncard = _
    rw [← Set.ncard_image_of_injective _ hemb_inj, himg, Set.ncard_coe_finset]
  have hdeg_card : ∀ (K : SimpleGraph (Fin n)) (v : Fin n),
      cardDel K v + 2 * K.degree v = (adjF K).card := by
    intro K v
    rw [hcardDel_eq]
    have hsplit : (adjF K).card =
        ((adjF K).filter (fun p => p.1 ≠ v ∧ p.2 ≠ v)).card +
        ((adjF K).filter (fun p => ¬ (p.1 ≠ v ∧ p.2 ≠ v))).card :=
      (Finset.card_filter_add_card_filter_not (s := adjF K)
        (p := fun p => p.1 ≠ v ∧ p.2 ≠ v)).symm
    have hcomp : ((adjF K).filter (fun p => ¬ (p.1 ≠ v ∧ p.2 ≠ v))).card = 2 * K.degree v := by
      let S1 := (adjF K).filter (fun p => p.1 = v)
      let S2 := (adjF K).filter (fun p => p.2 = v)
      have hunion : (adjF K).filter (fun p => ¬ (p.1 ≠ v ∧ p.2 ≠ v)) = S1 ∪ S2 := by
        ext p
        simp only [S1, S2, Finset.mem_filter, Finset.mem_union]
        tauto
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [S1, S2, adjF, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have hvv : K.Adj v v := by
          have h := hp1.1
          rw [hp1.2, hp2.2] at h
          exact h
        exact K.loopless.irrefl v hvv
      have hS1 : S1.card = K.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [S1, adjF, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [SimpleGraph.mem_neighborFinset]
          exact hp.2 ▸ hp.1
        · intro p1 hp1 p2 hp2 h
          simp only [S1, Finset.mem_filter] at hp1 hp2
          exact Prod.ext (hp1.2.trans hp2.2.symm) h
        · intro u hu
          rw [SimpleGraph.mem_neighborFinset] at hu
          refine ⟨(v, u), ?_, rfl⟩
          simp [S1, adjF, hu]
      have hS2 : S2.card = K.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          simp only [S2, adjF, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [SimpleGraph.mem_neighborFinset]
          exact (hp.2 ▸ hp.1).symm
        · intro p1 hp1 p2 hp2 h
          simp only [S2, Finset.mem_filter] at hp1 hp2
          exact Prod.ext h (hp1.2.trans hp2.2.symm)
        · intro u hu
          rw [SimpleGraph.mem_neighborFinset] at hu
          refine ⟨(u, v), ?_, rfl⟩
          simp [S2, adjF, hu.symm]
      rw [hunion, Finset.card_union_of_disjoint hdisj, hS1, hS2]
      omega
    omega
  have hsum_deg : ∀ (K : SimpleGraph (Fin n)), ∑ v : Fin n, K.degree v = (adjF K).card := by
    intro K
    have h1 : ∀ v : Fin n, K.degree v = ((adjF K).filter (fun p => p.1 = v)).card := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun u _ => (v, u)) ?_ ?_ ?_
      · intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        simp [adjF, hu]
      · intro u1 _ u2 _ h
        exact congrArg Prod.snd h
      · intro p hp
        simp only [adjF, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨p.2, ?_, Prod.ext hp.2.symm rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact hp.2 ▸ hp.1
    simp_rw [h1]
    exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := adjF K) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  have hsum_del : ∀ (K : SimpleGraph (Fin n)),
      ∑ v : Fin n, cardDel K v = (n - 2) * (adjF K).card := by
    intro K
    have htot : ∑ v : Fin n, (cardDel K v + 2 * K.degree v) = n * (adjF K).card := by
      simp_rw [hdeg_card K, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_deg] at htot
    have hmul : (n - 2) * (adjF K).card + 2 * (adjF K).card = n * (adjF K).card := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hcard_eq : ∀ v : Fin n, cardDel G v = cardDel H (σ v) := by
    intro v
    rcases cards v with ⟨f⟩
    exact ncard_dirEdges_iso f
  have hsum_eq : ∑ v : Fin n, cardDel G v = ∑ w : Fin n, cardDel H w := by
    calc ∑ v : Fin n, cardDel G v = ∑ v : Fin n, cardDel H (σ v) :=
          Finset.sum_congr rfl fun v _ => hcard_eq v
      _ = ∑ w : Fin n, cardDel H w := Equiv.sum_comp σ (cardDel H)
  rw [hsum_del G, hsum_del H] at hsum_eq
  have hE_eq : (adjF G).card = (adjF H).card := Nat.eq_of_mul_eq_mul_left (by omega) hsum_eq
  intro v
  have h1 := hdeg_card G v
  have h2 := hdeg_card H (σ v)
  have h3 := hcard_eq v
  omega

private lemma induce_connected_of_max_dist {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
    (r u : Fin n) (hru : r ≠ u) (hmax : ∀ x : Fin n, G.dist r x ≤ G.dist r u) :
    (G.induce ({u}ᶜ : Set (Fin n))).Connected := by
  classical
  have hne : Nonempty ({u}ᶜ : Set (Fin n)) := ⟨⟨r, hru⟩⟩
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  have hreach : ∀ z (hz : z ≠ u),
      (G.induce ({u}ᶜ : Set (Fin n))).Reachable ⟨r, hru⟩ ⟨z, hz⟩ := by
    intro z hz
    obtain ⟨p, hp⟩ := (hconn r z).exists_walk_length_eq_dist
    have hnotmem : u ∉ p.support := by
      intro hu
      let q := p.takeUntil u hu
      have hlen_lt : q.length < p.length := p.length_takeUntil_lt_length hu hz.symm
      have hdist_le : G.dist r u ≤ q.length := SimpleGraph.dist_le q
      have hmx := hmax z
      omega
    exact ⟨p.induce ({u}ᶜ : Set (Fin n)) (fun w hw heq => hnotmem (heq ▸ hw))⟩
  exact (hreach x hx).symm.trans (hreach y hy)

private lemma connected_of_hypomorphic {n : ℕ} (hn : 3 ≤ n) (G H : SimpleGraph (Fin n))
    (hG : G.Connected) (hhyp : Hypomorphic G H) : H.Connected := by
  classical
  rcases hhyp with ⟨σ, cards⟩
  let r0 : Fin n := ⟨0, by omega⟩
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ (fun x => G.dist r0 x)
    ⟨r0, Finset.mem_univ r0⟩
  have hr0_ne_u : r0 ≠ u := by
    intro heq
    subst heq
    let r1 : Fin n := ⟨1, by omega⟩
    have hne : r0 ≠ r1 := by intro h; simp [r0, r1] at h
    have hpos : 0 < G.dist r0 r1 := (hG r0 r1).pos_dist_of_ne hne
    have hle := hu_max r1 (Finset.mem_univ r1)
    rw [SimpleGraph.dist_self] at hle
    omega
  obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ (fun x => G.dist u x)
    ⟨u, Finset.mem_univ u⟩
  have hu_ne_v : u ≠ v := by
    intro heq
    subst heq
    have hpos : 0 < G.dist u r0 := (hG u r0).pos_dist_of_ne hr0_ne_u.symm
    have hle := hv_max r0 (Finset.mem_univ r0)
    rw [SimpleGraph.dist_self] at hle
    omega
  have huG := induce_connected_of_max_dist G hG r0 u hr0_ne_u (fun x => hu_max x (Finset.mem_univ x))
  have hvG := induce_connected_of_max_dist G hG u v hu_ne_v (fun x => hv_max x (Finset.mem_univ x))
  rcases cards u with ⟨fu⟩
  rcases cards v with ⟨fv⟩
  have huH : (H.induce ({σ u}ᶜ : Set (Fin n))).Connected := fu.connected_iff.mp huG
  have hvH : (H.induce ({σ v}ᶜ : Set (Fin n))).Connected := fv.connected_iff.mp hvG
  have huvH : σ u ≠ σ v := σ.injective.ne hu_ne_v
  have hw_ex : ∃ w : Fin n, w ≠ σ u ∧ w ≠ σ v := by
    have hcard : 0 < (Finset.univ \ ({σ u, σ v} : Finset (Fin n))).card := by
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({σ u, σ v} : Finset (Fin n)))
      have hpair : ({σ u, σ v} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      have huniv : (Finset.univ : Finset (Fin n)).card = n := by simp
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hw
    exact ⟨w, hw.1, hw.2⟩
  obtain ⟨w, hwu, hwv⟩ := hw_ex
  have hne : Nonempty (Fin n) := ⟨w⟩
  refine ⟨fun x y => ?_⟩
  have hreach_w : ∀ z : Fin n, H.Reachable w z := by
    intro z
    by_cases hzu : z = σ u
    · subst hzu
      obtain ⟨p⟩ := hvH ⟨w, hwv⟩ ⟨σ u, huvH⟩
      exact ⟨p.map (SimpleGraph.Embedding.induce ({σ v}ᶜ : Set (Fin n))).toHom⟩
    · obtain ⟨p⟩ := huH ⟨w, hwu⟩ ⟨z, hzu⟩
      exact ⟨p.map (SimpleGraph.Embedding.induce ({σ u}ᶜ : Set (Fin n))).toHom⟩
  exact (hreach_w x).symm.trans (hreach_w y)

private lemma interval_has_deg_le_one_of_max_deg_le_two {n : ℕ} (hn : 4 ≤ n)
    (G : SimpleGraph (Fin n)) (hG : IsInterval G)
    (hconn : G.Connected) (hdeg2 : ∀ v, G.degree v ≤ 2) :
    ∃ v : Fin n, G.degree v = 1 := by
  classical
  rcases hG with ⟨left, right, hlr, hadj⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨v0, _, hv0_min⟩ := Finset.exists_min_image Finset.univ right hne
  have hpos : 1 ≤ G.degree v0 := by
    let v1 : Fin n := if v0 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne01 : v0 ≠ v1 := by
      dsimp only [v1]
      split_ifs with h
      · intro h2; rw [h] at h2; simp at h2
      · exact h
    obtain ⟨p⟩ := hconn v0 v1
    have hex_adj : ∀ {x y : Fin n} (w : G.Walk x y), x ≠ y → ∃ z, G.Adj x z := by
      intro x y w hxy
      cases w with
      | nil => exact (hxy rfl).elim
      | @cons _ z _ hadj_xz _ => exact ⟨z, hadj_xz⟩
    obtain ⟨w, hadj_vw⟩ := hex_adj p hne01
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G v0 w).mpr hadj_vw⟩
  by_cases h1 : G.degree v0 = 1
  · exact ⟨v0, h1⟩
  · exfalso
    have h2 : G.degree v0 = 2 := by have := hdeg2 v0; omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h2
    obtain ⟨a, b, hab, hnab⟩ := Finset.card_eq_two.mp h2
    have hva : G.Adj v0 a := (SimpleGraph.mem_neighborFinset G v0 a).mp (by rw [hnab]; simp)
    have hvb : G.Adj v0 b := (SimpleGraph.mem_neighborFinset G v0 b).mp (by rw [hnab]; simp)
    have hab_adj : G.Adj a b := by
      rw [hadj] at hva hvb ⊢
      have hra : right v0 ≤ right a := hv0_min a (Finset.mem_univ a)
      have hrb : right v0 ≤ right b := hv0_min b (Finset.mem_univ b)
      exact ⟨hab, by linarith, by linarith⟩
    have hclosed : ∀ x ∈ ({v0, a, b} : Finset (Fin n)), ∀ y : Fin n, G.Adj x y →
        y ∈ ({v0, a, b} : Finset (Fin n)) := by
      intro x hx y hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with hx0 | hxa | hxb
      · rw [hx0] at hxy
        have hy : y ∈ G.neighborFinset v0 := (SimpleGraph.mem_neighborFinset G v0 y).mpr hxy
        rw [hnab] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        tauto
      · rw [hxa] at hxy
        have hsub : ({v0, b} : Finset (Fin n)) ⊆ G.neighborFinset a := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl
          · exact hva.symm
          · exact hab_adj
        have hcard2 : ({v0, b} : Finset (Fin n)).card = 2 :=
          Finset.card_pair (hadj v0 b |>.mp hvb).1
        have hle : (G.neighborFinset a).card ≤ 2 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg2 a
        have heq : G.neighborFinset a = {v0, b} :=
          (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hy : y ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a y).mpr hxy
        rw [heq] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        tauto
      · rw [hxb] at hxy
        have hsub : ({v0, a} : Finset (Fin n)) ⊆ G.neighborFinset b := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl
          · exact hvb.symm
          · exact hab_adj.symm
        have hcard2 : ({v0, a} : Finset (Fin n)).card = 2 :=
          Finset.card_pair (hadj v0 a |>.mp hva).1
        have hle : (G.neighborFinset b).card ≤ 2 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg2 b
        have heq : G.neighborFinset b = {v0, a} :=
          (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hy : y ∈ G.neighborFinset b := (SimpleGraph.mem_neighborFinset G b y).mpr hxy
        rw [heq] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        tauto
    have hout : ∃ z : Fin n, z ∉ ({v0, a, b} : Finset (Fin n)) := by
      by_contra hall
      push Not at hall
      have huniv : (Finset.univ : Finset (Fin n)) ⊆ {v0, a, b} := fun z _ => hall z
      have hcard := Finset.card_le_card huniv
      have h3 : ({v0, a, b} : Finset (Fin n)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
      simp at hcard
      omega
    obtain ⟨z, hz⟩ := hout
    obtain ⟨p⟩ := hconn v0 z
    have hstay : ∀ {x y : Fin n} (w : G.Walk x y),
        x ∈ ({v0, a, b} : Finset (Fin n)) → y ∈ ({v0, a, b} : Finset (Fin n)) := by
      intro x y w
      induction w with
      | nil => exact id
      | cons hadj_xy _ ih => intro hx; exact ih (hclosed _ hx _ hadj_xy)
    exact hz (hstay p (by simp))

private lemma kelly_triangles_eq {n : ℕ} (hn : 4 ≤ n) (G H : SimpleGraph (Fin n))
    (σ : Fin n ≃ Fin n)
    (cards : ∀ v : Fin n, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) :
    (Finset.univ.filter (fun t : Fin n × Fin n × Fin n =>
      G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1)).card =
    (Finset.univ.filter (fun t : Fin n × Fin n × Fin n =>
      H.Adj t.1 t.2.1 ∧ H.Adj t.2.1 t.2.2 ∧ H.Adj t.2.2 t.1)).card := by
  classical
  let triF (K : SimpleGraph (Fin n)) : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun t => K.Adj t.1 t.2.1 ∧ K.Adj t.2.1 t.2.2 ∧ K.Adj t.2.2 t.1)
  let triCard (K : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    (Finset.univ.filter (fun t : ({v}ᶜ : Set (Fin n)) × ({v}ᶜ : Set (Fin n)) × ({v}ᶜ : Set (Fin n)) =>
      (K.induce {v}ᶜ).Adj t.1 t.2.1 ∧ (K.induce {v}ᶜ).Adj t.2.1 t.2.2 ∧
      (K.induce {v}ᶜ).Adj t.2.2 t.1)).card
  have htriCard_iso : ∀ v : Fin n, triCard G v = triCard H (σ v) := by
    intro v
    rcases cards v with ⟨f⟩
    refine Finset.card_bij (fun t _ => (f t.1, f t.2.1, f t.2.2)) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨f.map_rel_iff.mpr ht.1, f.map_rel_iff.mpr ht.2.1, f.map_rel_iff.mpr ht.2.2⟩
    · intro t1 _ t2 _ h
      have h1 : f t1.1 = f t2.1 := congrArg Prod.fst h
      have h2 : f t1.2.1 = f t2.2.1 := congrArg (fun p => p.2.1) h
      have h3 : f t1.2.2 = f t2.2.2 := congrArg (fun p => p.2.2) h
      exact Prod.ext (f.injective h1) (Prod.ext (f.injective h2) (f.injective h3))
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨(f.symm t.1, f.symm t.2.1, f.symm t.2.2), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨f.symm.map_rel_iff.mpr ht.1, f.symm.map_rel_iff.mpr ht.2.1,
        f.symm.map_rel_iff.mpr ht.2.2⟩
  have htriCard_eq : ∀ (K : SimpleGraph (Fin n)) (v : Fin n),
      triCard K v = ((triF K).filter (fun t => t.1 ≠ v ∧ t.2.1 ≠ v ∧ t.2.2 ≠ v)).card := by
    intro K v
    refine Finset.card_bij (fun t _ => (t.1.1, t.2.1.1, t.2.2.1)) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, triF] at ht ⊢
      exact ⟨ht, t.1.2, t.2.1.2, t.2.2.2⟩
    · intro t1 _ t2 _ h
      have h1 : t1.1.1 = t2.1.1 := congrArg Prod.fst h
      have h2 : t1.2.1.1 = t2.2.1.1 := congrArg (fun p => p.2.1) h
      have h3 : t1.2.2.1 = t2.2.2.1 := congrArg (fun p => p.2.2) h
      exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3))
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, triF] at ht
      refine ⟨(⟨t.1, ht.2.1⟩, ⟨t.2.1, ht.2.2.1⟩, ⟨t.2.2, ht.2.2.2⟩), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ht.1
  have hsum_tri : ∀ (K : SimpleGraph (Fin n)),
      ∑ v : Fin n, triCard K v = (n - 3) * (triF K).card := by
    intro K
    simp_rw [htriCard_eq]
    have hswap : ∑ v : Fin n, ((triF K).filter (fun t => t.1 ≠ v ∧ t.2.1 ≠ v ∧ t.2.2 ≠ v)).card =
        ∑ t ∈ triF K, (Finset.univ.filter (fun v : Fin n => t.1 ≠ v ∧ t.2.1 ≠ v ∧ t.2.2 ≠ v)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hconst : ∀ t ∈ triF K,
        (Finset.univ.filter (fun v : Fin n => t.1 ≠ v ∧ t.2.1 ≠ v ∧ t.2.2 ≠ v)).card = n - 3 := by
      intro t ht
      simp only [triF, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have h12 : t.1 ≠ t.2.1 := K.ne_of_adj ht.1
      have h23 : t.2.1 ≠ t.2.2 := K.ne_of_adj ht.2.1
      have h31 : t.2.2 ≠ t.1 := K.ne_of_adj ht.2.2
      have hfilt : Finset.univ.filter (fun v : Fin n => t.1 ≠ v ∧ t.2.1 ≠ v ∧ t.2.2 ≠ v) =
          Finset.univ \ ({t.1, t.2.1, t.2.2} : Finset (Fin n)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨Ne.symm a, Ne.symm b, Ne.symm c⟩
      rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      have h3 : ({t.1, t.2.1, t.2.2} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
        simp [h12, h31.symm]
      simp [h3]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_eq : ∑ v : Fin n, triCard G v = ∑ w : Fin n, triCard H w := by
    calc ∑ v : Fin n, triCard G v = ∑ v : Fin n, triCard H (σ v) :=
          Finset.sum_congr rfl fun v _ => htriCard_iso v
      _ = ∑ w : Fin n, triCard H w := Equiv.sum_comp σ (triCard H)
  rw [hsum_tri G, hsum_tri H] at hsum_eq
  exact Nat.eq_of_mul_eq_mul_left (by omega) hsum_eq

/- ### Section 2: Chordality, Asteroidal Triples, and Interval -> Chordal + AT-Free -/

def IsInducedCycle {V : Type*} (K : SimpleGraph V) (k : ℕ) (f : Fin k → V) : Prop :=
  4 ≤ k ∧ Function.Injective f ∧
    ∀ i j : Fin k, K.Adj (f i) (f j) ↔ (i.1 + 1) % k = j.1 ∨ (j.1 + 1) % k = i.1

def IsChordal {V : Type*} (K : SimpleGraph V) : Prop :=
  ∀ k (f : Fin k → V), ¬ IsInducedCycle K k f

def IsInducedPath {V : Type*} (K : SimpleGraph V) (r : ℕ) (p : Fin (r + 1) → V) : Prop :=
  Function.Injective p ∧
    ∀ i j : Fin (r + 1), K.Adj (p i) (p j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1

def AvoidsClosedNbhd {V : Type*} (K : SimpleGraph V) (z : V) {x y : V} (w : K.Walk x y) : Prop :=
  ∀ u ∈ w.support, u ≠ z ∧ ¬ K.Adj u z

def IsAT {V : Type*} (K : SimpleGraph V) (a b c : V) : Prop :=
  a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
  ¬ K.Adj a b ∧ ¬ K.Adj b c ∧ ¬ K.Adj c a ∧
  (∃ w : K.Walk a b, AvoidsClosedNbhd K c w) ∧
  (∃ w : K.Walk b c, AvoidsClosedNbhd K a w) ∧
  (∃ w : K.Walk c a, AvoidsClosedNbhd K b w)

def ATFree {V : Type*} (K : SimpleGraph V) : Prop :=
  ∀ a b c : V, ¬ IsAT K a b c

private lemma isChordal_induce {V : Type*} {K : SimpleGraph V} (S : Set V)
    (h : IsChordal K) : IsChordal (K.induce S) := by
  intro k f hf
  apply h k (fun i => (f i).1)
  refine ⟨hf.1, fun i j hij => hf.2.1 (Subtype.ext hij), fun i j => ?_⟩
  exact hf.2.2 i j

private lemma isChordal_iso {V W : Type*} {K1 : SimpleGraph V} {K2 : SimpleGraph W}
    (e : K1 ≃g K2) (h : IsChordal K1) : IsChordal K2 := by
  intro k f hf
  apply h k (fun i => e.symm (f i))
  refine ⟨hf.1, e.symm.injective.comp hf.2.1, fun i j => ?_⟩
  rw [e.symm.map_rel_iff]
  exact hf.2.2 i j

private lemma mem_support_map_induce {V : Type*} {K : SimpleGraph V} {S : Set V}
    {a b : S} (w : (K.induce S).Walk a b) {u : V}
    (hu : u ∈ (w.map (SimpleGraph.Embedding.induce S).toHom).support) :
    ∃ v ∈ w.support, v.1 = u := by
  have h := SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce S).toHom w
  rw [h, List.mem_map] at hu
  exact hu

private lemma isAT_of_induce {V : Type*} {K : SimpleGraph V} {S : Set V}
    {a b c : S} (h : IsAT (K.induce S) a b c) : IsAT K a.1 b.1 c.1 := by
  rcases h with ⟨hab, hbc, hca, hnab, hnbc, hnca, ⟨wab, hwab⟩, ⟨wbc, hwbc⟩, ⟨wca, hwca⟩⟩
  refine ⟨fun h => hab (Subtype.ext h), fun h => hbc (Subtype.ext h),
    fun h => hca (Subtype.ext h), hnab, hnbc, hnca, ?_, ?_, ?_⟩
  · refine ⟨wab.map (SimpleGraph.Embedding.induce S).toHom, fun u hu => ?_⟩
    rcases mem_support_map_induce wab hu with ⟨v, hv, rfl⟩
    have := hwab v hv
    exact ⟨fun heq => this.1 (Subtype.ext heq), this.2⟩
  · refine ⟨wbc.map (SimpleGraph.Embedding.induce S).toHom, fun u hu => ?_⟩
    rcases mem_support_map_induce wbc hu with ⟨v, hv, rfl⟩
    have := hwbc v hv
    exact ⟨fun heq => this.1 (Subtype.ext heq), this.2⟩
  · refine ⟨wca.map (SimpleGraph.Embedding.induce S).toHom, fun u hu => ?_⟩
    rcases mem_support_map_induce wca hu with ⟨v, hv, rfl⟩
    have := hwca v hv
    exact ⟨fun heq => this.1 (Subtype.ext heq), this.2⟩

private lemma atFree_induce {V : Type*} {K : SimpleGraph V} (S : Set V)
    (h : ATFree K) : ATFree (K.induce S) :=
  fun a b c hat => h a.1 b.1 c.1 (isAT_of_induce hat)

private lemma isAT_iso {V W : Type*} {K1 : SimpleGraph V} {K2 : SimpleGraph W}
    (e : K1 ≃g K2) {a b c : V} (h : IsAT K1 a b c) : IsAT K2 (e a) (e b) (e c) := by
  rcases h with ⟨hab, hbc, hca, hnab, hnbc, hnca, ⟨wab, hwab⟩, ⟨wbc, hwbc⟩, ⟨wca, hwca⟩⟩
  refine ⟨e.injective.ne hab, e.injective.ne hbc, e.injective.ne hca,
    fun h => hnab (e.map_rel_iff.mp h), fun h => hnbc (e.map_rel_iff.mp h),
    fun h => hnca (e.map_rel_iff.mp h), ?_, ?_, ?_⟩
  · refine ⟨wab.map e.toHom, fun u hu => ?_⟩
    simp only [SimpleGraph.Walk.support_map, List.mem_map] at hu
    rcases hu with ⟨v, hv, rfl⟩
    exact ⟨e.injective.ne (hwab v hv).1, fun h => (hwab v hv).2 (e.map_rel_iff.mp h)⟩
  · refine ⟨wbc.map e.toHom, fun u hu => ?_⟩
    simp only [SimpleGraph.Walk.support_map, List.mem_map] at hu
    rcases hu with ⟨v, hv, rfl⟩
    exact ⟨e.injective.ne (hwbc v hv).1, fun h => (hwbc v hv).2 (e.map_rel_iff.mp h)⟩
  · refine ⟨wca.map e.toHom, fun u hu => ?_⟩
    simp only [SimpleGraph.Walk.support_map, List.mem_map] at hu
    rcases hu with ⟨v, hv, rfl⟩
    exact ⟨e.injective.ne (hwca v hv).1, fun h => (hwca v hv).2 (e.map_rel_iff.mp h)⟩

private lemma atFree_iso {V W : Type*} {K1 : SimpleGraph V} {K2 : SimpleGraph W}
    (e : K1 ≃g K2) (h : ATFree K1) : ATFree K2 :=
  fun a b c hat => h (e.symm a) (e.symm b) (e.symm c) (isAT_iso e.symm hat)

/-- Interval crossing lemma: if right x < left z <= right z < left y, any x-y walk hits N[z]. -/
private lemma interval_walk_hits_closedNbhd {V : Type*} {K : SimpleGraph V}
    (l r : V → ℝ) (hlr : ∀ v, l v ≤ r v)
    (hadj : ∀ u v, K.Adj u v ↔ u ≠ v ∧ l u ≤ r v ∧ l v ≤ r u)
    {x y z : V} (w : K.Walk x y) (hxz : r x < l z) (hzy : r z < l y) :
    ∃ u ∈ w.support, u = z ∨ K.Adj u z := by
  induction w with
  | @nil a =>
    have := hlr a
    have := hlr z
    linarith
  | @cons a b c hab w' ih =>
    have hab' := (hadj a b).mp hab
    by_cases hbz : r b < l z
    · obtain ⟨u, hu, hhit⟩ := ih hbz hzy
      exact ⟨u, List.mem_cons_of_mem a hu, hhit⟩
    · push Not at hbz
      refine ⟨b, List.mem_cons_of_mem a (SimpleGraph.Walk.start_mem_support w'), ?_⟩
      by_cases hbeq : b = z
      · exact Or.inl hbeq
      · right
        rw [hadj]
        have hla : l b ≤ r a := hab'.2.2
        have hlz : l z ≤ r z := hlr z
        exact ⟨hbeq, by linarith, hbz⟩

private lemma interval_isChordal {V : Type*} {K : SimpleGraph V} (h : IsInterval K) :
    IsChordal K := by
  rcases h with ⟨l, r, hlr, hadj⟩
  intro k f ⟨hk, hinj, hcyc⟩
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi_min⟩ := Finset.exists_min_image Finset.univ (fun j : Fin k => r (f j)) hne
  let i1 : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
  let i2 : Fin k := ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  have hi_i1 : K.Adj (f i) (f i1) := (hcyc i i1).mpr (Or.inl rfl)
  have hi_i2 : K.Adj (f i) (f i2) := by
    apply (hcyc i i2).mpr
    right
    have hi_lt := i.2
    have : (i.1 + k - 1) % k + 1 = i.1 ∨ ((i.1 + k - 1) % k = k - 1 ∧ i.1 = 0) := by
      by_cases h0 : i.1 = 0
      · right
        refine ⟨?_, h0⟩
        rw [h0, zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      · left
        have h1 : i.1 + k - 1 = k + (i.1 - 1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
    dsimp only [i2]
    rcases this with h | ⟨h1, h2⟩
    · rw [h, Nat.mod_eq_of_lt hi_lt]
    · rw [h1, h2]
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1, Nat.mod_self]
  have hi1_ne_i2 : i1 ≠ i2 := by
    intro heq
    have hval : (i.1 + 1) % k = (i.1 + k - 1) % k := congrArg Fin.val heq
    have hi_lt := i.2
    by_cases h0 : i.1 = 0
    · rw [h0] at hval
      simp only [zero_add] at hval
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · by_cases hlast : i.1 + 1 = k
      · rw [hlast, Nat.mod_self] at hval
        have h1 : i.1 + k - 1 = k + (i.1 - 1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval
        have h1 : i.1 + k - 1 = k + (i.1 - 1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval
        omega
  have h_adj12 : K.Adj (f i1) (f i2) := by
    rw [hadj] at hi_i1 hi_i2 ⊢
    have hr1 : r (f i) ≤ r (f i1) := hi_min i1 (Finset.mem_univ _)
    have hr2 : r (f i) ≤ r (f i2) := hi_min i2 (Finset.mem_univ _)
    exact ⟨hinj.ne hi1_ne_i2, by linarith, by linarith⟩
  have hmod := (hcyc i1 i2).mp h_adj12
  have hi_lt := i.2
  have h1 : i1.1 = (i.1 + 1) % k := rfl
  have h2 : i2.1 = (i.1 + k - 1) % k := rfl
  rw [h1, h2] at hmod
  -- Show (i+2)%k != (i+k-1)%k and (i+k)%k != (i+1)%k for k >= 4
  rcases hmod with hm | hm
  · have hstep : ((i.1 + 1) % k + 1) % k = (i.1 + 2) % k := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hstep] at hm
    have hdiff : ((i.1 + 2) + 1) % k = ((i.1 + k - 1) + 1) % k := by
      rw [Nat.add_mod, hm, ← Nat.add_mod]
    have hright : (i.1 + k - 1 + 1) % k = i.1 := by
      have : i.1 + k - 1 + 1 = i.1 + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
    rw [hright] at hdiff
    by_cases hlt : i.1 + 3 < k
    · rw [Nat.mod_eq_of_lt hlt] at hdiff; omega
    · have : i.1 + 2 + 1 = k + (i.1 + 3 - k) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hdiff
      omega
  · have hstep : ((i.1 + k - 1) % k + 1) % k = i.1 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : i.1 + k - 1 + 1 = i.1 + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
    rw [hstep] at hm
    by_cases hlast : i.1 + 1 < k
    · rw [Nat.mod_eq_of_lt hlast] at hm; omega
    · have : i.1 + 1 = k := by omega
      rw [this, Nat.mod_self] at hm
      omega

private lemma interval_atFree {V : Type*} {K : SimpleGraph V} (h : IsInterval K) :
    ATFree K := by
  rcases h with ⟨l, r, hlr, hadj⟩
  intro a b c ⟨hab, hbc, hca, hnab, hnbc, hnca, ⟨wab, hwab⟩, ⟨wbc, hwbc⟩, ⟨wca, hwca⟩⟩
  have hdisj : ∀ u v, u ≠ v → ¬ K.Adj u v → r u < l v ∨ r v < l u := by
    intro u v huv hnuv
    by_contra hnot
    push Not at hnot
    exact hnuv ((hadj u v).mpr ⟨huv, hnot.2, hnot.1⟩)
  have hkill : ∀ {x y z : V} (w : K.Walk x y),
      AvoidsClosedNbhd K z w → r x < l z → r z < l y → False := by
    intro x y z w hw hxz hzy
    obtain ⟨u, hu, hhit⟩ := interval_walk_hits_closedNbhd l r hlr hadj w hxz hzy
    rcases hhit with rfl | hadj_uz
    · exact (hw u hu).1 rfl
    · exact (hw u hu).2 hadj_uz
  rcases hdisj a b hab hnab with hab_lr | hba_lr
  · rcases hdisj b c hbc hnbc with hbc_lr | hcb_lr
    · exact hkill wca.reverse (fun u hu => hwca u (by simpa using hu)) hab_lr hbc_lr
    · rcases hdisj a c hca.symm (fun h => hnca h.symm) with hac_lr | hca_lr
      · exact hkill wab hwab hac_lr hcb_lr
      · exact hkill wbc.reverse (fun u hu => hwbc u (by simpa using hu)) hca_lr hab_lr
  · rcases hdisj a c hca.symm (fun h => hnca h.symm) with hac_lr | hca_lr
    · exact hkill wbc hwbc hba_lr hac_lr
    · rcases hdisj b c hbc hnbc with hbc_lr | hcb_lr
      · exact hkill wab.reverse (fun u hu => hwab u (by simpa using hu)) hbc_lr hca_lr
      · exact hkill wca hwca hcb_lr hba_lr

/- ### Section 2b: Induced Paths, Shortest Walks, and Induced Cycle Builders -/

private lemma exists_shortest_walk_in {V : Type*} [Fintype V] {K : SimpleGraph V}
    (S : Set V) {x y : V} {hx : x ∈ S} {hy : y ∈ S}
    (hreach : (K.induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    ∃ w : (K.induce S).Walk ⟨x, hx⟩ ⟨y, hy⟩,
      ∀ w' : (K.induce S).Walk ⟨x, hx⟩ ⟨y, hy⟩, w.length ≤ w'.length := by
  classical
  obtain ⟨w0⟩ := hreach
  have hne : ∃ n : ℕ, ∃ w : (K.induce S).Walk ⟨x, hx⟩ ⟨y, hy⟩, w.length = n := ⟨w0.length, w0, rfl⟩
  let m := Nat.find hne
  obtain ⟨w, hw⟩ := Nat.find_spec hne
  exact ⟨w, fun w' => by rw [hw]; exact Nat.find_min' hne ⟨w', rfl⟩⟩

private lemma walk_getVert_adj_succ {V : Type*} {K : SimpleGraph V} {x y : V}
    (w : K.Walk x y) {i : ℕ} (hi : i < w.length) :
    K.Adj (w.getVert i) (w.getVert (i + 1)) := by
  exact w.adj_getVert_succ hi

private lemma shortest_walk_isInducedPath {V : Type*} {K : SimpleGraph V}
    {x y : V} (w : K.Walk x y) (hmin : ∀ w' : K.Walk x y, w.length ≤ w'.length) :
    IsInducedPath K w.length (fun i : Fin (w.length + 1) => w.getVert i.1) := by
  have hdist_ge : ∀ i j : Fin (w.length + 1), i.1 < j.1 →
      w.getVert i.1 ≠ w.getVert j.1 := by
    intro i j hij heq
    let w1 := w.takeUntil (w.getVert i.1) (w.getVert_mem_support i.1)
    let w2 := w.dropUntil (w.getVert j.1) (w.getVert_mem_support j.1)
    have h1 : (w.take i.1).length = i.1 := by
      rw [SimpleGraph.Walk.take_length]; omega
    have h2 : (w.drop j.1).length = w.length - j.1 := by
      rw [SimpleGraph.Walk.drop_length]
    let w_short : K.Walk x y := (w.take i.1).append ((w.drop j.1).copy heq.symm rfl)
    have hlen : w_short.length = i.1 + (w.length - j.1) := by
      rw [SimpleGraph.Walk.length_append, h1, SimpleGraph.Walk.length_copy, h2]
    have hle := hmin w_short
    omega
  refine ⟨fun i j hij => ?_, fun i j => ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hdist_ge i j hlt hij
    · exact hdist_ge j i hgt hij.symm
  · constructor
    · intro hadj
      by_contra hnot
      push Not at hnot
      rcases lt_or_gt_of_ne (show i.1 ≠ j.1 from fun h => K.loopless.irrefl _ (by
        have hij : i = j := Fin.ext h
        rw [hij] at hadj; exact hadj)) with hlt | hgt
      · have hgap : i.1 + 2 ≤ j.1 := by omega
        let w_short : K.Walk x y :=
          (w.take i.1).append (SimpleGraph.Walk.cons hadj (w.drop j.1))
        have hlen : w_short.length = i.1 + 1 + (w.length - j.1) := by
          simp [w_short, SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_length,
            SimpleGraph.Walk.drop_length]
          omega
        have hle := hmin w_short
        omega
      · have hgap : j.1 + 2 ≤ i.1 := by omega
        let w_short : K.Walk x y :=
          (w.take j.1).append (SimpleGraph.Walk.cons hadj.symm (w.drop i.1))
        have hlen : w_short.length = j.1 + 1 + (w.length - i.1) := by
          simp [w_short, SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_length,
            SimpleGraph.Walk.drop_length]
          omega
        have hle := hmin w_short
        omega
    · rintro (h | h)
      · dsimp only
        have hi : i.1 < w.length := by omega
        have hj : j.1 = i.1 + 1 := h.symm
        rw [hj]
        exact w.adj_getVert_succ hi
      · dsimp only
        have hj : j.1 < w.length := by omega
        have hi : i.1 = j.1 + 1 := h.symm
        rw [hi]
        exact (w.adj_getVert_succ hj).symm

/-- A closed path of length r >= 3 whose endpoints are adjacent yields an induced cycle of length r+1. -/
private lemma inducedCycle_of_closed_path {V : Type*} {K : SimpleGraph V}
    {r : ℕ} (hr : 3 ≤ r) (p : Fin (r + 1) → V)
    (hinj : Function.Injective p)
    (hpath : ∀ i j : Fin (r + 1), ¬ ((i.1 = 0 ∧ j.1 = r) ∨ (j.1 = 0 ∧ i.1 = r)) →
      (K.Adj (p i) (p j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))
    (hclose : K.Adj (p ⟨0, by omega⟩) (p ⟨r, by omega⟩)) :
    IsInducedCycle K (r + 1) p := by
  refine ⟨by omega, hinj, fun i j => ?_⟩
  by_cases h0r : (i.1 = 0 ∧ j.1 = r) ∨ (j.1 = 0 ∧ i.1 = r)
  · rcases h0r with ⟨hi0, hjr⟩ | ⟨hj0, hir⟩
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      have hj : j = ⟨r, by omega⟩ := Fin.ext hjr
      have hpi : p i = p ⟨0, by omega⟩ := congrArg p hi
      have hpj : p j = p ⟨r, by omega⟩ := congrArg p hj
      have hadj : K.Adj (p i) (p j) := by rw [hpi, hpj]; exact hclose
      simp only [hadj, hi0, hjr, true_iff]
      right
      simp
    · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
      have hi : i = ⟨r, by omega⟩ := Fin.ext hir
      have hpi : p i = p ⟨r, by omega⟩ := congrArg p hi
      have hpj : p j = p ⟨0, by omega⟩ := congrArg p hj
      have hadj : K.Adj (p i) (p j) := by rw [hpi, hpj]; exact hclose.symm
      simp only [hadj, hj0, hir, true_iff]
      left
      simp
  · rw [hpath i j h0r]
    constructor
    · rintro (h | h)
      · left; rw [h, Nat.mod_eq_of_lt j.2]
      · right; rw [h, Nat.mod_eq_of_lt i.2]
    · rintro (h | h)
      · by_cases hi : i.1 + 1 < r + 1
        · rw [Nat.mod_eq_of_lt hi] at h; left; exact h
        · have hir : i.1 = r := by omega
          rw [show i.1 + 1 = r + 1 by omega, Nat.mod_self] at h
          exfalso; exact h0r (Or.inr ⟨h.symm, hir⟩)
      · by_cases hj : j.1 + 1 < r + 1
        · rw [Nat.mod_eq_of_lt hj] at h; right; exact h
        · have hjr : j.1 = r := by omega
          rw [show j.1 + 1 = r + 1 by omega, Nat.mod_self] at h
          exfalso; exact h0r (Or.inl ⟨h.symm, hjr⟩)

/-- Two internally disjoint induced paths of lengths a >= 2, b >= 2 sharing endpoints
    with no cross edges form an induced cycle of length a + b >= 4. -/
private lemma inducedCycle_of_two_paths {V : Type*} {K : SimpleGraph V}
    {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (p : Fin (a + 1) → V) (q : Fin (b + 1) → V)
    (hp : IsInducedPath K a p) (hq : IsInducedPath K b q)
    (hstart : p ⟨0, by omega⟩ = q ⟨0, by omega⟩)
    (hend : p ⟨a, by omega⟩ = q ⟨b, by omega⟩)
    (hdisj : ∀ (i : Fin (a + 1)) (j : Fin (b + 1)),
      0 < i.1 → i.1 < a → 0 < j.1 → j.1 < b → p i ≠ q j)
    (hnocross : ∀ (i : Fin (a + 1)) (j : Fin (b + 1)),
      0 < i.1 → i.1 < a → 0 < j.1 → j.1 < b → ¬ K.Adj (p i) (q j)) :
    IsInducedCycle K (a + b) (fun idx : Fin (a + b) =>
      if h : idx.1 ≤ a then p ⟨idx.1, by omega⟩ else q ⟨a + b - idx.1, by omega⟩) := by
  let f : Fin (a + b) → V := fun idx =>
    if h : idx.1 ≤ a then p ⟨idx.1, by omega⟩ else q ⟨a + b - idx.1, by omega⟩
  have hf_le : ∀ idx : Fin (a + b), (h : idx.1 ≤ a) → f idx = p ⟨idx.1, by omega⟩ :=
    fun idx h => dif_pos h
  have hf_gt : ∀ idx : Fin (a + b), (h : ¬ idx.1 ≤ a) → f idx = q ⟨a + b - idx.1, by omega⟩ :=
    fun idx h => dif_neg h
  have hinj : Function.Injective f := by
    intro i j hij
    have hilt := i.2; have hjlt := j.2
    by_cases hi : i.1 ≤ a <;> by_cases hj : j.1 ≤ a
    · rw [hf_le i hi, hf_le j hj] at hij
      have := congrArg Fin.val (hp.1 hij)
      exact Fin.ext this
    · rw [hf_le i hi, hf_gt j hj] at hij
      have hj_lo : 0 < a + b - j.1 := by omega
      have hj_hi : a + b - j.1 < b := by omega
      by_cases hi0 : i.1 = 0
      · have : p ⟨i.1, by omega⟩ = q ⟨0, by omega⟩ := by
          convert hstart using 2; exact Fin.ext hi0
        rw [this] at hij
        have := congrArg Fin.val (hq.1 hij)
        dsimp only at this; omega
      · by_cases hia : i.1 = a
        · have : p ⟨i.1, by omega⟩ = q ⟨b, by omega⟩ := by
            convert hend using 2; exact Fin.ext hia
          rw [this] at hij
          have := congrArg Fin.val (hq.1 hij)
          dsimp only at this; omega
        · exact (hdisj ⟨i.1, by omega⟩ ⟨a + b - j.1, by omega⟩ (show 0 < i.1 by omega) (show i.1 < a by omega) hj_lo hj_hi hij).elim
    · rw [hf_gt i hi, hf_le j hj] at hij
      have hi_lo : 0 < a + b - i.1 := by omega
      have hi_hi : a + b - i.1 < b := by omega
      by_cases hj0 : j.1 = 0
      · have : p ⟨j.1, by omega⟩ = q ⟨0, by omega⟩ := by
          convert hstart using 2; exact Fin.ext hj0
        rw [this] at hij
        have := congrArg Fin.val (hq.1 hij)
        dsimp only at this; omega
      · by_cases hja : j.1 = a
        · have : p ⟨j.1, by omega⟩ = q ⟨b, by omega⟩ := by
            convert hend using 2; exact Fin.ext hja
          rw [this] at hij
          have := congrArg Fin.val (hq.1 hij)
          dsimp only at this; omega
        · exact (hdisj ⟨j.1, by omega⟩ ⟨a + b - i.1, by omega⟩ (show 0 < j.1 by omega) (show j.1 < a by omega) hi_lo hi_hi hij.symm).elim
    · rw [hf_gt i hi, hf_gt j hj] at hij
      have := congrArg Fin.val (hq.1 hij)
      dsimp only at this; exact Fin.ext (by omega)
  refine ⟨by omega, hinj, fun i j => ?_⟩
  change K.Adj (f i) (f j) ↔ _
  have hilt := i.2; have hjlt := j.2
  have hmod_iff : ∀ u v : Fin (a + b),
      ((u.1 + 1) % (a + b) = v.1 ∨ (v.1 + 1) % (a + b) = u.1) ↔
      (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 ∨ (u.1 = a + b - 1 ∧ v.1 = 0) ∨ (v.1 = a + b - 1 ∧ u.1 = 0)) := by
    intro u v
    have hu := u.2; have hv := v.2
    constructor
    · rintro (h | h)
      · by_cases hu1 : u.1 + 1 < a + b
        · rw [Nat.mod_eq_of_lt hu1] at h; exact Or.inl h
        · have : u.1 + 1 = a + b := by omega
          rw [this, Nat.mod_self] at h
          exact Or.inr (Or.inr (Or.inl ⟨by omega, h.symm⟩))
      · by_cases hv1 : v.1 + 1 < a + b
        · rw [Nat.mod_eq_of_lt hv1] at h; exact Or.inr (Or.inl h)
        · have : v.1 + 1 = a + b := by omega
          rw [this, Nat.mod_self] at h
          exact Or.inr (Or.inr (Or.inr ⟨by omega, h.symm⟩))
    · rintro (h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; rw [h, Nat.mod_eq_of_lt hv]
      · right; rw [h, Nat.mod_eq_of_lt hu]
      · left; rw [show u.1 + 1 = a + b by omega, Nat.mod_self, h2]
      · right; rw [show v.1 + 1 = a + b by omega, Nat.mod_self, h2]
  rw [hmod_iff]
  by_cases hi : i.1 ≤ a <;> by_cases hj : j.1 ≤ a
  · rw [hf_le i hi, hf_le j hj, hp.2]
    dsimp only
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rintro (h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr h
      · omega
      · omega
  · rw [hf_le i hi, hf_gt j hj]
    have hj_lo : 0 < a + b - j.1 := by omega
    have hj_hi : a + b - j.1 < b := by omega
    by_cases hi0 : i.1 = 0
    · have hpi : p ⟨i.1, by omega⟩ = q ⟨0, by omega⟩ := by
        convert hstart using 2; exact Fin.ext hi0
      rw [hpi, hq.2]
      dsimp only
      omega
    · by_cases hia : i.1 = a
      · have hpi : p ⟨i.1, by omega⟩ = q ⟨b, by omega⟩ := by
          convert hend using 2; exact Fin.ext hia
        rw [hpi, hq.2]
        dsimp only
        omega
      · constructor
        · intro hadj
          exact (hnocross ⟨i.1, by omega⟩ ⟨a + b - j.1, by omega⟩ (show 0 < i.1 by omega) (show i.1 < a by omega) hj_lo hj_hi hadj).elim
        · intro h; omega
  · rw [hf_gt i hi, hf_le j hj]
    have hi_lo : 0 < a + b - i.1 := by omega
    have hi_hi : a + b - i.1 < b := by omega
    by_cases hj0 : j.1 = 0
    · have hpj : p ⟨j.1, by omega⟩ = q ⟨0, by omega⟩ := by
        convert hstart using 2; exact Fin.ext hj0
      rw [hpj, hq.2]
      dsimp only
      omega
    · by_cases hja : j.1 = a
      · have hpj : p ⟨j.1, by omega⟩ = q ⟨b, by omega⟩ := by
          convert hend using 2; exact Fin.ext hja
        rw [hpj, hq.2]
        dsimp only
        omega
      · constructor
        · intro hadj
          exact (hnocross ⟨j.1, by omega⟩ ⟨a + b - i.1, by omega⟩ (show 0 < j.1 by omega) (show j.1 < a by omega) hi_lo hi_hi hadj.symm).elim
        · intro h; omega
  · rw [hf_gt i hi, hf_gt j hj, hq.2]
    dsimp only
    omega

/-- In a chordal graph, the neighbors of any external vertex w on an induced path form a contiguous interval. -/
private lemma chordal_adj_interval_on_path {V : Type*} {K : SimpleGraph V}
    (hch : IsChordal K) {r : ℕ} (p : Fin (r + 1) → V) (hp : IsInducedPath K r p)
    (w : V) (hw : ∀ i, w ≠ p i)
    {i j k : Fin (r + 1)} (hij : i.1 < j.1) (hjk : j.1 < k.1)
    (hwi : K.Adj w (p i)) (hwk : K.Adj w (p k)) :
    K.Adj w (p j) := by
  classical
  by_contra hnwj
  -- Pick largest i' < j with K.Adj w (p i') and smallest k' > j with K.Adj w (p k')
  let Lset : Finset (Fin (r + 1)) := Finset.univ.filter (fun t => t.1 < j.1 ∧ K.Adj w (p t))
  let Rset : Finset (Fin (r + 1)) := Finset.univ.filter (fun t => j.1 < t.1 ∧ K.Adj w (p t))
  have hLne : Lset.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hwi⟩⟩
  have hRne : Rset.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, hwk⟩⟩
  obtain ⟨i', hi'mem, hi'max⟩ := Finset.exists_max_image Lset (fun t => t.1) hLne
  obtain ⟨k', hk'mem, hk'min⟩ := Finset.exists_min_image Rset (fun t => t.1) hRne
  simp only [Lset, Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hi'mem hk'mem
  have hgap : 2 ≤ k'.1 - i'.1 := by omega
  let a := k'.1 - i'.1
  let psub : Fin (a + 1) → V := fun t => p ⟨i'.1 + t.1, by omega⟩
  let qsub : Fin 3 → V := ![p i', w, p k']
  have hpsub : IsInducedPath K a psub := by
    refine ⟨fun x y hxy => ?_, fun x y => ?_⟩
    · have := congrArg Fin.val (hp.1 hxy)
      dsimp only at this; exact Fin.ext (by omega)
    · rw [hp.2]
      dsimp only
      omega
  have hqsub : IsInducedPath K 2 qsub := by
    have hnik : ¬ K.Adj (p i') (p k') := by
      rw [hp.2]; omega
    refine ⟨fun x y hxy => ?_, fun x y => ?_⟩
    · fin_cases x <;> fin_cases y <;> simp [qsub] at hxy ⊢
      · exact (hw i' hxy.symm).elim
      · have := congrArg Fin.val (hp.1 hxy); omega
      · exact (hw i' hxy).elim
      · exact (hw k' hxy).elim
      · have := congrArg Fin.val (hp.1 hxy); omega
      · exact (hw k' hxy.symm).elim
    · have hnki : ¬ K.Adj (p k') (p i') := fun h => hnik h.symm
      fin_cases x <;> fin_cases y <;>
        simp [qsub, hi'mem.2, hi'mem.2.symm,
          hk'mem.2, hk'mem.2.symm, hnik, hnki]
  have hcyc := inducedCycle_of_two_paths (a := a) (b := 2) hgap (by omega) psub qsub hpsub hqsub
    (by simp [psub, qsub])
    (by simp only [psub, qsub]
        congr 1; exact Fin.ext (by dsimp only [a]; omega))
    (fun t1 t2 ht1lo ht1hi ht2lo ht2hi => by
      have ht2 : t2 = 1 := Fin.ext (show t2.1 = 1 by omega)
      subst ht2
      simp only [psub, qsub, Matrix.cons_val_one]
      exact (hw _).symm)
    (fun t1 t2 ht1lo ht1hi ht2lo ht2hi => by
      have ht2 : t2 = 1 := Fin.ext (show t2.1 = 1 by omega)
      subst ht2
      simp only [psub, qsub, Matrix.cons_val_one]
      intro hadj
      let mid : Fin (r + 1) := ⟨i'.1 + t1.1, by omega⟩
      have hadj' : K.Adj (p mid) w := hadj
      by_cases hmj : mid.1 < j.1
      · have hmem : mid ∈ Lset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj, hadj'.symm⟩
        have := hi'max mid hmem
        dsimp only [mid] at this; omega
      · by_cases hmjeq : mid.1 = j.1
        · have heq : mid = j := Fin.ext hmjeq
          rw [heq] at hadj'
          exact hnwj hadj'.symm
        · have hmem : mid ∈ Rset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hadj'.symm⟩
          have := hk'min mid hmem
          dsimp only [mid] at this; omega)
  exact hch (a + 2) _ hcyc

/- ### Section 3: H is Chordal -/

private lemma H_isChordal {n : ℕ} (hn : 4 ≤ n) (G H : SimpleGraph (Fin n))
    (hG : IsInterval G) (hconnG : G.Connected) (hhyp : Hypomorphic G H) :
    IsChordal H := by
  classical
  rcases hhyp with ⟨σ, cards⟩
  have hdeg_eq : ∀ v : Fin n, G.degree v = H.degree (σ v) := kelly_degrees_eq (by omega) G H σ cards
  have hcard_int : ∀ w : Fin n, IsInterval (H.induce ({w}ᶜ : Set (Fin n))) := by
    intro w
    rcases cards (σ.symm w) with ⟨f⟩
    have h1 : IsInterval (G.induce ({σ.symm w}ᶜ : Set (Fin n))) := isInterval_induce _ hG
    have h2 : IsInterval (H.induce ({σ (σ.symm w)}ᶜ : Set (Fin n))) := isInterval_iso f h1
    rw [Equiv.apply_symm_apply] at h2
    exact h2
  intro k f ⟨hk, hinj, hcyc⟩
  by_cases hkn : k < n
  · -- f misses some vertex w, so f embeds into H - w which is interval -> chordal
    have hex : ∃ w : Fin n, ∀ i : Fin k, f i ≠ w := by
      by_contra hall
      push Not at hall
      have hsurj : Function.Surjective f := hall
      have hle := Fintype.card_le_of_surjective f hsurj
      simp at hle
      omega
    obtain ⟨w, hw⟩ := hex
    have hch_w : IsChordal (H.induce ({w}ᶜ : Set (Fin n))) := interval_isChordal (hcard_int w)
    exact hch_w k (fun i => ⟨f i, hw i⟩)
      ⟨hk, fun i j hij => hinj (congrArg Subtype.val hij), hcyc⟩
  · -- k = n, so f is a bijection and H is 2-regular -> G is 2-regular, contradiction
    have hkeq : k = n := by
      have hle := Fintype.card_le_of_injective f hinj
      simp at hle
      omega
    have hsurj : Function.Surjective f := by
      have hbij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hkeq]⟩
      exact hbij.2
    have hHdeg2 : ∀ v : Fin n, H.degree v = 2 := by
      intro v
      obtain ⟨i, rfl⟩ := hsurj v
      let i1 : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      let i2 : Fin k := ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
      have hne12 : f i1 ≠ f i2 := by
        apply hinj.ne
        intro heq
        have hval : (i.1 + 1) % k = (i.1 + k - 1) % k := congrArg Fin.val heq
        have hi_lt := i.2
        by_cases h0 : i.1 = 0
        · rw [h0] at hval; simp only [zero_add] at hval
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
        · by_cases hlast : i.1 + 1 = k
          · rw [hlast, Nat.mod_self] at hval
            have h1 : i.1 + k - 1 = k + (i.1 - 1) := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hval
            have h1 : i.1 + k - 1 = k + (i.1 - 1) := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hval; omega
      have hnb : H.neighborFinset (f i) = {f i1, f i2} := by
        ext u
        obtain ⟨j, rfl⟩ := hsurj u
        rw [SimpleGraph.mem_neighborFinset, hcyc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (hm | hm)
          · left; exact congrArg f (Fin.ext hm.symm)
          · right
            have hj : j = i2 := by
              apply Fin.ext
              dsimp only [i2]
              have hj_lt := j.2; have hi_lt := i.2
              by_cases h0 : i.1 = 0
              · rw [h0] at hm ⊢
                simp only [zero_add]
                rw [Nat.mod_eq_of_lt (by omega)]
                by_cases hjlast : j.1 + 1 < k
                · rw [Nat.mod_eq_of_lt hjlast] at hm; omega
                · omega
              · have h1 : i.1 + k - 1 = k + (i.1 - 1) := by omega
                rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                by_cases hjlast : j.1 + 1 < k
                · rw [Nat.mod_eq_of_lt hjlast] at hm; omega
                · rw [show j.1 + 1 = k by omega, Nat.mod_self] at hm; omega
            exact congrArg f hj
        · rintro (heq | heq)
          · left; rw [congrArg Fin.val (hinj heq)]
          · right
            rw [congrArg Fin.val (hinj heq)]
            dsimp only [i2]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : i.1 + k - 1 + 1 = i.1 + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair hne12]
    have hGdeg2 : ∀ v : Fin n, G.degree v = 2 := fun v => (hdeg_eq v).trans (hHdeg2 (σ v))
    obtain ⟨v, hv1⟩ := interval_has_deg_le_one_of_max_deg_le_two hn G hG hconnG
      (fun v => le_of_eq (hGdeg2 v))
    have := hGdeg2 v
    omega

/- ### Section 4: Lekkerkerker-Boland Theorem 1 (Chordal + AT-Free -> Interval) -/

def IsSimplicial {V : Type*} (K : SimpleGraph V) (v : V) : Prop :=
  ∀ x y, K.Adj v x → K.Adj v y → x ≠ y → K.Adj x y

/-- Dirac (1961): Every finite chordal graph is complete or has two non-adjacent simplicial vertices. -/
private lemma dirac_simplicial : ∀ (m : ℕ) {V : Type*} [Fintype V] (K : SimpleGraph V),
    Fintype.card V = m → IsChordal K →
    (∀ x y : V, x ≠ y → K.Adj x y) ∨
    (∃ u v : V, u ≠ v ∧ ¬ K.Adj u v ∧ IsSimplicial K u ∧ IsSimplicial K v) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro V _ K hcard hch
    classical
    by_cases hcomp : ∀ x y : V, x ≠ y → K.Adj x y
    · exact Or.inl hcomp
    · right
      push Not at hcomp
      obtain ⟨u0, v0, huv0, hnuv0⟩ := hcomp
      -- Find a minimum-cardinality vertex separator S between u0 and v0
      let SepSet : Finset (Finset V) :=
        Finset.univ.filter (fun S : Finset V =>
          ∃ (hu : u0 ∉ S) (hv : v0 ∉ S),
            ¬ (K.induce ((S : Set V)ᶜ)).Reachable ⟨u0, hu⟩ ⟨v0, hv⟩)
      have hSep_ne : SepSet.Nonempty := by
        let Sall : Finset V := Finset.univ.erase u0 |>.erase v0
        have hu : u0 ∉ Sall := by simp [Sall, huv0]
        have hv : v0 ∉ Sall := by simp [Sall]
        refine ⟨Sall, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv, ?_⟩⟩
        rintro ⟨w⟩
        cases w with
        | nil => exact huv0 rfl
        | @cons _ z _ hadj _ =>
          have hz : z.1 = u0 ∨ z.1 = v0 := by
            have := z.2
            simp [Sall] at this
            tauto
          have hadj' : K.Adj u0 z.1 := hadj
          rcases hz with hzu | hzv
          · rw [hzu] at hadj'; exact K.loopless.irrefl u0 hadj'
          · rw [hzv] at hadj'; exact hnuv0 hadj'
      obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image SepSet Finset.card hSep_ne
      simp only [SepSet, Finset.mem_filter, Finset.mem_univ, true_and] at hSmem
      obtain ⟨huS, hvS, hnosep⟩ := hSmem
      let A : Finset V := Finset.univ.filter (fun x =>
        ∃ hx : x ∉ S, (K.induce ((S : Set V)ᶜ)).Reachable ⟨u0, huS⟩ ⟨x, hx⟩)
      let B : Finset V := Finset.univ.filter (fun x =>
        ∃ hx : x ∉ S, (K.induce ((S : Set V)ᶜ)).Reachable ⟨v0, hvS⟩ ⟨x, hx⟩)
      have huA : u0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS, SimpleGraph.Reachable.refl _⟩
      have hvB : v0 ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS, SimpleGraph.Reachable.refl _⟩
      have hAdisjS : Disjoint A S := by
        rw [Finset.disjoint_left]; intro x hx; simp [A] at hx; exact hx.1
      have hBdisjS : Disjoint B S := by
        rw [Finset.disjoint_left]; intro x hx; simp [B] at hx; exact hx.1
      have hABdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        simp [A] at hxA; simp [B] at hxB
        rcases hxA with ⟨hxS, hr1⟩; rcases hxB with ⟨_, hr2⟩
        exact hnosep (hr1.trans hr2.symm)
      have hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ K.Adj a b := by
        intro a ha b hb hadj
        simp [A] at ha; simp [B] at hb
        rcases ha with ⟨haS, hra⟩; rcases hb with ⟨hbS, hrb⟩
        have hab : (K.induce ((S : Set V)ᶜ)).Reachable ⟨a, haS⟩ ⟨b, hbS⟩ :=
          SimpleGraph.Adj.reachable hadj
        exact hnosep ((hra.trans hab).trans hrb.symm)
      have hAclosed : ∀ a ∈ A, ∀ x : V, K.Adj a x → x ∈ A ∪ S := by
        intro a ha x hadj
        by_cases hxS : x ∈ S
        · exact Finset.mem_union_right _ hxS
        · apply Finset.mem_union_left
          simp [A] at ha ⊢
          rcases ha with ⟨haS, hra⟩
          exact ⟨hxS, hra.trans (SimpleGraph.Adj.reachable hadj)⟩
      have hBclosed : ∀ b ∈ B, ∀ x : V, K.Adj b x → x ∈ B ∪ S := by
        intro b hb x hadj
        by_cases hxS : x ∈ S
        · exact Finset.mem_union_right _ hxS
        · apply Finset.mem_union_left
          simp [B] at hb ⊢
          rcases hb with ⟨hbS, hrb⟩
          exact ⟨hxS, hrb.trans (SimpleGraph.Adj.reachable hadj)⟩
      -- Every s in S has a neighbor in A and a neighbor in B (by minimality of S)
      have hS_adj_AB : ∀ s ∈ S, (∃ a ∈ A, K.Adj s a) ∧ (∃ b ∈ B, K.Adj s b) := by
        intro s hs
        let S' := S.erase s
        have hlt : S'.card < S.card := Finset.card_erase_lt_of_mem hs
        have huS' : u0 ∉ S' := fun h => huS (Finset.mem_of_mem_erase h)
        have hvS' : v0 ∉ S' := fun h => hvS (Finset.mem_of_mem_erase h)
        have hreach' : (K.induce ((S' : Set V)ᶜ)).Reachable ⟨u0, huS'⟩ ⟨v0, hvS'⟩ := by
          by_contra hnr
          have hmem' : S' ∈ SepSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS', hvS', hnr⟩
          have := hSmin S' hmem'
          omega
        obtain ⟨w⟩ := hreach'
        have hs_mem : (⟨s, Finset.notMem_erase s S⟩ : ((S' : Set V)ᶜ : Set V)) ∈ w.support := by
          by_contra hnot
          have hsub : ∀ z ∈ w.support, z.1 ∉ S := by
            intro z hz hzS
            by_cases hzs : z.1 = s
            · have hz_eq : z = ⟨s, Finset.notMem_erase s S⟩ := Subtype.ext hzs
              exact hnot (hz_eq ▸ hz)
            · exact z.2 (Finset.mem_erase.mpr ⟨hzs, hzS⟩)
          let w0 : (K.induce ((S : Set V)ᶜ)).Walk ⟨u0, huS⟩ ⟨v0, hvS⟩ :=
            (w.map (SimpleGraph.Embedding.induce ((S' : Set V)ᶜ)).toHom).induce ((S : Set V)ᶜ)
              (fun z hz => by
                simp only [SimpleGraph.Walk.support_map, List.mem_map] at hz
                rcases hz with ⟨z', hz', rfl⟩
                exact hsub z' hz')
          exact hnosep ⟨w0⟩
        -- Take prefix up to first s and suffix from last s
        let w1 := w.takeUntil ⟨s, Finset.notMem_erase s S⟩ hs_mem
        have hw1_len : 0 < w1.length := by
          by_contra h0
          have hlen0 : w1.length = 0 := by omega
          have heq : u0 = s := congrArg Subtype.val (SimpleGraph.Walk.eq_of_length_eq_zero hlen0)
          exact huS (heq ▸ hs)
        let a_sub := w1.getVert (w1.length - 1)
        have ha_adj_s : K.Adj s a_sub.1 := by
          have hstep := w1.adj_getVert_succ (show w1.length - 1 < w1.length by omega)
          rw [show w1.length - 1 + 1 = w1.length by omega, SimpleGraph.Walk.getVert_length] at hstep
          exact hstep.symm
        have ha_in_A : a_sub.1 ∈ A := by
          let w1' := w1.take (w1.length - 1)
          have hno_s : ∀ z ∈ w1'.support, z.1 ∉ S := by
            intro z hz hzS
            by_cases hzs : z.1 = s
            · have hz_eq : z = ⟨s, Finset.notMem_erase s S⟩ := Subtype.ext hzs
              rw [hz_eq] at hz
              rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz with ⟨idx, hidx_eq, hidx_le⟩
              have hlen_w1' : w1'.length = w1.length - 1 := by
                rw [SimpleGraph.Walk.take_length]; omega
              rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega)] at hidx_eq
              rw [w.getVert_takeUntil hs_mem (by omega : idx ≤ w1.length)] at hidx_eq
              exact SimpleGraph.Walk.getVert_lt_length_takeUntil_ne hs_mem (by omega : idx < w1.length) hidx_eq
            · exact z.2 (Finset.mem_erase.mpr ⟨hzs, hzS⟩)
          have ha_notS : a_sub.1 ∉ S := hno_s a_sub (by
            have : w1'.getVert w1'.length = a_sub := by
              rw [SimpleGraph.Walk.getVert_length]
            rw [← this]; exact w1'.getVert_mem_support _)
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨ha_notS, ⟨(w1'.map (SimpleGraph.Embedding.induce ((S' : Set V)ᶜ)).toHom).induce
            ((S : Set V)ᶜ) (fun z hz => by
              simp only [SimpleGraph.Walk.support_map, List.mem_map] at hz
              rcases hz with ⟨z', hz', rfl⟩
              exact hno_s z' hz')⟩⟩
        -- Symmetrically for B using w.reverse
        let wr := w.reverse
        have hs_mem_r : (⟨s, Finset.notMem_erase s S⟩ : ((S' : Set V)ᶜ : Set V)) ∈ wr.support := by
          simpa [wr] using hs_mem
        let w2 := wr.takeUntil ⟨s, Finset.notMem_erase s S⟩ hs_mem_r
        have hw2_len : 0 < w2.length := by
          by_contra h0
          have hlen0 : w2.length = 0 := by omega
          have heq : v0 = s := congrArg Subtype.val (SimpleGraph.Walk.eq_of_length_eq_zero hlen0)
          exact hvS (heq ▸ hs)
        let b_sub := w2.getVert (w2.length - 1)
        have hb_adj_s : K.Adj s b_sub.1 := by
          have hstep := w2.adj_getVert_succ (show w2.length - 1 < w2.length by omega)
          rw [show w2.length - 1 + 1 = w2.length by omega, SimpleGraph.Walk.getVert_length] at hstep
          exact hstep.symm
        have hb_in_B : b_sub.1 ∈ B := by
          let w2' := w2.take (w2.length - 1)
          have hno_s : ∀ z ∈ w2'.support, z.1 ∉ S := by
            intro z hz hzS
            by_cases hzs : z.1 = s
            · have hz_eq : z = ⟨s, Finset.notMem_erase s S⟩ := Subtype.ext hzs
              rw [hz_eq] at hz
              rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz with ⟨idx, hidx_eq, hidx_le⟩
              have hlen_w2' : w2'.length = w2.length - 1 := by
                rw [SimpleGraph.Walk.take_length]; omega
              rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega)] at hidx_eq
              rw [wr.getVert_takeUntil hs_mem_r (by omega : idx ≤ w2.length)] at hidx_eq
              exact SimpleGraph.Walk.getVert_lt_length_takeUntil_ne hs_mem_r (by omega : idx < w2.length) hidx_eq
            · exact z.2 (Finset.mem_erase.mpr ⟨hzs, hzS⟩)
          have hb_notS : b_sub.1 ∉ S := hno_s b_sub (by
            have : w2'.getVert w2'.length = b_sub := by rw [SimpleGraph.Walk.getVert_length]
            rw [← this]; exact w2'.getVert_mem_support _)
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hb_notS, ⟨(w2'.map (SimpleGraph.Embedding.induce ((S' : Set V)ᶜ)).toHom).induce
            ((S : Set V)ᶜ) (fun z hz => by
              simp only [SimpleGraph.Walk.support_map, List.mem_map] at hz
              rcases hz with ⟨z', hz', rfl⟩
              exact hno_s z' hz')⟩⟩
        exact ⟨⟨a_sub.1, ha_in_A, ha_adj_s⟩, ⟨b_sub.1, hb_in_B, hb_adj_s⟩⟩
      -- Claim: S is a clique
      have hS_clique : ∀ s1 ∈ S, ∀ s2 ∈ S, s1 ≠ s2 → K.Adj s1 s2 := by
        intro s1 hs1 s2 hs2 hne
        by_contra hnadj
        obtain ⟨⟨a1, ha1, hs1a1⟩, ⟨b1, hb1, hs1b1⟩⟩ := hS_adj_AB s1 hs1
        obtain ⟨⟨a2, ha2, hs2a2⟩, ⟨b2, hb2, hs2b2⟩⟩ := hS_adj_AB s2 hs2
        let SA : Set V := (A : Set V) ∪ {s1, s2}
        let SB : Set V := (B : Set V) ∪ {s1, s2}
        have hs1A : s1 ∈ SA := Or.inr (Or.inl rfl)
        have hs2A : s2 ∈ SA := Or.inr (Or.inr rfl)
        have hs1B : s1 ∈ SB := Or.inr (Or.inl rfl)
        have hs2B : s2 ∈ SB := Or.inr (Or.inr rfl)
        have hreachA : (K.induce SA).Reachable ⟨s1, hs1A⟩ ⟨s2, hs2A⟩ := by
          have ha1' := (Finset.mem_filter.mp ha1).2
          have ha2' := (Finset.mem_filter.mp ha2).2
          rcases ha1' with ⟨ha1S, hr1⟩
          rcases ha2' with ⟨ha2S, hr2⟩
          obtain ⟨wa⟩ := hr1.symm.trans hr2
          have hwa_in_A : ∀ z ∈ wa.support, z.1 ∈ SA := by
            intro z hz
            left
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2, hr1.trans ⟨wa.takeUntil z hz⟩⟩
          let wa' : (K.induce SA).Walk ⟨a1, Or.inl ha1⟩ ⟨a2, Or.inl ha2⟩ :=
            (wa.map (SimpleGraph.Embedding.induce ((S : Set V)ᶜ)).toHom).induce SA (fun z hz => by
              simp only [SimpleGraph.Walk.support_map, List.mem_map] at hz
              rcases hz with ⟨z', hz', rfl⟩
              exact hwa_in_A z' hz')
          exact ⟨SimpleGraph.Walk.cons (show (K.induce SA).Adj ⟨s1, hs1A⟩ ⟨a1, Or.inl ha1⟩ from hs1a1)
            (wa'.append (SimpleGraph.Walk.cons (show (K.induce SA).Adj ⟨a2, Or.inl ha2⟩ ⟨s2, hs2A⟩ from hs2a2.symm) .nil))⟩
        have hreachB : (K.induce SB).Reachable ⟨s1, hs1B⟩ ⟨s2, hs2B⟩ := by
          have hb1' := (Finset.mem_filter.mp hb1).2
          have hb2' := (Finset.mem_filter.mp hb2).2
          rcases hb1' with ⟨hb1S, hr1⟩
          rcases hb2' with ⟨hb2S, hr2⟩
          obtain ⟨wb⟩ := hr1.symm.trans hr2
          have hwb_in_B : ∀ z ∈ wb.support, z.1 ∈ SB := by
            intro z hz
            left
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2, hr1.trans ⟨wb.takeUntil z hz⟩⟩
          let wb' : (K.induce SB).Walk ⟨b1, Or.inl hb1⟩ ⟨b2, Or.inl hb2⟩ :=
            (wb.map (SimpleGraph.Embedding.induce ((S : Set V)ᶜ)).toHom).induce SB (fun z hz => by
              simp only [SimpleGraph.Walk.support_map, List.mem_map] at hz
              rcases hz with ⟨z', hz', rfl⟩
              exact hwb_in_B z' hz')
          exact ⟨SimpleGraph.Walk.cons (show (K.induce SB).Adj ⟨s1, hs1B⟩ ⟨b1, Or.inl hb1⟩ from hs1b1)
            (wb'.append (SimpleGraph.Walk.cons (show (K.induce SB).Adj ⟨b2, Or.inl hb2⟩ ⟨s2, hs2B⟩ from hs2b2.symm) .nil))⟩
        obtain ⟨pW, hpWmin⟩ := exists_shortest_walk_in SA hreachA
        obtain ⟨qW, hqWmin⟩ := exists_shortest_walk_in SB hreachB
        have hp_len : 2 ≤ pW.length := by
          by_contra hlt
          have hle1 : pW.length ≤ 1 := by omega
          cases pW with
          | nil => exact hne rfl
          | cons hadj tail =>
            cases tail with
            | nil => exact hnadj hadj
            | cons _ _ => simp at hle1
        have hq_len : 2 ≤ qW.length := by
          by_contra hlt
          have hle1 : qW.length ≤ 1 := by omega
          cases qW with
          | nil => exact hne rfl
          | cons hadj tail =>
            cases tail with
            | nil => exact hnadj hadj
            | cons _ _ => simp at hle1
        have hp_ind := shortest_walk_isInducedPath pW hpWmin
        have hq_ind := shortest_walk_isInducedPath qW hqWmin
        let p : Fin (pW.length + 1) → V := fun i => (pW.getVert i.1).1
        let q : Fin (qW.length + 1) → V := fun j => (qW.getVert j.1).1
        have hp_in_A : ∀ i : Fin (pW.length + 1), 0 < i.1 → i.1 < pW.length → p i ∈ A := by
          intro i hi0 hilen
          rcases (pW.getVert i.1).2 with hA | (h1 | h2)
          · exact hA
          · exfalso
            have h0 : pW.getVert i.1 = pW.getVert 0 := Subtype.ext (by simp [h1])
            have := congrArg Fin.val (hp_ind.1 (a₁ := i) (a₂ := ⟨0, by omega⟩) h0)
            dsimp only at this; omega
          · exfalso
            have hlen : pW.getVert i.1 = pW.getVert pW.length :=
              Subtype.ext (by rw [SimpleGraph.Walk.getVert_length]; exact h2)
            have := congrArg Fin.val (hp_ind.1 (a₁ := i) (a₂ := ⟨pW.length, by omega⟩) hlen)
            dsimp only at this; omega
        have hq_in_B : ∀ j : Fin (qW.length + 1), 0 < j.1 → j.1 < qW.length → q j ∈ B := by
          intro j hj0 hjlen
          rcases (qW.getVert j.1).2 with hB | (h1 | h2)
          · exact hB
          · exfalso
            have h0 : qW.getVert j.1 = qW.getVert 0 := Subtype.ext (by simp [h1])
            have := congrArg Fin.val (hq_ind.1 (a₁ := j) (a₂ := ⟨0, by omega⟩) h0)
            dsimp only at this; omega
          · exfalso
            have hlen : qW.getVert j.1 = qW.getVert qW.length :=
              Subtype.ext (by rw [SimpleGraph.Walk.getVert_length]; exact h2)
            have := congrArg Fin.val (hq_ind.1 (a₁ := j) (a₂ := ⟨qW.length, by omega⟩) hlen)
            dsimp only at this; omega
        have hp_K : IsInducedPath K pW.length p :=
          ⟨fun i j hij => hp_ind.1 (Subtype.ext hij), hp_ind.2⟩
        have hq_K : IsInducedPath K qW.length q :=
          ⟨fun i j hij => hq_ind.1 (Subtype.ext hij), hq_ind.2⟩
        have hcyc := inducedCycle_of_two_paths hp_len hq_len p q hp_K hq_K
          (by simp [p, q])
          (by simp [p, q])
          (fun i j hi0 hia hj0 hjb heq =>
            Finset.disjoint_left.mp hABdisj (hp_in_A i hi0 hia) (heq ▸ hq_in_B j hj0 hjb))
          (fun i j hi0 hia hj0 hjb =>
            hnoAB (p i) (hp_in_A i hi0 hia) (q j) (hq_in_B j hj0 hjb))
        exact hch (pW.length + qW.length) _ hcyc
      -- Apply IH to K[A ∪ S] and K[B ∪ S]
      have hcardAS : Fintype.card ((A ∪ S : Finset V) : Set V) < m := by
        have hce : Fintype.card ((A ∪ S : Finset V) : Set V) = (A ∪ S).card := Fintype.card_coe (A ∪ S)
        rw [hce, ← hcard]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun heq => ?_⟩
        have hv_mem : v0 ∈ A ∪ S := by rw [heq]; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hv_mem with hvA | hvS'
        · exact Finset.disjoint_left.mp hABdisj hvA hvB
        · exact hvS hvS'
      have hcardBS : Fintype.card ((B ∪ S : Finset V) : Set V) < m := by
        have hce : Fintype.card ((B ∪ S : Finset V) : Set V) = (B ∪ S).card := Fintype.card_coe (B ∪ S)
        rw [hce, ← hcard]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun heq => ?_⟩
        have hu_mem : u0 ∈ B ∪ S := by rw [heq]; exact Finset.mem_univ _
        rcases Finset.mem_union.mp hu_mem with huB | huS'
        · exact Finset.disjoint_left.mp hABdisj huA huB
        · exact huS huS'
      have hsimA : ∃ a ∈ A, IsSimplicial K a := by
        have hres := ih _ hcardAS (K.induce ((A ∪ S : Finset V) : Set V)) rfl
          (isChordal_induce _ hch)
        rcases hres with hcompA | ⟨x, y, hxy, hnxy, hxsim, hysim⟩
        · refine ⟨u0, huA, fun p q hup huq hpq => ?_⟩
          have hp_in := hAclosed u0 huA p hup
          have hq_in := hAclosed u0 huA q huq
          exact hcompA ⟨p, hp_in⟩ ⟨q, hq_in⟩ (fun h => hpq (congrArg Subtype.val h))
        · have hexA : (x.1 ∈ A ∧ IsSimplicial (K.induce ((A ∪ S : Finset V) : Set V)) x) ∨
              (y.1 ∈ A ∧ IsSimplicial (K.induce ((A ∪ S : Finset V) : Set V)) y) := by
            by_cases hxA : x.1 ∈ A
            · exact Or.inl ⟨hxA, hxsim⟩
            · have hxS : x.1 ∈ S := by
                rcases Finset.mem_union.mp x.2 with h | h
                · exact (hxA h).elim
                · exact h
              by_cases hyA : y.1 ∈ A
              · exact Or.inr ⟨hyA, hysim⟩
              · have hyS : y.1 ∈ S := by
                  rcases Finset.mem_union.mp y.2 with h | h
                  · exact (hyA h).elim
                  · exact h
                exfalso
                exact hnxy (hS_clique x.1 hxS y.1 hyS (fun h => hxy (Subtype.ext h)))
          rcases hexA with ⟨ha, hsim⟩ | ⟨ha, hsim⟩
          · refine ⟨x.1, ha, fun p q hxp hxq hpq => ?_⟩
            exact hsim ⟨p, hAclosed x.1 ha p hxp⟩ ⟨q, hAclosed x.1 ha q hxq⟩ hxp hxq
              (fun h => hpq (congrArg Subtype.val h))
          · refine ⟨y.1, ha, fun p q hyp hyq hpq => ?_⟩
            exact hsim ⟨p, hAclosed y.1 ha p hyp⟩ ⟨q, hAclosed y.1 ha q hyq⟩ hyp hyq
              (fun h => hpq (congrArg Subtype.val h))
      have hsimB : ∃ b ∈ B, IsSimplicial K b := by
        have hres := ih _ hcardBS (K.induce ((B ∪ S : Finset V) : Set V)) rfl
          (isChordal_induce _ hch)
        rcases hres with hcompB | ⟨x, y, hxy, hnxy, hxsim, hysim⟩
        · refine ⟨v0, hvB, fun p q hvp hvq hpq => ?_⟩
          have hp_in := hBclosed v0 hvB p hvp
          have hq_in := hBclosed v0 hvB q hvq
          exact hcompB ⟨p, hp_in⟩ ⟨q, hq_in⟩ (fun h => hpq (congrArg Subtype.val h))
        · have hexB : (x.1 ∈ B ∧ IsSimplicial (K.induce ((B ∪ S : Finset V) : Set V)) x) ∨
              (y.1 ∈ B ∧ IsSimplicial (K.induce ((B ∪ S : Finset V) : Set V)) y) := by
            by_cases hxB : x.1 ∈ B
            · exact Or.inl ⟨hxB, hxsim⟩
            · have hxS : x.1 ∈ S := by
                rcases Finset.mem_union.mp x.2 with h | h
                · exact (hxB h).elim
                · exact h
              by_cases hyB : y.1 ∈ B
              · exact Or.inr ⟨hyB, hysim⟩
              · have hyS : y.1 ∈ S := by
                  rcases Finset.mem_union.mp y.2 with h | h
                  · exact (hyB h).elim
                  · exact h
                exfalso
                exact hnxy (hS_clique x.1 hxS y.1 hyS (fun h => hxy (Subtype.ext h)))
          rcases hexB with ⟨hb, hsim⟩ | ⟨hb, hsim⟩
          · refine ⟨x.1, hb, fun p q hxp hxq hpq => ?_⟩
            exact hsim ⟨p, hBclosed x.1 hb p hxp⟩ ⟨q, hBclosed x.1 hb q hxq⟩ hxp hxq
              (fun h => hpq (congrArg Subtype.val h))
          · refine ⟨y.1, hb, fun p q hyp hyq hpq => ?_⟩
            exact hsim ⟨p, hBclosed y.1 hb p hyp⟩ ⟨q, hBclosed y.1 hb q hyq⟩ hyp hyq
              (fun h => hpq (congrArg Subtype.val h))
      obtain ⟨a, haA, hsimA'⟩ := hsimA
      obtain ⟨b, hbB, hsimB'⟩ := hsimB
      have hab_ne : a ≠ b := fun h => Finset.disjoint_left.mp hABdisj haA (h ▸ hbB)
      exact ⟨a, b, hab_ne, hnoAB a haA b hbB, hsimA', hsimB'⟩

/-- Deleting a simplicial vertex from a connected graph leaves it connected (when >= 2 vertices). -/
private lemma connected_erase_simplicial {V : Type*} {K : SimpleGraph V}
    (D : Finset V) (hconn : (K.induce (D : Set V)).Connected)
    (d : V) (hd : d ∈ D) (hsim : IsSimplicial (K.induce (D : Set V)) ⟨d, hd⟩)
    (hne : (D.erase d).Nonempty) :
    (K.induce ((D.erase d : Finset V) : Set V)).Connected := by
  classical
  have hne' : Nonempty ((D.erase d : Finset V) : Set V) :=
    let ⟨x, hx⟩ := hne; ⟨⟨x, hx⟩⟩
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  have hxD : x ∈ D := Finset.mem_of_mem_erase hx
  have hyD : y ∈ D := Finset.mem_of_mem_erase hy
  obtain ⟨w0⟩ := hconn ⟨x, hxD⟩ ⟨y, hyD⟩
  -- Take a shortest walk in D from x to y; if it passes through d, shortcut using hsim!
  have hne_len : ∃ n : ℕ, ∃ w : (K.induce (D : Set V)).Walk ⟨x, hxD⟩ ⟨y, hyD⟩, w.length = n :=
    ⟨w0.length, w0, rfl⟩
  obtain ⟨w, hwlen⟩ := Nat.find_spec hne_len
  have hmin : ∀ w' : (K.induce (D : Set V)).Walk ⟨x, hxD⟩ ⟨y, hyD⟩, w.length ≤ w'.length :=
    fun w' => by rw [hwlen]; exact Nat.find_min' hne_len ⟨w', rfl⟩
  have hnotmem : (⟨d, hd⟩ : (D : Set V)) ∉ w.support := by
    intro hmem
    rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem with ⟨i, hi_eq, hi_le⟩
    have hi_pos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      rw [hi0, SimpleGraph.Walk.getVert_zero] at hi_eq
      exact (Finset.mem_erase.mp hx).1 (congrArg Subtype.val hi_eq)
    have hi_lt : i < w.length := by
      by_contra hge
      have hieq : i = w.length := by omega
      rw [hieq, SimpleGraph.Walk.getVert_length] at hi_eq
      exact (Finset.mem_erase.mp hy).1 (congrArg Subtype.val hi_eq)
    have hadj1 : (K.induce (D : Set V)).Adj (w.getVert (i - 1)) ⟨d, hd⟩ := by
      have := w.adj_getVert_succ (show i - 1 < w.length by omega)
      rw [show i - 1 + 1 = i by omega, hi_eq] at this
      exact this
    have hadj2 : (K.induce (D : Set V)).Adj ⟨d, hd⟩ (w.getVert (i + 1)) := by
      have := w.adj_getVert_succ hi_lt
      rw [hi_eq] at this
      exact this
    have hind := shortest_walk_isInducedPath w hmin
    have hne12 : w.getVert (i - 1) ≠ w.getVert (i + 1) := by
      intro heq
      have := congrArg Fin.val (hind.1 (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨i + 1, by omega⟩) heq)
      dsimp only at this; omega
    have hshort : (K.induce (D : Set V)).Adj (w.getVert (i - 1)) (w.getVert (i + 1)) :=
      hsim _ _ hadj1.symm hadj2 hne12
    have hiff := (hind.2 ⟨i - 1, by omega⟩ ⟨i + 1, by omega⟩).mp hshort
    dsimp only at hiff
    omega
  exact ⟨(w.map (SimpleGraph.Embedding.induce (D : Set V)).toHom).induce ((D.erase d : Finset V) : Set V)
    (fun z hz => by
      simp only [SimpleGraph.Walk.support_map, List.mem_map] at hz
      rcases hz with ⟨z', hz', rfl⟩
      exact Finset.mem_erase.mpr ⟨fun h => hnotmem (by convert hz' using 1; exact Subtype.ext h.symm), z'.2⟩)⟩

/-- Component-Clique Lemma: in a chordal graph, if S is a clique and D is a connected set
    disjoint from S such that every s in S has a neighbor in D, then some d in D is adjacent to all of S. -/
private lemma component_clique_lemma {V : Type*} [Fintype V] {K : SimpleGraph V}
    (hch : IsChordal K) (S : Finset V)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → K.Adj x y) :
    ∀ (m : ℕ) (D : Finset V), D.card = m → D.Nonempty → Disjoint D S →
      (K.induce (D : Set V)).Connected →
      (∀ s ∈ S, ∃ d ∈ D, K.Adj d s) →
      ∃ d ∈ D, ∀ s ∈ S, K.Adj d s := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro D hcard hDne hdisj hconn hcov
    classical
    rcases dirac_simplicial (Fintype.card ((D ∪ S : Finset V) : Set V))
      (K.induce ((D ∪ S : Finset V) : Set V)) rfl (isChordal_induce _ hch) with
      hcomp | ⟨x, y, hxy, hnxy, hxsim, hysim⟩
    · obtain ⟨d, hd⟩ := hDne
      refine ⟨d, hd, fun s hs => ?_⟩
      have hne : d ≠ s := fun h => Finset.disjoint_left.mp hdisj hd (h ▸ hs)
      exact hcomp ⟨d, Finset.mem_union_left _ hd⟩ ⟨s, Finset.mem_union_right _ hs⟩
        (fun h => hne (congrArg Subtype.val h))
    · -- At least one of x, y lies in D (since S is a clique)
      have hexD : ∃ d : ((D ∪ S : Finset V) : Set V), d.1 ∈ D ∧
          IsSimplicial (K.induce ((D ∪ S : Finset V) : Set V)) d := by
        by_cases hxD : x.1 ∈ D
        · exact ⟨x, hxD, hxsim⟩
        · have hxS : x.1 ∈ S := by
            rcases Finset.mem_union.mp x.2 with h | h
            · exact (hxD h).elim
            · exact h
          by_cases hyD : y.1 ∈ D
          · exact ⟨y, hyD, hysim⟩
          · have hyS : y.1 ∈ S := by
              rcases Finset.mem_union.mp y.2 with h | h
              · exact (hyD h).elim
              · exact h
            exfalso
            exact hnxy (hS x.1 hxS y.1 hyS (fun h => hxy (Subtype.ext h)))
      obtain ⟨d, hdD, hdsim⟩ := hexD
      by_cases hall : ∀ s ∈ S, K.Adj d.1 s
      · exact ⟨d.1, hdD, hall⟩
      · push Not at hall
        obtain ⟨s0, hs0S, hnds0⟩ := hall
        obtain ⟨d0, hd0D, hd0s0⟩ := hcov s0 hs0S
        have hd0_ne : d0 ≠ d.1 := fun h => hnds0 (h ▸ hd0s0)
        have hD'ne : (D.erase d.1).Nonempty := ⟨d0, Finset.mem_erase.mpr ⟨hd0_ne, hd0D⟩⟩
        -- Since D is connected and d0 != d, d has a neighbor d1 in D \ {d}
        obtain ⟨w⟩ := hconn ⟨d.1, hdD⟩ ⟨d0, hd0D⟩
        have hex_d1 : ∃ d1 ∈ D.erase d.1, K.Adj d.1 d1 := by
          cases w with
          | nil => exact (hd0_ne rfl).elim
          | @cons _ z _ hadj _ =>
            exact ⟨z.1, Finset.mem_erase.mpr ⟨(K.ne_of_adj hadj).symm, z.2⟩, hadj⟩
        obtain ⟨d1, hd1mem, hdd1⟩ := hex_d1
        have hd1D : d1 ∈ D := Finset.mem_of_mem_erase hd1mem
        have hsimD : IsSimplicial (K.induce (D : Set V)) ⟨d.1, hdD⟩ := fun a b ha hb hab =>
          hdsim ⟨a.1, Finset.mem_union_left _ a.2⟩ ⟨b.1, Finset.mem_union_left _ b.2⟩ ha hb
            (fun h => hab (Subtype.ext (congrArg (Subtype.val : ((D ∪ S : Finset V) : Set V) → V) h)))
        have hconn' := connected_erase_simplicial D hconn d.1 hdD hsimD hD'ne
        have hcov' : ∀ s ∈ S, ∃ u ∈ D.erase d.1, K.Adj u s := by
          intro s hs
          by_cases hds : K.Adj d.1 s
          · refine ⟨d1, hd1mem, ?_⟩
            have hd1_ne_s : d1 ≠ s := fun h => Finset.disjoint_left.mp hdisj hd1D (h ▸ hs)
            exact hdsim ⟨d1, Finset.mem_union_left _ hd1D⟩ ⟨s, Finset.mem_union_right _ hs⟩
              hdd1 hds (fun h => hd1_ne_s (congrArg Subtype.val h))
          · obtain ⟨u, huD, hus⟩ := hcov s hs
            exact ⟨u, Finset.mem_erase.mpr ⟨fun h => hds (h ▸ hus), huD⟩, hus⟩
        have hlt : (D.erase d.1).card < m := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hdD
        obtain ⟨u, hu, huS⟩ := ih _ hlt (D.erase d.1) rfl hD'ne
          (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj) hconn' hcov'
        exact ⟨u, Finset.mem_of_mem_erase hu, huS⟩

/-- Width-2 Dilworth Lemma: any finite preorder with no 3 pairwise incomparable elements
    partitions into 2 chains (expressed as a 2-coloring where monochromatic elements are comparable). -/
private lemma width_two_dilworth {α : Type*} [Fintype α] [DecidableEq α]
    (le : α → α → Prop)
    (hrefl : ∀ x, le x x)
    (htrans : ∀ x y z, le x y → le y z → le x z)
    (hw2 : ∀ x y z : α, x ≠ y → y ≠ z → z ≠ x →
      le x y ∨ le y x ∨ le y z ∨ le z y ∨ le z x ∨ le x z) :
    ∃ col : α → Bool, ∀ x y : α, col x = col y → le x y ∨ le y x := by
  classical
  -- Break ties in le using an arbitrary linear order on α to get a strict partial order lt
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let lt (x y : α) : Prop := (le x y ∧ ¬ le y x) ∨ (le x y ∧ le y x ∧ (e x).1 < (e y).1)
  have hlt_irrefl : ∀ x, ¬ lt x x := by
    intro x h; rcases h with ⟨_, h⟩ | ⟨_, _, h⟩
    · exact h (hrefl x)
    · exact Nat.lt_irrefl _ h
  have hlt_trans : ∀ x y z, lt x y → lt y z → lt x z := by
    intro x y z hxy hyz
    have hle_xy : le x y := hxy.elim And.left And.left
    have hle_yz : le y z := hyz.elim And.left And.left
    have hle_xz : le x z := htrans x y z hle_xy hle_yz
    by_cases hzx : le z x
    · right
      have hyx : le y x := htrans y z x hle_yz hzx
      have hzy : le z y := htrans z x y hzx hle_xy
      rcases hxy with ⟨_, hnyx⟩ | ⟨_, _, h1⟩
      · exact (hnyx hyx).elim
      · rcases hyz with ⟨_, hnzy⟩ | ⟨_, _, h2⟩
        · exact (hnzy hzy).elim
        · exact ⟨hle_xz, hzx, Nat.lt_trans h1 h2⟩
    · exact Or.inl ⟨hle_xz, hzx⟩
  have hcomp_iff : ∀ x y, (lt x y ∨ lt y x) ↔ (x ≠ y ∧ (le x y ∨ le y x)) := by
    intro x y
    constructor
    · rintro (h | h)
      · exact ⟨fun heq => hlt_irrefl x (heq ▸ h), Or.inl (h.elim And.left And.left)⟩
      · exact ⟨fun heq => hlt_irrefl x (heq ▸ h), Or.inr (h.elim And.left And.left)⟩
    · rintro ⟨hne, hxy | hyx⟩
      · by_cases hyx : le y x
        · have hne' : (e x).1 ≠ (e y).1 := fun h => hne (e.injective (Fin.ext h))
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · exact Or.inl (Or.inr ⟨hxy, hyx, hlt⟩)
          · exact Or.inr (Or.inr ⟨hyx, hxy, hgt⟩)
        · exact Or.inl (Or.inl ⟨hxy, hyx⟩)
      · by_cases hxy : le x y
        · have hne' : (e x).1 ≠ (e y).1 := fun h => hne (e.injective (Fin.ext h))
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · exact Or.inl (Or.inr ⟨hxy, hyx, hlt⟩)
          · exact Or.inr (Or.inr ⟨hyx, hxy, hgt⟩)
        · exact Or.inr (Or.inl ⟨hyx, hxy⟩)
  -- Incomparability graph I: Adj x y <-> x != y ∧ ¬ le x y ∧ ¬ le y x
  let I : SimpleGraph α := {
    Adj := fun x y => x ≠ y ∧ ¬ le x y ∧ ¬ le y x
    symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
    loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩
  }
  -- Show I has no odd cycle (hence is bipartite -> 2-colorable!)
  have hno_odd_walk : ∀ (x : α) (w : I.Walk x x), Even w.length := by
    by_contra hnot
    push Not at hnot
    have hex : ∃ n : ℕ, ∃ (x : α) (w : I.Walk x x), w.length = n ∧ ¬ Even w.length := by
      rcases hnot with ⟨x, w, hodd⟩; exact ⟨w.length, x, w, rfl, hodd⟩
    let k := Nat.find hex
    obtain ⟨x0, w, hlen, hodd⟩ := Nat.find_spec hex
    have hlen_k : w.length = k := hlen
    have hmin_odd : ∀ (y : α) (w' : I.Walk y y), ¬ Even w'.length → k ≤ w'.length :=
      fun y w' ho => Nat.find_min' hex ⟨y, w', rfl, ho⟩
    have hk_odd : ¬ Even k := by rw [← hlen_k]; exact hodd
    have hk_ge3 : 3 ≤ k := by
      have : k ≠ 0 := fun h => hk_odd (by rw [h]; exact Even.zero)
      have : k ≠ 1 := by
        intro h1
        have : w.length = 1 := hlen_k.trans h1
        cases w with
        | nil => simp at this
        | cons hadj tail =>
          cases tail with
          | nil => exact I.loopless.irrefl _ hadj
          | cons _ _ => simp at this
      have : k ≠ 2 := fun h => hk_odd (by rw [h]; exact ⟨1, rfl⟩)
      omega
    -- Any two non-adjacent vertices on a shortest odd closed walk must be distinct and comparable!
    let f : Fin k → α := fun i => w.getVert i.1
    have hstep_adj : ∀ i : Fin k, I.Adj (f i) (f ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      dsimp only [f]
      by_cases hi : i.1 + 1 < k
      · rw [Nat.mod_eq_of_lt hi]
        exact w.adj_getVert_succ (by omega)
      · have hilast : i.1 + 1 = k := by omega
        rw [hilast, Nat.mod_self]
        have h1 := w.adj_getVert_succ (show i.1 < w.length by omega)
        have h2 : w.getVert (i.1 + 1) = w.getVert 0 := by
          rw [hilast, ← hlen_k, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
        rwa [h2] at h1
    -- Any two vertices at distance 2 along the cycle are distinct and comparable (no triangle in I!)
    have hdist2_comp : ∀ i : Fin k,
        let j : Fin k := ⟨(i.1 + 2) % k, Nat.mod_lt _ (by omega)⟩
        lt (f i) (f j) ∨ lt (f j) (f i) := by
      intro i
      dsimp only
      let i1 : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      let i2 : Fin k := ⟨(i.1 + 2) % k, Nat.mod_lt _ (by omega)⟩
      have hadj01 : I.Adj (f i) (f i1) := hstep_adj i
      have hadj12 : I.Adj (f i1) (f i2) := by
        have h := hstep_adj i1
        have heq : (i1.1 + 1) % k = i2.1 := by
          dsimp only [i1, i2]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        simpa [heq] using h
      have hne02 : f i ≠ f i2 := by
        intro heq
        have hk2 : 2 ≤ w.length := by omega
        have hodd_k2 : ¬ Even (k - 2) := by
          intro ⟨m, hm⟩; exact hk_odd ⟨m + 1, by omega⟩
        by_cases hlt2 : i.1 + 2 < k
        · have heq' : w.getVert i.1 = w.getVert (i.1 + 2) := by
            simpa [f, i2, Nat.mod_eq_of_lt hlt2] using heq
          let w' : I.Walk x0 x0 := (w.take i.1).append ((w.drop (i.1 + 2)).copy heq'.symm rfl)
          have hlen' : w'.length = k - 2 := by
            rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_length,
              SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length, hlen]; omega
          have := hmin_odd x0 w' (by rw [hlen']; exact hodd_k2)
          omega
        · by_cases heq2 : i.1 + 2 = k
          · have heq' : w.getVert i.1 = x0 := by
              have h2 : i2.1 = 0 := by dsimp only [i2]; rw [heq2, Nat.mod_self]
              simpa [f, h2] using heq
            let w' : I.Walk x0 x0 := (w.take i.1).copy rfl heq'
            have hlen' : w'.length = k - 2 := by
              rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length, hlen]; omega
            have := hmin_odd x0 w' (by rw [hlen']; exact hodd_k2)
            omega
          · have hi_last : i.1 = k - 1 := by omega
            have heq' : w.getVert (k - 1) = w.getVert 1 := by
              have h2 : i2.1 = 1 := by
                dsimp only [i2]
                rw [show i.1 + 2 = k + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              simpa [f, hi_last, h2] using heq
            let w1 := w.drop 1
            have hw1len : w1.length = k - 1 := by
              rw [SimpleGraph.Walk.drop_length, hlen]
            have hu_eq : w1.getVert (k - 2) = w.getVert 1 := by
              dsimp only [w1]
              rw [SimpleGraph.Walk.drop_getVert, show 1 + (k - 2) = k - 1 by omega]
              exact heq'
            let w' : I.Walk (w.getVert 1) (w.getVert 1) := (w1.take (k - 2)).copy rfl hu_eq
            have hlen' : w'.length = k - 2 := by
              rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.take_length, hw1len]; omega
            have := hmin_odd _ w' (by rw [hlen']; exact hodd_k2)
            omega
      -- By width 2 on {f i, f i1, f i2}, f i and f i2 must be comparable!
      have hcomp := hw2 (f i) (f i1) (f i2) hadj01.1 hadj12.1 hne02.symm
      have hle02 : le (f i) (f i2) ∨ le (f i2) (f i) := by
        rcases hcomp with h | h | h | h | h | h
        · exact (hadj01.2.1 h).elim
        · exact (hadj01.2.2 h).elim
        · exact (hadj12.2.1 h).elim
        · exact (hadj12.2.2 h).elim
        · exact Or.inr h
        · exact Or.inl h
      exact (hcomp_iff (f i) (f i2)).mpr ⟨hne02, hle02⟩
    -- Notice k >= 5 (since k = 3 gives I.Adj (f 0) (f 2) contradicting hdist2_comp 0!)
    have hnot_adj2 : ∀ i : Fin k, ¬ I.Adj (f i) (f ⟨(i.1 + 2) % k, Nat.mod_lt _ (by omega)⟩) := by
      intro i hadj
      rcases (hcomp_iff _ _).mp (hdist2_comp i) with ⟨_, h | h⟩
      · exact hadj.2.1 h
      · exact hadj.2.2 h
    have hk_ge5 : 5 ≤ k := by
      by_contra hlt5
      have hk3 : k = 3 := by
        have : k ≠ 4 := fun h => hk_odd (by rw [h]; exact ⟨2, rfl⟩)
        omega
      have h02 := hstep_adj ⟨2, by omega⟩
      have hmod : (2 + 1) % k = 0 := by rw [hk3]
      have h20 : I.Adj (f ⟨2, by omega⟩) (f ⟨0, by omega⟩) := by simpa [hmod] using h02
      exact hnot_adj2 ⟨0, by omega⟩ (by simpa [hk3] using h20.symm)
    -- Helper: build a walk of length m from f a to f ((a + m) % k) along the cycle
    have hrec_walk : ∀ (m : ℕ) (a : Fin k),
        ∃ p : I.Walk (f a) (f ⟨(a.1 + m) % k, Nat.mod_lt _ (by omega)⟩), p.length = m := by
      intro m
      induction m with
      | zero =>
        intro a
        have heq : f a = f ⟨(a.1 + 0) % k, Nat.mod_lt _ (by omega)⟩ :=
          congrArg f (Fin.ext (by simp [Nat.mod_eq_of_lt a.2]))
        exact ⟨SimpleGraph.Walk.nil.copy rfl heq, by simp⟩
      | succ m ih =>
        intro a
        let a1 : Fin k := ⟨(a.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
        obtain ⟨p, hplen⟩ := ih a1
        have heq : f ⟨(a1.1 + m) % k, Nat.mod_lt _ (by omega)⟩ =
            f ⟨(a.1 + (m + 1)) % k, Nat.mod_lt _ (by omega)⟩ := by
          congr 1; apply Fin.ext; dsimp only [a1]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, add_comm 1 m]
        exact ⟨SimpleGraph.Walk.cons (hstep_adj a) (p.copy rfl heq), by simp [hplen]⟩
    -- Helper: no chord between f i and f (i + 3) (would give an odd closed walk of length k - 2)
    have hno_chord3 : ∀ i : Fin k, ¬ I.Adj (f i) (f ⟨(i.1 + 3) % k, Nat.mod_lt _ (by omega)⟩) := by
      intro i hadj03
      let i3 : Fin k := ⟨(i.1 + 3) % k, Nat.mod_lt _ (by omega)⟩
      obtain ⟨wrest, hwlen⟩ := hrec_walk (k - 3) i3
      have hend : f ⟨(i3.1 + (k - 3)) % k, Nat.mod_lt _ (by omega)⟩ = f i := by
        congr 1; apply Fin.ext; dsimp only [i3]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i.1 + 3 + (k - 3) = i.1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      let wshort : I.Walk (f i) (f i) := SimpleGraph.Walk.cons hadj03 (wrest.copy rfl hend)
      have hlen_short : wshort.length = k - 2 := by
        simp [wshort, hwlen]; omega
      have hodd_k2 : ¬ Even (k - 2) := fun ⟨m, hm⟩ => hk_odd ⟨m + 1, by omega⟩
      have := hmin_odd (f i) wshort (by rw [hlen_short]; exact hodd_k2)
      omega
    -- Step-by-step orientation propagation: lt (f i) (f (i+2)) -> lt (f (i+1)) (f (i+3))!
    have hprop : ∀ i : Fin k,
        lt (f i) (f ⟨(i.1 + 2) % k, Nat.mod_lt _ (by omega)⟩) →
        lt (f ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)
           (f ⟨(i.1 + 3) % k, Nat.mod_lt _ (by omega)⟩) := by
      intro i hlt02
      let i1 : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      let i2 : Fin k := ⟨(i.1 + 2) % k, Nat.mod_lt _ (by omega)⟩
      let i3 : Fin k := ⟨(i.1 + 3) % k, Nat.mod_lt _ (by omega)⟩
      have h13 : lt (f i1) (f i3) ∨ lt (f i3) (f i1) := by
        have h := hdist2_comp i1
        have heq : (i1.1 + 2) % k = i3.1 := by
          dsimp only [i1, i3]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        simpa [heq] using h
      rcases h13 with hok | hbad
      · exact hok
      · have hadj01 : I.Adj (f i) (f i1) := hstep_adj i
        have hadj23 : I.Adj (f i2) (f i3) := by
          have h := hstep_adj i2
          have heq : (i2.1 + 1) % k = i3.1 := by
            dsimp only [i2, i3]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          simpa [heq] using h
        have hle02 : le (f i) (f i2) := hlt02.elim And.left And.left
        have hle31 : le (f i3) (f i1) := hbad.elim And.left And.left
        have hn03 : ¬ le (f i) (f i3) := fun h => hadj01.2.1 (htrans _ _ _ h hle31)
        have hn30 : ¬ le (f i3) (f i) := fun h => hadj23.2.2 (htrans _ _ _ h hle02)
        have hne03 : f i ≠ f i3 := fun h => hn03 (h ▸ hrefl _)
        exact (hno_chord3 i ⟨hne03, hn03, hn30⟩).elim
    -- Symmetrically for the reverse direction
    have hprop_rev : ∀ i : Fin k,
        lt (f ⟨(i.1 + 2) % k, Nat.mod_lt _ (by omega)⟩) (f i) →
        lt (f ⟨(i.1 + 3) % k, Nat.mod_lt _ (by omega)⟩)
           (f ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
      intro i hlt20
      let i1 : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      let i2 : Fin k := ⟨(i.1 + 2) % k, Nat.mod_lt _ (by omega)⟩
      let i3 : Fin k := ⟨(i.1 + 3) % k, Nat.mod_lt _ (by omega)⟩
      have h13 : lt (f i1) (f i3) ∨ lt (f i3) (f i1) := by
        have h := hdist2_comp i1
        have heq : (i1.1 + 2) % k = i3.1 := by
          dsimp only [i1, i3]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        simpa [heq] using h
      rcases h13 with hbad | hok
      · have hadj01 : I.Adj (f i) (f i1) := hstep_adj i
        have hadj23 : I.Adj (f i2) (f i3) := by
          have h := hstep_adj i2
          have heq : (i2.1 + 1) % k = i3.1 := by
            dsimp only [i2, i3]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          simpa [heq] using h
        have hle20 : le (f i2) (f i) := hlt20.elim And.left And.left
        have hle13 : le (f i1) (f i3) := hbad.elim And.left And.left
        have hn03 : ¬ le (f i) (f i3) := fun h => hadj23.2.1 (htrans _ _ _ hle20 h)
        have hn30 : ¬ le (f i3) (f i) := fun h => hadj01.2.2 (htrans _ _ _ hle13 h)
        have hne03 : f i ≠ f i3 := fun h => hn03 (h ▸ hrefl _)
        exact (hno_chord3 i ⟨hne03, hn03, hn30⟩).elim
      · exact hok
    -- Now start at i = 0: by induction, ALL steps of +2 go the same way, so k steps of +2 give f 0 < f 0!
    rcases hdist2_comp ⟨0, by omega⟩ with h0 | h0
    · have hall : ∀ t : ℕ, lt (f ⟨t % k, Nat.mod_lt _ (by omega)⟩)
          (f ⟨(t + 2) % k, Nat.mod_lt _ (by omega)⟩) := by
        intro t
        induction t with
        | zero => simpa using h0
        | succ t ih =>
          have heq1 : (⟨(t % k + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(t + 2) % k, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by simp [Nat.add_mod])
          have h := hprop ⟨t % k, Nat.mod_lt _ (by omega)⟩ (heq1.symm ▸ ih)
          have ha1 : (⟨(t % k + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(t + 1) % k, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by simp [Nat.add_mod])
          have ha3 : (⟨(t % k + 3) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(t + 1 + 2) % k, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by simp [Nat.add_mod, add_assoc])
          rw [ha1, ha3] at h
          exact h
      have hchain : ∀ m : ℕ, m ≥ 1 →
          lt (f ⟨0, by omega⟩) (f ⟨(2 * m) % k, Nat.mod_lt _ (by omega)⟩) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0; simpa using h0
          · have h1 := ih (by omega)
            have h2 := hall (2 * m)
            have h3 := hlt_trans _ _ _ h1 h2
            convert h3 using 2
            exact Fin.ext (by ring_nf)
      have hloop := hchain k (by omega)
      have hmod0 : (2 * k) % k = 0 := by simp
      rw [show (⟨(2 * k) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ from
        Fin.ext hmod0] at hloop
      exact hlt_irrefl _ hloop
    · have hall : ∀ t : ℕ, lt (f ⟨(t + 2) % k, Nat.mod_lt _ (by omega)⟩)
          (f ⟨t % k, Nat.mod_lt _ (by omega)⟩) := by
        intro t
        induction t with
        | zero => simpa using h0
        | succ t ih =>
          have heq1 : (⟨(t % k + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(t + 2) % k, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by simp [Nat.add_mod])
          have h := hprop_rev ⟨t % k, Nat.mod_lt _ (by omega)⟩ (heq1.symm ▸ ih)
          have ha1 : (⟨(t % k + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(t + 1) % k, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by simp [Nat.add_mod])
          have ha3 : (⟨(t % k + 3) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(t + 1 + 2) % k, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext (by simp [Nat.add_mod, add_assoc])
          rw [ha1, ha3] at h
          exact h
      have hchain : ∀ m : ℕ, m ≥ 1 →
          lt (f ⟨(2 * m) % k, Nat.mod_lt _ (by omega)⟩) (f ⟨0, by omega⟩) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0; simpa using h0
          · have h1 := ih (by omega)
            have h2 := hall (2 * m)
            have h3 := hlt_trans _ _ _ h2 h1
            have hidx : (⟨(2 * (m + 1)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                ⟨(2 * m + 2) % k, Nat.mod_lt _ (by omega)⟩ :=
              Fin.ext (by dsimp only; congr 1)
            rw [hidx]
            exact h3
      have hloop := hchain k (by omega)
      have hmod0 : (2 * k) % k = 0 := by simp
      rw [show (⟨(2 * k) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ from
        Fin.ext hmod0] at hloop
      exact hlt_irrefl _ hloop
  -- Every component of I is 2-colorable by parity of distance from a chosen root in each component!
  let root (x : α) : α := (I.connectedComponentMk x).out
  let col (x : α) : Bool := decide (Even (I.dist (root x) x))
  refine ⟨col, fun x y hcol => ?_⟩
  by_contra hnot
  push Not at hnot
  have hxy : x ≠ y := fun h => hnot.1 (h ▸ hrefl x)
  have hadj : I.Adj x y := ⟨hxy, hnot.1, hnot.2⟩
  have hsame : I.connectedComponentMk x = I.connectedComponentMk y :=
    SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
  have hroot : root x = root y := congrArg Quot.out hsame
  have hreach_x : I.Reachable (root x) x :=
    SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)
  have hreach_y : I.Reachable (root x) y := hreach_x.trans hadj.reachable
  obtain ⟨wx, hwx⟩ := hreach_x.exists_walk_length_eq_dist
  obtain ⟨wy, hwy⟩ := hreach_y.exists_walk_length_eq_dist
  let wloop : I.Walk (root x) (root x) := wx.append (SimpleGraph.Walk.cons hadj wy.reverse)
  have hev := hno_odd_walk (root x) wloop
  have hlen_loop : wloop.length = I.dist (root x) x + 1 + I.dist (root x) y := by
    simp [wloop, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_reverse, hwx, hwy]
    omega
  rw [hlen_loop] at hev
  have hdy : I.dist (root y) y = I.dist (root x) y := by rw [hroot]
  have hpar : Even (I.dist (root x) x) ↔ Even (I.dist (root x) y) := by
    have : decide (Even (I.dist (root x) x)) = decide (Even (I.dist (root y) y)) := hcol
    rw [hdy] at this
    exact decide_eq_decide.mp this
  rw [Nat.even_add, Nat.even_add] at hev
  have hnot1 : ¬ Even (1 : ℕ) := by decide
  tauto

/-- Clique-path representation of a graph K, ending at a specified clique C,
    with every universal vertex of K present in every clique of the list. -/
private structure CliquePath {V : Type*} (K : SimpleGraph V) (C : Finset V) where
  cliques : List (Finset V)
  ne_nil : cliques ≠ []
  last_eq : cliques.getLast ne_nil = C
  is_clique : ∀ Q ∈ cliques, ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → K.Adj x y
  cov_vert : ∀ v : V, ∃ Q ∈ cliques, v ∈ Q
  cov_edge : ∀ x y : V, K.Adj x y → ∃ Q ∈ cliques, x ∈ Q ∧ y ∈ Q
  consec : ∀ (v : V) (i j k : ℕ), (hi : i < cliques.length) → (hj : j < cliques.length) →
    (hk : k < cliques.length) → i ≤ j → j ≤ k →
    v ∈ cliques[i] → v ∈ cliques[k] → v ∈ cliques[j]
  univ_in_all : ∀ u : V, (∀ x : V, x ≠ u → K.Adj u x) → ∀ Q ∈ cliques, u ∈ Q

/-- Convert any CliquePath of K into an interval representation IsInterval K. -/
private lemma isInterval_of_cliquePath {V : Type*} {K : SimpleGraph V} {C : Finset V}
    (cp : CliquePath K C) : IsInterval K := by
  classical
  let posSet (v : V) : Finset (Fin cp.cliques.length) :=
    Finset.univ.filter (fun i => v ∈ cp.cliques[i.1])
  have hpos_ne : ∀ v : V, (posSet v).Nonempty := by
    intro v
    obtain ⟨Q, hQmem, hvQ⟩ := cp.cov_vert v
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hQmem
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvQ⟩⟩
  let lnat (v : V) : ℕ := ((posSet v).image Fin.val).min' ((hpos_ne v).image _)
  let rnat (v : V) : ℕ := ((posSet v).image Fin.val).max' ((hpos_ne v).image _)
  have hl_mem : ∀ v : V, ∃ hi : lnat v < cp.cliques.length, v ∈ cp.cliques[lnat v] := by
    intro v
    have hm := Finset.min'_mem ((posSet v).image Fin.val) ((hpos_ne v).image _)
    rw [Finset.mem_image] at hm
    rcases hm with ⟨i, hi, hval⟩
    rw [Finset.mem_filter] at hi
    have hval' : i.1 = lnat v := hval
    exact ⟨by rw [← hval']; exact i.2, by convert hi.2 using 2; exact hval'.symm⟩
  have hr_mem : ∀ v : V, ∃ hi : rnat v < cp.cliques.length, v ∈ cp.cliques[rnat v] := by
    intro v
    have hm := Finset.max'_mem ((posSet v).image Fin.val) ((hpos_ne v).image _)
    rw [Finset.mem_image] at hm
    rcases hm with ⟨i, hi, hval⟩
    rw [Finset.mem_filter] at hi
    have hval' : i.1 = rnat v := hval
    exact ⟨by rw [← hval']; exact i.2, by convert hi.2 using 2; exact hval'.symm⟩
  have hle : ∀ v : V, lnat v ≤ rnat v := fun v =>
    Finset.min'_le _ _ (Finset.max'_mem _ _)
  have hmem_iff : ∀ (v : V) (i : Fin cp.cliques.length),
      v ∈ cp.cliques[i.1] ↔ lnat v ≤ i.1 ∧ i.1 ≤ rnat v := by
    intro v i
    constructor
    · intro hv
      have hi : i.1 ∈ (posSet v).image Fin.val :=
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
      exact ⟨Finset.min'_le _ _ hi, Finset.le_max' _ _ hi⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨hl_lt, hvl⟩ := hl_mem v
      obtain ⟨hr_lt, hvr⟩ := hr_mem v
      exact cp.consec v (lnat v) i.1 (rnat v) hl_lt i.2 hr_lt h1 h2 hvl hvr
  refine ⟨fun v => (lnat v : ℝ), fun v => (rnat v : ℝ), fun v => Nat.cast_le.mpr (hle v), ?_⟩
  intro x y
  constructor
  · intro hadj
    obtain ⟨Q, hQmem, hxQ, hyQ⟩ := cp.cov_edge x y hadj
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hQmem
    have hx := (hmem_iff x ⟨i, hi⟩).mp hxQ
    have hy := (hmem_iff y ⟨i, hi⟩).mp hyQ
    exact ⟨K.ne_of_adj hadj, Nat.cast_le.mpr (hx.1.trans hy.2), Nat.cast_le.mpr (hy.1.trans hx.2)⟩
  · rintro ⟨hne, h1, h2⟩
    have h1' : lnat x ≤ rnat y := Nat.cast_le.mp h1
    have h2' : lnat y ≤ rnat x := Nat.cast_le.mp h2
    let idx := max (lnat x) (lnat y)
    have hidx_lt : idx < cp.cliques.length := by
      have hxlt := (hr_mem x).1
      have hylt := (hr_mem y).1
      have := hle x; have := hle y
      omega
    have hx_in : x ∈ cp.cliques[idx] :=
      (hmem_iff x ⟨idx, hidx_lt⟩).mpr ⟨le_max_left _ _, max_le (hle x) h2'⟩
    have hy_in : y ∈ cp.cliques[idx] :=
      (hmem_iff y ⟨idx, hidx_lt⟩).mpr ⟨le_max_right _ _, max_le h1' (hle y)⟩
    exact cp.is_clique _ (List.getElem_mem hidx_lt) x hx_in y hy_in hne

/-- Component preorder on components of K - C for a maximal clique C:
    D1 <= D2 iff every u in D2 is adjacent to all of N_K(D1) cap C. -/
private noncomputable def compNbhd {V : Type*} [Fintype V] (K : SimpleGraph V) (C D : Finset V) : Finset V :=
  by classical exact C.filter (fun c => ∃ d ∈ D, K.Adj d c)

private def compLe {V : Type*} [Fintype V] (K : SimpleGraph V) (C D1 D2 : Finset V) : Prop :=
  D1 = D2 ∨ ∀ u ∈ D2, ∀ c ∈ compNbhd K C D1, K.Adj u c

/-- 3-Component Lemma: for a maximal clique C of a chordal AT-free graph K,
    among any 3 distinct components of K - C, at least two are compLe-comparable. -/
private lemma three_comp_comparable {V : Type*} [Fintype V] {K : SimpleGraph V}
    (hch : IsChordal K) (hat : ATFree K)
    (C : Finset V)
    (hC_clq : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → K.Adj x y)
    (hC_max : ∀ v : V, v ∉ C → ∃ c ∈ C, ¬ K.Adj v c)
    (D1 D2 D3 : Finset V)
    (hDne : D1.Nonempty ∧ D2.Nonempty ∧ D3.Nonempty)
    (hDdisjC : Disjoint D1 C ∧ Disjoint D2 C ∧ Disjoint D3 C)
    (hDconn : (K.induce (D1 : Set V)).Connected ∧ (K.induce (D2 : Set V)).Connected ∧
              (K.induce (D3 : Set V)).Connected)
    (hDnoedge : (∀ x ∈ D1, ∀ y ∈ D2, ¬ K.Adj x y) ∧
                (∀ x ∈ D2, ∀ y ∈ D3, ¬ K.Adj x y) ∧
                (∀ x ∈ D3, ∀ y ∈ D1, ¬ K.Adj x y))
    (hDdisj : Disjoint D1 D2 ∧ Disjoint D2 D3 ∧ Disjoint D3 D1) :
    compLe K C D1 D2 ∨ compLe K C D2 D1 ∨
    compLe K C D2 D3 ∨ compLe K C D3 D2 ∨
    compLe K C D3 D1 ∨ compLe K C D1 D3 := by
  classical
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hn12, hn21, hn23, hn32, hn31, hn13⟩
  -- Helper: given component D with two other components E1, E2 not <= D, find w in D missing a nbhd of each
  have hex_miss : ∀ (D E1 E2 : Finset V),
      D.Nonempty → Disjoint D C → (K.induce (D : Set V)).Connected →
      ¬ compLe K C E1 D → ¬ compLe K C E2 D →
      ∃ w ∈ D, (∃ c1 ∈ compNbhd K C E1, ¬ K.Adj w c1) ∧
               (∃ c2 ∈ compNbhd K C E2, ¬ K.Adj w c2) := by
    intro D E1 E2 hne hdisj hconn hnE1 hnE2
    by_contra hnone
    push Not at hnone
    -- Every u in D covers either N(E1) or N(E2)
    have hnot_all1 : ∃ b2 ∈ D, ∃ c1 ∈ compNbhd K C E1, ¬ K.Adj b2 c1 := by
      by_contra h
      push Not at h
      exact hnE1 (Or.inr h)
    have hnot_all2 : ∃ b1 ∈ D, ∃ c2 ∈ compNbhd K C E2, ¬ K.Adj b1 c2 := by
      by_contra h
      push Not at h
      exact hnE2 (Or.inr h)
    obtain ⟨b2, hb2D, c1, hc1E1, hnb2c1⟩ := hnot_all1
    obtain ⟨b1, hb1D, c2, hc2E2, hnb1c2⟩ := hnot_all2
    have hb1_c1 : K.Adj b1 c1 := by
      by_contra h; exact hnb1c2 (hnone b1 hb1D ⟨c1, hc1E1, h⟩ c2 hc2E2)
    have hb2_c2 : K.Adj b2 c2 := by
      by_contra h; exact h (hnone b2 hb2D ⟨c1, hc1E1, hnb2c1⟩ c2 hc2E2)
    have hc1C : c1 ∈ C := (Finset.mem_filter.mp hc1E1).1
    have hc2C : c2 ∈ C := (Finset.mem_filter.mp hc2E2).1
    have hc1_ne_c2 : c1 ≠ c2 := fun h => hnb1c2 (h ▸ hb1_c1)
    have hc12 : K.Adj c1 c2 := hC_clq c1 hc1C c2 hc2C hc1_ne_c2
    have hb1_ne_b2 : b1 ≠ b2 := fun h => hnb2c1 (h ▸ hb1_c1)
    have hnb1b2 : ¬ K.Adj b1 b2 := by
      intro hb12
      -- (b1, c1, c2, b2) is an induced C_4!
      let f : Fin 4 → V := ![b1, c1, c2, b2]
      have hinj : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
        · exact (Finset.disjoint_left.mp hdisj hb1D (hij ▸ hc1C)).elim
        · exact (Finset.disjoint_left.mp hdisj hb1D (hij ▸ hc2C)).elim
        · exact (hb1_ne_b2 hij).elim
        · exact (Finset.disjoint_left.mp hdisj hb1D (hij.symm ▸ hc1C)).elim
        · exact (hc1_ne_c2 hij).elim
        · exact (Finset.disjoint_left.mp hdisj hb2D (hij.symm ▸ hc1C)).elim
        · exact (Finset.disjoint_left.mp hdisj hb1D (hij.symm ▸ hc2C)).elim
        · exact (hc1_ne_c2 hij.symm).elim
        · exact (Finset.disjoint_left.mp hdisj hb2D (hij.symm ▸ hc2C)).elim
        · exact (hb1_ne_b2 hij.symm).elim
        · exact (Finset.disjoint_left.mp hdisj hb2D (hij ▸ hc1C)).elim
        · exact (Finset.disjoint_left.mp hdisj hb2D (hij ▸ hc2C)).elim
      apply hch 4 f
      refine ⟨le_refl 4, hinj, fun i j => ?_⟩
      have hnc2b1 : ¬ K.Adj c2 b1 := fun h => hnb1c2 h.symm
      have hnc1b2 : ¬ K.Adj c1 b2 := fun h => hnb2c1 h.symm
      fin_cases i <;> fin_cases j <;>
        simp [f, hb1_c1, hb1_c1.symm, hc12, hc12.symm,
          hb2_c2, hb2_c2.symm, hb12, hb12.symm, hnb1c2, hnc2b1,
          hnb2c1, hnc1b2]
    -- By Component-Clique Lemma + maximality of C, there exists c0 in C \ N(D)
    have hex_c0 : ∃ c0 ∈ C, ∀ u ∈ D, ¬ K.Adj u c0 := by
      by_contra hall
      push Not at hall
      obtain ⟨d, hdD, hdC⟩ := component_clique_lemma hch C hC_clq D.card D rfl hne hdisj hconn hall
      obtain ⟨c, hcC, hndc⟩ := hC_max d (fun h => Finset.disjoint_left.mp hdisj hdD h)
      exact hndc (hdC c hcC)
    obtain ⟨c0, hc0C, hc0_noD⟩ := hex_c0
    have hc0_ne_c1 : c0 ≠ c1 := fun h => hc0_noD b1 hb1D (h ▸ hb1_c1)
    have hc0_ne_c2 : c0 ≠ c2 := fun h => hc0_noD b2 hb2D (h ▸ hb2_c2)
    have hc0c1 : K.Adj c0 c1 := hC_clq c0 hc0C c1 hc1C hc0_ne_c1
    have hc0c2 : K.Adj c0 c2 := hC_clq c0 hc0C c2 hc2C hc0_ne_c2
    -- {c0, b1, b2} is an AT!
    obtain ⟨wD⟩ := hconn ⟨b1, hb1D⟩ ⟨b2, hb2D⟩
    apply hat c0 b1 b2
    refine ⟨fun h => Finset.disjoint_left.mp hdisj hb1D (h ▸ hc0C),
      hb1_ne_b2,
      fun h => Finset.disjoint_left.mp hdisj hb2D (h.symm ▸ hc0C),
      fun h => hc0_noD b1 hb1D h.symm,
      hnb1b2,
      hc0_noD b2 hb2D,
      ⟨SimpleGraph.Walk.cons hc0c1 (SimpleGraph.Walk.cons hb1_c1.symm .nil), fun u hu => by
        simp at hu
        rcases hu with rfl | rfl | rfl
        · exact ⟨fun h => Finset.disjoint_left.mp hdisj hb2D (h ▸ hc0C), fun h => hc0_noD b2 hb2D h.symm⟩
        · exact ⟨fun h => Finset.disjoint_left.mp hdisj hb2D (h ▸ hc1C), fun h => hnb2c1 h.symm⟩
        · exact ⟨hb1_ne_b2, hnb1b2⟩⟩,
      ⟨wD.map (SimpleGraph.Embedding.induce (D : Set V)).toHom, fun u hu => by
        rcases mem_support_map_induce wD hu with ⟨z, _, rfl⟩
        exact ⟨fun h => Finset.disjoint_left.mp hdisj z.2 (h ▸ hc0C), hc0_noD z.1 z.2⟩⟩,
      ⟨SimpleGraph.Walk.cons hb2_c2 (SimpleGraph.Walk.cons hc0c2.symm .nil), fun u hu => by
        simp at hu
        rcases hu with rfl | rfl | rfl
        · exact ⟨hb1_ne_b2.symm, fun h => hnb1b2 h.symm⟩
        · exact ⟨fun h => Finset.disjoint_left.mp hdisj hb1D (h ▸ hc2C), fun h => hnb1c2 h.symm⟩
        · exact ⟨fun h => Finset.disjoint_left.mp hdisj hb1D (h ▸ hc0C), fun h => hc0_noD b1 hb1D h.symm⟩⟩⟩
  obtain ⟨w1, hw1, ⟨c21, hc21, hnw1c21⟩, ⟨c31, hc31, hnw1c31⟩⟩ :=
    hex_miss D1 D2 D3 hDne.1 hDdisjC.1 hDconn.1 hn21 hn31
  obtain ⟨w2, hw2, ⟨c12, hc12, hnw2c12⟩, ⟨c32, hc32, hnw2c32⟩⟩ :=
    hex_miss D2 D1 D3 hDne.2.1 hDdisjC.2.1 hDconn.2.1 hn12 hn32
  obtain ⟨w3, hw3, ⟨c13, hc13, hnw3c13⟩, ⟨c23, hc23, hnw3c23⟩⟩ :=
    hex_miss D3 D1 D2 hDne.2.2 hDdisjC.2.2 hDconn.2.2 hn13 hn23
  -- Helper to connect wi to wj through C avoiding N[wk]
  have mkWalk : ∀ {Di Dj Dk : Finset V} {wi wj wk : V} {ci cj : V},
      wi ∈ Di → wj ∈ Dj → wk ∈ Dk →
      (K.induce (Di : Set V)).Connected → (K.induce (Dj : Set V)).Connected →
      Disjoint Di Dk → Disjoint Dj Dk → Disjoint Dk C →
      (∀ x ∈ Di, ∀ z ∈ Dk, ¬ K.Adj x z) → (∀ y ∈ Dj, ∀ z ∈ Dk, ¬ K.Adj y z) →
      ci ∈ compNbhd K C Di → cj ∈ compNbhd K C Dj →
      ¬ K.Adj wk ci → ¬ K.Adj wk cj →
      ∃ w : K.Walk wi wj, AvoidsClosedNbhd K wk w := by
    intro Di Dj Dk wi wj wk ci cj hwi hwj hwk hci_conn hcj_conn hdik hdjk hdkc hnoik hnojk hci hcj hnki hnkj
    rcases Finset.mem_filter.mp hci with ⟨hciC, di, hdiDi, hdici⟩
    rcases Finset.mem_filter.mp hcj with ⟨hcjC, dj, hdjDj, hdj_cj⟩
    obtain ⟨wi_walk⟩ := hci_conn ⟨wi, hwi⟩ ⟨di, hdiDi⟩
    obtain ⟨wj_walk⟩ := hcj_conn ⟨dj, hdjDj⟩ ⟨wj, hwj⟩
    let wi' := wi_walk.map (SimpleGraph.Embedding.induce (Di : Set V)).toHom
    let wj' := wj_walk.map (SimpleGraph.Embedding.induce (Dj : Set V)).toHom
    have hmid : ∃ wm : K.Walk ci cj, ∀ u ∈ wm.support, u = ci ∨ u = cj := by
      by_cases hceq : ci = cj
      · subst hceq; exact ⟨.nil, fun u hu => by simp at hu; exact Or.inl hu⟩
      · exact ⟨SimpleGraph.Walk.cons (hC_clq ci hciC cj hcjC hceq) .nil, fun u hu => by simp at hu; exact hu⟩
    obtain ⟨wm, hwm⟩ := hmid
    let wfull : K.Walk wi wj :=
      wi'.append (SimpleGraph.Walk.cons hdici (wm.append (SimpleGraph.Walk.cons hdj_cj.symm wj')))
    refine ⟨wfull, fun u hu => ?_⟩
    dsimp only [wfull] at hu
    have hmem := (SimpleGraph.Walk.mem_support_append_iff _ _).mp hu
    rcases hmem with hu1 | hu2
    · rcases mem_support_map_induce_val wi_walk hu1 with ⟨z, _, hz⟩
      subst hz
      exact ⟨fun h => Finset.disjoint_left.mp hdik z.2 (h ▸ hwk), hnoik z.1 z.2 wk hwk⟩
    · rcases List.mem_cons.mp hu2 with hu_eq | hu3
      · rw [hu_eq]; exact ⟨fun h => by change di = wk at h; exact Finset.disjoint_left.mp hdik hdiDi (h ▸ hwk), hnoik di hdiDi wk hwk⟩
      · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hu3 with hum | hu4
        · rcases hwm u hum with rfl | rfl
          · exact ⟨fun h => Finset.disjoint_left.mp hdkc hwk (h ▸ hciC), fun h => hnki h.symm⟩
          · exact ⟨fun h => Finset.disjoint_left.mp hdkc hwk (h ▸ hcjC), fun h => hnkj h.symm⟩
        · rcases List.mem_cons.mp hu4 with hu_eq | hu5
          · rw [hu_eq]; exact ⟨fun h => Finset.disjoint_left.mp hdkc hwk (h ▸ hcjC), fun h => hnkj h.symm⟩
          · rcases mem_support_map_induce_val wj_walk hu5 with ⟨z, _, hz⟩
            subst hz
            exact ⟨fun h => Finset.disjoint_left.mp hdjk z.2 (h ▸ hwk), hnojk z.1 z.2 wk hwk⟩
  have hw12 := mkWalk hw1 hw2 hw3 hDconn.1 hDconn.2.1 hDdisj.2.2.symm hDdisj.2.1 hDdisjC.2.2
    (fun x hx z hz h => hDnoedge.2.2 z hz x hx h.symm) hDnoedge.2.1 hc13 hc23 hnw3c13 hnw3c23
  have hw23 := mkWalk hw2 hw3 hw1 hDconn.2.1 hDconn.2.2 hDdisj.1.symm hDdisj.2.2 hDdisjC.1
    (fun x hx z hz h => hDnoedge.1 z hz x hx h.symm) hDnoedge.2.2 hc21 hc31 hnw1c21 hnw1c31
  have hw31 := mkWalk hw3 hw1 hw2 hDconn.2.2 hDconn.1 hDdisj.2.1.symm hDdisj.1 hDdisjC.2.1
    (fun x hx z hz h => hDnoedge.2.1 z hz x hx h.symm) hDnoedge.1 hc32 hc12 hnw2c32 hnw2c12
  exact hat w1 w2 w3
    ⟨fun h => Finset.disjoint_left.mp hDdisj.1 hw1 (h ▸ hw2),
    fun h => Finset.disjoint_left.mp hDdisj.2.1 hw2 (h ▸ hw3),
    fun h => Finset.disjoint_left.mp hDdisj.2.2 hw3 (h ▸ hw1),
    hDnoedge.1 w1 hw1 w2 hw2,
    hDnoedge.2.1 w2 hw2 w3 hw3,
    hDnoedge.2.2 w3 hw3 w1 hw1,
    hw12, hw23, hw31⟩

/-- Helper: partition of V \ C into connected components of K - C as a Finset of Finsets. -/
private noncomputable def compFinsets {V : Type*} [Fintype V] (K : SimpleGraph V) (C : Finset V) :
    Finset (Finset V) :=
  by
    classical
    let R := K.induce ((C : Set V)ᶜ)
    exact Finset.univ.image (fun cc : R.ConnectedComponent =>
      Finset.univ.filter (fun v : V => ∃ hv : v ∉ C, R.connectedComponentMk ⟨v, hv⟩ = cc))

private lemma mem_compFinsets_props {V : Type*} [Fintype V] (K : SimpleGraph V) (C : Finset V)
    {D : Finset V} (hD : D ∈ compFinsets K C) :
    D.Nonempty ∧ Disjoint D C ∧ (K.induce (D : Set V)).Connected ∧
    (∀ u ∈ D, ∀ v : V, v ∉ C → K.Adj u v → v ∈ D) := by
  classical
  simp only [compFinsets, Finset.mem_image, Finset.mem_univ, true_and] at hD
  rcases hD with ⟨cc, rfl⟩
  let R := K.induce ((C : Set V)ᶜ)
  have hne : (Finset.univ.filter (fun v : V => ∃ hv : v ∉ C, R.connectedComponentMk ⟨v, hv⟩ = cc)).Nonempty := by
    obtain ⟨⟨x, hx⟩, hcc⟩ := cc.exists_rep
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hcc⟩⟩
  have hdisj : Disjoint (Finset.univ.filter (fun v : V => ∃ hv : v ∉ C, R.connectedComponentMk ⟨v, hv⟩ = cc)) C := by
    rw [Finset.disjoint_left]
    intro v hv
    exact (Finset.mem_filter.mp hv).2.1
  have hclosed : ∀ u ∈ Finset.univ.filter (fun v : V => ∃ hv : v ∉ C, R.connectedComponentMk ⟨v, hv⟩ = cc),
      ∀ v : V, v ∉ C → K.Adj u v →
      v ∈ Finset.univ.filter (fun v : V => ∃ hv : v ∉ C, R.connectedComponentMk ⟨v, hv⟩ = cc) := by
    intro u hu v hvC huv
    rcases (Finset.mem_filter.mp hu).2 with ⟨huC, hcc⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvC, ?_⟩
    rw [← hcc]
    exact (SimpleGraph.ConnectedComponent.eq.mpr
      (SimpleGraph.Adj.reachable (show R.Adj ⟨u, huC⟩ ⟨v, hvC⟩ from huv))).symm
  have hconn : (K.induce ((Finset.univ.filter (fun v : V =>
      ∃ hv : v ∉ C, R.connectedComponentMk ⟨v, hv⟩ = cc) : Finset V) : Set V)).Connected := by
    have : Nonempty ((Finset.univ.filter (fun v : V =>
        ∃ hv : v ∉ C, R.connectedComponentMk ⟨v, hv⟩ = cc) : Finset V) : Set V) :=
      let ⟨x, hx⟩ := hne; ⟨⟨x, hx⟩⟩
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
    rcases (Finset.mem_filter.mp hx).2 with ⟨hxC, hcx⟩
    rcases (Finset.mem_filter.mp hy).2 with ⟨hyC, hcy⟩
    have hreach : R.Reachable ⟨x, hxC⟩ ⟨y, hyC⟩ :=
      SimpleGraph.ConnectedComponent.exact (hcx.trans hcy.symm)
    obtain ⟨w⟩ := hreach
    have hsub : ∀ z ∈ w.support, z.1 ∈ Finset.univ.filter (fun v : V =>
        ∃ hv : v ∉ C, R.connectedComponentMk ⟨v, hv⟩ = cc) := by
      intro z hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2, ?_⟩
      rw [← hcx]
      exact (SimpleGraph.ConnectedComponent.eq.mpr ⟨w.takeUntil z hz⟩).symm
    exact ⟨(w.map (SimpleGraph.Embedding.induce ((C : Set V)ᶜ)).toHom).induce _ (fun z hz => by
      simp only [SimpleGraph.Walk.support_map, List.mem_map] at hz
      rcases hz with ⟨z', hz', rfl⟩
      exact hsub z' hz')⟩
  exact ⟨hne, hdisj, hconn, hclosed⟩

private lemma compFinsets_disjoint_and_noedge {V : Type*} [Fintype V] (K : SimpleGraph V)
    (C : Finset V) {D1 D2 : Finset V} (h1 : D1 ∈ compFinsets K C) (h2 : D2 ∈ compFinsets K C)
    (hne : D1 ≠ D2) :
    Disjoint D1 D2 ∧ ∀ x ∈ D1, ∀ y ∈ D2, ¬ K.Adj x y := by
  classical
  simp only [compFinsets, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
  rcases h1 with ⟨c1, rfl⟩
  rcases h2 with ⟨c2, rfl⟩
  have hcne : c1 ≠ c2 := fun h => hne (by rw [h])
  refine ⟨?_, fun x hx1 y hy2 hadj => ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases (Finset.mem_filter.mp hx1).2 with ⟨hxC, h1'⟩
    rcases (Finset.mem_filter.mp hx2).2 with ⟨_, h2'⟩
    exact hcne (h1'.symm.trans h2')
  rcases (Finset.mem_filter.mp hx1).2 with ⟨hxC, h1'⟩
  rcases (Finset.mem_filter.mp hy2).2 with ⟨hyC, h2'⟩
  have heq : (K.induce ((C : Set V)ᶜ)).connectedComponentMk ⟨x, hxC⟩ =
      (K.induce ((C : Set V)ᶜ)).connectedComponentMk ⟨y, hyC⟩ :=
    SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj)
  exact hcne (h1'.symm.trans (heq.trans h2'))

private lemma compFinsets_cover {V : Type*} [Fintype V] (K : SimpleGraph V) (C : Finset V)
    {v : V} (hv : v ∉ C) : ∃ D ∈ compFinsets K C, v ∈ D := by
  classical
  let R := K.induce ((C : Set V)ᶜ)
  refine ⟨Finset.univ.filter (fun x : V => ∃ hx : x ∉ C,
      R.connectedComponentMk ⟨x, hx⟩ = R.connectedComponentMk ⟨v, hv⟩), ?_, ?_⟩
  · simp only [compFinsets, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨R.connectedComponentMk ⟨v, hv⟩, rfl⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, rfl⟩

/-- Transitivity of compLe on nonempty subsets. -/
private lemma compLe_trans {V : Type*} [Fintype V] {K : SimpleGraph V} {C D1 D2 D3 : Finset V}
    (hD2 : D2.Nonempty) (h12 : compLe K C D1 D2) (h23 : compLe K C D2 D3) :
    compLe K C D1 D3 := by
  classical
  rcases h12 with rfl | h12
  · exact h23
  · rcases h23 with rfl | h23
    · exact Or.inr h12
    · right
      obtain ⟨u0, hu0⟩ := hD2
      intro w hw c hc1
      have hc2 : c ∈ compNbhd K C D2 := by
        simp only [compNbhd, Finset.mem_filter] at hc1 ⊢
        exact ⟨hc1.1, u0, hu0, h12 u0 hu0 c (Finset.mem_filter.mpr hc1)⟩
      exact h23 w hw c hc2

/-- Sort a finite subset of a total preorder into a chain list [D_1, ..., D_p]. -/
private lemma exists_chain_list {α : Type*} [DecidableEq α] (le : α → α → Prop)
    (htrans : ∀ x y z, le x y → le y z → le x z)
    (htot : ∀ x y, le x y ∨ le y x) :
    ∀ (S : Finset α), ∃ L : List α,
      L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ S) ∧
      ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → le L[i] L[j] := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨[], List.nodup_nil, by simp, fun i j hi _ _ => by simp at hi⟩
  | @insert a s ha ih =>
    obtain ⟨L, hnodup, hmem, hord⟩ := ih
    -- Insert a into L at the first position where le a L[i]
    have hinsert : ∀ (M : List α), M.Nodup → a ∉ M →
        (∀ i j (hi : i < M.length) (hj : j < M.length), i < j → le M[i] M[j]) →
        ∃ M' : List α, M'.Nodup ∧ (∀ x, x ∈ M' ↔ x = a ∨ x ∈ M) ∧
          ∀ i j (hi : i < M'.length) (hj : j < M'.length), i < j → le M'[i] M'[j] := by
      intro M
      induction M with
      | nil =>
        intro _ _ _
        refine ⟨[a], List.nodup_singleton a, by simp, fun i j hi hj hij => by simp at hi hj; omega⟩
      | cons b t iht =>
        intro hnd hna hordM
        rcases htot a b with hab | hba
        · refine ⟨a :: b :: t, List.nodup_cons.mpr ⟨hna, hnd⟩, by simp, ?_⟩
          intro i j hi hj hij
          simp only [List.length_cons] at hi hj
          cases i with
          | zero =>
            cases j with
            | zero => omega
            | succ j' =>
              cases j' with
              | zero => exact hab
              | succ j'' =>
                have hb_j := hordM 0 (j'' + 1) (by simp) (by simp; omega) (by omega)
                exact htrans a b _ hab hb_j
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              exact hordM i' j' (by simp; omega) (by simp; omega) (by omega)
        · have hnd_t := (List.nodup_cons.mp hnd).2
          have hna_t : a ∉ t := fun h => hna (List.mem_cons_of_mem b h)
          have hord_t : ∀ i j (hi : i < t.length) (hj : j < t.length), i < j → le t[i] t[j] :=
            fun i j hi hj hij => hordM (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
          obtain ⟨t', hnd_t', hmem_t', hord_t'⟩ := iht hnd_t hna_t hord_t
          have hb_not_t' : b ∉ t' := by
            intro h
            rcases (hmem_t' b).mp h with rfl | hbt
            · exact hna List.mem_cons_self
            · exact (List.nodup_cons.mp hnd).1 hbt
          refine ⟨b :: t', List.nodup_cons.mpr ⟨hb_not_t', hnd_t'⟩, fun x => by
            simp only [List.mem_cons, hmem_t']; tauto, ?_⟩
          intro i j hi hj hij
          cases i with
          | zero =>
            cases j with
            | zero => omega
            | succ j' =>
              have hj_mem : t'[j']'(by simp at hj; omega) ∈ t' := List.getElem_mem _
              rcases (hmem_t' _).mp hj_mem with heq | hmt
              · exact heq.symm ▸ hba
              · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmt
                have hbk := hordM 0 (k + 1) (by simp) (by simp; omega) (by omega)
                exact hkeq ▸ hbk
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              exact hord_t' i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)
    obtain ⟨L', hnd', hmem', hord'⟩ := hinsert L hnodup (fun h => ha ((hmem a).mp h)) hord
    exact ⟨L', hnd', fun x => by simp [hmem', hmem], hord'⟩

/-- Lift a CliquePath on an induced subgraph K.induce S to vertices in V (as Finsets in V). -/
private lemma exists_maximal_clique_containing {V : Type*} [Fintype V] (K : SimpleGraph V)
    (A : Finset V) (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → K.Adj x y) :
    ∃ C : Finset V, A ⊆ C ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → K.Adj x y) ∧
      (∀ v : V, v ∉ C → ∃ c ∈ C, ¬ K.Adj v c) := by
  classical
  let Clqs := Finset.univ.filter (fun C : Finset V =>
    A ⊆ C ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → K.Adj x y)
  have hne : Clqs.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subset.rfl, hA⟩⟩
  obtain ⟨C, hCmem, hCmax⟩ := Finset.exists_max_image Clqs Finset.card hne
  simp only [Clqs, Finset.mem_filter, Finset.mem_univ, true_and] at hCmem
  refine ⟨C, hCmem.1, hCmem.2, fun v hv => ?_⟩
  by_contra hall
  push Not at hall
  let C' := insert v C
  have hC'mem : C' ∈ Clqs := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCmem.1.trans (Finset.subset_insert v C), ?_⟩
    intro x hx y hy hxy
    simp only [C', Finset.mem_insert] at hx hy
    rcases hx with rfl | hxC <;> rcases hy with rfl | hyC
    · exact (hxy rfl).elim
    · exact hall y hyC
    · exact (hall x hxC).symm
    · exact hCmem.2 x hxC y hyC hxy
  have hle := hCmax C' hC'mem
  have hlt : C.card < C'.card := by rw [Finset.card_insert_of_notMem hv]; omega
  omega

/-- Pinned-End Clique-Path Induction (Lekkerkerker-Boland Theorem 1 core):
    If K is a connected chordal AT-free graph, C is a maximal clique of K,
    and all components of K - C are pairwise compLe-comparable (a single chain),
    then K has a CliquePath ending at C. -/
private lemma pinned_cliquePath : ∀ (m : ℕ) {V : Type*} [Fintype V] (K : SimpleGraph V),
    Fintype.card V = m → K.Connected → IsChordal K → ATFree K →
    ∀ (C : Finset V),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → K.Adj x y) →
      (∀ v : V, v ∉ C → ∃ c ∈ C, ¬ K.Adj v c) →
      (∀ D1 ∈ compFinsets K C, ∀ D2 ∈ compFinsets K C, compLe K C D1 D2 ∨ compLe K C D2 D1) →
      Nonempty (CliquePath K C) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro V _ K hcard hconn hch hat C hC_clq hC_max hchain
    classical
    -- Helper to lift a CliquePath on K.induce (U : Set V) to a list of Finsets in V
    have hcomp_list : ∃ L : List (Finset V), L.Nodup ∧ (∀ D, D ∈ L ↔ D ∈ compFinsets K C) ∧
        ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → compLe K C L[i] L[j] := by
      -- Restrict compLe to the subtype of compFinsets K C
      let S := compFinsets K C
      let leSub (x y : S) : Prop := compLe K C x.1 y.1
      have htrans_sub : ∀ x y z : S, leSub x y → leSub y z → leSub x z := fun x y z h1 h2 =>
        compLe_trans (mem_compFinsets_props K C y.2).1 h1 h2
      have htot_sub : ∀ x y : S, leSub x y ∨ leSub y x := fun x y => hchain x.1 x.2 y.1 y.2
      obtain ⟨Ls, hnd, hmem, hord⟩ := exists_chain_list leSub htrans_sub htot_sub Finset.univ
      refine ⟨Ls.map Subtype.val, hnd.map Subtype.val_injective, fun D => ?_, fun i j hi hj hij => ?_⟩
      · simp only [List.mem_map, hmem, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨D', hD'⟩, rfl⟩; exact hD'
        · intro hD; exact ⟨⟨D, hD⟩, rfl⟩
      · simp only [List.length_map] at hi hj
        simp only [List.getElem_map]
        exact hord i j hi hj hij
    obtain ⟨L, hL_nd, hL_mem, hL_ord⟩ := hcomp_list
    -- Case split on L.length = 0, = 1, >= 2
    by_cases hL0 : L.length = 0
    · -- No components outside C, so C = univ!
      have hCuniv : ∀ v : V, v ∈ C := by
        intro v
        by_contra hv
        obtain ⟨D, hD, _⟩ := compFinsets_cover K C hv
        have hDmem : D ∈ L := (hL_mem D).mpr hD
        have := List.eq_nil_of_length_eq_zero hL0
        rw [this] at hDmem; simp at hDmem
      exact ⟨{
        cliques := [C]
        ne_nil := List.cons_ne_nil _ _
        last_eq := rfl
        is_clique := fun Q hQ => by simp at hQ; subst hQ; exact hC_clq
        cov_vert := fun v => ⟨C, by simp, hCuniv v⟩
        cov_edge := fun x y _ => ⟨C, by simp, hCuniv x, hCuniv y⟩
        consec := fun v i j k hi hj hk hij hjk hvi _ => by
          simp at hi hj hk
          have hi0 : i = 0 := by omega
          have hj0 : j = 0 := by omega
          subst hi0; subst hj0; exact hvi
        univ_in_all := fun u _ Q hQ => by simp at hQ; subst hQ; exact hCuniv u
      }⟩
    · by_cases hL1 : L.length = 1
      · -- Single component D = L[0]!
        let D : Finset V := L[0]'(by omega)
        have hD_in : D ∈ compFinsets K C := (hL_mem D).mp (List.getElem_mem _)
        obtain ⟨hDne, hDdisjC, hDconn, hDclosed⟩ := mem_compFinsets_props K C hD_in
        have hV_eq : ∀ v : V, v ∈ C ∨ v ∈ D := by
          intro v
          by_cases hvC : v ∈ C
          · exact Or.inl hvC
          · right
            obtain ⟨D', hD', hvD'⟩ := compFinsets_cover K C hvC
            have hD'L : D' ∈ L := (hL_mem D').mpr hD'
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hD'L
            have hidx0 : idx = 0 := by omega
            subst hidx0; exact hvD'
        let S : Finset V := compNbhd K C D
        have hS_sub_C : S ⊆ C := Finset.filter_subset _ _
        have hS_clq : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → K.Adj x y :=
          fun x hx y hy hxy => hC_clq x (hS_sub_C hx) y (hS_sub_C hy) hxy
        have hS_cov : ∀ s ∈ S, ∃ d ∈ D, K.Adj d s := fun s hs => (Finset.mem_filter.mp hs).2
        have hS_strict : (C \ S).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          have hSC : S = C := Finset.Subset.antisymm hS_sub_C hempty
          obtain ⟨d, hdD, hdS⟩ := component_clique_lemma hch C hC_clq D.card D rfl hDne hDdisjC
            hDconn (fun s hs => hS_cov s (hSC.symm ▸ hs))
          obtain ⟨c, hcC, hndc⟩ := hC_max d (fun h => Finset.disjoint_left.mp hDdisjC hdD h)
          exact hndc (hdS c hcC)
        obtain ⟨d0, hd0D, hd0S⟩ := component_clique_lemma hch S hS_clq D.card D rfl hDne
          (Finset.disjoint_of_subset_right hS_sub_C hDdisjC) hDconn hS_cov
        -- Extend S ∪ {d0} to a maximal clique C' of K[D ∪ S]
        let DS : Finset V := D ∪ S
        let KDS := K.induce (DS : Set V)
        let A0 : Finset (DS : Set V) :=
          Finset.univ.filter (fun x : (DS : Set V) => x.1 ∈ S ∨ x.1 = d0)
        have hA0_clq : ∀ x ∈ A0, ∀ y ∈ A0, x ≠ y → KDS.Adj x y := by
          intro x hx y hy hxy
          have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
          simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          rcases hx with hxS | hx0 <;> rcases hy with hyS | hy0
          · exact hS_clq x.1 hxS y.1 hyS hne
          · change K.Adj x.1 y.1; rw [hy0]; exact (hd0S x.1 hxS).symm
          · change K.Adj x.1 y.1; rw [hx0]; exact hd0S y.1 hyS
          · exact (hne (hx0.trans hy0.symm)).elim
        obtain ⟨C'_sub, hA0sub, hC'sub_clq, hC'sub_max⟩ := exists_maximal_clique_containing KDS A0 hA0_clq
        let C' : Finset V := C'_sub.image Subtype.val
        have hS_sub_C' : S ⊆ C' := by
          intro s hs
          refine Finset.mem_image.mpr ⟨⟨s, Finset.mem_union_right _ hs⟩, ?_, rfl⟩
          exact hA0sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hs⟩)
        have hd0_in_C' : d0 ∈ C' := by
          refine Finset.mem_image.mpr ⟨⟨d0, Finset.mem_union_left _ hd0D⟩, ?_, rfl⟩
          exact hA0sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩)
        have hC'_sub_DS : C' ⊆ D ∪ S := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
          exact y.2
        have hC'_clq : ∀ x ∈ C', ∀ y ∈ C', x ≠ y → K.Adj x y := by
          intro x hx y hy hxy
          rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
          rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
          exact hC'sub_clq x' hx' y' hy' (fun h => hxy (congrArg Subtype.val h))
        have hC'_max : ∀ v : V, v ∉ C' → ∃ c ∈ C', ¬ K.Adj v c := by
          intro v hv
          by_cases hvDS : v ∈ DS
          · have hv_not : (⟨v, hvDS⟩ : (DS : Set V)) ∉ C'_sub := fun h =>
              hv (Finset.mem_image.mpr ⟨⟨v, hvDS⟩, h, rfl⟩)
            obtain ⟨c, hc, hnc⟩ := hC'sub_max ⟨v, hvDS⟩ hv_not
            exact ⟨c.1, Finset.mem_image.mpr ⟨c, hc, rfl⟩, hnc⟩
          · -- v ∈ C \ S, so v is not adjacent to d0 ∈ C' ∩ D!
            have hvC : v ∈ C := by
              rcases hV_eq v with h | h
              · exact h
              · exact (hvDS (Finset.mem_union_left _ h)).elim
            have hvnotS : v ∉ S := fun h => hvDS (Finset.mem_union_right _ h)
            refine ⟨d0, hd0_in_C', fun hadj => hvnotS ?_⟩
            exact Finset.mem_filter.mpr ⟨hvC, d0, hd0D, hadj.symm⟩
        -- C \ S is one component of K - C'!
        have hCS_comp : C \ S ∈ compFinsets K C' := by
          obtain ⟨c0, hc0⟩ := hS_strict
          have hc0_notC' : c0 ∉ C' := fun h => by
            have := hC'_sub_DS h
            rcases Finset.mem_union.mp this with hD | hS
            · exact Finset.disjoint_left.mp hDdisjC hD (Finset.mem_sdiff.mp hc0).1
            · exact (Finset.mem_sdiff.mp hc0).2 hS
          obtain ⟨E0, hE0in, hc0E0⟩ := compFinsets_cover K C' hc0_notC'
          have hEq : E0 = C \ S := by
            ext x
            constructor
            · intro hxE0
              obtain ⟨_, hE0disjC', hE0conn, _⟩ := mem_compFinsets_props K C' hE0in
              obtain ⟨w⟩ := hE0conn ⟨c0, hc0E0⟩ ⟨x, hxE0⟩
              have hstay : ∀ {a b : (E0 : Set V)} (p : (K.induce (E0 : Set V)).Walk a b),
                  a.1 ∈ C \ S → b.1 ∈ C \ S := by
                intro a b p
                induction p with
                | nil => exact id
                | @cons u v _ huv _ ihp =>
                  intro huCS
                  apply ihp
                  have hv_notC' : v.1 ∉ C' := fun h => Finset.disjoint_left.mp hE0disjC' v.2 h
                  have hv_notD : v.1 ∉ D := fun hvD =>
                    (Finset.mem_sdiff.mp huCS).2
                      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp huCS).1, v.1, hvD, huv.symm⟩)
                  rcases hV_eq v.1 with hvC | hvD
                  · exact Finset.mem_sdiff.mpr ⟨hvC, fun h => hv_notC' (hS_sub_C' h)⟩
                  · exact (hv_notD hvD).elim
              exact hstay w hc0
            · intro hxCS
              have hx_notC' : x ∉ C' := fun h => by
                rcases Finset.mem_union.mp (hC'_sub_DS h) with hD | hS
                · exact Finset.disjoint_left.mp hDdisjC hD (Finset.mem_sdiff.mp hxCS).1
                · exact (Finset.mem_sdiff.mp hxCS).2 hS
              by_cases hxc0 : x = c0
              · exact hxc0 ▸ hc0E0
              · have hadj : K.Adj c0 x :=
                  hC_clq c0 (Finset.mem_sdiff.mp hc0).1 x (Finset.mem_sdiff.mp hxCS).1 (Ne.symm hxc0)
                exact (mem_compFinsets_props K C' hE0in).2.2.2 c0 hc0E0 x hx_notC' hadj
          exact hEq ▸ hE0in
        -- No other component E of K - C' satisfies compLe K C' E (C \ S)
        have hno_below_CS : ∀ E ∈ compFinsets K C', E ≠ C \ S → ¬ compLe K C' E (C \ S) := by
          intro E hEin hEne hle
          rcases hle with heq | hcov
          · exact hEne heq
          · -- E ⊆ D \ C'; since D is connected and d0 ∈ D ∩ C', E has a neighbor in C' ∩ D!
            obtain ⟨hEne', hEdisjC', _, hEclosed⟩ := mem_compFinsets_props K C' hEin
            obtain ⟨hEdisjCS, _⟩ := compFinsets_disjoint_and_noedge K C' hEin hCS_comp hEne
            have hE_sub_D : E ⊆ D := by
              intro x hx
              rcases hV_eq x with hxC | hxD
              · exfalso
                by_cases hxS : x ∈ S
                · exact Finset.disjoint_left.mp hEdisjC' hx (hS_sub_C' hxS)
                · exact Finset.disjoint_left.mp hEdisjCS hx (Finset.mem_sdiff.mpr ⟨hxC, hxS⟩)
              · exact hxD
            obtain ⟨e0, he0E⟩ := hEne'
            obtain ⟨w⟩ := hDconn ⟨e0, hE_sub_D he0E⟩ ⟨d0, hd0D⟩
            -- First vertex along w that leaves E must be in C' ∩ D
            have hex_exit : ∃ c ∈ C', c ∈ D ∧ ∃ e ∈ E, K.Adj e c := by
              have hstep : ∀ {a b : (D : Set V)} (p : (K.induce (D : Set V)).Walk a b),
                  a.1 ∈ E → b.1 ∉ E → ∃ c ∈ C', c ∈ D ∧ ∃ e ∈ E, K.Adj e c := by
                intro a b p
                induction p with
                | nil => intro ha hna; exact (hna ha).elim
                | @cons u v _ huv _ ihp =>
                  intro huE hnb
                  by_cases hvE : v.1 ∈ E
                  · exact ihp hvE hnb
                  · have hvC' : v.1 ∈ C' := by
                      by_contra hv_notC'
                      exact hvE (hEclosed u.1 huE v.1 hv_notC' huv)
                    exact ⟨v.1, hvC', v.2, u.1, huE, huv⟩
              exact hstep w he0E (fun h => Finset.disjoint_left.mp hEdisjC' h hd0_in_C')
            obtain ⟨c, hcC', hcD, e, heE, hec⟩ := hex_exit
            have hc_in_NE : c ∈ compNbhd K C' E :=
              Finset.mem_filter.mpr ⟨hcC', e, heE, hec⟩
            obtain ⟨u0, hu0CS⟩ := hS_strict
            have hu0c : K.Adj u0 c := hcov u0 hu0CS c hc_in_NE
            have hu0S : u0 ∈ S :=
              Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu0CS).1, c, hcD, hu0c.symm⟩
            exact (Finset.mem_sdiff.mp hu0CS).2 hu0S
        -- Apply Width-2 Dilworth to compFinsets K C'!
        let comps' := compFinsets K C'
        let le' (X Y : comps') : Prop := compLe K C' X.1 Y.1
        have hrefl' : ∀ X : comps', le' X X := fun _ => Or.inl rfl
        have htrans' : ∀ X Y Z : comps', le' X Y → le' Y Z → le' X Z := fun X Y Z h1 h2 =>
          compLe_trans (mem_compFinsets_props K C' Y.2).1 h1 h2
        have hw2' : ∀ X Y Z : comps', X ≠ Y → Y ≠ Z → Z ≠ X →
            le' X Y ∨ le' Y X ∨ le' Y Z ∨ le' Z Y ∨ le' Z X ∨ le' X Z := by
          intro X Y Z hXY hYZ hZX
          have hX := mem_compFinsets_props K C' X.2
          have hY := mem_compFinsets_props K C' Y.2
          have hZ := mem_compFinsets_props K C' Z.2
          have h12 := compFinsets_disjoint_and_noedge K C' X.2 Y.2 (fun h => hXY (Subtype.ext h))
          have h23 := compFinsets_disjoint_and_noedge K C' Y.2 Z.2 (fun h => hYZ (Subtype.ext h))
          have h31 := compFinsets_disjoint_and_noedge K C' Z.2 X.2 (fun h => hZX (Subtype.ext h))
          exact three_comp_comparable hch hat C' hC'_clq hC'_max X.1 Y.1 Z.1
            ⟨hX.1, hY.1, hZ.1⟩ ⟨hX.2.1, hY.2.1, hZ.2.1⟩ ⟨hX.2.2.1, hY.2.2.1, hZ.2.2.1⟩
            ⟨h12.2, h23.2, h31.2⟩ ⟨h12.1, h23.1, h31.1⟩
        obtain ⟨col, hcol⟩ := width_two_dilworth le' hrefl' htrans' hw2'
        let cCS : Bool := col ⟨C \ S, hCS_comp⟩
        -- Split components != C \ S into A-side (same color as C \ S) and B-side (opposite color)
        let Acomps : Finset (Finset V) :=
          (comps'.filter (fun E => E ≠ C \ S ∧ ∃ h : E ∈ comps', col ⟨E, h⟩ = cCS))
        let Bcomps : Finset (Finset V) :=
          (comps'.filter (fun E => E ≠ C \ S ∧ ∃ h : E ∈ comps', col ⟨E, h⟩ ≠ cCS))
        let VA : Finset V := C' ∪ Acomps.biUnion id
        let VB : Finset V := C' ∪ Bcomps.biUnion id
        have hCS_not_VA : ∀ x ∈ C \ S, x ∉ VA := by
          intro x hxCS hxVA
          rcases Finset.mem_union.mp hxVA with hxC' | hxA
          · rcases Finset.mem_union.mp (hC'_sub_DS hxC') with hxD | hxS
            · exact Finset.disjoint_left.mp hDdisjC hxD (Finset.mem_sdiff.mp hxCS).1
            · exact (Finset.mem_sdiff.mp hxCS).2 hxS
          · rcases Finset.mem_biUnion.mp hxA with ⟨E, hEA, hxE⟩
            have hE' := Finset.mem_filter.mp hEA
            exact Finset.disjoint_left.mp
              (compFinsets_disjoint_and_noedge K C' hE'.1 hCS_comp hE'.2.1).1 hxE hxCS
        have hCS_not_VB : ∀ x ∈ C \ S, x ∉ VB := by
          intro x hxCS hxVB
          rcases Finset.mem_union.mp hxVB with hxC' | hxB
          · rcases Finset.mem_union.mp (hC'_sub_DS hxC') with hxD | hxS
            · exact Finset.disjoint_left.mp hDdisjC hxD (Finset.mem_sdiff.mp hxCS).1
            · exact (Finset.mem_sdiff.mp hxCS).2 hxS
          · rcases Finset.mem_biUnion.mp hxB with ⟨E, hEB, hxE⟩
            have hE' := Finset.mem_filter.mp hEB
            exact Finset.disjoint_left.mp
              (compFinsets_disjoint_and_noedge K C' hE'.1 hCS_comp hE'.2.1).1 hxE hxCS
        -- Every s ∈ S is universal in K[VA]!
        have hS_univ_VA : ∀ s ∈ S, ∀ u ∈ VA, u ≠ s → K.Adj s u := by
          intro s hs u huVA hus
          rcases Finset.mem_union.mp huVA with huC' | huA
          · exact hC'_clq s (hS_sub_C' hs) u huC' hus.symm
          · rcases Finset.mem_biUnion.mp huA with ⟨E, hEA, huE⟩
            have hE' := Finset.mem_filter.mp hEA
            have hcomp := hcol ⟨C \ S, hCS_comp⟩ ⟨E, hE'.1⟩ hE'.2.2.choose_spec.symm
            rcases hcomp with hCS_le_E | hE_le_CS
            · rcases hCS_le_E with heq | hcov
              · exact (hE'.2.1 heq.symm).elim
              · have hs_in_NCS : s ∈ compNbhd K C' (C \ S) := by
                  obtain ⟨c0, hc0⟩ := hS_strict
                  refine Finset.mem_filter.mpr ⟨hS_sub_C' hs, c0, hc0, ?_⟩
                  exact hC_clq c0 (Finset.mem_sdiff.mp hc0).1 s (hS_sub_C hs)
                    (fun h => (Finset.mem_sdiff.mp hc0).2 (h ▸ hs))
                exact (hcov u huE s hs_in_NCS).symm
            · exact (hno_below_CS E hE'.1 hE'.2.1 hE_le_CS).elim
        -- Helper: build CliquePath for K[C' ∪ Ucomps.biUnion id] via IH!
        have hsub_cp : ∀ (Ucomps : Finset (Finset V)),
            Ucomps ⊆ comps' →
            (∀ E ∈ Ucomps, E ≠ C \ S) →
            (∀ E1 ∈ Ucomps, ∀ E2 ∈ Ucomps, compLe K C' E1 E2 ∨ compLe K C' E2 E1) →
            let VU := C' ∪ Ucomps.biUnion id
            ∃ cp : CliquePath (K.induce (VU : Set V))
              (Finset.univ.filter (fun x : (VU : Set V) => x.1 ∈ C')), True := by
          intro Ucomps hUsub hUneCS hUchain VU
          have hcardU : Fintype.card (VU : Set V) < m := by
            have hce : Fintype.card (VU : Set V) = VU.card := Fintype.card_coe VU
            rw [hce, ← hcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_univ _, fun heq => ?_⟩
            obtain ⟨c0, hc0⟩ := hS_strict
            have hc0VU : c0 ∈ VU := by rw [heq]; exact Finset.mem_univ _
            rcases Finset.mem_union.mp hc0VU with hc0C' | hc0U
            · rcases Finset.mem_union.mp (hC'_sub_DS hc0C') with hD | hS
              · exact Finset.disjoint_left.mp hDdisjC hD (Finset.mem_sdiff.mp hc0).1
              · exact (Finset.mem_sdiff.mp hc0).2 hS
            · rcases Finset.mem_biUnion.mp hc0U with ⟨E, hEU, hc0E⟩
              exact Finset.disjoint_left.mp
                (compFinsets_disjoint_and_noedge K C' (hUsub hEU) hCS_comp (hUneCS E hEU)).1 hc0E hc0
          let KU := K.induce (VU : Set V)
          let CU : Finset (VU : Set V) := Finset.univ.filter (fun x : (VU : Set V) => x.1 ∈ C')
          -- Show KU is connected: every E ∈ Ucomps has a neighbor in C' (since K is connected)
          have hKU_conn : KU.Connected := by
            have hd0VU : d0 ∈ VU := Finset.mem_union_left _ hd0_in_C'
            have hneU : Nonempty (VU : Set V) := ⟨⟨d0, hd0VU⟩⟩
            have hreach_d0 : ∀ x : (VU : Set V), KU.Reachable ⟨d0, hd0VU⟩ x := by
              intro ⟨x, hxVU⟩
              rcases Finset.mem_union.mp hxVU with hxC' | hxU
              · by_cases hxd : x = d0
                · subst hxd; exact SimpleGraph.Reachable.refl _
                · exact SimpleGraph.Adj.reachable (hC'_clq d0 hd0_in_C' x hxC' (Ne.symm hxd))
              · rcases Finset.mem_biUnion.mp hxU with ⟨E, hEU, hxE⟩
                have hEin := hUsub hEU
                obtain ⟨_, hEdisjC', hEconn, hEclosed⟩ := mem_compFinsets_props K C' hEin
                -- Since K is connected, walk from x to d0 exits E into C'
                obtain ⟨w⟩ := hconn x d0
                have hex_c : ∃ c ∈ C', ∃ e ∈ E, K.Adj e c := by
                  have hstep : ∀ {a b : V} (p : K.Walk a b), a ∈ E → b ∉ E →
                      ∃ c ∈ C', ∃ e ∈ E, K.Adj e c := by
                    intro a b p
                    induction p with
                    | nil => intro ha hnb; exact (hnb ha).elim
                    | @cons u v _ huv _ ihp =>
                      intro huE hnb
                      by_cases hvE : v ∈ E
                      · exact ihp hvE hnb
                      · have hvC' : v ∈ C' := by
                          by_contra hv_notC'; exact hvE (hEclosed u huE v hv_notC' huv)
                        exact ⟨v, hvC', u, huE, huv⟩
                  exact hstep w hxE (fun h => Finset.disjoint_left.mp hEdisjC' h hd0_in_C')
                obtain ⟨c, hcC', e, heE, hec⟩ := hex_c
                have hcVU : c ∈ VU := Finset.mem_union_left _ hcC'
                have heVU : e ∈ VU := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨E, hEU, heE⟩)
                have h1 : KU.Reachable ⟨d0, hd0VU⟩ ⟨c, hcVU⟩ := by
                  by_cases hcd : c = d0
                  · subst hcd; exact SimpleGraph.Reachable.refl _
                  · exact SimpleGraph.Adj.reachable (hC'_clq d0 hd0_in_C' c hcC' (Ne.symm hcd))
                have h2 : KU.Reachable ⟨c, hcVU⟩ ⟨e, heVU⟩ := SimpleGraph.Adj.reachable hec.symm
                obtain ⟨wE⟩ := hEconn ⟨e, heE⟩ ⟨x, hxE⟩
                have h3 : KU.Reachable ⟨e, heVU⟩ ⟨x, hxVU⟩ :=
                  ⟨(wE.map (SimpleGraph.Embedding.induce (E : Set V)).toHom).induce (VU : Set V)
                    (fun z hz => by
                      simp only [SimpleGraph.Walk.support_map, List.mem_map] at hz
                      rcases hz with ⟨z', _, rfl⟩
                      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨E, hEU, z'.2⟩))⟩
                exact (h1.trans h2).trans h3
            exact ⟨fun x y => (hreach_d0 x).symm.trans (hreach_d0 y)⟩
          have hCU_clq : ∀ x ∈ CU, ∀ y ∈ CU, x ≠ y → KU.Adj x y := fun x hx y hy hxy =>
            hC'_clq x.1 (Finset.mem_filter.mp hx).2 y.1 (Finset.mem_filter.mp hy).2
              (fun h => hxy (Subtype.ext h))
          have hCU_max : ∀ v : (VU : Set V), v ∉ CU → ∃ c ∈ CU, ¬ KU.Adj v c := by
            intro v hv
            have hv_notC' : v.1 ∉ C' := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            obtain ⟨c, hcC', hnc⟩ := hC'_max v.1 hv_notC'
            exact ⟨⟨c, Finset.mem_union_left _ hcC'⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcC'⟩, hnc⟩
          -- Components of KU - CU are exactly the lifts of Ucomps!
          have hcomp_lift : ∀ F ∈ compFinsets KU CU, ∃ E ∈ Ucomps,
              F = Finset.univ.filter (fun x : (VU : Set V) => x.1 ∈ E) := by
            intro F hFin
            obtain ⟨⟨x0, hx0F⟩, hFdisjCU, hFconn, hFclosed⟩ := mem_compFinsets_props KU CU hFin
            have hx0_notC' : x0.1 ∉ C' := fun h =>
              Finset.disjoint_left.mp hFdisjCU hx0F (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            rcases Finset.mem_union.mp x0.2 with hx0C' | hx0U
            · exact (hx0_notC' hx0C').elim
            · rcases Finset.mem_biUnion.mp hx0U with ⟨E, hEU, hx0E⟩
              refine ⟨E, hEU, ?_⟩
              have hEin := hUsub hEU
              obtain ⟨_, hEdisjC', hEconn, hEclosed⟩ := mem_compFinsets_props K C' hEin
              ext y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hyF
                obtain ⟨w⟩ := hFconn ⟨x0, hx0F⟩ ⟨y, hyF⟩
                have hstay : ∀ {a b : (F : Set (VU : Set V))} (p : (KU.induce (F : Set (VU : Set V))).Walk a b),
                    a.1.1 ∈ E → b.1.1 ∈ E := by
                  intro a b p
                  induction p with
                  | nil => exact id
                  | @cons u v _ huv _ ihp =>
                    intro huE
                    apply ihp
                    have hv_notC' : v.1.1 ∉ C' := fun h =>
                      Finset.disjoint_left.mp hFdisjCU v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                    exact hEclosed u.1.1 huE v.1.1 hv_notC' huv
                exact hstay w hx0E
              · intro hyE
                obtain ⟨w⟩ := hEconn ⟨x0.1, hx0E⟩ ⟨y.1, hyE⟩
                have hstay : ∀ {a b : (E : Set V)} (p : (K.induce (E : Set V)).Walk a b),
                    (ha : a.1 ∈ VU) → (⟨a.1, ha⟩ : (VU : Set V)) ∈ F →
                    (hb : b.1 ∈ VU) → (⟨b.1, hb⟩ : (VU : Set V)) ∈ F := by
                  intro a b p
                  induction p with
                  | nil => intro _ h _; exact h
                  | @cons u v _ huv _ ihp =>
                    intro huVU huF hbVU
                    have hvVU : v.1 ∈ VU :=
                      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨E, hEU, v.2⟩)
                    have hv_notCU : (⟨v.1, hvVU⟩ : (VU : Set V)) ∉ CU := fun h =>
                      Finset.disjoint_left.mp hEdisjC' v.2 (Finset.mem_filter.mp h).2
                    exact ihp hvVU (hFclosed _ huF _ hv_notCU huv) hbVU
                exact hstay w x0.2 hx0F y.2
          have hchainU : ∀ F1 ∈ compFinsets KU CU, ∀ F2 ∈ compFinsets KU CU,
              compLe KU CU F1 F2 ∨ compLe KU CU F2 F1 := by
            intro F1 hF1 F2 hF2
            obtain ⟨E1, hE1U, rfl⟩ := hcomp_lift F1 hF1
            obtain ⟨E2, hE2U, rfl⟩ := hcomp_lift F2 hF2
            have hconv : ∀ {Ea Eb : Finset V}, compLe K C' Ea Eb →
                compLe KU CU (Finset.univ.filter (fun x : (VU : Set V) => x.1 ∈ Ea))
                             (Finset.univ.filter (fun x : (VU : Set V) => x.1 ∈ Eb)) := by
              intro Ea Eb hle
              rcases hle with rfl | hcov
              · exact Or.inl rfl
              · right
                intro u hu c hc
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                simp only [compNbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hc
                rcases hc with ⟨hcCU, d, hdEa, hdc⟩
                have hcC' : c.1 ∈ C' := (Finset.mem_filter.mp hcCU).2
                exact hcov u.1 hu c.1 (Finset.mem_filter.mpr ⟨hcC', d.1, hdEa, hdc⟩)
            rcases hUchain E1 hE1U E2 hE2U with h12 | h21
            · exact Or.inl (hconv h12)
            · exact Or.inr (hconv h21)
          obtain ⟨cp⟩ := ih _ hcardU KU rfl hKU_conn (isChordal_induce _ hch) (atFree_induce _ hat)
            CU hCU_clq hCU_max hchainU
          exact ⟨cp, trivial⟩
        -- Build CliquePaths for A-side and B-side
        obtain ⟨cpA, _⟩ := hsub_cp Acomps (Finset.filter_subset _ _)
          (fun E hE => (Finset.mem_filter.mp hE).2.1)
          (fun E1 h1 E2 h2 => by
            have h1' := (Finset.mem_filter.mp h1).2.2
            have h2' := (Finset.mem_filter.mp h2).2.2
            exact hcol ⟨E1, h1'.choose⟩ ⟨E2, h2'.choose⟩ (h1'.choose_spec.trans h2'.choose_spec.symm))
        obtain ⟨cpB, _⟩ := hsub_cp Bcomps (Finset.filter_subset _ _)
          (fun E hE => (Finset.mem_filter.mp hE).2.1)
          (fun E1 h1 E2 h2 => by
            have h1' := (Finset.mem_filter.mp h1).2.2
            have h2' := (Finset.mem_filter.mp h2).2.2
            have hcol_eq : col ⟨E1, h1'.choose⟩ = col ⟨E2, h2'.choose⟩ := by
              have hbool : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b := by decide
              exact hbool _ _ _ h1'.choose_spec h2'.choose_spec
            exact hcol ⟨E1, h1'.choose⟩ ⟨E2, h2'.choose⟩ hcol_eq)
        -- Lift lists to Finset V: P = cpB lifted (ends at C'), R = cpA lifted (ends at C')
        -- Combine: P ++ R.reverse ++ [C]
        let P : List (Finset V) := cpB.cliques.map (Finset.image Subtype.val)
        let R : List (Finset V) := cpA.cliques.map (Finset.image Subtype.val)
        have hP_ne : P ≠ [] := by simp [P, cpB.ne_nil]
        have hR_ne : R ≠ [] := by simp [R, cpA.ne_nil]
        have hP_last : P.getLast hP_ne = C' := by
          simp only [P, List.getLast_map, cpB.last_eq]
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ hy, fun hx => ⟨⟨x, Finset.mem_union_left _ hx⟩, hx, rfl⟩⟩
        have hR_last : R.getLast hR_ne = C' := by
          simp only [R, List.getLast_map, cpA.last_eq]
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ hy, fun hx => ⟨⟨x, Finset.mem_union_left _ hx⟩, hx, rfl⟩⟩
        have hP_sub : ∀ Q ∈ P, Q ⊆ VB := by
          intro Q hQ
          rcases List.mem_map.mp hQ with ⟨Q', _, rfl⟩
          intro x hx; rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
        have hR_sub : ∀ Q ∈ R, Q ⊆ VA := by
          intro Q hQ
          rcases List.mem_map.mp hQ with ⟨Q', _, rfl⟩
          intro x hx; rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
        have hS_in_all_R : ∀ s ∈ S, ∀ Q ∈ R, s ∈ Q := by
          intro s hs Q hQ
          rcases List.mem_map.mp hQ with ⟨Q', hQ'mem, rfl⟩
          have hsVA : s ∈ VA := Finset.mem_union_left _ (hS_sub_C' hs)
          refine Finset.mem_image.mpr ⟨⟨s, hsVA⟩, ?_, rfl⟩
          exact cpA.univ_in_all ⟨s, hsVA⟩
            (fun x hxs => (hS_univ_VA s hs x.1 x.2 (fun h => hxs (Subtype.ext h)))) Q' hQ'mem
        have hVA_VB_inter : ∀ x : V, x ∈ VA → x ∈ VB → x ∈ C' := by
          intro x hxA hxB
          rcases Finset.mem_union.mp hxA with hxC' | hxA'
          · exact hxC'
          · rcases Finset.mem_union.mp hxB with hxC' | hxB'
            · exact hxC'
            · rcases Finset.mem_biUnion.mp hxA' with ⟨Ea, hEa, hxEa⟩
              rcases Finset.mem_biUnion.mp hxB' with ⟨Eb, hEb, hxEb⟩
              have hEa' := Finset.mem_filter.mp hEa
              have hEb' := Finset.mem_filter.mp hEb
              have hne : Ea ≠ Eb := by
                intro heq; subst heq
                exact hEb'.2.2.choose_spec hEa'.2.2.choose_spec
              exact (Finset.disjoint_left.mp
                (compFinsets_disjoint_and_noedge K C' hEa'.1 hEb'.1 hne).1 hxEa hxEb).elim
        let Ltot : List (Finset V) := P ++ R.reverse ++ [C]
        have hLtot_ne : Ltot ≠ [] := by simp [Ltot]
        have hLtot_last : Ltot.getLast hLtot_ne = C := by
          simp [Ltot]
        have hP_consec : ∀ (v : V) (i j k : ℕ) (hi : i < P.length) (hj : j < P.length)
            (hk : k < P.length), i ≤ j → j ≤ k → v ∈ P[i] → v ∈ P[k] → v ∈ P[j] := by
          intro v i j k hi hj hk hij hjk hvi hvk
          simp only [P, List.length_map] at hi hj hk
          simp only [P, List.getElem_map, Finset.mem_image] at hvi hvk ⊢
          rcases hvi with ⟨v1, hv1, rfl⟩
          rcases hvk with ⟨v2, hv2, heq⟩
          rw [show v2 = v1 from Subtype.ext heq] at hv2
          exact ⟨v1, cpB.consec v1 i j k hi hj hk hij hjk hv1 hv2, rfl⟩
        have hR_consec : ∀ (v : V) (i j k : ℕ) (hi : i < R.length) (hj : j < R.length)
            (hk : k < R.length), i ≤ j → j ≤ k → v ∈ R[i] → v ∈ R[k] → v ∈ R[j] := by
          intro v i j k hi hj hk hij hjk hvi hvk
          simp only [R, List.length_map] at hi hj hk
          simp only [R, List.getElem_map, Finset.mem_image] at hvi hvk ⊢
          rcases hvi with ⟨v1, hv1, rfl⟩
          rcases hvk with ⟨v2, hv2, heq⟩
          rw [show v2 = v1 from Subtype.ext heq] at hv2
          exact ⟨v1, cpA.consec v1 i j k hi hj hk hij hjk hv1 hv2, rfl⟩
        have hRrev_consec : ∀ (v : V) (i j k : ℕ) (hi : i < R.reverse.length)
            (hj : j < R.reverse.length) (hk : k < R.reverse.length),
            i ≤ j → j ≤ k → v ∈ R.reverse[i] → v ∈ R.reverse[k] → v ∈ R.reverse[j] := by
          intro v i j k hi hj hk hij hjk hvi hvk
          simp only [List.length_reverse] at hi hj hk
          rw [List.getElem_reverse] at hvi hvk ⊢
          exact hR_consec v (R.length - 1 - k) (R.length - 1 - j) (R.length - 1 - i)
            (by omega) (by omega) (by omega) (by omega) (by omega) hvk hvi
        have hRrev_head : R.reverse[0]'(by simp [List.length_pos_iff.mpr hR_ne]) = C' := by
          rw [List.getElem_reverse]
          have : R.length - 1 - 0 = R.length - 1 := by omega
          simp only [this]
          rw [← List.getLast_eq_getElem hR_ne]
          exact hR_last
        have hP_end : P[P.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hP_ne) (by omega)) = C' := by
          rw [← List.getLast_eq_getElem hP_ne]; exact hP_last
        -- Every vertex of V belongs to VA ∪ VB ∪ (C \ S)
        have hV_split : ∀ v : V, v ∈ VA ∨ v ∈ VB ∨ v ∈ C \ S := by
          intro v
          by_cases hvC' : v ∈ C'
          · exact Or.inl (Finset.mem_union_left _ hvC')
          · obtain ⟨E, hEin, hvE⟩ := compFinsets_cover K C' hvC'
            by_cases hECS : E = C \ S
            · exact Or.inr (Or.inr (hECS ▸ hvE))
            · by_cases hcolE : col ⟨E, hEin⟩ = cCS
              · exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                  ⟨E, Finset.mem_filter.mpr ⟨hEin, hECS, hEin, hcolE⟩, hvE⟩))
              · exact Or.inr (Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                  ⟨E, Finset.mem_filter.mpr ⟨hEin, hECS, hEin, hcolE⟩, hvE⟩)))
        -- Helper: edge coverage
        have hcov_edge : ∀ x y : V, K.Adj x y → ∃ Q ∈ Ltot, x ∈ Q ∧ y ∈ Q := by
          intro x y hxy
          by_cases hxCS : x ∈ C \ S
          · have hyC : y ∈ C := by
              rcases hV_eq y with hyC | hyD
              · exact hyC
              · exfalso
                exact (Finset.mem_sdiff.mp hxCS).2
                  (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxCS).1, y, hyD, hxy.symm⟩)
            exact ⟨C, by simp [Ltot], (Finset.mem_sdiff.mp hxCS).1, hyC⟩
          · by_cases hyCS : y ∈ C \ S
            · have hxC : x ∈ C := by
                rcases hV_eq x with hxC | hxD
                · exact hxC
                · exfalso
                  exact (Finset.mem_sdiff.mp hyCS).2
                    (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hyCS).1, x, hxD, hxy⟩)
              exact ⟨C, by simp [Ltot], hxC, (Finset.mem_sdiff.mp hyCS).1⟩
            · -- Neither x nor y is in C \ S; so both are in VA ∪ VB, and no edge crosses VA\C' to VB\C'
              have hboth : (x ∈ VA ∧ y ∈ VA) ∨ (x ∈ VB ∧ y ∈ VB) := by
                rcases hV_split x with hxA | hxB | hxCS'
                · rcases hV_split y with hyA | hyB | hyCS'
                  · exact Or.inl ⟨hxA, hyA⟩
                  · by_cases hxC' : x ∈ C'
                    · exact Or.inr ⟨Finset.mem_union_left _ hxC', hyB⟩
                    · by_cases hyC' : y ∈ C'
                      · exact Or.inl ⟨hxA, Finset.mem_union_left _ hyC'⟩
                      · exfalso
                        rcases Finset.mem_union.mp hxA with h | hxA'
                        · exact hxC' h
                        · rcases Finset.mem_union.mp hyB with h | hyB'
                          · exact hyC' h
                          · rcases Finset.mem_biUnion.mp hxA' with ⟨Ea, hEa, hxEa⟩
                            rcases Finset.mem_biUnion.mp hyB' with ⟨Eb, hEb, hyEb⟩
                            have hEa' := Finset.mem_filter.mp hEa
                            have hEb' := Finset.mem_filter.mp hEb
                            have hne : Ea ≠ Eb := fun heq => by
                              subst heq; exact hEb'.2.2.choose_spec hEa'.2.2.choose_spec
                            exact (compFinsets_disjoint_and_noedge K C' hEa'.1 hEb'.1 hne).2 x hxEa y hyEb hxy
                  · exact (hyCS hyCS').elim
                · rcases hV_split y with hyA | hyB | hyCS'
                  · by_cases hyC' : y ∈ C'
                    · exact Or.inr ⟨hxB, Finset.mem_union_left _ hyC'⟩
                    · by_cases hxC' : x ∈ C'
                      · exact Or.inl ⟨Finset.mem_union_left _ hxC', hyA⟩
                      · exfalso
                        rcases Finset.mem_union.mp hxB with h | hxB'
                        · exact hxC' h
                        · rcases Finset.mem_union.mp hyA with h | hyA'
                          · exact hyC' h
                          · rcases Finset.mem_biUnion.mp hxB' with ⟨Eb, hEb, hxEb⟩
                            rcases Finset.mem_biUnion.mp hyA' with ⟨Ea, hEa, hyEa⟩
                            have hEa' := Finset.mem_filter.mp hEa
                            have hEb' := Finset.mem_filter.mp hEb
                            have hne : Eb ≠ Ea := fun heq => by
                              subst heq; exact hEb'.2.2.choose_spec hEa'.2.2.choose_spec
                            exact (compFinsets_disjoint_and_noedge K C' hEb'.1 hEa'.1 hne).2 x hxEb y hyEa hxy
                  · exact Or.inr ⟨hxB, hyB⟩
                  · exact (hyCS hyCS').elim
                · exact (hxCS hxCS').elim
              rcases hboth with ⟨hxA, hyA⟩ | ⟨hxB, hyB⟩
              · obtain ⟨Q', hQ'mem, hxQ', hyQ'⟩ := cpA.cov_edge ⟨x, hxA⟩ ⟨y, hyA⟩ hxy
                refine ⟨Q'.image Subtype.val, ?_, Finset.mem_image.mpr ⟨_, hxQ', rfl⟩,
                  Finset.mem_image.mpr ⟨_, hyQ', rfl⟩⟩
                simp only [Ltot, List.mem_append, List.mem_reverse, List.mem_singleton]
                left; right; exact List.mem_map.mpr ⟨Q', hQ'mem, rfl⟩
              · obtain ⟨Q', hQ'mem, hxQ', hyQ'⟩ := cpB.cov_edge ⟨x, hxB⟩ ⟨y, hyB⟩ hxy
                refine ⟨Q'.image Subtype.val, ?_, Finset.mem_image.mpr ⟨_, hxQ', rfl⟩,
                  Finset.mem_image.mpr ⟨_, hyQ', rfl⟩⟩
                simp only [Ltot, List.mem_append]
                left; left; exact List.mem_map.mpr ⟨Q', hQ'mem, rfl⟩
        -- Build the CliquePath for K ending at C!
        refine ⟨{
          cliques := Ltot
          ne_nil := hLtot_ne
          last_eq := hLtot_last
          is_clique := fun Q hQ => by
            simp only [Ltot, List.mem_append, List.mem_reverse, List.mem_singleton] at hQ
            rcases hQ with (hQP | hQR) | rfl
            · rcases List.mem_map.mp hQP with ⟨Q', hQ'mem, rfl⟩
              intro x hx y hy hxy
              rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
              rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
              exact cpB.is_clique Q' hQ'mem x' hx' y' hy' (fun h => hxy (congrArg Subtype.val h))
            · rcases List.mem_map.mp hQR with ⟨Q', hQ'mem, rfl⟩
              intro x hx y hy hxy
              rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
              rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
              exact cpA.is_clique Q' hQ'mem x' hx' y' hy' (fun h => hxy (congrArg Subtype.val h))
            · exact hC_clq
          cov_vert := fun v => by
            rcases hV_split v with hvA | hvB | hvCS
            · obtain ⟨Q', hQ'mem, hvQ'⟩ := cpA.cov_vert ⟨v, hvA⟩
              refine ⟨Q'.image Subtype.val, ?_, Finset.mem_image.mpr ⟨_, hvQ', rfl⟩⟩
              simp only [Ltot, List.mem_append, List.mem_reverse]
              left; right; exact List.mem_map.mpr ⟨Q', hQ'mem, rfl⟩
            · obtain ⟨Q', hQ'mem, hvQ'⟩ := cpB.cov_vert ⟨v, hvB⟩
              refine ⟨Q'.image Subtype.val, ?_, Finset.mem_image.mpr ⟨_, hvQ', rfl⟩⟩
              simp only [Ltot, List.mem_append]
              left; left; exact List.mem_map.mpr ⟨Q', hQ'mem, rfl⟩
            · exact ⟨C, by simp [Ltot], (Finset.mem_sdiff.mp hvCS).1⟩
          cov_edge := hcov_edge
          consec := fun v i j k hi hj hk hij hjk hvi hvk => by
            -- Unpack Ltot[idx] in 3 blocks: [0, P.length), [P.length, P.length + R.length), and {P.length + R.length}
            have hLlen : Ltot.length = P.length + R.length + 1 := by simp [Ltot]; omega
            have hget_P : ∀ t (ht : t < P.length), Ltot[t]'(by omega) = P[t] := by
              intro t ht
              simp only [Ltot]
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_left ht]
            have hget_R : ∀ t (ht1 : P.length ≤ t) (ht2 : t < P.length + R.length),
                Ltot[t]'(by omega) = R.reverse[t - P.length]'(by simp; omega) := by
              intro t ht1 ht2
              simp only [Ltot]
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_right ht1]
            have hget_C : Ltot[P.length + R.length]'(by omega) = C := by
              simp only [Ltot]
              rw [List.getElem_append_right (by simp)]
              simp
            -- Case split on which blocks i, j, k fall into
            by_cases hkP : k < P.length
            · rw [hget_P i (by omega)] at hvi
              rw [hget_P k hkP] at hvk
              rw [hget_P j (by omega)]
              exact hP_consec v i j k (by omega) (by omega) hkP hij hjk hvi hvk
            · by_cases hkR : k < P.length + R.length
              · rw [hget_R k (by omega) hkR] at hvk
                by_cases hiP : i < P.length
                · rw [hget_P i hiP] at hvi
                  have hvB : v ∈ VB := hP_sub _ (List.getElem_mem _) hvi
                  have hvA : v ∈ VA := hR_sub _ (List.mem_reverse.mp (List.getElem_mem _)) hvk
                  have hvC' : v ∈ C' := hVA_VB_inter v hvA hvB
                  by_cases hjP : j < P.length
                  · rw [hget_P j hjP]
                    exact hP_consec v i j (P.length - 1) hiP hjP (by omega) hij (by omega)
                      hvi (hP_end.symm ▸ hvC')
                  · rw [hget_R j (by omega) (by omega)]
                    exact hRrev_consec v 0 (j - P.length) (k - P.length)
                      (by simp [List.length_pos_iff.mpr hR_ne]) (by simp; omega) (by simp; omega)
                      (Nat.zero_le _) (by omega) (hRrev_head.symm ▸ hvC') hvk
                · rw [hget_R i (by omega) (by omega)] at hvi
                  rw [hget_R j (by omega) (by omega)]
                  exact hRrev_consec v (i - P.length) (j - P.length) (k - P.length)
                    (by simp; omega) (by simp; omega) (by simp; omega) (by omega) (by omega) hvi hvk
              · -- k = P.length + R.length, so v ∈ C!
                have hkeq : k = P.length + R.length := by omega
                subst hkeq
                rw [hget_C] at hvk
                by_cases hj_end : j = P.length + R.length
                · subst hj_end; rw [hget_C]; exact hvk
                · -- j < P.length + R.length, so i < P.length + R.length, hence v ∈ VA ∪ VB AND v ∈ C => v ∈ S!
                  have hvS : v ∈ S := by
                    by_contra hvnotS
                    have hvCS : v ∈ C \ S := Finset.mem_sdiff.mpr ⟨hvk, hvnotS⟩
                    by_cases hiP : i < P.length
                    · rw [hget_P i hiP] at hvi
                      exact hCS_not_VB v hvCS (hP_sub _ (List.getElem_mem _) hvi)
                    · rw [hget_R i (by omega) (by omega)] at hvi
                      exact hCS_not_VA v hvCS (hR_sub _ (List.mem_reverse.mp (List.getElem_mem _)) hvi)
                  by_cases hjP : j < P.length
                  · rw [hget_P i (by omega)] at hvi
                    rw [hget_P j hjP]
                    exact hP_consec v i j (P.length - 1) (by omega) hjP (by omega) hij (by omega)
                      hvi (hP_end.symm ▸ hS_sub_C' hvS)
                  · rw [hget_R j (by omega) (by omega)]
                    exact hS_in_all_R v hvS _ (List.mem_reverse.mp (List.getElem_mem _))
          univ_in_all := fun u hu Q hQ => by
            -- u is universal in K, so u ∈ C, u ∈ S, u ∈ C', and universal in VA and VB!
            have huC : u ∈ C := by
              by_contra hu_notC
              obtain ⟨c, hcC, hnuc⟩ := hC_max u hu_notC
              exact hnuc (hu c (fun h => hu_notC (h ▸ hcC)))
            have huS : u ∈ S := by
              obtain ⟨d, hdD⟩ := hDne
              have hud : u ≠ d := fun h => Finset.disjoint_left.mp hDdisjC hdD (h ▸ huC)
              exact Finset.mem_filter.mpr ⟨huC, d, hdD, (hu d hud.symm).symm⟩
            simp only [Ltot, List.mem_append, List.mem_reverse, List.mem_singleton] at hQ
            rcases hQ with (hQP | hQR) | rfl
            · rcases List.mem_map.mp hQP with ⟨Q', hQ'mem, rfl⟩
              have huVB : u ∈ VB := Finset.mem_union_left _ (hS_sub_C' huS)
              refine Finset.mem_image.mpr ⟨⟨u, huVB⟩, ?_, rfl⟩
              exact cpB.univ_in_all ⟨u, huVB⟩ (fun x hxu => hu x.1 (fun h => hxu (Subtype.ext h))) Q' hQ'mem
            · exact hS_in_all_R u huS Q hQR
            · exact huC
        }⟩
      · -- L.length >= 2: split chain L into prefix L1 = L.dropLast and last component Dp = L.getLast!
        have hLge2 : 2 ≤ L.length := by omega
        let Dp : Finset V := L[L.length - 1]'(by omega)
        let L1 : List (Finset V) := L.dropLast
        have hDp_in : Dp ∈ compFinsets K C := (hL_mem Dp).mp (List.getElem_mem _)
        obtain ⟨hDp_ne, hDp_disjC, hDp_conn, hDp_closed⟩ := mem_compFinsets_props K C hDp_in
        have hL0_in : L[0]'(by omega) ∈ compFinsets K C := (hL_mem _).mp (List.getElem_mem _)
        obtain ⟨hL0_ne, hL0_disjC, _, _⟩ := mem_compFinsets_props K C hL0_in
        have hL0_ne_Dp : L[0]'(by omega) ≠ Dp := by
          intro heq
          have hinj := List.nodup_iff_injective_getElem.mp hL_nd
          have := hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨L.length - 1, by omega⟩) heq
          have := congrArg Fin.val this; dsimp only at this; omega
        let U1comps : Finset (Finset V) := L1.toFinset
        let V1 : Finset V := C ∪ U1comps.biUnion id
        let V2 : Finset V := C ∪ Dp
        have hDp_not_in_L1 : Dp ∉ L1 := by
          intro hmem
          obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
          simp only [L1, List.length_dropLast] at hi
          simp only [L1, List.getElem_dropLast] at heq
          have hinj := List.nodup_iff_injective_getElem.mp hL_nd
          have := hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨L.length - 1, by omega⟩) heq
          have := congrArg Fin.val this; dsimp only at this; omega
        have hU1_sub : ∀ E ∈ U1comps, E ∈ compFinsets K C ∧ E ≠ Dp := by
          intro E hE
          have hEL1 : E ∈ L1 := List.mem_toFinset.mp hE
          have hEL : E ∈ L := List.mem_of_mem_dropLast hEL1
          exact ⟨(hL_mem E).mp hEL, fun heq => hDp_not_in_L1 (heq ▸ hEL1)⟩
        -- V1 < m (misses Dp) and V2 < m (misses L[0])
        have hcardV1 : Fintype.card (V1 : Set V) < m := by
          have hce : Fintype.card (V1 : Set V) = V1.card := Fintype.card_coe V1
          rw [hce, ← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun heq => ?_⟩
          obtain ⟨x, hxDp⟩ := hDp_ne
          have hxV1 : x ∈ V1 := by rw [heq]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp hxV1 with hxC | hxU1
          · exact Finset.disjoint_left.mp hDp_disjC hxDp hxC
          · rcases Finset.mem_biUnion.mp hxU1 with ⟨E, hEU1, hxE⟩
            have hE := hU1_sub E hEU1
            exact Finset.disjoint_left.mp
              (compFinsets_disjoint_and_noedge K C hE.1 hDp_in hE.2).1 hxE hxDp
        have hcardV2 : Fintype.card (V2 : Set V) < m := by
          have hce : Fintype.card (V2 : Set V) = V2.card := Fintype.card_coe V2
          rw [hce, ← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun heq => ?_⟩
          obtain ⟨x, hx0⟩ := hL0_ne
          have hxV2 : x ∈ V2 := by rw [heq]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp hxV2 with hxC | hxDp
          · exact Finset.disjoint_left.mp hL0_disjC hx0 hxC
          · exact Finset.disjoint_left.mp
              (compFinsets_disjoint_and_noedge K C hL0_in hDp_in hL0_ne_Dp).1 hx0 hxDp
        -- Reusable helper for subsets C ∪ Wcomps.biUnion id where Wcomps ⊆ compFinsets K C
        have hsub_C : ∀ (Wcomps : Finset (Finset V)),
            Wcomps ⊆ compFinsets K C →
            Fintype.card ((C ∪ Wcomps.biUnion id : Finset V) : Set V) < m →
            Nonempty (CliquePath (K.induce ((C ∪ Wcomps.biUnion id : Finset V) : Set V))
              (Finset.univ.filter (fun x : ((C ∪ Wcomps.biUnion id : Finset V) : Set V) => x.1 ∈ C))) := by
          intro Wcomps hWsub hcardW
          let VW := C ∪ Wcomps.biUnion id
          let KW := K.induce (VW : Set V)
          let CW : Finset (VW : Set V) := Finset.univ.filter (fun x : (VW : Set V) => x.1 ∈ C)
          have hCne : C.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            obtain ⟨x0, hx0⟩ := hL0_ne
            obtain ⟨xp, hxp⟩ := hDp_ne
            obtain ⟨w⟩ := hconn x0 xp
            have hstay : ∀ {a b : V} (p : K.Walk a b), a ∈ L[0]'(by omega) → b ∈ L[0]'(by omega) := by
              intro a b p
              induction p with
              | nil => exact id
              | @cons u v _ huv _ ihp =>
                intro hu
                apply ihp
                have hv_notC : v ∉ C := by rw [hempty]; simp
                exact (mem_compFinsets_props K C hL0_in).2.2.2 u hu v hv_notC huv
            exact Finset.disjoint_left.mp
              (compFinsets_disjoint_and_noedge K C hL0_in hDp_in hL0_ne_Dp).1 (hstay w hx0) hxp
          obtain ⟨c0, hc0C⟩ := hCne
          have hKW_conn : KW.Connected := by
            have hc0W : c0 ∈ VW := Finset.mem_union_left _ hc0C
            have hneW : Nonempty (VW : Set V) := ⟨⟨c0, hc0W⟩⟩
            have hreach_c0 : ∀ x : (VW : Set V), KW.Reachable ⟨c0, hc0W⟩ x := by
              intro ⟨x, hxW⟩
              rcases Finset.mem_union.mp hxW with hxC | hxU
              · by_cases hxc : x = c0
                · subst hxc; exact SimpleGraph.Reachable.refl _
                · exact SimpleGraph.Adj.reachable (hC_clq c0 hc0C x hxC (Ne.symm hxc))
              · rcases Finset.mem_biUnion.mp hxU with ⟨E, hEW, hxE⟩
                have hEin := hWsub hEW
                obtain ⟨_, hEdisjC, hEconn, hEclosed⟩ := mem_compFinsets_props K C hEin
                obtain ⟨w⟩ := hconn x c0
                have hex_c : ∃ c ∈ C, ∃ e ∈ E, K.Adj e c := by
                  have hstep : ∀ {a b : V} (p : K.Walk a b), a ∈ E → b ∉ E →
                      ∃ c ∈ C, ∃ e ∈ E, K.Adj e c := by
                    intro a b p
                    induction p with
                    | nil => intro ha hnb; exact (hnb ha).elim
                    | @cons u v _ huv _ ihp =>
                      intro huE hnb
                      by_cases hvE : v ∈ E
                      · exact ihp hvE hnb
                      · have hvC : v ∈ C := by
                          by_contra hv_notC; exact hvE (hEclosed u huE v hv_notC huv)
                        exact ⟨v, hvC, u, huE, huv⟩
                  exact hstep w hxE (fun h => Finset.disjoint_left.mp hEdisjC h hc0C)
                obtain ⟨c, hcC, e, heE, hec⟩ := hex_c
                have hcW : c ∈ VW := Finset.mem_union_left _ hcC
                have heW : e ∈ VW := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨E, hEW, heE⟩)
                have h1 : KW.Reachable ⟨c0, hc0W⟩ ⟨c, hcW⟩ := by
                  by_cases hcc : c = c0
                  · subst hcc; exact SimpleGraph.Reachable.refl _
                  · exact SimpleGraph.Adj.reachable (hC_clq c0 hc0C c hcC (Ne.symm hcc))
                have h2 : KW.Reachable ⟨c, hcW⟩ ⟨e, heW⟩ := SimpleGraph.Adj.reachable hec.symm
                obtain ⟨wE⟩ := hEconn ⟨e, heE⟩ ⟨x, hxE⟩
                have h3 : KW.Reachable ⟨e, heW⟩ ⟨x, hxW⟩ :=
                  ⟨(wE.map (SimpleGraph.Embedding.induce (E : Set V)).toHom).induce (VW : Set V)
                    (fun z hz => by
                      simp only [SimpleGraph.Walk.support_map, List.mem_map] at hz
                      rcases hz with ⟨z', _, rfl⟩
                      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨E, hEW, z'.2⟩))⟩
                exact (h1.trans h2).trans h3
            exact ⟨fun x y => (hreach_c0 x).symm.trans (hreach_c0 y)⟩
          have hCW_clq : ∀ x ∈ CW, ∀ y ∈ CW, x ≠ y → KW.Adj x y := fun x hx y hy hxy =>
            hC_clq x.1 (Finset.mem_filter.mp hx).2 y.1 (Finset.mem_filter.mp hy).2
              (fun h => hxy (Subtype.ext h))
          have hCW_max : ∀ v : (VW : Set V), v ∉ CW → ∃ c ∈ CW, ¬ KW.Adj v c := by
            intro v hv
            have hv_notC : v.1 ∉ C := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            obtain ⟨c, hcC, hnc⟩ := hC_max v.1 hv_notC
            exact ⟨⟨c, Finset.mem_union_left _ hcC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcC⟩, hnc⟩
          have hcomp_lift : ∀ F ∈ compFinsets KW CW, ∃ E ∈ Wcomps,
              F = Finset.univ.filter (fun x : (VW : Set V) => x.1 ∈ E) := by
            intro F hFin
            obtain ⟨⟨x0, hx0F⟩, hFdisjCW, hFconn, hFclosed⟩ := mem_compFinsets_props KW CW hFin
            have hx0_notC : x0.1 ∉ C := fun h =>
              Finset.disjoint_left.mp hFdisjCW hx0F (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            rcases Finset.mem_union.mp x0.2 with hx0C | hx0U
            · exact (hx0_notC hx0C).elim
            · rcases Finset.mem_biUnion.mp hx0U with ⟨E, hEW, hx0E⟩
              refine ⟨E, hEW, ?_⟩
              have hEin := hWsub hEW
              obtain ⟨_, hEdisjC, hEconn, hEclosed⟩ := mem_compFinsets_props K C hEin
              ext y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hyF
                obtain ⟨w⟩ := hFconn ⟨x0, hx0F⟩ ⟨y, hyF⟩
                have hstay : ∀ {a b : (F : Set (VW : Set V))} (p : (KW.induce (F : Set (VW : Set V))).Walk a b),
                    a.1.1 ∈ E → b.1.1 ∈ E := by
                  intro a b p
                  induction p with
                  | nil => exact id
                  | @cons u v _ huv _ ihp =>
                    intro huE
                    apply ihp
                    have hv_notC : v.1.1 ∉ C := fun h =>
                      Finset.disjoint_left.mp hFdisjCW v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                    exact hEclosed u.1.1 huE v.1.1 hv_notC huv
                exact hstay w hx0E
              · intro hyE
                obtain ⟨w⟩ := hEconn ⟨x0.1, hx0E⟩ ⟨y.1, hyE⟩
                have hstay : ∀ {a b : (E : Set V)} (p : (K.induce (E : Set V)).Walk a b),
                    (ha : a.1 ∈ VW) → (⟨a.1, ha⟩ : (VW : Set V)) ∈ F →
                    (hb : b.1 ∈ VW) → (⟨b.1, hb⟩ : (VW : Set V)) ∈ F := by
                  intro a b p
                  induction p with
                  | nil => intro _ h _; exact h
                  | @cons u v _ huv _ ihp =>
                    intro huVW huF hbVW
                    have hvVW : v.1 ∈ VW :=
                      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨E, hEW, v.2⟩)
                    have hv_notCW : (⟨v.1, hvVW⟩ : (VW : Set V)) ∉ CW := fun h =>
                      Finset.disjoint_left.mp hEdisjC v.2 (Finset.mem_filter.mp h).2
                    exact ihp hvVW (hFclosed _ huF _ hv_notCW huv) hbVW
                exact hstay w x0.2 hx0F y.2
          have hchainW : ∀ F1 ∈ compFinsets KW CW, ∀ F2 ∈ compFinsets KW CW,
              compLe KW CW F1 F2 ∨ compLe KW CW F2 F1 := by
            intro F1 hF1 F2 hF2
            obtain ⟨E1, hE1W, rfl⟩ := hcomp_lift F1 hF1
            obtain ⟨E2, hE2W, rfl⟩ := hcomp_lift F2 hF2
            have hconv : ∀ {Ea Eb : Finset V}, compLe K C Ea Eb →
                compLe KW CW (Finset.univ.filter (fun x : (VW : Set V) => x.1 ∈ Ea))
                             (Finset.univ.filter (fun x : (VW : Set V) => x.1 ∈ Eb)) := by
              intro Ea Eb hle
              rcases hle with rfl | hcov
              · exact Or.inl rfl
              · right
                intro u hu c hc
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                simp only [compNbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hc
                rcases hc with ⟨hcCW, d, hdEa, hdc⟩
                have hcC : c.1 ∈ C := (Finset.mem_filter.mp hcCW).2
                exact hcov u.1 hu c.1 (Finset.mem_filter.mpr ⟨hcC, d.1, hdEa, hdc⟩)
            rcases hchain E1 (hWsub hE1W) E2 (hWsub hE2W) with h12 | h21
            · exact Or.inl (hconv h12)
            · exact Or.inr (hconv h21)
          exact ih _ hcardW KW rfl hKW_conn (isChordal_induce _ hch) (atFree_induce _ hat)
            CW hCW_clq hCW_max hchainW
        obtain ⟨cp1⟩ := hsub_C U1comps (fun E hE => (hU1_sub E hE).1) hcardV1
        have hV2_eq : C ∪ ({Dp} : Finset (Finset V)).biUnion id = V2 := by simp [V2]
        obtain ⟨cp2⟩ := hsub_C {Dp} (by intro E hE; simp at hE; exact hE ▸ hDp_in) (by simpa [hV2_eq] using hcardV2)
        -- S' = union of N_K(E) for E ∈ U1comps. Every s ∈ S' is universal in K[V2]!
        let S' : Finset V := C.filter (fun c => ∃ E ∈ U1comps, ∃ u ∈ E, K.Adj u c)
        have hS'_sub_C : S' ⊆ C := Finset.filter_subset _ _
        have hS'_univ_V2 : ∀ s ∈ S', ∀ u ∈ V2, u ≠ s → K.Adj s u := by
          intro s hs u huV2 hus
          rcases Finset.mem_union.mp huV2 with huC | huDp
          · exact hC_clq s (hS'_sub_C hs) u huC hus.symm
          · rcases (Finset.mem_filter.mp hs).2 with ⟨E, hEU1, e, heE, hes⟩
            have hEL1 : E ∈ L1 := List.mem_toFinset.mp hEU1
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hEL1
            simp only [L1, List.length_dropLast] at hidx
            simp only [L1, List.getElem_dropLast] at heE hes
            have hord := hL_ord idx (L.length - 1) (by omega) (by omega) (by omega)
            rcases hord with heq | hcov
            · exfalso
              have hinj := List.nodup_iff_injective_getElem.mp hL_nd
              have := hinj (a₁ := ⟨idx, by omega⟩) (a₂ := ⟨L.length - 1, by omega⟩) heq
              have := congrArg Fin.val this; dsimp only at this; omega
            · exact (hcov u huDp s (Finset.mem_filter.mpr ⟨hS'_sub_C hs, e, heE, hes⟩)).symm
        -- P' = cp1 lifted with (C \ S') filtered out, R = cp2 lifted; combine P' ++ R!
        let P : List (Finset V) := cp1.cliques.map (Finset.image Subtype.val)
        let P' : List (Finset V) := P.map (fun Q => Q.filter (fun x => x ∉ C \ S'))
        let R : List (Finset V) := cp2.cliques.map (Finset.image Subtype.val)
        have hP_ne : P ≠ [] := by simp [P, cp1.ne_nil]
        have hP'_ne : P' ≠ [] := by simp [P', hP_ne]
        have hR_ne : R ≠ [] := by simp [R, cp2.ne_nil]
        have hP_last : P.getLast hP_ne = C := by
          simp only [P, List.getLast_map, cp1.last_eq]
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ hy, fun hx => ⟨⟨x, Finset.mem_union_left _ hx⟩, hx, rfl⟩⟩
        have hP'_last : P'.getLast hP'_ne = S' := by
          simp only [P', List.getLast_map, hP_last]
          ext x
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨hxC, hnot⟩
            by_contra hnotS'
            exact hnot ⟨hxC, hnotS'⟩
          · intro hxS'
            exact ⟨hS'_sub_C hxS', fun h => h.2 hxS'⟩
        have hR_last : R.getLast hR_ne = C := by
          simp only [R, List.getLast_map, cp2.last_eq]
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ hy, fun hx => ⟨⟨x, Finset.mem_union_left _ hx⟩, hx, rfl⟩⟩
        have hS'_in_all_R : ∀ s ∈ S', ∀ Q ∈ R, s ∈ Q := by
          intro s hs Q hQ
          rcases List.mem_map.mp hQ with ⟨Q', hQ'mem, rfl⟩
          have hsV2 : s ∈ C ∪ ({Dp} : Finset (Finset V)).biUnion id :=
            Finset.mem_union_left _ (hS'_sub_C hs)
          refine Finset.mem_image.mpr ⟨⟨s, hsV2⟩, ?_, rfl⟩
          exact cp2.univ_in_all ⟨s, hsV2⟩ (fun x hxs =>
            hS'_univ_V2 s hs x.1 (by rw [← hV2_eq]; exact x.2) (fun h => hxs (Subtype.ext h))) Q' hQ'mem
        have hV_cover : ∀ v : V, v ∈ V1 ∨ v ∈ V2 := by
          intro v
          by_cases hvC : v ∈ C
          · exact Or.inl (Finset.mem_union_left _ hvC)
          · obtain ⟨E, hEin, hvE⟩ := compFinsets_cover K C hvC
            have hEL : E ∈ L := (hL_mem E).mpr hEin
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hEL
            by_cases hilast : i = L.length - 1
            · subst hilast; exact Or.inr (Finset.mem_union_right _ hvE)
            · left
              have hEL1 : L[i] ∈ L1 := by
                refine List.mem_iff_getElem.mpr ⟨i, by simp [L1]; omega, by simp [L1]⟩
              exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨L[i], List.mem_toFinset.mpr hEL1, hvE⟩)
        have hP'_sub : ∀ Q ∈ P', Q ⊆ (U1comps.biUnion id) ∪ S' := by
          intro Q hQ
          rcases List.mem_map.mp hQ with ⟨Q0, hQ0P, rfl⟩
          rcases List.mem_map.mp hQ0P with ⟨Q1, _, rfl⟩
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hximg, hxnotCS'⟩
          rcases Finset.mem_image.mp hximg with ⟨y, _, rfl⟩
          rcases Finset.mem_union.mp y.2 with hyC | hyU1
          · apply Finset.mem_union_right
            by_contra hy_notS'
            exact hxnotCS' (Finset.mem_sdiff.mpr ⟨hyC, hy_notS'⟩)
          · exact Finset.mem_union_left _ hyU1
        have hR_sub : ∀ Q ∈ R, Q ⊆ V2 := by
          intro Q hQ
          rcases List.mem_map.mp hQ with ⟨Q1, _, rfl⟩
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
          rw [← hV2_eq]; exact y.2
        have hP'_R_inter : ∀ x : V, x ∈ (U1comps.biUnion id) ∪ S' → x ∈ V2 → x ∈ S' := by
          intro x hx1 hx2
          rcases Finset.mem_union.mp hx1 with hxU1 | hxS'
          · exfalso
            rcases Finset.mem_biUnion.mp hxU1 with ⟨E, hEU1, hxE⟩
            have hE := hU1_sub E hEU1
            rcases Finset.mem_union.mp hx2 with hxC | hxDp
            · exact Finset.disjoint_left.mp (mem_compFinsets_props K C hE.1).2.1 hxE hxC
            · exact Finset.disjoint_left.mp
                (compFinsets_disjoint_and_noedge K C hE.1 hDp_in hE.2).1 hxE hxDp
          · exact hxS'
        let Ltot : List (Finset V) := P' ++ R
        have hLtot_ne : Ltot ≠ [] := by simp [Ltot, hR_ne]
        have hLtot_last : Ltot.getLast hLtot_ne = C := by
          rw [List.getLast_append_of_ne_nil _ hR_ne]; exact hR_last
        have hP'_consec : ∀ (v : V) (i j k : ℕ) (hi : i < P'.length) (hj : j < P'.length)
            (hk : k < P'.length), i ≤ j → j ≤ k → v ∈ P'[i] → v ∈ P'[k] → v ∈ P'[j] := by
          intro v i j k hi hj hk hij hjk hvi hvk
          simp only [P', P, List.length_map] at hi hj hk
          simp only [P', P, List.getElem_map, Finset.mem_filter, Finset.mem_image] at hvi hvk ⊢
          rcases hvi with ⟨⟨v1, hv1, rfl⟩, hnotCS'⟩
          rcases hvk with ⟨⟨v2, hv2, heq⟩, _⟩
          have hv12 : v2 = v1 := Subtype.ext heq
          rw [hv12] at hv2
          exact ⟨⟨v1, cp1.consec v1 i j k hi hj hk hij hjk hv1 hv2, rfl⟩, hnotCS'⟩
        have hR_consec : ∀ (v : V) (i j k : ℕ) (hi : i < R.length) (hj : j < R.length)
            (hk : k < R.length), i ≤ j → j ≤ k → v ∈ R[i] → v ∈ R[k] → v ∈ R[j] := by
          intro v i j k hi hj hk hij hjk hvi hvk
          simp only [R, List.length_map] at hi hj hk
          simp only [R, List.getElem_map, Finset.mem_image] at hvi hvk ⊢
          rcases hvi with ⟨v1, hv1, rfl⟩
          rcases hvk with ⟨v2, hv2, heq⟩
          rw [show v2 = v1 from Subtype.ext heq] at hv2
          exact ⟨v1, cp2.consec v1 i j k hi hj hk hij hjk hv1 hv2, rfl⟩
        have hP'_end : P'[P'.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hP'_ne) (by omega)) = S' := by
          rw [← List.getLast_eq_getElem hP'_ne]; exact hP'_last
        refine ⟨{
          cliques := Ltot
          ne_nil := hLtot_ne
          last_eq := hLtot_last
          is_clique := fun Q hQ => by
            simp only [Ltot, List.mem_append] at hQ
            rcases hQ with hQP' | hQR
            · rcases List.mem_map.mp hQP' with ⟨Q0, hQ0P, rfl⟩
              rcases List.mem_map.mp hQ0P with ⟨Q1, hQ1mem, rfl⟩
              intro x hx y hy hxy
              rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).1 with ⟨x', hx', rfl⟩
              rcases Finset.mem_image.mp (Finset.mem_filter.mp hy).1 with ⟨y', hy', rfl⟩
              exact cp1.is_clique Q1 hQ1mem x' hx' y' hy' (fun h => hxy (congrArg Subtype.val h))
            · rcases List.mem_map.mp hQR with ⟨Q1, hQ1mem, rfl⟩
              intro x hx y hy hxy
              rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
              rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
              exact cp2.is_clique Q1 hQ1mem x' hx' y' hy' (fun h => hxy (congrArg Subtype.val h))
          cov_vert := fun v => by
            by_cases hvV2 : v ∈ V2
            · have hvV2' : v ∈ C ∪ ({Dp} : Finset (Finset V)).biUnion id := by rw [hV2_eq]; exact hvV2
              obtain ⟨Q1, hQ1mem, hvQ1⟩ := cp2.cov_vert ⟨v, hvV2'⟩
              refine ⟨Q1.image Subtype.val, ?_, Finset.mem_image.mpr ⟨_, hvQ1, rfl⟩⟩
              exact List.mem_append_right _ (List.mem_map.mpr ⟨Q1, hQ1mem, rfl⟩)
            · have hvV1 : v ∈ V1 := (hV_cover v).resolve_right hvV2
              have hv_notC : v ∉ C := fun h => hvV2 (Finset.mem_union_left _ h)
              obtain ⟨Q1, hQ1mem, hvQ1⟩ := cp1.cov_vert ⟨v, hvV1⟩
              refine ⟨(Q1.image Subtype.val).filter (fun x => x ∉ C \ S'), ?_, ?_⟩
              · exact List.mem_append_left _ (List.mem_map.mpr ⟨Q1.image Subtype.val,
                  List.mem_map.mpr ⟨Q1, hQ1mem, rfl⟩, rfl⟩)
              · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, hvQ1, rfl⟩,
                  fun h => hv_notC (Finset.mem_sdiff.mp h).1⟩
          cov_edge := fun x y hxy => by
            by_cases hboth2 : x ∈ V2 ∧ y ∈ V2
            · have hx2 : x ∈ C ∪ ({Dp} : Finset (Finset V)).biUnion id := by rw [hV2_eq]; exact hboth2.1
              have hy2 : y ∈ C ∪ ({Dp} : Finset (Finset V)).biUnion id := by rw [hV2_eq]; exact hboth2.2
              obtain ⟨Q1, hQ1mem, hxQ1, hyQ1⟩ := cp2.cov_edge ⟨x, hx2⟩ ⟨y, hy2⟩ hxy
              exact ⟨Q1.image Subtype.val, List.mem_append_right _ (List.mem_map.mpr ⟨Q1, hQ1mem, rfl⟩),
                Finset.mem_image.mpr ⟨_, hxQ1, rfl⟩, Finset.mem_image.mpr ⟨_, hyQ1, rfl⟩⟩
            · -- At least one of x, y is outside V2, hence in U1comps.biUnion id!
              -- The other cannot be in Dp (no edge between distinct components) and cannot be in C \ S'!
              have hnotCS' : ∀ a b : V, a ∉ V2 → K.Adj a b →
                  a ∈ V1 ∧ b ∈ V1 ∧ a ∉ C \ S' ∧ b ∉ C \ S' := by
                intro a b ha2 hab
                have ha1 : a ∈ V1 := (hV_cover a).resolve_right ha2
                have ha_notC : a ∉ C := fun h => ha2 (Finset.mem_union_left _ h)
                have haU1 : a ∈ U1comps.biUnion id := (Finset.mem_union.mp ha1).resolve_left ha_notC
                rcases Finset.mem_biUnion.mp haU1 with ⟨E, hEU1, haE⟩
                have hE := hU1_sub E hEU1
                have ha_notCS' : a ∉ C \ S' := fun h => ha_notC (Finset.mem_sdiff.mp h).1
                by_cases hbC : b ∈ C
                · have hbS' : b ∈ S' := Finset.mem_filter.mpr ⟨hbC, E, hEU1, a, haE, hab⟩
                  exact ⟨ha1, Finset.mem_union_left _ hbC, ha_notCS', fun h => (Finset.mem_sdiff.mp h).2 hbS'⟩
                · have hbE : b ∈ E := (mem_compFinsets_props K C hE.1).2.2.2 a haE b hbC hab
                  exact ⟨ha1, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨E, hEU1, hbE⟩),
                    ha_notCS', fun h => hbC (Finset.mem_sdiff.mp h).1⟩
              have h1 : x ∈ V1 ∧ y ∈ V1 ∧ x ∉ C \ S' ∧ y ∉ C \ S' := by
                by_cases hx2 : x ∈ V2
                · have hy2 : y ∉ V2 := fun hy => hboth2 ⟨hx2, hy⟩
                  obtain ⟨hy1, hx1, hyCS, hxCS⟩ := hnotCS' y x hy2 hxy.symm
                  exact ⟨hx1, hy1, hxCS, hyCS⟩
                · exact hnotCS' x y hx2 hxy
              obtain ⟨Q1, hQ1mem, hxQ1, hyQ1⟩ := cp1.cov_edge ⟨x, h1.1⟩ ⟨y, h1.2.1⟩ hxy
              refine ⟨(Q1.image Subtype.val).filter (fun z => z ∉ C \ S'),
                List.mem_append_left _ (List.mem_map.mpr ⟨Q1.image Subtype.val,
                  List.mem_map.mpr ⟨Q1, hQ1mem, rfl⟩, rfl⟩),
                Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, hxQ1, rfl⟩, h1.2.2.1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, hyQ1, rfl⟩, h1.2.2.2⟩⟩
          consec := fun v i j k hi hj hk hij hjk hvi hvk => by
            have hLlen : Ltot.length = P'.length + R.length := by simp [Ltot]
            by_cases hkP : k < P'.length
            · rw [List.getElem_append_left (by omega)] at hvi
              rw [List.getElem_append_left hkP] at hvk
              rw [List.getElem_append_left (by omega)]
              exact hP'_consec v i j k (by omega) (by omega) hkP hij hjk hvi hvk
            · rw [List.getElem_append_right (by omega)] at hvk
              by_cases hiP : i < P'.length
              · rw [List.getElem_append_left hiP] at hvi
                have hvS' : v ∈ S' := hP'_R_inter v (hP'_sub _ (List.getElem_mem _) hvi)
                  (hR_sub _ (List.getElem_mem _) hvk)
                by_cases hjP : j < P'.length
                · rw [List.getElem_append_left hjP]
                  exact hP'_consec v i j (P'.length - 1) hiP hjP (by omega) hij (by omega)
                    hvi (hP'_end.symm ▸ hvS')
                · rw [List.getElem_append_right (by omega)]
                  exact hS'_in_all_R v hvS' _ (List.getElem_mem _)
              · rw [List.getElem_append_right (by omega)] at hvi
                rw [List.getElem_append_right (by omega)]
                exact hR_consec v (i - P'.length) (j - P'.length) (k - P'.length)
                  (by omega) (by omega) (by omega) (by omega) (by omega) hvi hvk
          univ_in_all := fun u hu Q hQ => by
            have huC : u ∈ C := by
              by_contra hu_notC
              obtain ⟨c, hcC, hnuc⟩ := hC_max u hu_notC
              exact hnuc (hu c (fun h => hu_notC (h ▸ hcC)))
            have huS' : u ∈ S' := by
              obtain ⟨x0, hx0⟩ := hL0_ne
              have hL0_U1 : L[0]'(by omega) ∈ U1comps := by
                refine List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨0, by simp [L1]; omega, by simp [L1]⟩)
              have hux0 : u ≠ x0 := fun h => Finset.disjoint_left.mp hL0_disjC hx0 (h ▸ huC)
              exact Finset.mem_filter.mpr ⟨huC, L[0]'(by omega), hL0_U1, x0, hx0, (hu x0 hux0.symm).symm⟩
            simp only [Ltot, List.mem_append] at hQ
            rcases hQ with hQP' | hQR
            · rcases List.mem_map.mp hQP' with ⟨Q0, hQ0P, rfl⟩
              rcases List.mem_map.mp hQ0P with ⟨Q1, hQ1mem, rfl⟩
              have huV1 : u ∈ V1 := Finset.mem_union_left _ huC
              refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨u, huV1⟩, ?_, rfl⟩,
                fun h => (Finset.mem_sdiff.mp h).2 huS'⟩
              exact cp1.univ_in_all ⟨u, huV1⟩ (fun x hxu => hu x.1 (fun h => hxu (Subtype.ext h))) Q1 hQ1mem
            · exact hS'_in_all_R u huS' Q hQR
        }⟩

/-- Lekkerkerker-Boland Theorem 1: Every finite connected chordal AT-free graph is an interval graph. -/
private lemma chordal_atFree_isInterval {V : Type*} [Fintype V] [Nonempty V] (K : SimpleGraph V)
    (hconn : K.Connected) (hch : IsChordal K) (hat : ATFree K) :
    IsInterval K := by
  classical
  -- Pick any maximal clique C of K
  obtain ⟨C, _, hC_clq, hC_max⟩ := exists_maximal_clique_containing K ∅ (fun _ h => by simp at h)
  have hCne : C.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨v0⟩ := ‹Nonempty V›
    obtain ⟨c, hcC, _⟩ := hC_max v0 (by simp [hempty])
    rw [hempty] at hcC; simp at hcC
  -- Split compFinsets K C into 2 chains via 3-Component Lemma + Width-2 Dilworth!
  let comps := compFinsets K C
  let le (X Y : comps) : Prop := compLe K C X.1 Y.1
  have hrefl : ∀ X : comps, le X X := fun _ => Or.inl rfl
  have htrans : ∀ X Y Z : comps, le X Y → le Y Z → le X Z := fun X Y Z h1 h2 =>
    compLe_trans (mem_compFinsets_props K C Y.2).1 h1 h2
  have hw2 : ∀ X Y Z : comps, X ≠ Y → Y ≠ Z → Z ≠ X →
      le X Y ∨ le Y X ∨ le Y Z ∨ le Z Y ∨ le Z X ∨ le X Z := by
    intro X Y Z hXY hYZ hZX
    have hX := mem_compFinsets_props K C X.2
    have hY := mem_compFinsets_props K C Y.2
    have hZ := mem_compFinsets_props K C Z.2
    have h12 := compFinsets_disjoint_and_noedge K C X.2 Y.2 (fun h => hXY (Subtype.ext h))
    have h23 := compFinsets_disjoint_and_noedge K C Y.2 Z.2 (fun h => hYZ (Subtype.ext h))
    have h31 := compFinsets_disjoint_and_noedge K C Z.2 X.2 (fun h => hZX (Subtype.ext h))
    exact three_comp_comparable hch hat C hC_clq hC_max X.1 Y.1 Z.1
      ⟨hX.1, hY.1, hZ.1⟩ ⟨hX.2.1, hY.2.1, hZ.2.1⟩ ⟨hX.2.2.1, hY.2.2.1, hZ.2.2.1⟩
      ⟨h12.2, h23.2, h31.2⟩ ⟨h12.1, h23.1, h31.1⟩
  obtain ⟨col, hcol⟩ := width_two_dilworth le hrefl htrans hw2
  let Lcomps : Finset (Finset V) := comps.filter (fun E => ∃ h : E ∈ comps, col ⟨E, h⟩ = true)
  let Rcomps : Finset (Finset V) := comps.filter (fun E => ∃ h : E ∈ comps, col ⟨E, h⟩ = false)
  let VL : Finset V := C ∪ Lcomps.biUnion id
  let VR : Finset V := C ∪ Rcomps.biUnion id
  -- Build CliquePaths for K[VL] and K[VR] ending at C via pinned_cliquePath!
  have mkSide : ∀ (Wcomps : Finset (Finset V)),
      Wcomps ⊆ comps →
      (∀ E1 ∈ Wcomps, ∀ E2 ∈ Wcomps, compLe K C E1 E2 ∨ compLe K C E2 E1) →
      Nonempty (CliquePath (K.induce ((C ∪ Wcomps.biUnion id : Finset V) : Set V))
        (Finset.univ.filter (fun x : ((C ∪ Wcomps.biUnion id : Finset V) : Set V) => x.1 ∈ C))) := by
    intro Wcomps hWsub hWchain
    let VW := C ∪ Wcomps.biUnion id
    let KW := K.induce (VW : Set V)
    let CW : Finset (VW : Set V) := Finset.univ.filter (fun x : (VW : Set V) => x.1 ∈ C)
    obtain ⟨c0, hc0C⟩ := hCne
    have hKW_conn : KW.Connected := by
      have hc0W : c0 ∈ VW := Finset.mem_union_left _ hc0C
      have hneW : Nonempty (VW : Set V) := ⟨⟨c0, hc0W⟩⟩
      have hreach_c0 : ∀ x : (VW : Set V), KW.Reachable ⟨c0, hc0W⟩ x := by
        intro ⟨x, hxW⟩
        rcases Finset.mem_union.mp hxW with hxC | hxU
        · by_cases hxc : x = c0
          · subst hxc; exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable (hC_clq c0 hc0C x hxC (Ne.symm hxc))
        · rcases Finset.mem_biUnion.mp hxU with ⟨E, hEW, hxE⟩
          have hEin := hWsub hEW
          obtain ⟨_, hEdisjC, hEconn, hEclosed⟩ := mem_compFinsets_props K C hEin
          obtain ⟨w⟩ := hconn x c0
          have hex_c : ∃ c ∈ C, ∃ e ∈ E, K.Adj e c := by
            have hstep : ∀ {a b : V} (p : K.Walk a b), a ∈ E → b ∉ E →
                ∃ c ∈ C, ∃ e ∈ E, K.Adj e c := by
              intro a b p
              induction p with
              | nil => intro ha hnb; exact (hnb ha).elim
              | @cons u v _ huv _ ihp =>
                intro huE hnb
                by_cases hvE : v ∈ E
                · exact ihp hvE hnb
                · have hvC : v ∈ C := by
                    by_contra hv_notC; exact hvE (hEclosed u huE v hv_notC huv)
                  exact ⟨v, hvC, u, huE, huv⟩
            exact hstep w hxE (fun h => Finset.disjoint_left.mp hEdisjC h hc0C)
          obtain ⟨c, hcC, e, heE, hec⟩ := hex_c
          have hcW : c ∈ VW := Finset.mem_union_left _ hcC
          have heW : e ∈ VW := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨E, hEW, heE⟩)
          have h1 : KW.Reachable ⟨c0, hc0W⟩ ⟨c, hcW⟩ := by
            by_cases hcc : c = c0
            · subst hcc; exact SimpleGraph.Reachable.refl _
            · exact SimpleGraph.Adj.reachable (hC_clq c0 hc0C c hcC (Ne.symm hcc))
          have h2 : KW.Reachable ⟨c, hcW⟩ ⟨e, heW⟩ := SimpleGraph.Adj.reachable hec.symm
          obtain ⟨wE⟩ := hEconn ⟨e, heE⟩ ⟨x, hxE⟩
          have h3 : KW.Reachable ⟨e, heW⟩ ⟨x, hxW⟩ :=
            ⟨(wE.map (SimpleGraph.Embedding.induce (E : Set V)).toHom).induce (VW : Set V)
              (fun z hz => by
                simp only [SimpleGraph.Walk.support_map, List.mem_map] at hz
                rcases hz with ⟨z', _, rfl⟩
                exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨E, hEW, z'.2⟩))⟩
          exact (h1.trans h2).trans h3
      exact ⟨fun x y => (hreach_c0 x).symm.trans (hreach_c0 y)⟩
    have hCW_clq : ∀ x ∈ CW, ∀ y ∈ CW, x ≠ y → KW.Adj x y := fun x hx y hy hxy =>
      hC_clq x.1 (Finset.mem_filter.mp hx).2 y.1 (Finset.mem_filter.mp hy).2
        (fun h => hxy (Subtype.ext h))
    have hCW_max : ∀ v : (VW : Set V), v ∉ CW → ∃ c ∈ CW, ¬ KW.Adj v c := by
      intro v hv
      have hv_notC : v.1 ∉ C := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      obtain ⟨c, hcC, hnc⟩ := hC_max v.1 hv_notC
      exact ⟨⟨c, Finset.mem_union_left _ hcC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcC⟩, hnc⟩
    have hcomp_lift : ∀ F ∈ compFinsets KW CW, ∃ E ∈ Wcomps,
        F = Finset.univ.filter (fun x : (VW : Set V) => x.1 ∈ E) := by
      intro F hFin
      obtain ⟨⟨x0, hx0F⟩, hFdisjCW, hFconn, hFclosed⟩ := mem_compFinsets_props KW CW hFin
      have hx0_notC : x0.1 ∉ C := fun h =>
        Finset.disjoint_left.mp hFdisjCW hx0F (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rcases Finset.mem_union.mp x0.2 with hx0C | hx0U
      · exact (hx0_notC hx0C).elim
      · rcases Finset.mem_biUnion.mp hx0U with ⟨E, hEW, hx0E⟩
        refine ⟨E, hEW, ?_⟩
        have hEin := hWsub hEW
        obtain ⟨_, hEdisjC, hEconn, hEclosed⟩ := mem_compFinsets_props K C hEin
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hyF
          obtain ⟨w⟩ := hFconn ⟨x0, hx0F⟩ ⟨y, hyF⟩
          have hstay : ∀ {a b : (F : Set (VW : Set V))} (p : (KW.induce (F : Set (VW : Set V))).Walk a b),
              a.1.1 ∈ E → b.1.1 ∈ E := by
            intro a b p
            induction p with
            | nil => exact id
            | @cons u v _ huv _ ihp =>
              intro huE
              apply ihp
              have hv_notC : v.1.1 ∉ C := fun h =>
                Finset.disjoint_left.mp hFdisjCW v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              exact hEclosed u.1.1 huE v.1.1 hv_notC huv
          exact hstay w hx0E
        · intro hyE
          obtain ⟨w⟩ := hEconn ⟨x0.1, hx0E⟩ ⟨y.1, hyE⟩
          have hstay : ∀ {a b : (E : Set V)} (p : (K.induce (E : Set V)).Walk a b),
              (ha : a.1 ∈ VW) → (⟨a.1, ha⟩ : (VW : Set V)) ∈ F →
              (hb : b.1 ∈ VW) → (⟨b.1, hb⟩ : (VW : Set V)) ∈ F := by
            intro a b p
            induction p with
            | nil => intro _ h _; exact h
            | @cons u v _ huv _ ihp =>
              intro huVW huF hbVW
              have hvVW : v.1 ∈ VW :=
                Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨E, hEW, v.2⟩)
              have hv_notCW : (⟨v.1, hvVW⟩ : (VW : Set V)) ∉ CW := fun h =>
                Finset.disjoint_left.mp hEdisjC v.2 (Finset.mem_filter.mp h).2
              exact ihp hvVW (hFclosed _ huF _ hv_notCW huv) hbVW
          exact hstay w x0.2 hx0F y.2
    have hchainW : ∀ F1 ∈ compFinsets KW CW, ∀ F2 ∈ compFinsets KW CW,
        compLe KW CW F1 F2 ∨ compLe KW CW F2 F1 := by
      intro F1 hF1 F2 hF2
      obtain ⟨E1, hE1W, rfl⟩ := hcomp_lift F1 hF1
      obtain ⟨E2, hE2W, rfl⟩ := hcomp_lift F2 hF2
      have hconv : ∀ {Ea Eb : Finset V}, compLe K C Ea Eb →
          compLe KW CW (Finset.univ.filter (fun x : (VW : Set V) => x.1 ∈ Ea))
                       (Finset.univ.filter (fun x : (VW : Set V) => x.1 ∈ Eb)) := by
        intro Ea Eb hle
        rcases hle with rfl | hcov
        · exact Or.inl rfl
        · right
          intro u hu c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          simp only [compNbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          rcases hc with ⟨hcCW, d, hdEa, hdc⟩
          have hcC : c.1 ∈ C := (Finset.mem_filter.mp hcCW).2
          exact hcov u.1 hu c.1 (Finset.mem_filter.mpr ⟨hcC, d.1, hdEa, hdc⟩)
      rcases hWchain E1 hE1W E2 hE2W with h12 | h21
      · exact Or.inl (hconv h12)
      · exact Or.inr (hconv h21)
    exact pinned_cliquePath (Fintype.card (VW : Set V)) KW rfl hKW_conn
      (isChordal_induce _ hch) (atFree_induce _ hat) CW hCW_clq hCW_max hchainW
  obtain ⟨cpL⟩ := mkSide Lcomps (Finset.filter_subset _ _) (fun E1 h1 E2 h2 => by
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    exact hcol ⟨E1, h1'.choose⟩ ⟨E2, h2'.choose⟩ (h1'.choose_spec.trans h2'.choose_spec.symm))
  obtain ⟨cpR⟩ := mkSide Rcomps (Finset.filter_subset _ _) (fun E1 h1 E2 h2 => by
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    exact hcol ⟨E1, h1'.choose⟩ ⟨E2, h2'.choose⟩ (h1'.choose_spec.trans h2'.choose_spec.symm))
  -- Combine P ++ Q.reverse where P = cpL lifted (ends at C), Q = cpR lifted (ends at C)
  let P : List (Finset V) := cpL.cliques.map (Finset.image Subtype.val)
  let Q : List (Finset V) := cpR.cliques.map (Finset.image Subtype.val)
  have hP_ne : P ≠ [] := by simp [P, cpL.ne_nil]
  have hQ_ne : Q ≠ [] := by simp [Q, cpR.ne_nil]
  have hP_last : P.getLast hP_ne = C := by
    simp only [P, List.getLast_map, cpL.last_eq]
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ hy, fun hx => ⟨⟨x, Finset.mem_union_left _ hx⟩, hx, rfl⟩⟩
  have hQ_last : Q.getLast hQ_ne = C := by
    simp only [Q, List.getLast_map, cpR.last_eq]
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ hy, fun hx => ⟨⟨x, Finset.mem_union_left _ hx⟩, hx, rfl⟩⟩
  have hP_sub : ∀ X ∈ P, X ⊆ VL := by
    intro X hX; rcases List.mem_map.mp hX with ⟨X', _, rfl⟩
    intro x hx; rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
  have hQ_sub : ∀ X ∈ Q, X ⊆ VR := by
    intro X hX; rcases List.mem_map.mp hX with ⟨X', _, rfl⟩
    intro x hx; rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
  have hVL_VR_inter : ∀ x : V, x ∈ VL → x ∈ VR → x ∈ C := by
    intro x hxL hxR
    rcases Finset.mem_union.mp hxL with hxC | hxL'
    · exact hxC
    · rcases Finset.mem_union.mp hxR with hxC | hxR'
      · exact hxC
      · rcases Finset.mem_biUnion.mp hxL' with ⟨EL, hEL, hxEL⟩
        rcases Finset.mem_biUnion.mp hxR' with ⟨ER, hER, hxER⟩
        have hEL' := Finset.mem_filter.mp hEL
        have hER' := Finset.mem_filter.mp hER
        have hne : EL ≠ ER := by
          intro heq; subst heq
          have h1 := hEL'.2.choose_spec
          have h2 := hER'.2.choose_spec
          rw [h1] at h2; cases h2
        exact (Finset.disjoint_left.mp
          (compFinsets_disjoint_and_noedge K C hEL'.1 hER'.1 hne).1 hxEL hxER).elim
  have hV_cov : ∀ v : V, v ∈ VL ∨ v ∈ VR := by
    intro v
    by_cases hvC : v ∈ C
    · exact Or.inl (Finset.mem_union_left _ hvC)
    · obtain ⟨E, hEin, hvE⟩ := compFinsets_cover K C hvC
      cases hcolE : col ⟨E, hEin⟩
      · exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨E, Finset.mem_filter.mpr ⟨hEin, hEin, hcolE⟩, hvE⟩))
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨E, Finset.mem_filter.mpr ⟨hEin, hEin, hcolE⟩, hvE⟩))
  have hP_consec : ∀ (v : V) (i j k : ℕ) (hi : i < P.length) (hj : j < P.length)
      (hk : k < P.length), i ≤ j → j ≤ k → v ∈ P[i] → v ∈ P[k] → v ∈ P[j] := by
    intro v i j k hi hj hk hij hjk hvi hvk
    simp only [P, List.length_map] at hi hj hk
    simp only [P, List.getElem_map, Finset.mem_image] at hvi hvk ⊢
    rcases hvi with ⟨v1, hv1, rfl⟩; rcases hvk with ⟨v2, hv2, heq⟩
    rw [show v2 = v1 from Subtype.ext heq] at hv2
    exact ⟨v1, cpL.consec v1 i j k hi hj hk hij hjk hv1 hv2, rfl⟩
  have hQ_consec : ∀ (v : V) (i j k : ℕ) (hi : i < Q.length) (hj : j < Q.length)
      (hk : k < Q.length), i ≤ j → j ≤ k → v ∈ Q[i] → v ∈ Q[k] → v ∈ Q[j] := by
    intro v i j k hi hj hk hij hjk hvi hvk
    simp only [Q, List.length_map] at hi hj hk
    simp only [Q, List.getElem_map, Finset.mem_image] at hvi hvk ⊢
    rcases hvi with ⟨v1, hv1, rfl⟩; rcases hvk with ⟨v2, hv2, heq⟩
    rw [show v2 = v1 from Subtype.ext heq] at hv2
    exact ⟨v1, cpR.consec v1 i j k hi hj hk hij hjk hv1 hv2, rfl⟩
  have hQrev_consec : ∀ (v : V) (i j k : ℕ) (hi : i < Q.reverse.length)
      (hj : j < Q.reverse.length) (hk : k < Q.reverse.length),
      i ≤ j → j ≤ k → v ∈ Q.reverse[i] → v ∈ Q.reverse[k] → v ∈ Q.reverse[j] := by
    intro v i j k hi hj hk hij hjk hvi hvk
    simp only [List.length_reverse] at hi hj hk
    rw [List.getElem_reverse] at hvi hvk ⊢
    exact hQ_consec v (Q.length - 1 - k) (Q.length - 1 - j) (Q.length - 1 - i)
      (by omega) (by omega) (by omega) (by omega) (by omega) hvk hvi
  have hQrev_head : Q.reverse[0]'(by simp [List.length_pos_iff.mpr hQ_ne]) = C := by
    rw [List.getElem_reverse]
    have : Q.length - 1 - 0 = Q.length - 1 := by omega
    simp only [this]; rw [← List.getLast_eq_getElem hQ_ne]; exact hQ_last
  have hP_end : P[P.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hP_ne) (by omega)) = C := by
    rw [← List.getLast_eq_getElem hP_ne]; exact hP_last
  let Ltot : List (Finset V) := P ++ Q.reverse
  have hLtot_ne : Ltot ≠ [] := by simp [Ltot, hP_ne]
  exact isInterval_of_cliquePath (C := Ltot.getLast hLtot_ne) {
    cliques := Ltot
    ne_nil := hLtot_ne
    last_eq := rfl
    is_clique := fun X hX => by
      simp only [Ltot, List.mem_append, List.mem_reverse] at hX
      rcases hX with hXP | hXQ
      · rcases List.mem_map.mp hXP with ⟨X', hX'mem, rfl⟩
        intro x hx y hy hxy
        rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
        rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
        exact cpL.is_clique X' hX'mem x' hx' y' hy' (fun h => hxy (congrArg Subtype.val h))
      · rcases List.mem_map.mp hXQ with ⟨X', hX'mem, rfl⟩
        intro x hx y hy hxy
        rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
        rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
        exact cpR.is_clique X' hX'mem x' hx' y' hy' (fun h => hxy (congrArg Subtype.val h))
    cov_vert := fun v => by
      rcases hV_cov v with hvL | hvR
      · obtain ⟨X', hX'mem, hvX'⟩ := cpL.cov_vert ⟨v, hvL⟩
        exact ⟨X'.image Subtype.val, List.mem_append_left _ (List.mem_map.mpr ⟨X', hX'mem, rfl⟩),
          Finset.mem_image.mpr ⟨_, hvX', rfl⟩⟩
      · obtain ⟨X', hX'mem, hvX'⟩ := cpR.cov_vert ⟨v, hvR⟩
        exact ⟨X'.image Subtype.val, List.mem_append_right _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨X', hX'mem, rfl⟩)),
          Finset.mem_image.mpr ⟨_, hvX', rfl⟩⟩
    cov_edge := fun x y hxy => by
      have hboth : (x ∈ VL ∧ y ∈ VL) ∨ (x ∈ VR ∧ y ∈ VR) := by
        rcases hV_cov x with hxL | hxR <;> rcases hV_cov y with hyL | hyR
        · exact Or.inl ⟨hxL, hyL⟩
        · by_cases hxC : x ∈ C
          · exact Or.inr ⟨Finset.mem_union_left _ hxC, hyR⟩
          · by_cases hyC : y ∈ C
            · exact Or.inl ⟨hxL, Finset.mem_union_left _ hyC⟩
            · exfalso
              rcases Finset.mem_biUnion.mp ((Finset.mem_union.mp hxL).resolve_left hxC) with ⟨EL, hEL, hxEL⟩
              rcases Finset.mem_biUnion.mp ((Finset.mem_union.mp hyR).resolve_left hyC) with ⟨ER, hER, hyER⟩
              have hEL' := Finset.mem_filter.mp hEL
              have hER' := Finset.mem_filter.mp hER
              have hne : EL ≠ ER := by
                intro heq; subst heq
                have h1 := hEL'.2.choose_spec; have h2 := hER'.2.choose_spec
                rw [h1] at h2; cases h2
              exact (compFinsets_disjoint_and_noedge K C hEL'.1 hER'.1 hne).2 x hxEL y hyER hxy
        · by_cases hyC : y ∈ C
          · exact Or.inr ⟨hxR, Finset.mem_union_left _ hyC⟩
          · by_cases hxC : x ∈ C
            · exact Or.inl ⟨Finset.mem_union_left _ hxC, hyL⟩
            · exfalso
              rcases Finset.mem_biUnion.mp ((Finset.mem_union.mp hxR).resolve_left hxC) with ⟨ER, hER, hxER⟩
              rcases Finset.mem_biUnion.mp ((Finset.mem_union.mp hyL).resolve_left hyC) with ⟨EL, hEL, hyEL⟩
              have hEL' := Finset.mem_filter.mp hEL
              have hER' := Finset.mem_filter.mp hER
              have hne : ER ≠ EL := by
                intro heq; subst heq
                have h1 := hEL'.2.choose_spec; have h2 := hER'.2.choose_spec
                rw [h1] at h2; cases h2
              exact (compFinsets_disjoint_and_noedge K C hER'.1 hEL'.1 hne).2 x hxER y hyEL hxy
        · exact Or.inr ⟨hxR, hyR⟩
      rcases hboth with ⟨hxL, hyL⟩ | ⟨hxR, hyR⟩
      · obtain ⟨X', hX'mem, hxX', hyX'⟩ := cpL.cov_edge ⟨x, hxL⟩ ⟨y, hyL⟩ hxy
        exact ⟨X'.image Subtype.val, List.mem_append_left _ (List.mem_map.mpr ⟨X', hX'mem, rfl⟩),
          Finset.mem_image.mpr ⟨_, hxX', rfl⟩, Finset.mem_image.mpr ⟨_, hyX', rfl⟩⟩
      · obtain ⟨X', hX'mem, hxX', hyX'⟩ := cpR.cov_edge ⟨x, hxR⟩ ⟨y, hyR⟩ hxy
        exact ⟨X'.image Subtype.val, List.mem_append_right _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨X', hX'mem, rfl⟩)),
          Finset.mem_image.mpr ⟨_, hxX', rfl⟩, Finset.mem_image.mpr ⟨_, hyX', rfl⟩⟩
    consec := fun v i j k hi hj hk hij hjk hvi hvk => by
      have hLlen : Ltot.length = P.length + Q.reverse.length := by simp [Ltot]
      by_cases hkP : k < P.length
      · rw [List.getElem_append_left (by omega)] at hvi
        rw [List.getElem_append_left hkP] at hvk
        rw [List.getElem_append_left (by omega)]
        exact hP_consec v i j k (by omega) (by omega) hkP hij hjk hvi hvk
      · rw [List.getElem_append_right (by omega)] at hvk
        by_cases hiP : i < P.length
        · rw [List.getElem_append_left hiP] at hvi
          have hvC : v ∈ C := hVL_VR_inter v (hP_sub _ (List.getElem_mem _) hvi)
            (hQ_sub _ (List.mem_reverse.mp (List.getElem_mem _)) hvk)
          by_cases hjP : j < P.length
          · rw [List.getElem_append_left hjP]
            exact hP_consec v i j (P.length - 1) hiP hjP (by omega) hij (by omega)
              hvi (hP_end.symm ▸ hvC)
          · rw [List.getElem_append_right (by omega)]
            exact hQrev_consec v 0 (j - P.length) (k - P.length)
              (by simp [List.length_pos_iff.mpr hQ_ne]) (by omega) (by omega)
              (Nat.zero_le _) (by omega) (hQrev_head.symm ▸ hvC) hvk
        · rw [List.getElem_append_right (by omega)] at hvi
          rw [List.getElem_append_right (by omega)]
          exact hQrev_consec v (i - P.length) (j - P.length) (k - P.length)
            (by omega) (by omega) (by omega) (by omega) (by omega) hvi hvk
    univ_in_all := fun u hu X hX => by
      have huC : u ∈ C := by
        by_contra hu_notC
        obtain ⟨c, hcC, hnuc⟩ := hC_max u hu_notC
        exact hnuc (hu c (fun h => hu_notC (h ▸ hcC)))
      simp only [Ltot, List.mem_append, List.mem_reverse] at hX
      rcases hX with hXP | hXQ
      · rcases List.mem_map.mp hXP with ⟨X', hX'mem, rfl⟩
        have huVL : u ∈ VL := Finset.mem_union_left _ huC
        exact Finset.mem_image.mpr ⟨⟨u, huVL⟩,
          cpL.univ_in_all ⟨u, huVL⟩ (fun x hxu => hu x.1 (fun h => hxu (Subtype.ext h))) X' hX'mem, rfl⟩
      · rcases List.mem_map.mp hXQ with ⟨X', hX'mem, rfl⟩
        have huVR : u ∈ VR := Finset.mem_union_left _ huC
        exact Finset.mem_image.mpr ⟨⟨u, huVR⟩,
          cpR.univ_in_all ⟨u, huVR⟩ (fun x hxu => hu x.1 (fun h => hxu (Subtype.ext h))) X' hX'mem, rfl⟩
  }

/- ### Section 5: Lekkerkerker-Boland Theorem 2 (Minimal Chordal AT Classification) -/

private def IsT2Like {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  n = 7 ∧ ∃ c : Fin n, H.degree c = 3 ∧ (∀ v : Fin n, v ≠ c → H.degree v < 3) ∧
    ∀ u : ({c}ᶜ : Set (Fin n)), (H.induce ({c}ᶜ : Set (Fin n))).degree u = 1

private def IsUmbrellaLike {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  n = 7 ∧ ∃ (p : Fin 5 → Fin n) (x y : Fin n),
    Function.Injective p ∧ (∀ i, x ≠ p i) ∧ (∀ i, y ≠ p i) ∧ x ≠ y ∧
    (∀ v : Fin n, (∃ i, v = p i) ∨ v = x ∨ v = y) ∧
    (∀ i j : Fin 5, H.Adj (p i) (p j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∧
    (∀ i : Fin 5, H.Adj x (p i)) ∧
    ¬ H.Adj x y ∧
    (∀ i : Fin 5, H.Adj y (p i) ↔ i.1 = 2)

private def IsNetLike {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∃ (r : ℕ) (p : Fin (r + 1) → Fin n) (c d : Fin n),
    3 ≤ r ∧ n = r + 3 ∧
    Function.Injective p ∧ (∀ i, c ≠ p i) ∧ (∀ i, d ≠ p i) ∧ c ≠ d ∧
    (∀ v : Fin n, (∃ i, v = p i) ∨ v = c ∨ v = d) ∧
    (∀ i j : Fin (r + 1), H.Adj (p i) (p j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∧
    (∀ i : Fin (r + 1), H.Adj c (p i) ↔ 1 ≤ i.1 ∧ i.1 ≤ r - 1) ∧
    H.Adj c d ∧ (∀ i : Fin (r + 1), ¬ H.Adj d (p i))

private def IsTentLike {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ∃ (r : ℕ) (p : Fin (r + 1) → Fin n) (x y c : Fin n),
    2 ≤ r ∧ n = r + 4 ∧
    Function.Injective p ∧ (∀ i, x ≠ p i) ∧ (∀ i, y ≠ p i) ∧ (∀ i, c ≠ p i) ∧
    x ≠ y ∧ x ≠ c ∧ y ≠ c ∧
    (∀ v : Fin n, (∃ i, v = p i) ∨ v = x ∨ v = y ∨ v = c) ∧
    (∀ i j : Fin (r + 1), H.Adj (p i) (p j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∧
    (∀ i : Fin (r + 1), H.Adj x (p i) ↔ i.1 ≤ r - 1) ∧
    (∀ i : Fin (r + 1), H.Adj y (p i) ↔ 1 ≤ i.1) ∧
    H.Adj x y ∧ H.Adj c x ∧ H.Adj c y ∧
    (∀ i : Fin (r + 1), ¬ H.Adj c (p i))

/-- Build a walk along a path p from index i to index j (for i <= j) with exact support {p t | i <= t <= j}. -/
private lemma walk_of_path_le {V : Type*} {K : SimpleGraph V} {r : ℕ}
    (p : Fin (r + 1) → V)
    (hadj : ∀ i : Fin r, K.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩)) :
    ∀ (i j : ℕ) (hi : i ≤ j) (hj : j ≤ r),
      ∃ w : K.Walk (p ⟨i, by omega⟩) (p ⟨j, by omega⟩),
        w.length = j - i ∧
        ∀ u ∈ w.support, ∃ k : Fin (r + 1), i ≤ k.1 ∧ k.1 ≤ j ∧ u = p k := by
  intro i j hi hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction d generalizing i with
  | zero =>
    refine ⟨.nil, by simp, fun u hu => ?_⟩
    simp at hu
    exact ⟨⟨i, by omega⟩, le_refl i, le_refl i, hu⟩
  | succ d ih =>
    obtain ⟨w', hwlen, hwsup⟩ := ih (i + 1) (by omega) (by omega)
    have hstep : K.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩) := hadj ⟨i, by omega⟩
    let w'c : K.Walk (p ⟨i + 1, by omega⟩) (p ⟨i + (d + 1), by omega⟩) :=
      w'.copy rfl (congrArg p (Fin.ext (by dsimp only; omega)))
    let w : K.Walk (p ⟨i, by omega⟩) (p ⟨i + (d + 1), by omega⟩) :=
      SimpleGraph.Walk.cons hstep w'c
    refine ⟨w, ?_, fun u hu => ?_⟩
    · simp only [w, w'c, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy, hwlen]
      omega
    · simp only [w, w'c, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy, List.mem_cons] at hu
      rcases hu with rfl | hu'
      · exact ⟨⟨i, by omega⟩, le_refl i, by omega, rfl⟩
      · obtain ⟨k, hk1, hk2, rfl⟩ := hwsup u hu'
        exact ⟨k, by omega, by omega, rfl⟩

/-- Minimality lemma: if every H - v is AT-free, then any 3 AT-walks cover all vertices of H. -/
private lemma minimal_AT_cover {V : Type*} {H : SimpleGraph V}
    (hmin : ∀ v : V, ATFree (H.induce ({v}ᶜ : Set V)))
    {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hnab : ¬ H.Adj a b) (hnbc : ¬ H.Adj b c) (hnca : ¬ H.Adj c a)
    (wab : H.Walk a b) (hwab : AvoidsClosedNbhd H c wab)
    (wbc : H.Walk b c) (hwbc : AvoidsClosedNbhd H a wbc)
    (wca : H.Walk c a) (hwca : AvoidsClosedNbhd H b wca) :
    ∀ v : V, v ∈ wab.support ∨ v ∈ wbc.support ∨ v ∈ wca.support := by
  intro v
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hv1, hv2, hv3⟩
  have hva : a ≠ v := fun h => hv1 (h ▸ SimpleGraph.Walk.start_mem_support wab)
  have hvb : b ≠ v := fun h => hv1 (h ▸ SimpleGraph.Walk.end_mem_support wab)
  have hvc : c ≠ v := fun h => hv2 (h ▸ SimpleGraph.Walk.end_mem_support wbc)
  apply hmin v ⟨a, hva⟩ ⟨b, hvb⟩ ⟨c, hvc⟩
  refine ⟨fun h => hab (congrArg Subtype.val h),
    fun h => hbc (congrArg Subtype.val h),
    fun h => hca (congrArg Subtype.val h),
    hnab, hnbc, hnca, ?_, ?_, ?_⟩
  · refine ⟨wab.induce ({v}ᶜ : Set V) (fun u hu h => hv1 (h ▸ hu)), fun u hu => ?_⟩
    have hu' : u.1 ∈ wab.support := mem_support_of_induce (S := ({v}ᶜ : Set V)) wab (fun u hu h => hv1 (h ▸ hu)) hu
    exact ⟨fun h => (hwab u.1 hu').1 (congrArg Subtype.val h), (hwab u.1 hu').2⟩
  · refine ⟨wbc.induce ({v}ᶜ : Set V) (fun u hu h => hv2 (h ▸ hu)), fun u hu => ?_⟩
    have hu' : u.1 ∈ wbc.support := mem_support_of_induce (S := ({v}ᶜ : Set V)) wbc (fun u hu h => hv2 (h ▸ hu)) hu
    exact ⟨fun h => (hwbc u.1 hu').1 (congrArg Subtype.val h), (hwbc u.1 hu').2⟩
  · refine ⟨wca.induce ({v}ᶜ : Set V) (fun u hu h => hv3 (h ▸ hu)), fun u hu => ?_⟩
    have hu' : u.1 ∈ wca.support := mem_support_of_induce (S := ({v}ᶜ : Set V)) wca (fun u hu h => hv3 (h ▸ hu)) hu
    exact ⟨fun h => (hwca u.1 hu').1 (congrArg Subtype.val h), (hwca u.1 hu').2⟩

/-- Helper: build a shortest walk avoiding N[z] between x and y (given one exists). -/
private lemma exists_shortest_avoid_walk {V : Type*} {H : SimpleGraph V}
    {x y z : V} (hex : ∃ w : H.Walk x y, AvoidsClosedNbhd H z w) :
    ∃ w : H.Walk x y, AvoidsClosedNbhd H z w ∧
      ∀ w' : H.Walk x y, AvoidsClosedNbhd H z w' → w.length ≤ w'.length := by
  classical
  have hne : ∃ n : ℕ, ∃ w : H.Walk x y, AvoidsClosedNbhd H z w ∧ w.length = n := by
    rcases hex with ⟨w, hw⟩; exact ⟨w.length, w, hw, rfl⟩
  obtain ⟨w, hw, hlen⟩ := Nat.find_spec hne
  exact ⟨w, hw, fun w' hw' => by rw [hlen]; exact Nat.find_min' hne ⟨w', hw', rfl⟩⟩

/-- Shortest walk avoiding N[z] is an induced path in H. -/
private lemma shortest_avoid_isInducedPath {V : Type*} {H : SimpleGraph V}
    {x y z : V} (w : H.Walk x y) (hw : AvoidsClosedNbhd H z w)
    (hmin : ∀ w' : H.Walk x y, AvoidsClosedNbhd H z w' → w.length ≤ w'.length) :
    IsInducedPath H w.length (fun i : Fin (w.length + 1) => w.getVert i.1) := by
  let S : Set V := {u : V | u ≠ z ∧ ¬ H.Adj u z}
  have hwS : ∀ u ∈ w.support, u ∈ S := hw
  let wS : (H.induce S).Walk ⟨x, hwS x (SimpleGraph.Walk.start_mem_support w)⟩
      ⟨y, hwS y (SimpleGraph.Walk.end_mem_support w)⟩ := w.induce S hwS
  have hlen : wS.length = w.length := by
    rw [← SimpleGraph.Walk.length_map (SimpleGraph.Embedding.induce S).toHom wS]
    exact congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.map_induce (s := S) w hwS)
  have hwS_min : ∀ w' : (H.induce S).Walk ⟨x, hwS x (SimpleGraph.Walk.start_mem_support w)⟩
      ⟨y, hwS y (SimpleGraph.Walk.end_mem_support w)⟩, wS.length ≤ w'.length := by
    intro w'
    let w'' : H.Walk x y := w'.map (SimpleGraph.Embedding.induce S).toHom
    have hw'' : AvoidsClosedNbhd H z w'' := by
      intro u hu
      rcases mem_support_map_induce_val w' hu with ⟨v, _, rfl⟩
      exact v.2
    have h2 : w''.length = w'.length := SimpleGraph.Walk.length_map _ _
    rw [hlen, ← h2]
    exact hmin w'' hw''
  have hind := shortest_walk_isInducedPath wS hwS_min
  have hget : ∀ i : Fin (w.length + 1),
      (wS.getVert i.1).1 = w.getVert i.1 := by
    intro i
    have hmap := SimpleGraph.Walk.map_induce (s := S) w hwS
    have hgv := SimpleGraph.Walk.getVert_map (SimpleGraph.Embedding.induce S).toHom wS i.1
    change (wS.map (SimpleGraph.Embedding.induce S).toHom).getVert i.1 = (wS.getVert i.1).1 at hgv
    rw [hmap] at hgv
    exact hgv.symm
  refine ⟨fun i j hij => ?_, fun i j => ?_⟩
  · have := hind.1 (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩)
      (Subtype.ext (by rw [hget i, hget j]; exact hij))
    exact Fin.ext (congrArg (Fin.val : Fin (wS.length + 1) → ℕ) this)
  · have h := hind.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    change H.Adj (wS.getVert i.1).1 (wS.getVert j.1).1 ↔ _ at h
    rw [hget i, hget j] at h
    exact h

/-- Extend an induced path mid (length m) by prepending u0 (adj only to mid 0) and
    appending u1 (adj only to mid m) to get an injective path of length m + 2 whose only
    possible chord is between endpoints 0 and m + 2. -/
private lemma extend_induced_path_both_ends {V : Type*} {H : SimpleGraph V}
    {m : ℕ} (mid : Fin (m + 1) → V) (hmid : IsInducedPath H m mid)
    (u0 u1 : V) (h01 : u0 ≠ u1)
    (hu0_mid : ∀ k : Fin (m + 1), u0 ≠ mid k)
    (hu1_mid : ∀ k : Fin (m + 1), u1 ≠ mid k)
    (hu0_adj : ∀ k : Fin (m + 1), H.Adj u0 (mid k) ↔ k.1 = 0)
    (hu1_adj : ∀ k : Fin (m + 1), H.Adj u1 (mid k) ↔ k.1 = m) :
    let q : Fin (m + 3) → V := fun i =>
      if h0 : i.1 = 0 then u0
      else if hlast : i.1 = m + 2 then u1
      else mid ⟨i.1 - 1, by omega⟩
    Function.Injective q ∧
    ∀ i j : Fin (m + 3), ¬ ((i.1 = 0 ∧ j.1 = m + 2) ∨ (j.1 = 0 ∧ i.1 = m + 2)) →
      (H.Adj (q i) (q j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
  intro q
  refine ⟨fun i j hij => ?_, fun i j hnot => ?_⟩
  · by_cases hi0 : i.1 = 0
    · simp only [q, hi0, ↓reduceDIte] at hij
      by_cases hj0 : j.1 = 0
      · exact Fin.ext (by omega)
      · by_cases hja : j.1 = m + 2
        · simp only [hja, ↓reduceDIte] at hij; exact (h01 hij).elim
        · simp only [hj0, hja, ↓reduceDIte] at hij; exact (hu0_mid _ hij).elim
    · by_cases hia : i.1 = m + 2
      · simp only [q, hia, ↓reduceDIte] at hij
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ↓reduceDIte] at hij; exact (h01 hij.symm).elim
        · by_cases hja : j.1 = m + 2
          · exact Fin.ext (by omega)
          · simp only [hj0, hja, ↓reduceDIte] at hij; exact (hu1_mid _ hij).elim
      · simp only [q, hi0, hia, ↓reduceDIte] at hij
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ↓reduceDIte] at hij; exact (hu0_mid _ hij.symm).elim
        · by_cases hja : j.1 = m + 2
          · simp only [hja, ↓reduceDIte] at hij; exact (hu1_mid _ hij.symm).elim
          · simp only [hj0, hja, ↓reduceDIte] at hij
            have h1 := congrArg Fin.val (hmid.1 hij)
            dsimp only at h1; exact Fin.ext (by omega)
  · by_cases hi0 : i.1 = 0
    · by_cases hj0 : j.1 = 0
      · simp only [q, hi0, hj0, ↓reduceDIte, H.loopless.irrefl, false_iff]; omega
      · by_cases hja : j.1 = m + 2
        · exact (hnot (Or.inl ⟨hi0, hja⟩)).elim
        · simp only [q, hi0, hj0, hja, ↓reduceDIte, hu0_adj]; omega
    · by_cases hia : i.1 = m + 2
      · by_cases hj0 : j.1 = 0
        · exact (hnot (Or.inr ⟨hj0, hia⟩)).elim
        · by_cases hja : j.1 = m + 2
          · simp only [q, hia, hja, ↓reduceDIte, H.loopless.irrefl, false_iff]; omega
          · have := j.isLt; simp only [q, hia, hj0, hja, show (m + 2 : ℕ) ≠ 0 by omega, ↓reduceDIte, hu1_adj]; omega
      · by_cases hj0 : j.1 = 0
        · simp only [q, hi0, hia, hj0, ↓reduceDIte]
          rw [H.adj_comm, hu0_adj]; dsimp only; omega
        · by_cases hja : j.1 = m + 2
          · simp only [q, hi0, hia, hja, show (m + 2 : ℕ) ≠ 0 by omega, ↓reduceDIte]
            rw [H.adj_comm, hu1_adj]; dsimp only; omega
          · simp only [q, hi0, hia, hj0, hja, ↓reduceDIte, hmid.2]; omega

/-- Two external vertices x, y adjacent to c (c non-adjacent to P) and to P must be adjacent
    with overlapping neighbor intervals on P (in a chordal graph). -/
private lemma chordal_pair_nbhd_on_path {V : Type*} {H : SimpleGraph V}
    (hch : IsChordal H) {r : ℕ} (p : Fin (r + 1) → V) (hp : IsInducedPath H r p)
    (c x y : V) (hxy : x ≠ y)
    (hcP : ∀ i, c ≠ p i ∧ ¬ H.Adj c (p i))
    (hxP : ∀ i, x ≠ p i) (hyP : ∀ i, y ≠ p i)
    (hcx : H.Adj c x) (hcy : H.Adj c y)
    (Rx Ly : Fin (r + 1))
    (hxRx : H.Adj x (p Rx)) (hyLy : H.Adj y (p Ly))
    (hx_max : ∀ i : Fin (r + 1), H.Adj x (p i) → i.1 ≤ Rx.1)
    (hy_min : ∀ i : Fin (r + 1), H.Adj y (p i) → Ly.1 ≤ i.1) :
    H.Adj x y ∧ Ly.1 ≤ Rx.1 := by
  classical
  have hsub_ind : ∀ (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ r),
      IsInducedPath H (hi - lo) (fun k : Fin (hi - lo + 1) => p ⟨lo + k.1, by omega⟩) := by
    intro lo hi hlo hhi
    refine ⟨fun i j hij => ?_, fun i j => ?_⟩
    · have h1 := congrArg Fin.val (hp.1 hij); dsimp only at h1; exact Fin.ext (by omega)
    · rw [hp.2]; dsimp only; omega
  -- Helper: given u0, u1 adjacent to c with R0 < L1 (max nbhd of u0 < min nbhd of u1),
  -- build the path (u0, p R0, ..., p L1, u1) and get contradiction with chordality!
  have hgap_kill : ∀ (u0 u1 : V) (h01 : u0 ≠ u1) (h01_nadj : ¬ H.Adj u0 u1)
      (hu0P : ∀ i, u0 ≠ p i) (hu1P : ∀ i, u1 ≠ p i)
      (hcu0 : H.Adj c u0) (hcu1 : H.Adj c u1)
      (R0 L1 : Fin (r + 1)) (hR0L1 : R0.1 < L1.1)
      (hu0R : H.Adj u0 (p R0)) (hu1L : H.Adj u1 (p L1))
      (hu0_max : ∀ i : Fin (r + 1), H.Adj u0 (p i) → i.1 ≤ R0.1)
      (hu1_min : ∀ i : Fin (r + 1), H.Adj u1 (p i) → L1.1 ≤ i.1), False := by
    intro u0 u1 h01 h01_nadj hu0P hu1P hcu0 hcu1 R0 L1 hR0L1 hu0R hu1L hu0_max hu1_min
    have h10_nadj : ¬ H.Adj u1 u0 := fun h => h01_nadj h.symm
    let m := L1.1 - R0.1
    let mid : Fin (m + 1) → V := fun k => p ⟨R0.1 + k.1, by omega⟩
    have hmid : IsInducedPath H m mid := hsub_ind R0.1 L1.1 (by omega) (by omega)
    have hext := extend_induced_path_both_ends mid hmid u0 u1 h01
      (fun k => hu0P _) (fun k => hu1P _)
      (fun k => ⟨fun h => by have := hu0_max _ h; dsimp only at this; omega,
        fun hk => by dsimp only [mid]; rw [show (⟨R0.1 + k.1, by omega⟩ : Fin (r + 1)) = R0 from Fin.ext (by dsimp only; omega)]; exact hu0R⟩)
      (fun k => ⟨fun h => by have := hu1_min _ h; dsimp only at this; omega,
        fun hk => by dsimp only [mid]; rw [show (⟨R0.1 + k.1, by omega⟩ : Fin (r + 1)) = L1 from Fin.ext (by dsimp only; omega)]; exact hu1L⟩)
    let q1 : Fin (m + 3) → V := fun i =>
      if h0 : i.1 = 0 then u0
      else if hlast : i.1 = m + 2 then u1
      else mid ⟨i.1 - 1, by omega⟩
    have hq1 : IsInducedPath H (m + 2) q1 := by
      refine ⟨hext.1, fun i j => ?_⟩
      by_cases h0a : (i.1 = 0 ∧ j.1 = m + 2) ∨ (j.1 = 0 ∧ i.1 = m + 2)
      · rcases h0a with ⟨hi0, hja⟩ | ⟨hj0, hia⟩
        · simp only [q1, hi0, hja, show (m + 2 : ℕ) ≠ 0 by omega, ↓reduceDIte, h01_nadj, false_iff]; omega
        · simp only [q1, hj0, hia, show (m + 2 : ℕ) ≠ 0 by omega, ↓reduceDIte, h10_nadj, false_iff]; omega
      · exact hext.2 i j h0a
    let q2 : Fin 3 → V := ![u0, c, u1]
    have hq2 : IsInducedPath H 2 q2 := by
      refine ⟨fun i j hij => ?_, fun i j => ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [q2] at hij ⊢
        · exact (H.ne_of_adj hcu0.symm hij).elim
        · exact (h01 hij).elim
        · exact (H.ne_of_adj hcu0 hij).elim
        · exact (H.ne_of_adj hcu1 hij).elim
        · exact (h01 hij.symm).elim
        · exact (H.ne_of_adj hcu1.symm hij).elim
      · fin_cases i <;> fin_cases j <;> simp [q2, hcu0, hcu0.symm, hcu1, hcu1.symm,
          h01_nadj, h10_nadj]
    exact hch (m + 2 + 2) _ (inducedCycle_of_two_paths (by omega) (by omega) q1 q2 hq1 hq2
      (by simp [q1, q2]) (by simp [q1, q2])
      (fun i j hi0 hia hj0 hjb => by
        have hj1 : j = 1 := Fin.ext (show j.1 = 1 by omega)
        subst hj1
        simp only [q1, q2, show i.1 ≠ 0 by omega, show i.1 ≠ m + 2 by omega, ↓reduceDIte,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        exact (hcP _).1.symm)
      (fun i j hi0 hia hj0 hjb => by
        have hj1 : j = 1 := Fin.ext (show j.1 = 1 by omega)
        subst hj1
        simp only [q1, q2, show i.1 ≠ 0 by omega, show i.1 ≠ m + 2 by omega, ↓reduceDIte,
          Matrix.cons_val_one, Matrix.cons_val_zero]
        exact fun h => (hcP _).2 h.symm))
  have hxy_adj : H.Adj x y := by
    by_contra hnxy
    have hnyx : ¬ H.Adj y x := fun h => hnxy h.symm
    by_cases hle : Rx.1 < Ly.1
    · exact hgap_kill x y hxy hnxy hxP hyP hcx hcy Rx Ly hle hxRx hyLy hx_max hy_min
    · let Sx := Finset.univ.filter (fun i : Fin (r + 1) => H.Adj x (p i))
      let Sy := Finset.univ.filter (fun i : Fin (r + 1) => H.Adj y (p i))
      obtain ⟨Lx, hLxmem, hLxmin⟩ := Finset.exists_min_image Sx Fin.val ⟨Rx, by simp [Sx, hxRx]⟩
      obtain ⟨Ry, hRymem, hRymax⟩ := Finset.exists_max_image Sy Fin.val ⟨Ly, by simp [Sy, hyLy]⟩
      have hxLx : H.Adj x (p Lx) := (Finset.mem_filter.mp hLxmem).2
      have hyRy : H.Adj y (p Ry) := (Finset.mem_filter.mp hRymem).2
      have hC4 : ∀ m : Fin (r + 1), H.Adj x (p m) → H.Adj y (p m) → False := by
        intro m hxm hym
        let f : Fin 4 → V := ![x, p m, y, c]
        have hncm : ¬ H.Adj c (p m) := (hcP m).2
        have hnmc : ¬ H.Adj (p m) c := fun h => hncm h.symm
        have hinj : Function.Injective f := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
          · exact (hxP m hij).elim
          · exact (hxy hij).elim
          · exact (H.ne_of_adj hcx.symm hij).elim
          · exact (hxP m hij.symm).elim
          · exact (hyP m hij.symm).elim
          · exact ((hcP m).1 hij.symm).elim
          · exact (hxy hij.symm).elim
          · exact (hyP m hij).elim
          · exact (H.ne_of_adj hcy.symm hij).elim
          · exact (H.ne_of_adj hcx hij).elim
          · exact ((hcP m).1 hij).elim
          · exact (H.ne_of_adj hcy hij).elim
        exact hch 4 f ⟨le_refl 4, hinj, fun i j => by
          fin_cases i <;> fin_cases j <;> simp [f, hxm, hxm.symm, hym, hym.symm,
            hcx, hcx.symm, hcy, hcy.symm, hnxy, hnyx, hncm, hnmc]⟩
      by_cases h1 : Lx.1 ≤ Ly.1
      · have hxLy : H.Adj x (p Ly) := by
          by_cases heq : Lx.1 = Ly.1
          · exact (Fin.ext heq) ▸ hxLx
          · by_cases heq2 : Ly.1 = Rx.1
            · exact (Fin.ext heq2) ▸ hxRx
            · exact chordal_adj_interval_on_path hch p hp x hxP (by omega) (by omega) hxLx hxRx
        exact hC4 Ly hxLy hyLy
      · by_cases h2 : Lx.1 ≤ Ry.1
        · have hyLx : H.Adj y (p Lx) := by
            by_cases heq : Lx.1 = Ry.1
            · exact (Fin.ext heq) ▸ hyRy
            · exact chordal_adj_interval_on_path hch p hp y hyP (by omega) (by omega) hyLy hyRy
          exact hC4 Lx hxLx hyLx
        · exact hgap_kill y x hxy.symm hnyx hyP hxP hcy hcx Ry Lx (by omega) hyRy hxLx
            (fun i hi => hRymax i (by simp [Sy, hi])) (fun i hi => hLxmin i (by simp [Sx, hi]))
  refine ⟨hxy_adj, ?_⟩
  by_contra hlt
  push Not at hlt
  let m := Ly.1 - Rx.1
  let mid : Fin (m + 1) → V := fun k => p ⟨Rx.1 + k.1, by omega⟩
  have hmid : IsInducedPath H m mid := hsub_ind Rx.1 Ly.1 (by omega) (by omega)
  have hext := extend_induced_path_both_ends mid hmid x y hxy
    (fun k => hxP _) (fun k => hyP _)
    (fun k => ⟨fun h => by have := hx_max _ h; dsimp only at this; omega,
      fun hk => by dsimp only [mid]; rw [show (⟨Rx.1 + k.1, by omega⟩ : Fin (r + 1)) = Rx from Fin.ext (by dsimp only; omega)]; exact hxRx⟩)
    (fun k => ⟨fun h => by have := hy_min _ h; dsimp only at this; omega,
      fun hk => by dsimp only [mid]; rw [show (⟨Rx.1 + k.1, by omega⟩ : Fin (r + 1)) = Ly from Fin.ext (by dsimp only; omega)]; exact hyLy⟩)
  let q : Fin (m + 3) → V := fun i =>
    if h0 : i.1 = 0 then x
    else if hlast : i.1 = m + 2 then y
    else mid ⟨i.1 - 1, by omega⟩
  exact hch (m + 3) q (inducedCycle_of_closed_path (by omega) q hext.1 hext.2
    (by simp [q, hxy_adj]))

/-- Core Structure Lemma: in a minimal chordal AT graph, for any AT (a, b, c) and shortest
    a-b path P in H - N[c], every shortest c-a path Qa (avoiding N[b]) and c-b path Qb (avoiding N[a])
    immediately enters N(P) at its first step (i.e., Qa.getVert 1 and Qb.getVert 1 both have neighbors in P). -/
private lemma minimal_AT_first_step_hits_P {n : ℕ} {H : SimpleGraph (Fin n)}
    (hch : IsChordal H) (hmin : ∀ v : Fin n, ATFree (H.induce ({v}ᶜ : Set (Fin n))))
    {a b c : Fin n}
    (hab : a ≠ b) (_hbc : b ≠ c) (_hca : c ≠ a)
    (hnab : ¬ H.Adj a b) (_hnbc : ¬ H.Adj b c) (_hnca : ¬ H.Adj c a)
    (P : H.Walk a b) (hP_av : AvoidsClosedNbhd H c P)
    (_hP_min : ∀ w : H.Walk a b, AvoidsClosedNbhd H c w → P.length ≤ w.length)
    (Qa : H.Walk c a) (hQa_av : AvoidsClosedNbhd H b Qa)
    (hQa_min : ∀ w : H.Walk c a, AvoidsClosedNbhd H b w → Qa.length ≤ w.length)
    (Qb : H.Walk c b) (hQb_av : AvoidsClosedNbhd H a Qb)
    (hQb_min : ∀ w : H.Walk c b, AvoidsClosedNbhd H a w → Qb.length ≤ w.length) :
    (∃ u ∈ P.support, H.Adj (Qa.getVert 1) u) ∧
    (∃ u ∈ P.support, H.Adj (Qb.getVert 1) u) := by
  classical
  -- Let Sc be the connected component of c in H - N[P]
  let NP : Finset (Fin n) := Finset.univ.filter (fun v => v ∈ P.support ∨ ∃ u ∈ P.support, H.Adj v u)
  have hc_notNP : c ∉ NP := by
    simp only [NP, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    exact ⟨fun hc => (hP_av c hc).1 rfl, fun ⟨u, hu, hcu⟩ => (hP_av u hu).2 hcu.symm⟩
  let Sc : Finset (Fin n) := Finset.univ.filter (fun v =>
    ∃ hv : v ∉ NP, (H.induce ((NP : Set (Fin n))ᶜ)).Reachable ⟨c, hc_notNP⟩ ⟨v, hv⟩)
  have hcSc : c ∈ Sc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_notNP, SimpleGraph.Reachable.refl _⟩
  have hSc_conn : (H.induce (Sc : Set (Fin n))).Connected := by
    have hne : Nonempty (Sc : Set (Fin n)) := ⟨⟨c, hcSc⟩⟩
    have hreach : ∀ x : (Sc : Set (Fin n)), (H.induce (Sc : Set (Fin n))).Reachable ⟨c, hcSc⟩ x := by
      intro ⟨x, hx⟩
      rcases (Finset.mem_filter.mp hx).2 with ⟨hxNP, hr⟩
      obtain ⟨w⟩ := hr
      exact ⟨(w.map (SimpleGraph.Embedding.induce ((NP : Set (Fin n))ᶜ)).toHom).induce (Sc : Set (Fin n))
        (fun z hz => by
          simp only [SimpleGraph.Walk.support_map, List.mem_map] at hz
          rcases hz with ⟨z', hz', rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z'.2, ⟨w.takeUntil z' hz'⟩⟩)⟩
    exact ⟨fun x y => (hreach x).symm.trans (hreach y)⟩
  have hSc_disjNP : ∀ s ∈ Sc, s ∉ NP := fun s hs => (Finset.mem_filter.mp hs).2.1
  have hSc_closed : ∀ s ∈ Sc, ∀ v : Fin n, H.Adj s v → v ∉ NP → v ∈ Sc := by
    intro s hs v hsv hvNP
    rcases (Finset.mem_filter.mp hs).2 with ⟨hsNP, hr⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvNP, hr.trans (SimpleGraph.Adj.reachable hsv)⟩
  -- For any walk Q from c to a vertex in P, find the first index where Q leaves Sc (it lies in N(P) \ P!)
  have hexit : ∀ {t : Fin n} (Q : H.Walk c t), t ∈ P.support →
      ∃ idx : ℕ, 1 ≤ idx ∧ idx ≤ Q.length ∧
        Q.getVert (idx - 1) ∈ Sc ∧ Q.getVert idx ∉ Sc ∧
        Q.getVert idx ∈ NP ∧ Q.getVert idx ∉ P.support ∧
        (∀ k : ℕ, k < idx → Q.getVert k ∈ Sc) := by
    intro t Q htP
    have ht_notSc : t ∉ Sc := fun h => hSc_disjNP t h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl htP⟩)
    have hex_out : ∃ k : ℕ, k ≤ Q.length ∧ Q.getVert k ∉ Sc :=
      ⟨Q.length, le_refl _, by rw [SimpleGraph.Walk.getVert_length]; exact ht_notSc⟩
    let idx := Nat.find hex_out
    have hspec : idx ≤ Q.length ∧ Q.getVert idx ∉ Sc := Nat.find_spec hex_out
    have hidx_pos : 1 ≤ idx := by
      by_contra h0
      have hi0 : idx = 0 := by omega
      have := hspec.2; rw [hi0, SimpleGraph.Walk.getVert_zero] at this
      exact this hcSc
    have hprev : Q.getVert (idx - 1) ∈ Sc := by
      by_contra hnot
      have := Nat.find_min' hex_out ⟨by omega, hnot⟩
      omega
    have hall_prev : ∀ k : ℕ, k < idx → Q.getVert k ∈ Sc := by
      intro k hk
      by_contra hnot
      have := Nat.find_min' hex_out ⟨by omega, hnot⟩
      omega
    have hadj : H.Adj (Q.getVert (idx - 1)) (Q.getVert idx) := by
      have := Q.adj_getVert_succ (show idx - 1 < Q.length by omega)
      rw [show idx - 1 + 1 = idx by omega] at this; exact this
    have hidx_NP : Q.getVert idx ∈ NP := by
      by_contra hnotNP
      exact hspec.2 (hSc_closed _ hprev _ hadj hnotNP)
    have hidx_notP : Q.getVert idx ∉ P.support := fun hP =>
      hSc_disjNP _ hprev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨_, hP, hadj⟩⟩)
    exact ⟨idx, hidx_pos, hspec.1, hprev, hspec.2, hidx_NP, hidx_notP, hall_prev⟩
  obtain ⟨ia, hia1, hia_le, hpa_Sc, hxa_notSc, hxa_NP, hxa_notP, hQa_prev⟩ :=
    hexit Qa (SimpleGraph.Walk.start_mem_support P)
  obtain ⟨ib, hib1, hib_le, hpb_Sc, hyb_notSc, hyb_NP, hyb_notP, hQb_prev⟩ :=
    hexit Qb (SimpleGraph.Walk.end_mem_support P)
  let x := Qa.getVert ia
  let y := Qb.getVert ib
  have hx_nbhdP : ∃ u ∈ P.support, H.Adj x u :=
    ((Finset.mem_filter.mp hxa_NP).2).resolve_left hxa_notP
  have hy_nbhdP : ∃ u ∈ P.support, H.Adj y u :=
    ((Finset.mem_filter.mp hyb_NP).2).resolve_left hyb_notP
  have hx_adj_Sc : ∃ s ∈ Sc, H.Adj s x := ⟨Qa.getVert (ia - 1), hpa_Sc, by
    have := Qa.adj_getVert_succ (show ia - 1 < Qa.length by omega)
    rw [show ia - 1 + 1 = ia by omega] at this; exact this⟩
  have hy_adj_Sc : ∃ s ∈ Sc, H.Adj s y := ⟨Qb.getVert (ib - 1), hpb_Sc, by
    have := Qb.adj_getVert_succ (show ib - 1 < Qb.length by omega)
    rw [show ib - 1 + 1 = ib by omega] at this; exact this⟩
  -- Take a shortest walk W in Sc from {s in Sc | s ~ x} to {s in Sc | s ~ y}
  have hex_W : ∃ len : ℕ, ∃ (sx sy : (Sc : Set (Fin n))) (W : (H.induce (Sc : Set (Fin n))).Walk sx sy),
      H.Adj sx.1 x ∧ H.Adj sy.1 y ∧ W.length = len := by
    rcases hx_adj_Sc with ⟨sx, hsx, hsxx⟩
    rcases hy_adj_Sc with ⟨sy, hsy, hsyy⟩
    obtain ⟨W⟩ := hSc_conn ⟨sx, hsx⟩ ⟨sy, hsy⟩
    exact ⟨W.length, ⟨sx, hsx⟩, ⟨sy, hsy⟩, W, hsxx, hsyy, rfl⟩
  let t := Nat.find hex_W
  obtain ⟨sx, sy, W, hsxx, hsyy, hWlen⟩ := Nat.find_spec hex_W
  have hWmin : ∀ (u v : (Sc : Set (Fin n))) (W' : (H.induce (Sc : Set (Fin n))).Walk u v),
      H.Adj u.1 x → H.Adj v.1 y → t ≤ W'.length :=
    fun u v W' hu hv => Nat.find_min' hex_W ⟨u, v, W', hu, hv, rfl⟩
  -- Claim: t = 0!
  have ht0 : t = 0 := by
    by_contra htpos
    have ht1 : 1 ≤ t := by omega
    have hxy_ne : x ≠ y := by
      intro heq
      have := hWmin sx sx .nil hsxx (by rw [← heq]; exact hsxx)
      simp at this; omega
    -- W is an induced path in Sc, no internal/end vertex (other than sx) ~ x, no vertex (other than sy) ~ y
    have hW_ind := shortest_walk_isInducedPath W (fun W' => by rw [hWlen]; exact hWmin sx sy W' hsxx hsyy)
    have hno_x : ∀ i : Fin (W.length + 1), 0 < i.1 → ¬ H.Adj (W.getVert i.1).1 x := by
      intro i hi0 hadj
      let W' := W.drop i.1
      have h1 := hWmin (W.getVert i.1) sy W' hadj hsyy
      have h2 : W'.length = W.length - i.1 := SimpleGraph.Walk.drop_length W i.1
      omega
    have hno_y : ∀ i : Fin (W.length + 1), i.1 < W.length → ¬ H.Adj (W.getVert i.1).1 y := by
      intro i hilt hadj
      let W' := W.take i.1
      have h1 := hWmin sx (W.getVert i.1) W' hsxx hadj
      have h2 : W'.length = min i.1 W.length := SimpleGraph.Walk.take_length W i.1
      omega
    -- Shortest path R from x to y in P ∪ {x, y}
    let Pxy : Set (Fin n) := {u : Fin n | u ∈ P.support ∨ u = x ∨ u = y}
    have hreach_xy : (H.induce Pxy).Reachable ⟨x, Or.inr (Or.inl rfl)⟩ ⟨y, Or.inr (Or.inr rfl)⟩ := by
      rcases hx_nbhdP with ⟨ux, hux, hxux⟩
      rcases hy_nbhdP with ⟨uy, huy, hyuy⟩
      let wP := (P.takeUntil ux hux).reverse.append (P.takeUntil uy huy)
      have hwP_in : ∀ u ∈ wP.support, u ∈ Pxy := by
        intro u hu
        left
        rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hu with h1 | h2
        · exact SimpleGraph.Walk.support_takeUntil_subset_support P hux (by simpa using h1)
        · exact SimpleGraph.Walk.support_takeUntil_subset_support P huy h2
      let wux_uy : (H.induce Pxy).Walk ⟨ux, Or.inl hux⟩ ⟨uy, Or.inl huy⟩ := wP.induce Pxy hwP_in
      exact ⟨SimpleGraph.Walk.cons (show (H.induce Pxy).Adj ⟨x, Or.inr (Or.inl rfl)⟩ ⟨ux, Or.inl hux⟩ from hxux)
        (wux_uy.append (SimpleGraph.Walk.cons (show (H.induce Pxy).Adj ⟨uy, Or.inl huy⟩ ⟨y, Or.inr (Or.inr rfl)⟩ from hyuy.symm) .nil))⟩
    obtain ⟨R, hRmin⟩ := exists_shortest_walk_in Pxy hreach_xy
    have hRind := shortest_walk_isInducedPath R hRmin
    -- Build path qW = (x, W[0], ..., W[t], y) of length t + 2 >= 3
    let midW : Fin (t + 1) → Fin n := fun k => (W.getVert k.1).1
    have hmidW : IsInducedPath H t midW := by
      refine ⟨fun i j hij => ?_, fun i j => ?_⟩
      · have h1 := hW_ind.1 (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) (Subtype.ext hij)
        exact Fin.ext (congrArg (Fin.val : Fin (W.length + 1) → ℕ) h1)
      · have h2 := hW_ind.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
        change H.Adj (W.getVert i.1).1 (W.getVert j.1).1 ↔ _ at h2
        exact h2
    have hextW := extend_induced_path_both_ends midW hmidW x y hxy_ne
      (fun k heq => hxa_notSc (by dsimp only [x] at heq; rw [heq]; exact (W.getVert k.1).2))
      (fun k heq => hyb_notSc (by dsimp only [y] at heq; rw [heq]; exact (W.getVert k.1).2))
      (fun k => ⟨fun h => by by_contra hne0; exact hno_x ⟨k.1, by omega⟩ (by dsimp only; omega) h.symm,
        fun hk0 => by dsimp only [midW]; rw [hk0, SimpleGraph.Walk.getVert_zero]; exact hsxx.symm⟩)
      (fun k => ⟨fun h => by by_contra hnet; exact hno_y ⟨k.1, by omega⟩ (by dsimp only; omega) h.symm,
        fun hkt => by
          dsimp only [midW]
          have hWlen' : W.length = t := hWlen
          rw [hkt, ← hWlen', SimpleGraph.Walk.getVert_length]
          exact hsyy.symm⟩)
    let qW : Fin (t + 3) → Fin n := fun i =>
      if h0 : i.1 = 0 then x
      else if hlast : i.1 = t + 2 then y
      else midW ⟨i.1 - 1, by omega⟩
    have hqW_in_Sc : ∀ i : Fin (t + 3), 0 < i.1 → i.1 < t + 2 → qW i ∈ Sc := by
      intro i hi0 hi2
      simp only [qW, show i.1 ≠ 0 by omega, show i.1 ≠ t + 2 by omega, ↓reduceDIte]
      exact (W.getVert (i.1 - 1)).2
    have hqW_inj : Function.Injective qW := hextW.1
    have hqW_path : ∀ i j : Fin (t + 3), ¬ ((i.1 = 0 ∧ j.1 = t + 2) ∨ (j.1 = 0 ∧ i.1 = t + 2)) →
        (H.Adj (qW i) (qW j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := hextW.2
    by_cases hxy_adj : H.Adj x y
    · exact hch (t + 3) qW (inducedCycle_of_closed_path (by omega) qW hqW_inj hqW_path
        (by simp [qW, hxy_adj]))
    · have hnyx_adj : ¬ H.Adj y x := fun h => hxy_adj h.symm
      have hRlen : 2 ≤ R.length := by
        by_contra hlt
        by_cases h0 : R.length = 0
        · exact hxy_ne (congrArg Subtype.val (SimpleGraph.Walk.eq_of_length_eq_zero h0))
        · have h1 : R.length = 1 := by omega
          have hadj : (H.induce Pxy).Adj (R.getVert 0) (R.getVert 1) := R.adj_getVert_succ (by omega)
          rw [SimpleGraph.Walk.getVert_zero, show (1 : ℕ) = R.length from h1.symm, SimpleGraph.Walk.getVert_length] at hadj
          exact hxy_adj hadj
      have hqW_ind : IsInducedPath H (t + 2) qW := by
        refine ⟨hqW_inj, fun i j => ?_⟩
        by_cases h0a : (i.1 = 0 ∧ j.1 = t + 2) ∨ (j.1 = 0 ∧ i.1 = t + 2)
        · rcases h0a with ⟨hi0, hj2⟩ | ⟨hj0, hi2⟩
          · simp only [qW, hi0, hj2, show (t + 2 : ℕ) ≠ 0 by omega, ↓reduceDIte, hxy_adj, false_iff]; omega
          · simp only [qW, hj0, hi2, show (t + 2 : ℕ) ≠ 0 by omega, ↓reduceDIte, hnyx_adj, false_iff]; omega
        · exact hqW_path i j h0a
      let qR : Fin (R.length + 1) → Fin n := fun j => (R.getVert j.1).1
      have hqR_ind : IsInducedPath H R.length qR :=
        ⟨fun i j hij => hRind.1 (Subtype.ext hij), hRind.2⟩
      have hqR_in_P : ∀ j : Fin (R.length + 1), 0 < j.1 → j.1 < R.length → qR j ∈ P.support := by
        intro j hj0 hjlen
        rcases (R.getVert j.1).2 with hP | hx | hy
        · exact hP
        · exfalso
          have := congrArg Fin.val (hRind.1 (a₁ := j) (a₂ := ⟨0, by omega⟩) (Subtype.ext (by simpa using hx)))
          dsimp only at this; omega
        · exfalso
          have := congrArg Fin.val (hRind.1 (a₁ := j) (a₂ := ⟨R.length, by omega⟩) (Subtype.ext (by simpa using hy)))
          dsimp only at this; omega
      exact hch (t + 2 + R.length) _ (inducedCycle_of_two_paths (by omega) hRlen qW qR hqW_ind hqR_ind
        (by simp [qW, qR]) (by simp [qW, qR])
        (fun i j hi0 hia hj0 hjb heq =>
          hSc_disjNP (qW i) (hqW_in_Sc i hi0 hia)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (heq ▸ hqR_in_P j hj0 hjb)⟩))
        (fun i j hi0 hia hj0 hjb hadj =>
          hSc_disjNP (qW i) (hqW_in_Sc i hi0 hia)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨qR j, hqR_in_P j hj0 hjb, hadj⟩⟩)))
  -- Since t = 0, w0 := sx.1 ∈ Sc is adjacent to BOTH x and y!
  have hsy_eq_sx : sy = sx := (SimpleGraph.Walk.eq_of_length_eq_zero (hWlen.trans ht0)).symm
  let w0 : Fin n := sx.1
  have hw0Sc : w0 ∈ Sc := sx.2
  have hw0x : H.Adj w0 x := hsxx
  have hw0y : H.Adj w0 y := by dsimp only [w0]; rw [← hsy_eq_sx]; exact hsyy
  have hw0_notNP : w0 ∉ NP := hSc_disjNP w0 hw0Sc
  -- Every vertex in P avoids N[w0] (since w0 ∉ NP)
  have hP_av_w0 : AvoidsClosedNbhd H w0 P := by
    intro u hu
    refine ⟨fun h => hw0_notNP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (h ▸ hu)⟩),
      fun hadj => hw0_notNP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨u, hu, hadj.symm⟩⟩)⟩
  -- Walk w0 - x - Qa.drop ia avoids N[b] and misses every vertex of Sc \ {w0}!
  let Qa_tail : H.Walk x a := Qa.drop ia
  let Wa_w0 : H.Walk w0 a := SimpleGraph.Walk.cons hw0x Qa_tail
  have hWa_av : AvoidsClosedNbhd H b Wa_w0 := by
    intro u hu
    simp only [Wa_w0, SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with hu_eq | hu'
    · rw [hu_eq]
      exact ⟨fun h => hw0_notNP (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Or.inl (by rw [h]; exact SimpleGraph.Walk.end_mem_support P)⟩),
        fun hadj => hw0_notNP (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Or.inr ⟨b, SimpleGraph.Walk.end_mem_support P, hadj⟩⟩)⟩
    · have hu_Qa : u ∈ Qa.support := by
        rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu' with ⟨k, rfl, _⟩
        rw [SimpleGraph.Walk.drop_getVert]
        exact Qa.getVert_mem_support _
      exact hQa_av u hu_Qa
  let Qb_tail : H.Walk y b := Qb.drop ib
  let Wb_w0 : H.Walk w0 b := SimpleGraph.Walk.cons hw0y Qb_tail
  have hWb_av : AvoidsClosedNbhd H a Wb_w0 := by
    intro u hu
    simp only [Wb_w0, SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with hu_eq | hu'
    · rw [hu_eq]
      exact ⟨fun h => hw0_notNP (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Or.inl (by rw [h]; exact SimpleGraph.Walk.start_mem_support P)⟩),
        fun hadj => hw0_notNP (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Or.inr ⟨a, SimpleGraph.Walk.start_mem_support P, hadj⟩⟩)⟩
    · have hu_Qb : u ∈ Qb.support := by
        rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu' with ⟨k, rfl, _⟩
        rw [SimpleGraph.Walk.drop_getVert]
        exact Qb.getVert_mem_support _
      exact hQb_av u hu_Qb
  -- Therefore {a, b, w0} is an AT, so by minimality c must lie in P ∪ Wa_w0 ∪ Wb_w0!
  have hw0_ne_a : w0 ≠ a := (hP_av_w0 a (SimpleGraph.Walk.start_mem_support P)).1.symm
  have hw0_ne_b : w0 ≠ b := (hP_av_w0 b (SimpleGraph.Walk.end_mem_support P)).1.symm
  have hnw0a : ¬ H.Adj w0 a := fun h => (hP_av_w0 a (SimpleGraph.Walk.start_mem_support P)).2 h.symm
  have hnw0b : ¬ H.Adj w0 b := fun h => (hP_av_w0 b (SimpleGraph.Walk.end_mem_support P)).2 h.symm
  have hc_cov := minimal_AT_cover hmin hab hw0_ne_b.symm hw0_ne_a hnab (fun h => hnw0b h.symm) hnw0a
    P hP_av_w0 Wb_w0.reverse (fun u hu => hWb_av u (by simpa using hu)) Wa_w0 hWa_av c
  -- c cannot be in P (since c ∉ NP), and c cannot be in Qa.drop ia or Qb.drop ib (since ia, ib >= 1 and Qa, Qb shortest!)
  have hc_not_Qatail : c ∉ Qa_tail.support := by
    intro hmem
    rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem with ⟨k, hk_eq, hk_le⟩
    rw [SimpleGraph.Walk.drop_getVert] at hk_eq
    have hind := shortest_avoid_isInducedPath Qa hQa_av hQa_min
    have hlen_tail : Qa_tail.length = Qa.length - ia := SimpleGraph.Walk.drop_length Qa ia
    have h1 := hind.1 (a₁ := ⟨ia + k, by omega⟩) (a₂ := ⟨0, by omega⟩)
      (by simp [hk_eq])
    have := congrArg Fin.val h1; dsimp only at this; omega
  have hc_not_Qbtail : c ∉ Qb_tail.support := by
    intro hmem
    rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem with ⟨k, hk_eq, hk_le⟩
    rw [SimpleGraph.Walk.drop_getVert] at hk_eq
    have hind := shortest_avoid_isInducedPath Qb hQb_av hQb_min
    have hlen_tail : Qb_tail.length = Qb.length - ib := SimpleGraph.Walk.drop_length Qb ib
    have h1 := hind.1 (a₁ := ⟨ib + k, by omega⟩) (a₂ := ⟨0, by omega⟩)
      (by simp [hk_eq])
    have := congrArg Fin.val h1; dsimp only at this; omega
  have hcw0 : c = w0 := by
    rcases hc_cov with hcP | hcWb | hcWa
    · exact (hc_notNP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hcP⟩)).elim
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hcWb
      simp only [Wb_w0, SimpleGraph.Walk.support_cons, List.mem_cons] at hcWb
      rcases hcWb with hc_eq | hc'
      · exact hc_eq
      · exact (hc_not_Qbtail hc').elim
    · simp only [Wa_w0, SimpleGraph.Walk.support_cons, List.mem_cons] at hcWa
      rcases hcWa with hc_eq | hc'
      · exact hc_eq
      · exact (hc_not_Qatail hc').elim
  -- Now c = w0 is adjacent to x = Qa.getVert ia and y = Qb.getVert ib!
  -- Since Qa and Qb are shortest induced paths, ia = 1 and ib = 1!
  have hia_eq1 : ia = 1 := by
    have hind := shortest_avoid_isInducedPath Qa hQa_av hQa_min
    have hcx : H.Adj (Qa.getVert 0) (Qa.getVert ia) := by
      rw [SimpleGraph.Walk.getVert_zero]; change H.Adj c x; rw [hcw0]; exact hw0x
    have hiff := (hind.2 ⟨0, by omega⟩ ⟨ia, by omega⟩).mp hcx
    dsimp only at hiff; omega
  have hib_eq1 : ib = 1 := by
    have hind := shortest_avoid_isInducedPath Qb hQb_av hQb_min
    have hcy : H.Adj (Qb.getVert 0) (Qb.getVert ib) := by
      rw [SimpleGraph.Walk.getVert_zero]; change H.Adj c y; rw [hcw0]; exact hw0y
    have hiff := (hind.2 ⟨0, by omega⟩ ⟨ib, by omega⟩).mp hcy
    dsimp only at hiff; omega
  exact ⟨hia_eq1 ▸ hx_nbhdP, hib_eq1 ▸ hy_nbhdP⟩

/-- The p1-Shortcut Lemma: if r >= 3, |Qb| <= r, and y = Qb[1] has N_P(y) = {p 1},
    then there exist walks W' (a -> b avoiding N[c]) and Qb (c -> b avoiding N[a])
    that BOTH miss p 2! -/
private lemma p1_shortcut_lemma {n : ℕ} {H : SimpleGraph (Fin n)}
    (hch : IsChordal H)
    {a b c : Fin n}
    (P : H.Walk a b) (hP_av : AvoidsClosedNbhd H c P)
    (hP_min : ∀ w : H.Walk a b, AvoidsClosedNbhd H c w → P.length ≤ w.length)
    (hr : 3 ≤ P.length)
    (Qb : H.Walk c b) (hQb_av : AvoidsClosedNbhd H a Qb)
    (hQb_min : ∀ w : H.Walk c b, AvoidsClosedNbhd H a w → Qb.length ≤ w.length)
    (hQb_le : Qb.length ≤ P.length)
    (hy_notP : Qb.getVert 1 ∉ P.support)
    (hy_only1 : ∀ i : Fin (P.length + 1), H.Adj (Qb.getVert 1) (P.getVert i.1) ↔ i.1 = 1) :
    (∃ W' : H.Walk a b, AvoidsClosedNbhd H c W' ∧ P.getVert 2 ∉ W'.support) ∧
    P.getVert 2 ∉ Qb.support := by
  classical
  let r := P.length
  have hr' : 3 ≤ r := hr
  let p : Fin (r + 1) → Fin n := fun i => P.getVert i.1
  have hp : IsInducedPath H r p := shortest_avoid_isInducedPath P hP_av hP_min
  have hQb_ind : IsInducedPath H Qb.length (fun i : Fin (Qb.length + 1) => Qb.getVert i.1) :=
    shortest_avoid_isInducedPath Qb hQb_av hQb_min
  have hQb_ge2 : 2 ≤ Qb.length := by
    by_contra hlt
    have hle1 : Qb.length ≤ 1 := by omega
    cases Qb with
    | nil => exact (hP_av b (SimpleGraph.Walk.end_mem_support P)).1 rfl
    | cons hadj tail =>
      cases tail with
      | nil => exact (hP_av b (SimpleGraph.Walk.end_mem_support P)).2 hadj.symm
      | cons _ _ => simp at hle1
  -- Find smallest j >= 2 in Qb such that Qb.getVert j has a neighbor in {p t | 2 <= t <= r}
  -- Note Qb.getVert Qb.length = b = p r, and Qb.getVert (Qb.length - 1) ~ b = p r!
  have hex_j : ∃ j : ℕ, 2 ≤ j ∧ j ≤ Qb.length ∧
      ∃ t : Fin (r + 1), 2 ≤ t.1 ∧ H.Adj (Qb.getVert j) (p t) := by
    have hadj_last : H.Adj (Qb.getVert (Qb.length - 1)) (p ⟨r, by omega⟩) := by
      have h1 := Qb.adj_getVert_succ (show Qb.length - 1 < Qb.length by omega)
      rw [show Qb.length - 1 + 1 = Qb.length by omega, SimpleGraph.Walk.getVert_length] at h1
      simpa [p, r] using h1
    have hge2 : 2 ≤ Qb.length - 1 := by
      by_contra hlt
      have heq1 : Qb.length - 1 = 1 := by omega
      rw [heq1] at hadj_last
      have := (hy_only1 ⟨r, by omega⟩).mp hadj_last
      dsimp only [r] at this; omega
    exact ⟨Qb.length - 1, hge2, by omega, ⟨r, by omega⟩, by dsimp only [r]; omega, hadj_last⟩
  let j := Nat.find hex_j
  obtain ⟨hj_ge2, hj_le, t0, ht0_ge2, hqjt0⟩ := Nat.find_spec hex_j
  have hj_min : ∀ m : ℕ, 2 ≤ m → m < j → ∀ t : Fin (r + 1), 2 ≤ t.1 → ¬ H.Adj (Qb.getVert m) (p t) := by
    intro m hm2 hmj t ht2 hadj
    have := Nat.find_min' hex_j ⟨hm2, by omega, t, ht2, hadj⟩
    omega
  -- Check that Qb.getVert m ∉ P.support for all 1 <= m <= j!
  have hq_notP : ∀ m : ℕ, 1 ≤ m → m ≤ j → Qb.getVert m ∉ P.support := by
    intro m hm1 hmj hmem
    rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem with ⟨i, hi_eq, hi_le⟩
    have hi_ge2 : 2 ≤ i := by
      by_contra hlt
      have h01 : i = 0 ∨ i = 1 := by omega
      rcases h01 with rfl | rfl
      · rw [SimpleGraph.Walk.getVert_zero] at hi_eq
        exact (hQb_av a (hi_eq ▸ Qb.getVert_mem_support m)).1 rfl
      · have hpa : H.Adj (P.getVert 1) a := by
          have := P.adj_getVert_succ (show 0 < P.length by omega)
          simpa using this.symm
        exact (hQb_av (P.getVert 1) (hi_eq ▸ Qb.getVert_mem_support m)).2 hpa
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt
      have : m = 1 := by omega
      rw [this] at hmem; exact hy_notP hmem
    have hprev_adj : H.Adj (Qb.getVert (m - 1)) (p ⟨i, by omega⟩) := by
      have := Qb.adj_getVert_succ (show m - 1 < Qb.length by omega)
      rw [show m - 1 + 1 = m by omega, ← hi_eq] at this
      exact this
    by_cases hm2 : m = 2
    · subst hm2
      have := (hy_only1 ⟨i, by omega⟩).mp hprev_adj
      dsimp only at this; omega
    · exact hj_min (m - 1) (by omega) (by omega) ⟨i, by omega⟩ hi_ge2 hprev_adj
  -- Pick smallest t >= 2 with H.Adj (Qb.getVert j) (p t)
  let Tset := Finset.univ.filter (fun t : Fin (r + 1) => 2 ≤ t.1 ∧ H.Adj (Qb.getVert j) (p t))
  obtain ⟨t, htmem, htmin⟩ := Finset.exists_min_image Tset Fin.val
    ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0_ge2, hqjt0⟩⟩
  obtain ⟨ht_ge2, hqjt⟩ := (Finset.mem_filter.mp htmem).2
  -- Pick largest k with 1 <= k < j and H.Adj (Qb.getVert k) (p 1)
  let Kset := (Finset.range j).filter (fun k => 1 ≤ k ∧ H.Adj (Qb.getVert k) (p ⟨1, by omega⟩))
  have h1K : 1 ∈ Kset := by
    simp only [Kset, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, le_refl 1, (hy_only1 ⟨1, by omega⟩).mpr rfl⟩
  obtain ⟨k, hkmem, hkmax⟩ := Finset.exists_max_image Kset id ⟨1, h1K⟩
  simp only [Kset, Finset.mem_filter, Finset.mem_range] at hkmem
  obtain ⟨hkj, hk1, hqkp1⟩ := hkmem
  -- Claim: H.Adj (Qb.getVert j) (p 1)!
  have hqjp1 : H.Adj (Qb.getVert j) (p ⟨1, by omega⟩) := by
    by_contra hnqjp1
    -- Path Q1 = (p 1, Qb[k], Qb[k+1], ..., Qb[j], p t) of length (j - k + 2) >= 3
    let m1 := j - k
    let a1 := m1 + 2
    have ha1_ge3 : 3 ≤ a1 := by omega
    let mid1 : Fin (m1 + 1) → Fin n := fun l => Qb.getVert (k + l.1)
    have hmid1 : IsInducedPath H m1 mid1 := by
      refine ⟨fun u v huv => ?_, fun u v => ?_⟩
      · have h1 := congrArg (Fin.val : Fin (Qb.length + 1) → ℕ)
          (hQb_ind.1 (a₁ := ⟨k + u.1, by omega⟩) (a₂ := ⟨k + v.1, by omega⟩) huv)
        dsimp only at h1; exact Fin.ext (by omega)
      · have h2 := hQb_ind.2 ⟨k + u.1, by omega⟩ ⟨k + v.1, by omega⟩
        dsimp only at h2; rw [h2]; omega
    have hext1 := extend_induced_path_both_ends mid1 hmid1 (p ⟨1, by omega⟩) (p t)
      (fun h => by have := congrArg Fin.val (hp.1 h); dsimp only at this; omega)
      (fun l heq => hq_notP (k + l.1) (by omega) (by omega) (by dsimp only [mid1] at heq; rw [← heq]; exact P.getVert_mem_support 1))
      (fun l heq => hq_notP (k + l.1) (by omega) (by omega) (by dsimp only [mid1] at heq; rw [← heq]; exact P.getVert_mem_support t.1))
      (fun l => ⟨fun hadj => by
          by_contra hl0
          by_cases hlj : k + l.1 = j
          · rw [show mid1 l = Qb.getVert j by dsimp only [mid1]; rw [hlj]] at hadj
            exact hnqjp1 hadj.symm
          · have hmem : k + l.1 ∈ Kset := by
              simp only [Kset, Finset.mem_filter, Finset.mem_range]
              exact ⟨by omega, by omega, hadj.symm⟩
            have := hkmax _ hmem; dsimp only [id] at this; omega,
        fun hl0 => by dsimp only [mid1]; rw [show k + l.1 = k by omega]; exact hqkp1.symm⟩)
      (fun l => ⟨fun hadj => by
          by_contra hlm
          by_cases hlk : k + l.1 = 1
          · rw [show mid1 l = Qb.getVert 1 by dsimp only [mid1]; rw [hlk]] at hadj
            have := (hy_only1 t).mp hadj.symm; omega
          · exact hj_min (k + l.1) (by omega) (by omega) t ht_ge2 hadj.symm,
        fun hlm => by dsimp only [mid1]; rw [show k + l.1 = j by omega]; exact hqjt.symm⟩)
    let q1 : Fin (m1 + 3) → Fin n := fun idx =>
      if h0 : idx.1 = 0 then p ⟨1, by omega⟩
      else if hlast : idx.1 = m1 + 2 then p t
      else mid1 ⟨idx.1 - 1, by omega⟩
    have hq1_inj : Function.Injective q1 := hext1.1
    have hq1_path : ∀ u v : Fin (m1 + 3), ¬ ((u.1 = 0 ∧ v.1 = m1 + 2) ∨ (v.1 = 0 ∧ u.1 = m1 + 2)) →
        (H.Adj (q1 u) (q1 v) ↔ u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) := hext1.2
    by_cases ht2 : t.1 = 2
    · have hclose : H.Adj (q1 ⟨0, by omega⟩) (q1 ⟨m1 + 2, by omega⟩) := by
        simp only [q1, ↓reduceDIte, show (m1 + 2 : ℕ) ≠ 0 by omega]
        exact (hp.2 _ _).mpr (Or.inl (by dsimp only; omega))
      exact hch (m1 + 3) q1 (inducedCycle_of_closed_path (by omega) q1 hq1_inj hq1_path hclose)
    · have ht_ge3 : 3 ≤ t.1 := by omega
      let b1 := t.1 - 1
      let q2 : Fin (b1 + 1) → Fin n := fun idx => p ⟨1 + idx.1, by omega⟩
      have hn1t : ¬ H.Adj (p ⟨1, by omega⟩) (p t) := by rw [hp.2]; dsimp only; omega
      have hnt1 : ¬ H.Adj (p t) (p ⟨1, by omega⟩) := fun h => hn1t h.symm
      have hq1_ind : IsInducedPath H (m1 + 2) q1 := by
        refine ⟨hq1_inj, fun u v => ?_⟩
        by_cases h0a : (u.1 = 0 ∧ v.1 = m1 + 2) ∨ (v.1 = 0 ∧ u.1 = m1 + 2)
        · rcases h0a with ⟨hu0, hva⟩ | ⟨hv0, hua⟩
          · simp only [q1, hu0, hva, show (m1 + 2 : ℕ) ≠ 0 by omega, ↓reduceDIte, hn1t, false_iff]; omega
          · simp only [q1, hv0, hua, show (m1 + 2 : ℕ) ≠ 0 by omega, ↓reduceDIte, hnt1, false_iff]; omega
        · exact hq1_path u v h0a
      have hq2_ind : IsInducedPath H b1 q2 := by
        refine ⟨fun u v huv => Fin.ext (by have := congrArg Fin.val (hp.1 huv); dsimp only at this; omega),
          fun u v => by rw [hp.2]; dsimp only; omega⟩
      exact hch (m1 + 2 + b1) _ (inducedCycle_of_two_paths (by omega) (by omega) q1 q2 hq1_ind hq2_ind
        (by simp [q1, q2])
        (by simp [q1, q2]; congr 1; exact Fin.ext (by dsimp only [b1]; omega))
        (fun u v hu0 hua hv0 hvb heq => by
          simp only [q1, q2, mid1, show u.1 ≠ 0 by omega, show u.1 ≠ m1 + 2 by omega, ↓reduceDIte] at heq
          exact hq_notP (k + (u.1 - 1)) (by omega) (by omega) (by rw [heq]; exact P.getVert_mem_support _))
        (fun u v hu0 hua hv0 hvb hadj => by
          simp only [q1, q2, mid1, show u.1 ≠ 0 by omega, show u.1 ≠ m1 + 2 by omega, ↓reduceDIte] at hadj
          by_cases huj : k + (u.1 - 1) = j
          · rw [huj] at hadj
            have hmem : (⟨1 + v.1, by omega⟩ : Fin (r + 1)) ∈ Tset := by
              simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by omega, hadj⟩
            have := htmin _ hmem; dsimp only at this; omega
          · by_cases huk : k + (u.1 - 1) = 1
            · rw [huk] at hadj; have := (hy_only1 ⟨1 + v.1, by omega⟩).mp hadj; dsimp only at this; omega
            · exact hj_min (k + (u.1 - 1)) (by omega) (by omega) ⟨1 + v.1, by omega⟩ (by dsimp only; omega) hadj))
  -- Every vertex Qb.getVert m for m >= 2 avoids N[c] (since Qb is a shortest induced path from c!)
  have hQb_tail_av_c : ∀ m : ℕ, 2 ≤ m → m ≤ Qb.length →
      Qb.getVert m ≠ c ∧ ¬ H.Adj (Qb.getVert m) c := by
    intro m hm2 hmle
    constructor
    · intro heq
      have := congrArg Fin.val (hQb_ind.1 (a₁ := ⟨m, by omega⟩) (a₂ := ⟨0, by omega⟩) (by simpa using heq))
      dsimp only at this; omega
    · intro hadj
      have hiff := (hQb_ind.2 ⟨m, by omega⟩ ⟨0, by omega⟩).mp (by simpa using hadj)
      dsimp only at hiff; omega
  -- Build W' = (a = p 0, p 1, Qb.getVert j) ++ Qb.drop j!
  have hp01 : H.Adj a (p ⟨1, by omega⟩) := by
    have := P.adj_getVert_succ (show 0 < P.length by omega)
    simpa [p] using this
  let W' : H.Walk a b :=
    SimpleGraph.Walk.cons hp01 (SimpleGraph.Walk.cons hqjp1.symm (Qb.drop j))
  have hW'_av : AvoidsClosedNbhd H c W' := by
    intro u hu
    simp only [W', SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with hu | hu | hu'
    · rw [hu]; exact hP_av a (SimpleGraph.Walk.start_mem_support P)
    · rw [hu]; exact hP_av (p ⟨1, by omega⟩) (P.getVert_mem_support 1)
    · rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu' with ⟨m, rfl, hmle⟩
      rw [SimpleGraph.Walk.drop_getVert]
      have hlen_drop : (Qb.drop j).length = Qb.length - j := SimpleGraph.Walk.drop_length Qb j
      exact hQb_tail_av_c (j + m) (by omega) (by omega)
  have hW'_len : W'.length = 2 + (Qb.length - j) := by
    simp [W', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.drop_length]; omega
  -- Since P is shortest avoiding N[c], r <= W'.length = 2 + (Qb.length - j) <= 2 + r - j -> j = 2!
  have hj_eq2 : j = 2 := by
    have hle := hP_min W' hW'_av
    rw [hW'_len] at hle
    omega
  -- Now prove p 2 ∉ Qb.support!
  have hp2_not_Qb : P.getVert 2 ∉ Qb.support := by
    intro hmem
    rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem with ⟨m, hmeq, hmle⟩
    have hm_ge3 : 3 ≤ m := by
      by_contra hlt
      by_cases hm0 : m = 0
      · rw [hm0, SimpleGraph.Walk.getVert_zero] at hmeq
        exact (hP_av (P.getVert 2) (P.getVert_mem_support 2)).1 hmeq.symm
      · exact hq_notP m (by omega) (by omega) (hmeq ▸ P.getVert_mem_support 2)
    -- Build walk (p 0, p 1, p 2) ++ Qb.drop m from a to b avoiding N[c], length 2 + (Qb.length - m)!
    have hp12 : H.Adj (p ⟨1, by omega⟩) (P.getVert 2) := P.adj_getVert_succ (show 1 < P.length by omega)
    let W2 : H.Walk a b :=
      SimpleGraph.Walk.cons hp01 (SimpleGraph.Walk.cons hp12 ((Qb.drop m).copy hmeq rfl))
    have hW2_av : AvoidsClosedNbhd H c W2 := by
      intro u hu
      simp only [W2, SimpleGraph.Walk.support_cons, List.mem_cons] at hu
      rcases hu with hu | hu | hu'
      · rw [hu]; exact hP_av a (SimpleGraph.Walk.start_mem_support P)
      · rw [hu]; exact hP_av (p ⟨1, by omega⟩) (P.getVert_mem_support 1)
      · rw [SimpleGraph.Walk.support_copy] at hu'
        rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu' with ⟨l, rfl, hlle⟩
        rw [SimpleGraph.Walk.drop_getVert]
        have hlen_d : (Qb.drop m).length = Qb.length - m := SimpleGraph.Walk.drop_length Qb m
        exact hQb_tail_av_c (m + l) (by omega) (by omega)
    have hW2_len : W2.length = 2 + (Qb.length - m) := by
      simp only [W2, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length]
      omega
    have hle := hP_min W2 hW2_av
    rw [hW2_len] at hle
    omega
  refine ⟨⟨W', hW'_av, ?_⟩, hp2_not_Qb⟩
  intro hmem
  simp only [W', SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
  rcases hmem with h0 | h1 | htail
  · have := congrArg Fin.val (hp.1 (a₁ := ⟨2, by omega⟩) (a₂ := ⟨0, by omega⟩) (by simpa [p] using h0))
    dsimp only at this; omega
  · have := congrArg Fin.val (hp.1 (a₁ := ⟨2, by omega⟩) (a₂ := ⟨1, by omega⟩) (by simpa [p] using h1))
    dsimp only at this; omega
  · apply hp2_not_Qb
    rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp htail with ⟨m, hm_eq, _⟩
    rw [SimpleGraph.Walk.drop_getVert] at hm_eq
    rw [← hm_eq]
    exact Qb.getVert_mem_support _

private lemma classify_r2 {n : ℕ} {H : SimpleGraph (Fin n)}
    (hch : IsChordal H)
    (hmin : ∀ v : Fin n, ATFree (H.induce ({v}ᶜ : Set (Fin n))))
    {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hnab : ¬ H.Adj a b) (hnbc : ¬ H.Adj b c) (hnca : ¬ H.Adj c a)
    (P : H.Walk a b) (hP_av : AvoidsClosedNbhd H c P) (hP_len : P.length = 2)
    (hp : IsInducedPath H 2 (fun i : Fin 3 => P.getVert i.1))
    (Qa : H.Walk c a) (hQa_av : AvoidsClosedNbhd H b Qa) (hQa2 : Qa.length = 2)
    (Qb : H.Walk c b) (hQb_av : AvoidsClosedNbhd H a Qb) (hQb2 : Qb.length = 2) :
    IsTentLike H := by
  classical
  let p : Fin 3 → Fin n := fun i => P.getVert i.1
  let wc := P.getVert 1
  let wb := Qa.getVert 1
  let wa := Qb.getVert 1
  have hp0 : p ⟨0, by omega⟩ = a := SimpleGraph.Walk.getVert_zero P
  have hp1 : p ⟨1, by omega⟩ = wc := rfl
  have hp2 : p ⟨2, by omega⟩ = b := by
    change P.getVert 2 = b; rw [← hP_len]; exact SimpleGraph.Walk.getVert_length P
  have hawc : H.Adj a wc := by simpa [wc] using P.adj_getVert_succ (show 0 < P.length by omega)
  have hwcb : H.Adj wc b := by
    have := P.adj_getVert_succ (show 1 < P.length by omega)
    simpa [wc, show 1 + 1 = P.length by omega] using this
  have hcwb : H.Adj c wb := by simpa [wb] using Qa.adj_getVert_succ (show 0 < Qa.length by omega)
  have hwba : H.Adj wb a := by
    have := Qa.adj_getVert_succ (show 1 < Qa.length by omega)
    simpa [wb, show 1 + 1 = Qa.length by omega] using this
  have hcwa : H.Adj c wa := by simpa [wa] using Qb.adj_getVert_succ (show 0 < Qb.length by omega)
  have hwab : H.Adj wa b := by
    have := Qb.adj_getVert_succ (show 1 < Qb.length by omega)
    simpa [wa, show 1 + 1 = Qb.length by omega] using this
  have hwc_av := hP_av wc (P.getVert_mem_support 1)
  have hwb_av := hQa_av wb (Qa.getVert_mem_support 1)
  have hwa_av := hQb_av wa (Qb.getVert_mem_support 1)
  have hne_wb_wa : wb ≠ wa := fun h => hwb_av.2 (h ▸ hwab)
  have hne_wb_wc : wb ≠ wc := fun h => hwb_av.2 (h ▸ hwcb)
  have hne_wa_wc : wa ≠ wc := fun h => hwa_av.2 (h ▸ hawc.symm)
  have hP_sup : ∀ u ∈ P.support, u = a ∨ u = wc ∨ u = b := by
    intro u hu
    rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu with ⟨k, rfl, hk⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · left; exact SimpleGraph.Walk.getVert_zero P
    · right; left; rfl
    · right; right; rw [← hP_len]; exact SimpleGraph.Walk.getVert_length P
  have hQa_sup : ∀ u ∈ Qa.support, u = c ∨ u = wb ∨ u = a := by
    intro u hu
    rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu with ⟨k, rfl, hk⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · left; exact SimpleGraph.Walk.getVert_zero Qa
    · right; left; rfl
    · right; right; rw [← hQa2]; exact SimpleGraph.Walk.getVert_length Qa
  have hQb_sup : ∀ u ∈ Qb.support, u = c ∨ u = wa ∨ u = b := by
    intro u hu
    rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu with ⟨k, rfl, hk⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · left; exact SimpleGraph.Walk.getVert_zero Qb
    · right; left; rfl
    · right; right; rw [← hQb2]; exact SimpleGraph.Walk.getVert_length Qb
  have hcov : ∀ v : Fin n, v = a ∨ v = wc ∨ v = b ∨ v = wb ∨ v = wa ∨ v = c := by
    intro v
    rcases minimal_AT_cover hmin hab hbc hca hnab hnbc hnca P hP_av
        Qb.reverse (fun u hu => hQb_av u (by simpa using hu)) Qa hQa_av v with h1 | h2 | h3
    · rcases hP_sup v h1 with rfl | rfl | rfl <;> tauto
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2
      rcases hQb_sup v h2 with rfl | rfl | rfl <;> tauto
    · rcases hQa_sup v h3 with rfl | rfl | rfl <;> tauto
  have hwb_wa_wc : H.Adj wb wa ∧ H.Adj wb wc ∧ H.Adj wa wc := by
    have hwb_notP : ∀ i : Fin 3, wb ≠ p i := by
      intro i; fin_cases i
      · rw [hp0]; exact H.ne_of_adj hwba
      · rw [hp1]; exact hne_wb_wc
      · rw [hp2]; exact hwb_av.1
    have hwa_notP : ∀ i : Fin 3, wa ≠ p i := by
      intro i; fin_cases i
      · rw [hp0]; exact hwa_av.1
      · rw [hp1]; exact hne_wa_wc
      · rw [hp2]; exact H.ne_of_adj hwab
    have hc_notP : ∀ i : Fin 3, c ≠ p i ∧ ¬ H.Adj c (p i) := fun i =>
      let h := hP_av (p i) (P.getVert_mem_support i.1); ⟨h.1.symm, fun h' => h.2 h'.symm⟩
    let Swb := Finset.univ.filter (fun i : Fin 3 => H.Adj wb (p i))
    let Swa := Finset.univ.filter (fun i : Fin 3 => H.Adj wa (p i))
    have h0mem : (⟨0, by omega⟩ : Fin 3) ∈ Swb := by
      simp only [Swb, Finset.mem_filter, Finset.mem_univ, true_and, hp0]; exact hwba
    have h2mem : (⟨2, by omega⟩ : Fin 3) ∈ Swa := by
      simp only [Swa, Finset.mem_filter, Finset.mem_univ, true_and, hp2]; exact hwab
    obtain ⟨Rx, hRxmem, hRxmax⟩ := Finset.exists_max_image Swb Fin.val ⟨⟨0, by omega⟩, h0mem⟩
    obtain ⟨Ly, hLymem, hLymin⟩ := Finset.exists_min_image Swa Fin.val ⟨⟨2, by omega⟩, h2mem⟩
    have hpair := chordal_pair_nbhd_on_path hch p hp c wb wa hne_wb_wa hc_notP hwb_notP hwa_notP
      hcwb hcwa Rx Ly (Finset.mem_filter.mp hRxmem).2 (Finset.mem_filter.mp hLymem).2
      (fun i hi => hRxmax i (by simp [Swb, hi])) (fun i hi => hLymin i (by simp [Swa, hi]))
    have hRx_lt2 : Rx.1 < 2 := by
      by_contra hge
      have hRx_lt3 : Rx.1 < 3 := Rx.isLt
      have h2 : Rx = ⟨2, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hadj := (Finset.mem_filter.mp hRxmem).2
      rw [h2, hp2] at hadj; exact hwb_av.2 hadj
    have hLy_gt0 : 0 < Ly.1 := by
      by_contra hle
      have h0 : Ly = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hadj := (Finset.mem_filter.mp hLymem).2
      rw [h0, hp0] at hadj; exact hwa_av.2 hadj
    have hRx_lt3 : Rx.1 < 3 := Rx.isLt
    have hLy_lt3 : Ly.1 < 3 := Ly.isLt
    have hRx1 : Rx = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hLy1 : Ly = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hwb_wc : H.Adj wb wc := by
      have h := (Finset.mem_filter.mp hRxmem).2; rw [hRx1, hp1] at h; exact h
    have hwa_wc : H.Adj wa wc := by
      have h := (Finset.mem_filter.mp hLymem).2; rw [hLy1, hp1] at h; exact h
    exact ⟨hpair.1, hwb_wc, hwa_wc⟩
  let p2 : Fin 3 → Fin n := ![a, wc, b]
  have hp2_inj : Function.Injective p2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p2] at hij ⊢
    · exact (H.ne_of_adj hawc hij).elim
    · exact (hab hij).elim
    · exact (H.ne_of_adj hawc.symm hij).elim
    · exact (H.ne_of_adj hwcb hij).elim
    · exact (hab hij.symm).elim
    · exact (H.ne_of_adj hwcb.symm hij).elim
  have hn6 : n = 6 := by
    let S6 : Finset (Fin n) := {a, wc, b, wb, wa, c}
    have huniv : Finset.univ = S6 := by
      ext v; simp only [S6, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hcov v
    have hcard6 : S6.card = 6 := by
      simp only [S6]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_pair (H.ne_of_adj hcwa).symm]
      · simp [hne_wb_wa, (H.ne_of_adj hcwb).symm]
      · simp [(H.ne_of_adj hwab).symm, hwb_av.1.symm, hbc]
      · simp [H.ne_of_adj hwcb, hne_wb_wc.symm, hne_wa_wc.symm, hwc_av.1]
      · simp [H.ne_of_adj hawc, hab, (H.ne_of_adj hwba).symm, hwa_av.1.symm, hca.symm]
    have hfin : (Finset.univ : Finset (Fin n)).card = n := by simp
    rw [huniv, hcard6] at hfin; exact hfin.symm
  have hnba : ¬ H.Adj b a := fun h => hnab h.symm
  have hnc_wc : ¬ H.Adj c wc := fun h => hwc_av.2 h.symm
  have hnc_b : ¬ H.Adj c b := fun h => hnbc h.symm
  refine ⟨2, p2, wb, wa, c, le_refl 2, by omega, hp2_inj, ?_, ?_, ?_,
    hne_wb_wa, H.ne_of_adj hcwb.symm, H.ne_of_adj hcwa.symm, ?_, ?_, ?_, ?_,
    hwb_wa_wc.1, hcwb, hcwa, ?_⟩
  · intro i; fin_cases i <;> simp [p2, H.ne_of_adj hwba, hne_wb_wc, hwb_av.1]
  · intro i; fin_cases i <;> simp [p2, hwa_av.1, hne_wa_wc, H.ne_of_adj hwab]
  · intro i; fin_cases i <;> simp [p2, hca, hwc_av.1.symm, hbc.symm]
  · intro v
    rcases hcov v with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inl ⟨2, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · intro i j; fin_cases i <;> fin_cases j <;>
      simp [p2, hawc, hawc.symm, hwcb, hwcb.symm, hnab, hnba]
  · intro i; fin_cases i <;> simp [p2, hwba, hwb_wa_wc.2.1, hwb_av.2]
  · intro i; fin_cases i <;> simp [p2, hwa_av.2, hwb_wa_wc.2.2, hwab]
  · intro i; fin_cases i <;> simp [p2, hnca, hnc_wc, hnc_b]

private lemma classify_interior_bridge {n r : ℕ} {H : SimpleGraph (Fin n)}
    (hmin : ∀ v : Fin n, ATFree (H.induce ({v}ᶜ : Set (Fin n))))
    {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hnab : ¬ H.Adj a b) (hnbc : ¬ H.Adj b c) (hnca : ¬ H.Adj c a)
    (P : H.Walk a b) (hr : P.length = r) (hr3 : 3 ≤ r)
    (hP_av : AvoidsClosedNbhd H c P)
    (hp : IsInducedPath H r (fun i : Fin (r + 1) => P.getVert i.1))
    (w : Fin n) (Lw Rw : Fin (r + 1))
    (hcw : H.Adj c w)
    (hw_notP : ∀ i : Fin (r + 1), w ≠ P.getVert i.1)
    (hw_iff : ∀ i : Fin (r + 1), H.Adj w (P.getVert i.1) ↔ Lw.1 ≤ i.1 ∧ i.1 ≤ Rw.1)
    (hLw1 : 1 ≤ Lw.1) (hLw2 : Lw.1 ≤ r - 2) (hRw1 : 2 ≤ Rw.1) (hRw2 : Rw.1 ≤ r - 1) (hLR : Lw.1 ≤ Rw.1) :
    IsT2Like H ∨ IsNetLike H := by
  classical
  let p : Fin (r + 1) → Fin n := fun i => P.getVert i.1
  have hp0 : p ⟨0, by omega⟩ = a := SimpleGraph.Walk.getVert_zero P
  have hpr : p ⟨r, by omega⟩ = b := by
    change P.getVert r = b; rw [← hr]; exact SimpleGraph.Walk.getVert_length P
  have hc_notP : ∀ i : Fin (r + 1), c ≠ p i ∧ ¬ H.Adj c (p i) := fun i =>
    let h := hP_av (p i) (P.getVert_mem_support i.1); ⟨h.1.symm, fun h' => h.2 h'.symm⟩
  have hadj_step : ∀ i : Fin r, H.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩) :=
    fun i => (hp.2 _ _).mpr (Or.inl rfl)
  obtain ⟨wL, _, hwL_sup⟩ := walk_of_path_le p hadj_step 0 Lw.1 (Nat.zero_le _) (by omega)
  obtain ⟨wR, _, hwR_sup⟩ := walk_of_path_le p hadj_step Rw.1 r (by omega) (le_refl r)
  have hwa_L : H.Adj (p ⟨Lw.1, by omega⟩) w := ((hw_iff ⟨Lw.1, by omega⟩).mpr ⟨le_refl _, hLR⟩).symm
  have hwb_R : H.Adj w (p ⟨Rw.1, by omega⟩) := (hw_iff ⟨Rw.1, by omega⟩).mpr ⟨hLR, le_refl _⟩
  let Wca : H.Walk c a :=
    (SimpleGraph.Walk.cons hcw (SimpleGraph.Walk.cons hwa_L.symm wL.reverse)).copy rfl hp0
  let Wbc : H.Walk b c :=
    ((wR.reverse.append (SimpleGraph.Walk.cons hwb_R.symm (SimpleGraph.Walk.cons hcw.symm .nil))).copy hpr rfl)
  have hw_not_nb_b : w ≠ b ∧ ¬ H.Adj w b :=
    ⟨by rw [← hpr]; exact hw_notP ⟨r, by omega⟩, fun h => by
      rw [← hpr] at h; have := ((hw_iff ⟨r, by omega⟩).mp h).2; dsimp only at this; omega⟩
  have hw_not_nb_a : w ≠ a ∧ ¬ H.Adj w a :=
    ⟨by rw [← hp0]; exact hw_notP ⟨0, by omega⟩, fun h => by
      rw [← hp0] at h; have := ((hw_iff ⟨0, by omega⟩).mp h).1; dsimp only at this; omega⟩
  have hWca_av : AvoidsClosedNbhd H b Wca := by
    intro u hu
    rw [SimpleGraph.Walk.support_copy] at hu
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | rfl | hu''
    · exact ⟨hbc.symm, fun h => hnbc h.symm⟩
    · exact hw_not_nb_b
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu''
      obtain ⟨k, _, hk2, rfl⟩ := hwL_sup u hu''
      exact ⟨fun h => by rw [← hpr] at h; have := congrArg Fin.val (hp.1 h); dsimp only at this; omega,
        fun hadj => by rw [← hpr] at hadj; have := (hp.2 k ⟨r, by omega⟩).mp hadj; dsimp only at this; omega⟩
  have hWbc_av : AvoidsClosedNbhd H a Wbc := by
    intro u hu
    rw [SimpleGraph.Walk.support_copy] at hu
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hu with hu1 | hu2
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu1
      obtain ⟨k, hk1, _, rfl⟩ := hwR_sup u hu1
      exact ⟨fun h => by rw [← hp0] at h; have := congrArg Fin.val (hp.1 h); dsimp only at this; omega,
        fun hadj => by rw [← hp0] at hadj; have := (hp.2 k ⟨0, by omega⟩).mp hadj; dsimp only at this; omega⟩
    · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu2
      rcases hu2 with rfl | rfl | hu3
      · obtain ⟨k, hk1, _, heq⟩ := hwR_sup _ (SimpleGraph.Walk.start_mem_support wR)
        rw [heq]
        exact ⟨fun h => by rw [← hp0] at h; have := congrArg Fin.val (hp.1 h); dsimp only at this; omega,
          fun hadj => by rw [← hp0] at hadj; have := (hp.2 k ⟨0, by omega⟩).mp hadj; dsimp only at this; omega⟩
      · exact hw_not_nb_a
      · simp at hu3; subst hu3; exact ⟨hca, hnca⟩
  have hVcov : ∀ v : Fin n, (∃ i : Fin (r + 1), v = p i) ∨ v = w ∨ v = c := by
    intro v
    rcases minimal_AT_cover hmin hab hbc hca hnab hnbc hnca P hP_av Wbc hWbc_av Wca hWca_av v with h1 | h2 | h3
    · rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp h1 with ⟨k, rfl, hk⟩
      exact Or.inl ⟨⟨k, by omega⟩, rfl⟩
    · rw [SimpleGraph.Walk.support_copy] at h2
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h2 with hu1 | hu2
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu1
        obtain ⟨k, _, _, rfl⟩ := hwR_sup v hu1; exact Or.inl ⟨k, rfl⟩
      · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu2
        rcases hu2 with rfl | rfl | hu3
        · exact Or.inl ⟨⟨Rw.1, by omega⟩, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · simp at hu3; exact Or.inr (Or.inr hu3)
    · rw [SimpleGraph.Walk.support_copy] at h3
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at h3
      rcases h3 with rfl | rfl | hu''
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu''
        obtain ⟨k, _, _, rfl⟩ := hwL_sup v hu''; exact Or.inl ⟨k, rfl⟩
  have hkill_subAT : ∀ (i0 j0 vidx : ℕ), i0 ≤ r → j0 ≤ r → vidx ≤ r →
      i0 + 2 ≤ j0 → i0 < Lw.1 → Rw.1 < j0 → Lw.1 + 2 ≤ j0 → i0 + 2 ≤ Rw.1 →
      (vidx < i0 ∨ j0 < vidx) → False := by
    intro i0 j0 vidx hi0_le hj0_le hv_le hij hi0L hRj0 hL2j hi2R hvout
    let fi : Fin (r + 1) := ⟨i0, by omega⟩
    let fj : Fin (r + 1) := ⟨j0, by omega⟩
    let fv : Fin (r + 1) := ⟨vidx, by omega⟩
    have hne_ij : p fi ≠ p fj := fun h => by have := congrArg Fin.val (hp.1 h); dsimp only [fi, fj] at this; omega
    have hne_jc : p fj ≠ c := (hc_notP fj).1.symm
    have hne_ci : c ≠ p fi := (hc_notP fi).1
    have hnij : ¬ H.Adj (p fi) (p fj) := by rw [hp.2]; dsimp only [fi, fj]; omega
    have hnjc : ¬ H.Adj (p fj) c := fun h => (hc_notP fj).2 h.symm
    have hnci : ¬ H.Adj c (p fi) := (hc_notP fi).2
    have hnw_i0 : ¬ H.Adj w (p fi) := fun h => by have := ((hw_iff fi).mp h).1; dsimp only [fi] at this; omega
    have hnw_j0 : ¬ H.Adj w (p fj) := fun h => by have := ((hw_iff fj).mp h).2; dsimp only [fj] at this; omega
    obtain ⟨wp1, _, hwp1_sup⟩ := walk_of_path_le p hadj_step i0 j0 (by omega) hj0_le
    obtain ⟨wp2, _, hwp2_sup⟩ := walk_of_path_le p hadj_step i0 Lw.1 (by omega) (by omega)
    obtain ⟨wp3, _, hwp3_sup⟩ := walk_of_path_le p hadj_step Rw.1 j0 (by omega) hj0_le
    let w1 : H.Walk (p fi) (p fj) := wp1.copy rfl rfl
    let w2 : H.Walk (p fj) c :=
      (wp3.reverse.append (SimpleGraph.Walk.cons hwb_R.symm (SimpleGraph.Walk.cons hcw.symm .nil))).copy rfl rfl
    let w3 : H.Walk c (p fi) :=
      (SimpleGraph.Walk.cons hcw (SimpleGraph.Walk.cons hwa_L.symm wp2.reverse)).copy rfl rfl
    have hmiss := minimal_AT_cover hmin hne_ij hne_jc hne_ci hnij hnjc hnci w1
      (fun u hu => by
        rw [SimpleGraph.Walk.support_copy] at hu
        obtain ⟨k, _, _, rfl⟩ := hwp1_sup u hu
        exact ⟨(hc_notP k).1.symm, fun h => (hc_notP k).2 h.symm⟩)
      w2 (fun u hu => by
        rw [SimpleGraph.Walk.support_copy] at hu
        rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hu with h1 | h2
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
          obtain ⟨k, hk1, _, rfl⟩ := hwp3_sup u h1
          exact ⟨fun h => by have := congrArg Fin.val (hp.1 h); dsimp only [fi] at this; omega,
            fun h => by have := (hp.2 k fi).mp h; dsimp only [fi] at this; omega⟩
        · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at h2
          rcases h2 with rfl | rfl | h3
          · exact ⟨fun h => by have := congrArg Fin.val (hp.1 h); dsimp only [fi] at this; omega,
              fun h => by have := (hp.2 ⟨Rw.1, by omega⟩ fi).mp h; dsimp only [fi] at this; omega⟩
          · exact ⟨hw_notP fi, hnw_i0⟩
          · simp at h3; subst h3; exact ⟨hne_ci, hnci⟩)
      w3 (fun u hu => by
        rw [SimpleGraph.Walk.support_copy] at hu
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
        rcases hu with rfl | rfl | h2
        · exact ⟨hne_jc.symm, fun h => hnjc h.symm⟩
        · exact ⟨hw_notP fj, hnw_j0⟩
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2
          obtain ⟨k, _, hk2, rfl⟩ := hwp2_sup u h2
          exact ⟨fun h => by have := congrArg Fin.val (hp.1 h); dsimp only [fj] at this; omega,
            fun h => by have := (hp.2 k fj).mp h; dsimp only [fj] at this; omega⟩)
      (p fv)
    rcases hmiss with h1 | h2 | h3
    · rw [SimpleGraph.Walk.support_copy] at h1
      obtain ⟨k, hk1, hk2, heq⟩ := hwp1_sup _ h1
      have := congrArg Fin.val (hp.1 heq); dsimp only [fv] at this; omega
    · rw [SimpleGraph.Walk.support_copy] at h2
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h2 with ha | hb
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at ha
        obtain ⟨k, hk1, hk2, heq⟩ := hwp3_sup _ ha
        have := congrArg Fin.val (hp.1 heq); dsimp only [fv] at this; omega
      · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hb
        rcases hb with heq | heq | hc'
        · have := congrArg Fin.val (hp.1 heq); dsimp only [fv] at this; omega
        · exact hw_notP fv heq.symm
        · simp at hc'; exact (hc_notP fv).1 hc'.symm
    · rw [SimpleGraph.Walk.support_copy] at h3
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at h3
      rcases h3 with heq | heq | hb
      · exact (hc_notP fv).1 heq.symm
      · exact hw_notP fv heq.symm
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hb
        obtain ⟨k, hk1, hk2, heq⟩ := hwp2_sup _ hb
        have := congrArg Fin.val (hp.1 heq); dsimp only [fv] at this; omega
  by_cases hL1 : Lw.1 = 1
  · by_cases hR1 : Rw.1 = r - 1
    · right
      have hnr3 : n = r + 3 := by
        let Simg := Finset.univ.image p
        have hdisj : w ∉ Simg ∧ c ∉ Simg ∧ w ≠ c := by
          refine ⟨fun h => ?_, fun h => ?_, H.ne_of_adj hcw.symm⟩
          · rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact hw_notP i hi.symm
          · rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact (hc_notP i).1 hi.symm
        have huniv : Finset.univ = insert c (insert w Simg) := by
          ext v
          simp only [Finset.mem_univ, Finset.mem_insert, Simg, Finset.mem_image, true_and, true_iff]
          rcases hVcov v with ⟨i, rfl⟩ | rfl | rfl
          · right; right; exact ⟨i, rfl⟩
          · right; left; rfl
          · left; rfl
        have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
        rw [huniv, Finset.card_insert_of_notMem (by simp [hdisj.2.1, hdisj.2.2.symm]),
          Finset.card_insert_of_notMem hdisj.1, Finset.card_image_of_injective _ hp.1] at hcard
        simp at hcard; omega
      exact ⟨r, p, w, c, hr3, hnr3, hp.1, hw_notP, fun i => (hc_notP i).1, H.ne_of_adj hcw.symm,
        hVcov, hp.2, fun i => by rw [hw_iff i, hL1, hR1], hcw.symm, fun i => (hc_notP i).2⟩
    · exfalso
      exact hkill_subAT 0 (Rw.1 + 1) r (by omega) (by omega) (le_refl r)
        (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
  · by_cases hR1 : Rw.1 = r - 1
    · exfalso
      exact hkill_subAT (Lw.1 - 1) r 0 (by omega) (le_refl r) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    · by_cases hLgt2 : 2 < Lw.1
      · exfalso
        exact hkill_subAT (Lw.1 - 2) r 0 (by omega) (le_refl r) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
      · by_cases hRlt2 : Rw.1 < r - 2
        · exfalso
          exact hkill_subAT 0 (Rw.1 + 2) r (by omega) (by omega) (le_refl r)
            (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
        · by_cases hLRlt : Lw.1 < Rw.1
          · exfalso
            exact hkill_subAT 1 (r - 1) 0 (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
          · left
            have hr4 : r = 4 := by omega
            have hLw_eq2 : Lw.1 = 2 := by omega
            have hRw_eq2 : Rw.1 = 2 := by omega
            have hn7 : n = 7 := by
              let Simg := Finset.univ.image p
              have hdisj : w ∉ Simg ∧ c ∉ Simg ∧ w ≠ c := by
                refine ⟨fun h => ?_, fun h => ?_, H.ne_of_adj hcw.symm⟩
                · rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact hw_notP i hi.symm
                · rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact (hc_notP i).1 hi.symm
              have huniv : Finset.univ = insert c (insert w Simg) := by
                ext v
                simp only [Finset.mem_univ, Finset.mem_insert, Simg, Finset.mem_image, true_and, true_iff]
                rcases hVcov v with ⟨i, rfl⟩ | rfl | rfl
                · right; right; exact ⟨i, rfl⟩
                · right; left; rfl
                · left; rfl
              have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
              rw [huniv, Finset.card_insert_of_notMem (by simp [hdisj.2.1, hdisj.2.2.symm]),
                Finset.card_insert_of_notMem hdisj.1, Finset.card_image_of_injective _ hp.1] at hcard
              simp at hcard; omega
            let center : Fin n := p ⟨2, by omega⟩
            have hnb_center : H.neighborFinset center = {p ⟨1, by omega⟩, p ⟨3, by omega⟩, w} := by
              ext u
              rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
              rcases hVcov u with ⟨i, hu⟩ | hu | hu
              · rw [hu, hp.2]; dsimp only
                constructor
                · intro h; have : i.1 = 1 ∨ i.1 = 3 := by omega
                  rcases this with hi | hi
                  · left; exact congrArg p (Fin.ext hi)
                  · right; left; exact congrArg p (Fin.ext hi)
                · rintro (h | h | h)
                  · have := congrArg Fin.val (hp.1 h); dsimp only at this; omega
                  · have := congrArg Fin.val (hp.1 h); dsimp only at this; omega
                  · exact (hw_notP i h.symm).elim
              · rw [hu]
                have hcw2 : H.Adj center w := ((hw_iff ⟨2, by omega⟩).mpr (by dsimp only; omega)).symm
                simp [hcw2]
              · rw [hu]
                have hnc2 : ¬ H.Adj center c := fun h => (hc_notP ⟨2, by omega⟩).2 h.symm
                simp [hnc2, (hc_notP ⟨1, by omega⟩).1, (hc_notP ⟨3, by omega⟩).1, H.ne_of_adj hcw]
            have hdeg_center : H.degree center = 3 := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_center,
                Finset.card_insert_of_notMem, Finset.card_pair]
              · exact (hw_notP ⟨3, by omega⟩).symm
              · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => by have := congrArg Fin.val (hp.1 h); dsimp only at this; omega, (hw_notP ⟨1, by omega⟩).symm⟩
            have hdeg_lt3 : ∀ v : Fin n, v ≠ center → H.degree v < 3 := by
              intro v hv
              have hcard_le : ∀ (S : Finset (Fin n)), H.neighborFinset v ⊆ S → S.card ≤ 2 → H.degree v < 3 := by
                intro S hsub hS; rw [← SimpleGraph.card_neighborFinset_eq_degree]
                exact lt_of_le_of_lt (Finset.card_le_card hsub) (by omega)
              rcases hVcov v with ⟨i, hv_eq⟩ | hv_eq | hv_eq
              · subst v
                have hi_ne2 : i.1 ≠ 2 := fun h => hv (congrArg p (Fin.ext h))
                have hcases : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 3 ∨ i.1 = 4 := by omega
                rcases hcases with hi | hi | hi | hi
                · refine hcard_le {p ⟨1, by omega⟩} (fun u hu => ?_) (by simp)
                  rw [SimpleGraph.mem_neighborFinset] at hu; simp only [Finset.mem_singleton]
                  rcases hVcov u with ⟨j, hu_eq⟩ | hu_eq | hu_eq
                  · rw [hu_eq] at hu ⊢; rw [hp.2] at hu; exact congrArg p (Fin.ext (by dsimp only; omega))
                  · rw [hu_eq] at hu; exfalso; have := (hw_iff i).mp hu.symm; omega
                  · rw [hu_eq] at hu; exfalso; exact (hc_notP i).2 hu.symm
                · refine hcard_le {p ⟨0, by omega⟩, center} (fun u hu => ?_) Finset.card_le_two
                  rw [SimpleGraph.mem_neighborFinset] at hu; simp only [Finset.mem_insert, Finset.mem_singleton]
                  rcases hVcov u with ⟨j, hu_eq⟩ | hu_eq | hu_eq
                  · rw [hu_eq] at hu ⊢; rw [hp.2] at hu
                    have : j.1 = 0 ∨ j.1 = 2 := by omega
                    rcases this with hj | hj
                    · left; exact congrArg p (Fin.ext hj)
                    · right; exact congrArg p (Fin.ext hj)
                  · rw [hu_eq] at hu; exfalso; have := (hw_iff i).mp hu.symm; omega
                  · rw [hu_eq] at hu; exfalso; exact (hc_notP i).2 hu.symm
                · refine hcard_le {center, p ⟨4, by omega⟩} (fun u hu => ?_) Finset.card_le_two
                  rw [SimpleGraph.mem_neighborFinset] at hu; simp only [Finset.mem_insert, Finset.mem_singleton]
                  rcases hVcov u with ⟨j, hu_eq⟩ | hu_eq | hu_eq
                  · rw [hu_eq] at hu ⊢; rw [hp.2] at hu
                    have : j.1 = 2 ∨ j.1 = 4 := by omega
                    rcases this with hj | hj
                    · left; exact congrArg p (Fin.ext hj)
                    · right; exact congrArg p (Fin.ext hj)
                  · rw [hu_eq] at hu; exfalso; have := (hw_iff i).mp hu.symm; omega
                  · rw [hu_eq] at hu; exfalso; exact (hc_notP i).2 hu.symm
                · refine hcard_le {p ⟨3, by omega⟩} (fun u hu => ?_) (by simp)
                  rw [SimpleGraph.mem_neighborFinset] at hu; simp only [Finset.mem_singleton]
                  rcases hVcov u with ⟨j, hu_eq⟩ | hu_eq | hu_eq
                  · rw [hu_eq] at hu ⊢; rw [hp.2] at hu; exact congrArg p (Fin.ext (by dsimp only; omega))
                  · rw [hu_eq] at hu; exfalso; have := (hw_iff i).mp hu.symm; omega
                  · rw [hu_eq] at hu; exfalso; exact (hc_notP i).2 hu.symm
              · subst v
                refine hcard_le {center, c} (fun u hu => ?_) Finset.card_le_two
                rw [SimpleGraph.mem_neighborFinset] at hu; simp only [Finset.mem_insert, Finset.mem_singleton]
                rcases hVcov u with ⟨j, hu_eq⟩ | hu_eq | hu_eq
                · rw [hu_eq] at hu ⊢; have := (hw_iff j).mp hu; left; exact congrArg p (Fin.ext (by dsimp only; omega))
                · rw [hu_eq] at hu; exact (H.loopless.irrefl w hu).elim
                · rw [hu_eq]; right; rfl
              · subst v
                refine hcard_le {w} (fun u hu => ?_) (by simp)
                rw [SimpleGraph.mem_neighborFinset] at hu; simp only [Finset.mem_singleton]
                rcases hVcov u with ⟨j, hu_eq⟩ | hu_eq | hu_eq
                · rw [hu_eq] at hu; exact ((hc_notP j).2 hu).elim
                · exact hu_eq
                · rw [hu_eq] at hu; exact (H.loopless.irrefl c hu).elim
            have hdeg_del : ∀ u : ({center}ᶜ : Set (Fin n)),
                (H.induce ({center}ᶜ : Set (Fin n))).degree u = 1 := by
              intro ⟨u, hu⟩
              have hmk : ∀ (v : Fin n) (hv : v ≠ center), H.Adj u v →
                  (∀ z : Fin n, z ≠ center → H.Adj u z → z = v) →
                  (H.induce ({center}ᶜ : Set (Fin n))).degree ⟨u, hu⟩ = 1 := by
                intro v hv huv huniq
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                have hset : (H.induce ({center}ᶜ : Set (Fin n))).neighborFinset ⟨u, hu⟩ = {⟨v, hv⟩} := by
                  ext ⟨z, hz⟩
                  rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
                  exact ⟨fun hadj => Subtype.ext (huniq z hz hadj), fun heq => by rw [heq]; exact huv⟩
                rw [hset, Finset.card_singleton]
              rcases hVcov u with ⟨i, hu_eq⟩ | hu_eq | hu_eq
              · subst u
                have hi_ne2 : i.1 ≠ 2 := fun h => hu (congrArg p (Fin.ext h))
                have hcases : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 3 ∨ i.1 = 4 := by omega
                rcases hcases with hi | hi | hi | hi
                · refine hmk (p ⟨1, by omega⟩) (fun h => by have := congrArg Fin.val (hp.1 h); dsimp only at this; omega)
                    ((hp.2 _ _).mpr (Or.inl (by dsimp only; omega))) (fun z hz hadj => ?_)
                  rcases hVcov z with ⟨j, hz_eq⟩ | hz_eq | hz_eq
                  · rw [hz_eq] at hadj ⊢; rw [hp.2] at hadj; exact congrArg p (Fin.ext (by dsimp only; omega))
                  · rw [hz_eq] at hadj; exfalso; have := (hw_iff i).mp hadj.symm; omega
                  · rw [hz_eq] at hadj; exact ((hc_notP i).2 hadj.symm).elim
                · refine hmk (p ⟨0, by omega⟩) (fun h => by have := congrArg Fin.val (hp.1 h); dsimp only at this; omega)
                    ((hp.2 _ _).mpr (Or.inr (by dsimp only; omega))) (fun z hz hadj => ?_)
                  rcases hVcov z with ⟨j, hz_eq⟩ | hz_eq | hz_eq
                  · rw [hz_eq] at hz hadj ⊢; rw [hp.2] at hadj
                    have : j.1 = 0 ∨ j.1 = 2 := by omega
                    rcases this with hj | hj
                    · exact congrArg p (Fin.ext hj)
                    · exact (hz (congrArg p (Fin.ext hj))).elim
                  · rw [hz_eq] at hadj; exfalso; have := (hw_iff i).mp hadj.symm; omega
                  · rw [hz_eq] at hadj; exact ((hc_notP i).2 hadj.symm).elim
                · refine hmk (p ⟨4, by omega⟩) (fun h => by have := congrArg Fin.val (hp.1 h); dsimp only at this; omega)
                    ((hp.2 _ _).mpr (Or.inl (by dsimp only; omega))) (fun z hz hadj => ?_)
                  rcases hVcov z with ⟨j, hz_eq⟩ | hz_eq | hz_eq
                  · rw [hz_eq] at hz hadj ⊢; rw [hp.2] at hadj
                    have : j.1 = 2 ∨ j.1 = 4 := by omega
                    rcases this with hj | hj
                    · exact (hz (congrArg p (Fin.ext hj))).elim
                    · exact congrArg p (Fin.ext hj)
                  · rw [hz_eq] at hadj; exfalso; have := (hw_iff i).mp hadj.symm; omega
                  · rw [hz_eq] at hadj; exact ((hc_notP i).2 hadj.symm).elim
                · refine hmk (p ⟨3, by omega⟩) (fun h => by have := congrArg Fin.val (hp.1 h); dsimp only at this; omega)
                    ((hp.2 _ _).mpr (Or.inr (by dsimp only; omega))) (fun z hz hadj => ?_)
                  rcases hVcov z with ⟨j, hz_eq⟩ | hz_eq | hz_eq
                  · rw [hz_eq] at hadj ⊢; rw [hp.2] at hadj; exact congrArg p (Fin.ext (by dsimp only; omega))
                  · rw [hz_eq] at hadj; exfalso; have := (hw_iff i).mp hadj.symm; omega
                  · rw [hz_eq] at hadj; exact ((hc_notP i).2 hadj.symm).elim
              · subst u
                refine hmk c (hc_notP ⟨2, by omega⟩).1 hcw.symm (fun z hz hadj => ?_)
                rcases hVcov z with ⟨j, hz_eq⟩ | hz_eq | hz_eq
                · rw [hz_eq] at hz hadj; have := (hw_iff j).mp hadj
                  exact (hz (congrArg p (Fin.ext (by dsimp only; omega)))).elim
                · rw [hz_eq] at hadj; exact (H.loopless.irrefl w hadj).elim
                · exact hz_eq
              · subst u
                refine hmk w (hw_notP ⟨2, by omega⟩) hcw (fun z hz hadj => ?_)
                rcases hVcov z with ⟨j, hz_eq⟩ | hz_eq | hz_eq
                · rw [hz_eq] at hadj; exact ((hc_notP j).2 hadj).elim
                · exact hz_eq
                · rw [hz_eq] at hadj; exact (H.loopless.irrefl c hadj).elim
            exact ⟨hn7, center, hdeg_center, hdeg_lt3, hdeg_del⟩

private lemma classify_both_endpoints {n r : ℕ} {H : SimpleGraph (Fin n)}
    (hch : IsChordal H)
    (hmin : ∀ v : Fin n, ATFree (H.induce ({v}ᶜ : Set (Fin n))))
    {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hnab : ¬ H.Adj a b) (hnbc : ¬ H.Adj b c) (hnca : ¬ H.Adj c a)
    (P : H.Walk a b) (hr : P.length = r) (hr3 : 3 ≤ r)
    (hP_av : AvoidsClosedNbhd H c P)
    (hp : IsInducedPath H r (fun i : Fin (r + 1) => P.getVert i.1))
    (x y : Fin n) (hcx : H.Adj c x) (hcy : H.Adj c y)
    (hx_av_b : x ≠ b ∧ ¬ H.Adj x b) (hy_av_a : y ≠ a ∧ ¬ H.Adj y a)
    (Rx Ly : Fin (r + 1)) (hRx_lt : Rx.1 < r) (hLy_gt : 0 < Ly.1)
    (hx_iff : ∀ i : Fin (r + 1), H.Adj x (P.getVert i.1) ↔ i.1 ≤ Rx.1)
    (hy_iff : ∀ i : Fin (r + 1), H.Adj y (P.getVert i.1) ↔ Ly.1 ≤ i.1) :
    IsTentLike H := by
  classical
  let p : Fin (r + 1) → Fin n := fun i => P.getVert i.1
  have hp0 : p ⟨0, by omega⟩ = a := SimpleGraph.Walk.getVert_zero P
  have hpr : p ⟨r, by omega⟩ = b := by
    change P.getVert r = b; rw [← hr]; exact SimpleGraph.Walk.getVert_length P
  have hc_notP : ∀ i : Fin (r + 1), c ≠ p i ∧ ¬ H.Adj c (p i) := fun i =>
    let h := hP_av (p i) (P.getVert_mem_support i.1); ⟨h.1.symm, fun h' => h.2 h'.symm⟩
  have hx_notP : ∀ i : Fin (r + 1), x ≠ p i := fun i heq => (hc_notP i).2 (heq ▸ hcx)
  have hy_notP : ∀ i : Fin (r + 1), y ≠ p i := fun i heq => (hc_notP i).2 (heq ▸ hcy)
  have hadj_step : ∀ i : Fin r, H.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩) :=
    fun i => (hp.2 _ _).mpr (Or.inl rfl)
  have hxa : H.Adj x a := by have h := (hx_iff ⟨0, by omega⟩).mpr (Nat.zero_le _); change H.Adj x (p ⟨0, by omega⟩) at h; rwa [hp0] at h
  have hyb : H.Adj y b := by have h := (hy_iff ⟨r, by omega⟩).mpr (by dsimp only; omega); change H.Adj y (p ⟨r, by omega⟩) at h; rwa [hpr] at h
  have hxy_ne : x ≠ y := fun h => hx_av_b.2 (h ▸ hyb)
  obtain ⟨hxy_adj, hLy_le_Rx⟩ := chordal_pair_nbhd_on_path hch p hp c x y hxy_ne hc_notP hx_notP hy_notP
    hcx hcy Rx Ly ((hx_iff Rx).mpr (le_refl _)) ((hy_iff Ly).mpr (le_refl _))
    (fun i hi => (hx_iff i).mp hi) (fun i hi => (hy_iff i).mp hi)
  let Wca : H.Walk c a := SimpleGraph.Walk.cons hcx (SimpleGraph.Walk.cons hxa .nil)
  let Wbc : H.Walk b c := SimpleGraph.Walk.cons hyb.symm (SimpleGraph.Walk.cons hcy.symm .nil)
  have hWca_av : AvoidsClosedNbhd H b Wca := by
    intro u hu; simp only [Wca, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨hbc.symm, fun h => hnbc h.symm⟩
    · exact hx_av_b
    · exact ⟨hab, hnab⟩
  have hWbc_av : AvoidsClosedNbhd H a Wbc := by
    intro u hu; simp only [Wbc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨hab.symm, fun h => hnab h.symm⟩
    · exact hy_av_a
    · exact ⟨hca, hnca⟩
  have hVcov : ∀ v : Fin n, (∃ i : Fin (r + 1), v = p i) ∨ v = x ∨ v = y ∨ v = c := by
    intro v
    rcases minimal_AT_cover hmin hab hbc hca hnab hnbc hnca P hP_av Wbc hWbc_av Wca hWca_av v with h1 | h2 | h3
    · rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp h1 with ⟨k, rfl, hk⟩
      exact Or.inl ⟨⟨k, by omega⟩, rfl⟩
    · simp only [Wbc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl
      · exact Or.inl ⟨⟨r, by omega⟩, hpr.symm⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · simp only [Wca, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨⟨0, by omega⟩, hp0.symm⟩
  have hRx_eq : Rx.1 = r - 1 := by
    by_contra hne
    have hRx_le : Rx.1 ≤ r - 2 := by omega
    let j0 : Fin (r + 1) := ⟨Rx.1 + 1, by omega⟩
    have hj0_ge2 : 2 ≤ j0.1 := by dsimp only [j0]; omega
    obtain ⟨w1, _, hw1_sup⟩ := walk_of_path_le p hadj_step 0 j0.1 (Nat.zero_le _) (by dsimp only [j0]; omega)
    have hyj0 : H.Adj y (p j0) := (hy_iff j0).mpr (by dsimp only [j0]; omega)
    have hnxj0 : ¬ H.Adj x (p j0) := fun h => by have := (hx_iff j0).mp h; dsimp only [j0] at this; omega
    have hmiss := minimal_AT_cover hmin
      (fun h => by have := congrArg Fin.val (hp.1 (hp0.trans h)); dsimp only [j0] at this; omega)
      (hc_notP j0).1.symm hca
      (fun h => by have h' : H.Adj (p ⟨0, by omega⟩) (p j0) := by rw [hp0]; exact h
                   have := (hp.2 ⟨0, by omega⟩ j0).mp h'; dsimp only [j0] at this; omega)
      (fun h => (hc_notP j0).2 h.symm) hnca
      (w1.copy hp0 rfl)
      (fun u hu => by
        rw [SimpleGraph.Walk.support_copy] at hu
        obtain ⟨k, _, _, rfl⟩ := hw1_sup u hu
        exact ⟨(hc_notP k).1.symm, fun h => (hc_notP k).2 h.symm⟩)
      (SimpleGraph.Walk.cons hyj0.symm (SimpleGraph.Walk.cons hcy.symm .nil))
      (fun u hu => by
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact ⟨fun h => by have := congrArg Fin.val (hp.1 (h.trans hp0.symm)); dsimp only [j0] at this; omega,
            fun h => by have h' : H.Adj (p j0) (p ⟨0, by omega⟩) := by rw [hp0]; exact h
                        have := (hp.2 j0 ⟨0, by omega⟩).mp h'; dsimp only [j0] at this; omega⟩
        · exact hy_av_a
        · exact ⟨hca, hnca⟩)
      Wca
      (fun u hu => by
        simp only [Wca, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact ⟨(hc_notP j0).1, (hc_notP j0).2⟩
        · exact ⟨hx_notP j0, hnxj0⟩
        · exact ⟨fun h => by have := congrArg Fin.val (hp.1 (hp0.trans h)); dsimp only [j0] at this; omega,
            fun h => by have h' : H.Adj (p ⟨0, by omega⟩) (p j0) := by rw [hp0]; exact h
                        have := (hp.2 ⟨0, by omega⟩ j0).mp h'; dsimp only [j0] at this; omega⟩)
      (p ⟨r, by omega⟩)
    rcases hmiss with h1 | h2 | h3
    · rw [SimpleGraph.Walk.support_copy] at h1
      obtain ⟨k, _, hk2, heq⟩ := hw1_sup _ h1
      have := congrArg Fin.val (hp.1 heq); dsimp only [j0] at hk2 this; omega
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h2
      rcases h2 with h | h | h
      · have := congrArg Fin.val (hp.1 h); dsimp only [j0] at this; omega
      · exact hy_notP ⟨r, by omega⟩ h.symm
      · exact (hc_notP ⟨r, by omega⟩).1 h.symm
    · simp only [Wca, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h3
      rcases h3 with h | h | h
      · exact (hc_notP ⟨r, by omega⟩).1 h.symm
      · exact hx_notP ⟨r, by omega⟩ h.symm
      · have := congrArg Fin.val (hp.1 (h.trans hp0.symm)); dsimp only at this; omega
  have hLy_eq : Ly.1 = 1 := by
    by_contra hne
    have hLy_ge2 : 2 ≤ Ly.1 := by omega
    let i0 : Fin (r + 1) := ⟨Ly.1 - 1, by omega⟩
    obtain ⟨w1, _, hw1_sup⟩ := walk_of_path_le p hadj_step i0.1 r (by dsimp only [i0]; omega) (le_refl r)
    have hxi0 : H.Adj x (p i0) := (hx_iff i0).mpr (by dsimp only [i0]; omega)
    have hnyi0 : ¬ H.Adj y (p i0) := fun h => by have := (hy_iff i0).mp h; dsimp only [i0] at this; omega
    have hmiss := minimal_AT_cover hmin
      (fun h => by have := congrArg Fin.val (hp.1 (h.trans hpr.symm)); dsimp only [i0] at this; omega)
      hbc (hc_notP i0).1
      (fun h => by have h' : H.Adj (p i0) (p ⟨r, by omega⟩) := by rw [hpr]; exact h
                   have := (hp.2 i0 ⟨r, by omega⟩).mp h'; dsimp only [i0] at this; omega)
      hnbc (hc_notP i0).2
      (w1.copy rfl hpr)
      (fun u hu => by
        rw [SimpleGraph.Walk.support_copy] at hu
        obtain ⟨k, _, _, rfl⟩ := hw1_sup u hu
        exact ⟨(hc_notP k).1.symm, fun h => (hc_notP k).2 h.symm⟩)
      Wbc
      (fun u hu => by
        simp only [Wbc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact ⟨fun h => by have := congrArg Fin.val (hp.1 (hpr.trans h)); dsimp only [i0] at this; omega,
            fun h => by have h' : H.Adj (p ⟨r, by omega⟩) (p i0) := by rw [hpr]; exact h
                        have := (hp.2 ⟨r, by omega⟩ i0).mp h'; dsimp only [i0] at this; omega⟩
        · exact ⟨hy_notP i0, hnyi0⟩
        · exact ⟨(hc_notP i0).1, (hc_notP i0).2⟩)
      (SimpleGraph.Walk.cons hcx (SimpleGraph.Walk.cons hxi0 .nil))
      (fun u hu => by
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact ⟨hbc.symm, fun h => hnbc h.symm⟩
        · exact hx_av_b
        · exact ⟨fun h => by have := congrArg Fin.val (hp.1 (h.trans hpr.symm)); dsimp only [i0] at this; omega,
            fun h => by have h' : H.Adj (p i0) (p ⟨r, by omega⟩) := by rw [hpr]; exact h
                        have := (hp.2 i0 ⟨r, by omega⟩).mp h'; dsimp only [i0] at this; omega⟩)
      (p ⟨0, by omega⟩)
    rcases hmiss with h1 | h2 | h3
    · rw [SimpleGraph.Walk.support_copy] at h1
      obtain ⟨k, hk1, _, heq⟩ := hw1_sup _ h1
      have := congrArg Fin.val (hp.1 heq); dsimp only [i0] at hk1 this; omega
    · simp only [Wbc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h2
      rcases h2 with h | h | h
      · have := congrArg Fin.val (hp.1 (h.trans hpr.symm)); dsimp only at this; omega
      · exact hy_notP ⟨0, by omega⟩ h.symm
      · exact (hc_notP ⟨0, by omega⟩).1 h.symm
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h3
      rcases h3 with h | h | h
      · exact (hc_notP ⟨0, by omega⟩).1 h.symm
      · exact hx_notP ⟨0, by omega⟩ h.symm
      · have := congrArg Fin.val (hp.1 h); dsimp only [i0] at this; omega
  have hnr4 : n = r + 4 := by
    let Simg := Finset.univ.image p
    have hdisj : x ∉ Simg ∧ y ∉ Simg ∧ c ∉ Simg := by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact hx_notP i hi.symm
      · rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact hy_notP i hi.symm
      · rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact (hc_notP i).1 hi.symm
    have huniv : Finset.univ = insert c (insert y (insert x Simg)) := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_insert, Simg, Finset.mem_image, true_and, true_iff]
      rcases hVcov v with ⟨i, rfl⟩ | rfl | rfl | rfl
      · right; right; right; exact ⟨i, rfl⟩
      · right; right; left; rfl
      · right; left; rfl
      · left; rfl
    have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
    rw [huniv,
      Finset.card_insert_of_notMem (by simp [hdisj.2.2, H.ne_of_adj hcy, H.ne_of_adj hcx]),
      Finset.card_insert_of_notMem (by simp [hdisj.2.1, hxy_ne.symm]),
      Finset.card_insert_of_notMem hdisj.1,
      Finset.card_image_of_injective _ hp.1] at hcard
    simp at hcard; omega
  exact ⟨r, p, x, y, c, by omega, hnr4, hp.1, hx_notP, hy_notP, fun i => (hc_notP i).1,
    hxy_ne, H.ne_of_adj hcx.symm, H.ne_of_adj hcy.symm, hVcov, hp.2,
    fun i => by rw [hx_iff i, hRx_eq],
    fun i => by rw [hy_iff i, hLy_eq],
    hxy_adj, hcx, hcy, fun i => (hc_notP i).2⟩

private lemma classify_umbrella_left {n r : ℕ} {H : SimpleGraph (Fin n)}
    (hch : IsChordal H)
    (hmin : ∀ v : Fin n, ATFree (H.induce ({v}ᶜ : Set (Fin n))))
    {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hnab : ¬ H.Adj a b) (hnbc : ¬ H.Adj b c) (hnca : ¬ H.Adj c a)
    (P : H.Walk a b) (hr : P.length = r) (hr3 : 3 ≤ r)
    (hP_av : AvoidsClosedNbhd H c P)
    (hp : IsInducedPath H r (fun i : Fin (r + 1) => P.getVert i.1))
    (x y : Fin n) (hcx : H.Adj c x) (hcy : H.Adj c y)
    (hx_av_b : x ≠ b ∧ ¬ H.Adj x b) (hy_av_a : y ≠ a ∧ ¬ H.Adj y a)
    (Rx : Fin (r + 1)) (hRx_lt : Rx.1 < r)
    (hx_iff : ∀ i : Fin (r + 1), H.Adj x (P.getVert i.1) ↔ i.1 ≤ Rx.1)
    (hy_iff : ∀ i : Fin (r + 1), H.Adj y (P.getVert i.1) ↔ i.1 = r - 1) :
    IsUmbrellaLike H := by
  classical
  let p : Fin (r + 1) → Fin n := fun i => P.getVert i.1
  have hp0 : p ⟨0, by omega⟩ = a := SimpleGraph.Walk.getVert_zero P
  have hpr : p ⟨r, by omega⟩ = b := by
    change P.getVert r = b; rw [← hr]; exact SimpleGraph.Walk.getVert_length P
  have hc_notP : ∀ i : Fin (r + 1), c ≠ p i ∧ ¬ H.Adj c (p i) := fun i =>
    let h := hP_av (p i) (P.getVert_mem_support i.1); ⟨h.1.symm, fun h' => h.2 h'.symm⟩
  have hx_notP : ∀ i : Fin (r + 1), x ≠ p i := fun i heq => (hc_notP i).2 (heq ▸ hcx)
  have hy_notP : ∀ i : Fin (r + 1), y ≠ p i := fun i heq => (hc_notP i).2 (heq ▸ hcy)
  have hadj_step : ∀ i : Fin r, H.Adj (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩) :=
    fun i => (hp.2 _ _).mpr (Or.inl rfl)
  have hxa : H.Adj x a := by have h := (hx_iff ⟨0, by omega⟩).mpr (Nat.zero_le _); change H.Adj x (p ⟨0, by omega⟩) at h; rwa [hp0] at h
  have hxy_ne : x ≠ y := fun h => hy_av_a.2 (h ▸ hxa)
  obtain ⟨hxy_adj, hLy_le_Rx⟩ := chordal_pair_nbhd_on_path hch p hp c x y hxy_ne hc_notP hx_notP hy_notP
    hcx hcy Rx ⟨r - 1, by omega⟩ ((hx_iff Rx).mpr (le_refl _)) ((hy_iff ⟨r - 1, by omega⟩).mpr rfl)
    (fun i hi => (hx_iff i).mp hi) (fun i hi => le_of_eq ((hy_iff i).mp hi).symm)
  have hRx_eq : Rx.1 = r - 1 := by dsimp only at hLy_le_Rx; omega
  have hyr1 : H.Adj y (p ⟨r - 1, by omega⟩) := (hy_iff ⟨r - 1, by omega⟩).mpr rfl
  have hbr1 : H.Adj b (p ⟨r - 1, by omega⟩) := by
    have h := (hp.2 ⟨r, by omega⟩ ⟨r - 1, by omega⟩).mpr (Or.inr (by dsimp only; omega))
    change H.Adj (p ⟨r, by omega⟩) (p ⟨r - 1, by omega⟩) at h
    rwa [hpr] at h
  let Wca : H.Walk c a := SimpleGraph.Walk.cons hcx (SimpleGraph.Walk.cons hxa .nil)
  let Wbc : H.Walk b c :=
    SimpleGraph.Walk.cons hbr1 (SimpleGraph.Walk.cons hyr1.symm (SimpleGraph.Walk.cons hcy.symm .nil))
  have hWca_av : AvoidsClosedNbhd H b Wca := by
    intro u hu; simp only [Wca, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨hbc.symm, fun h => hnbc h.symm⟩
    · exact hx_av_b
    · exact ⟨hab, hnab⟩
  have hWbc_av : AvoidsClosedNbhd H a Wbc := by
    intro u hu; simp only [Wbc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨hab.symm, fun h => hnab h.symm⟩
    · exact ⟨fun h => by have := congrArg Fin.val (hp.1 (h.trans hp0.symm)); dsimp only at this; omega,
        fun h => by have h' : H.Adj (p ⟨r - 1, by omega⟩) (p ⟨0, by omega⟩) := by rw [hp0]; exact h
                    have := (hp.2 ⟨r - 1, by omega⟩ ⟨0, by omega⟩).mp h'; dsimp only at this; omega⟩
    · exact hy_av_a
    · exact ⟨hca, hnca⟩
  have hVcov : ∀ v : Fin n, (∃ i : Fin (r + 1), v = p i) ∨ v = x ∨ v = y ∨ v = c := by
    intro v
    rcases minimal_AT_cover hmin hab hbc hca hnab hnbc hnca P hP_av Wbc hWbc_av Wca hWca_av v with h1 | h2 | h3
    · rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp h1 with ⟨k, rfl, hk⟩
      exact Or.inl ⟨⟨k, by omega⟩, rfl⟩
    · simp only [Wbc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨⟨r, by omega⟩, hpr.symm⟩
      · exact Or.inl ⟨⟨r - 1, by omega⟩, rfl⟩
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · simp only [Wca, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨⟨0, by omega⟩, hp0.symm⟩
  have hr_eq3 : r = 3 := by
    by_contra hne
    have hr4 : 4 ≤ r := by omega
    obtain ⟨w1, _, hw1_sup⟩ := walk_of_path_le p hadj_step 1 r (by omega) (le_refl r)
    have hxp1 : H.Adj x (p ⟨1, by omega⟩) := (hx_iff ⟨1, by omega⟩).mpr (by dsimp only; omega)
    have hmiss := minimal_AT_cover hmin
      (fun h => by have := congrArg Fin.val (hp.1 (h.trans hpr.symm)); dsimp only at this; omega)
      hbc (hc_notP ⟨1, by omega⟩).1
      (fun h => by have h' : H.Adj (p ⟨1, by omega⟩) (p ⟨r, by omega⟩) := by rw [hpr]; exact h
                   have := (hp.2 ⟨1, by omega⟩ ⟨r, by omega⟩).mp h'; dsimp only at this; omega)
      hnbc (hc_notP ⟨1, by omega⟩).2
      (w1.copy rfl hpr)
      (fun u hu => by
        rw [SimpleGraph.Walk.support_copy] at hu
        obtain ⟨k, _, _, rfl⟩ := hw1_sup u hu
        exact ⟨(hc_notP k).1.symm, fun h => (hc_notP k).2 h.symm⟩)
      Wbc
      (fun u hu => by
        simp only [Wbc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact ⟨fun h => by have := congrArg Fin.val (hp.1 (hpr.trans h)); dsimp only at this; omega,
            fun h => by have h' : H.Adj (p ⟨r, by omega⟩) (p ⟨1, by omega⟩) := by rw [hpr]; exact h
                        have := (hp.2 ⟨r, by omega⟩ ⟨1, by omega⟩).mp h'; dsimp only at this; omega⟩
        · exact ⟨fun h => by have := congrArg Fin.val (hp.1 h); dsimp only at this; omega,
            fun h => by have := (hp.2 ⟨r - 1, by omega⟩ ⟨1, by omega⟩).mp h; dsimp only at this; omega⟩
        · exact ⟨hy_notP ⟨1, by omega⟩, fun h => by have := (hy_iff ⟨1, by omega⟩).mp h; dsimp only at this; omega⟩
        · exact ⟨(hc_notP ⟨1, by omega⟩).1, (hc_notP ⟨1, by omega⟩).2⟩)
      (SimpleGraph.Walk.cons hcx (SimpleGraph.Walk.cons hxp1 .nil))
      (fun u hu => by
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact ⟨hbc.symm, fun h => hnbc h.symm⟩
        · exact hx_av_b
        · exact ⟨fun h => by have := congrArg Fin.val (hp.1 (h.trans hpr.symm)); dsimp only at this; omega,
            fun h => by have h' : H.Adj (p ⟨1, by omega⟩) (p ⟨r, by omega⟩) := by rw [hpr]; exact h
                        have := (hp.2 ⟨1, by omega⟩ ⟨r, by omega⟩).mp h'; dsimp only at this; omega⟩)
      (p ⟨0, by omega⟩)
    rcases hmiss with h1 | h2 | h3
    · rw [SimpleGraph.Walk.support_copy] at h1
      obtain ⟨k, hk1, _, heq⟩ := hw1_sup _ h1
      have := congrArg Fin.val (hp.1 heq); dsimp only at this; omega
    · simp only [Wbc, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h2
      rcases h2 with h | h | h | h
      · have := congrArg Fin.val (hp.1 (h.trans hpr.symm)); dsimp only at this; omega
      · have := congrArg Fin.val (hp.1 h); dsimp only at this; omega
      · exact hy_notP ⟨0, by omega⟩ h.symm
      · exact (hc_notP ⟨0, by omega⟩).1 h.symm
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h3
      rcases h3 with h | h | h
      · exact (hc_notP ⟨0, by omega⟩).1 h.symm
      · exact hx_notP ⟨0, by omega⟩ h.symm
      · have := congrArg Fin.val (hp.1 h); dsimp only at this; omega
  let q : Fin 5 → Fin n := ![a, P.getVert 1, P.getVert 2, y, c]
  have hq_inj : Function.Injective q := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [q] at hij ⊢
    all_goals try (have h1 := congrArg Fin.val (hp.1 (a₁ := ⟨_, by omega⟩) (a₂ := ⟨_, by omega⟩) (hp0.trans hij)); try dsimp only at h1; omega)
    all_goals try (have h1 := congrArg Fin.val (hp.1 (a₁ := ⟨_, by omega⟩) (a₂ := ⟨_, by omega⟩) (hij.trans hp0.symm)); try dsimp only at h1; omega)
    all_goals try (have h1 := congrArg Fin.val (hp.1 (a₁ := ⟨_, by omega⟩) (a₂ := ⟨_, by omega⟩) hij); try dsimp only at h1; omega)
    all_goals try exact (hy_notP ⟨0, by omega⟩ (hp0.trans hij).symm).elim
    all_goals try exact (hy_notP ⟨0, by omega⟩ (hij.trans hp0.symm)).elim
    all_goals try exact (hy_notP ⟨_, by omega⟩ hij.symm).elim
    all_goals try exact (hy_notP ⟨_, by omega⟩ hij).elim
    all_goals try exact ((hc_notP ⟨0, by omega⟩).1 (hp0.trans hij).symm).elim
    all_goals try exact ((hc_notP ⟨0, by omega⟩).1 (hij.trans hp0.symm)).elim
    all_goals try exact ((hc_notP ⟨_, by omega⟩).1 hij.symm).elim
    all_goals try exact ((hc_notP ⟨_, by omega⟩).1 hij).elim
    all_goals try exact (H.ne_of_adj hcy hij).elim
    all_goals try exact (H.ne_of_adj hcy.symm hij).elim
  have hn7 : n = 7 := by
    let Simg := Finset.univ.image p
    have hdisj : x ∉ Simg ∧ y ∉ Simg ∧ c ∉ Simg := by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact hx_notP i hi.symm
      · rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact hy_notP i hi.symm
      · rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact (hc_notP i).1 hi.symm
    have huniv : Finset.univ = insert c (insert y (insert x Simg)) := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_insert, Simg, Finset.mem_image, true_and, true_iff]
      rcases hVcov v with ⟨i, rfl⟩ | rfl | rfl | rfl
      · right; right; right; exact ⟨i, rfl⟩
      · right; right; left; rfl
      · right; left; rfl
      · left; rfl
    have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
    rw [huniv,
      Finset.card_insert_of_notMem (by simp [hdisj.2.2, H.ne_of_adj hcy, H.ne_of_adj hcx]),
      Finset.card_insert_of_notMem (by simp [hdisj.2.1, hxy_ne.symm]),
      Finset.card_insert_of_notMem hdisj.1,
      Finset.card_image_of_injective _ hp.1] at hcard
    simp at hcard; omega
  have hp01 : H.Adj a (P.getVert 1) := by
    have h := (hp.2 ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl rfl)
    change H.Adj (p ⟨0, by omega⟩) (P.getVert 1) at h; rwa [hp0] at h
  have hp12 : H.Adj (P.getVert 1) (P.getVert 2) := (hp.2 ⟨1, by omega⟩ ⟨2, by omega⟩).mpr (Or.inl rfl)
  have hp23 : H.Adj (P.getVert 2) (P.getVert 3) := (hp.2 ⟨2, by omega⟩ ⟨3, by omega⟩).mpr (Or.inl rfl)
  have hnp02 : ¬ H.Adj a (P.getVert 2) := fun h => by
    have h' : H.Adj (p ⟨0, by omega⟩) (p ⟨2, by omega⟩) := by rwa [hp0]
    rw [hp.2] at h'; dsimp only at h'; omega
  have hnp20 : ¬ H.Adj (P.getVert 2) a := fun h => hnp02 h.symm
  have hnp03 : ¬ H.Adj a (P.getVert 3) := fun h => by
    have h' : H.Adj (p ⟨0, by omega⟩) (p ⟨3, by omega⟩) := by rwa [hp0]
    rw [hp.2] at h'; dsimp only at h'; omega
  have hnp30 : ¬ H.Adj (P.getVert 3) a := fun h => hnp03 h.symm
  have hnp13 : ¬ H.Adj (P.getVert 1) (P.getVert 3) := by
    change ¬ H.Adj (p ⟨1, by omega⟩) (p ⟨3, by omega⟩); rw [hp.2]; dsimp only; omega
  have hnp31 : ¬ H.Adj (P.getVert 3) (P.getVert 1) := fun h => hnp13 h.symm
  have hyp2 : H.Adj y (P.getVert 2) := (hy_iff ⟨2, by omega⟩).mpr (by dsimp only; omega)
  have hnyp0 : ¬ H.Adj y a := fun h => by
    have h' : H.Adj y (p ⟨0, by omega⟩) := by rwa [hp0]
    have := (hy_iff ⟨0, by omega⟩).mp h'; dsimp only at this; omega
  have hnp0y : ¬ H.Adj a y := fun h => hnyp0 h.symm
  have hnyp1 : ¬ H.Adj y (P.getVert 1) := fun h => by have := (hy_iff ⟨1, by omega⟩).mp h; dsimp only at this; omega
  have hnp1y : ¬ H.Adj (P.getVert 1) y := fun h => hnyp1 h.symm
  have hnyp3 : ¬ H.Adj y (P.getVert 3) := fun h => by have := (hy_iff ⟨3, by omega⟩).mp h; dsimp only at this; omega
  have hnp3y : ¬ H.Adj (P.getVert 3) y := fun h => hnyp3 h.symm
  have hnxp3 : ¬ H.Adj x (P.getVert 3) := fun h => by have := (hx_iff ⟨3, by omega⟩).mp h; dsimp only at this; omega
  have hncp0 : ¬ H.Adj c a := fun h => (hc_notP ⟨0, by omega⟩).2 (by rwa [hp0])
  have hnp0c : ¬ H.Adj a c := fun h => hncp0 h.symm
  have hncp1 : ¬ H.Adj c (P.getVert 1) := (hc_notP ⟨1, by omega⟩).2
  have hnp1c : ¬ H.Adj (P.getVert 1) c := fun h => hncp1 h.symm
  have hncp2 : ¬ H.Adj c (P.getVert 2) := (hc_notP ⟨2, by omega⟩).2
  have hnp2c : ¬ H.Adj (P.getVert 2) c := fun h => hncp2 h.symm
  have hnp3c : ¬ H.Adj (P.getVert 3) c := fun h => (hc_notP ⟨3, by omega⟩).2 h.symm
  have hx_ne_a : x ≠ a := fun h => hx_notP ⟨0, by omega⟩ (h.trans hp0.symm)
  refine ⟨hn7, q, x, P.getVert 3, hq_inj, ?_, ?_, hx_notP ⟨3, by omega⟩, ?_, ?_, ?_, hnxp3, ?_⟩
  · intro i; fin_cases i
    · exact hx_ne_a
    · exact hx_notP ⟨1, by omega⟩
    · exact hx_notP ⟨2, by omega⟩
    · exact hxy_ne
    · exact H.ne_of_adj hcx.symm
  · intro i; fin_cases i <;> simp [q]
    · exact fun h => by have := congrArg Fin.val (hp.1 (a₁ := ⟨3, by omega⟩) (a₂ := ⟨0, by omega⟩) (h.trans hp0.symm)); dsimp only at this; omega
    · exact fun h => by have := congrArg Fin.val (hp.1 (a₁ := ⟨3, by omega⟩) (a₂ := ⟨1, by omega⟩) h); dsimp only at this; omega
    · exact fun h => by have := congrArg Fin.val (hp.1 (a₁ := ⟨3, by omega⟩) (a₂ := ⟨2, by omega⟩) h); dsimp only at this; omega
    · exact (hy_notP ⟨3, by omega⟩).symm
    · exact (hc_notP ⟨3, by omega⟩).1.symm
  · intro v
    rcases hVcov v with ⟨i, rfl⟩ | rfl | rfl | rfl
    · have : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by omega
      rcases this with hi | hi | hi | hi
      · left; exact ⟨0, by simp [q, p, hi]⟩
      · left; exact ⟨1, by simp [q, p, hi]⟩
      · left; exact ⟨2, by simp [q, p, hi]⟩
      · right; right; simp [p, hi]
    · right; left; rfl
    · left; exact ⟨3, rfl⟩
    · left; exact ⟨4, rfl⟩
  · intro i j; fin_cases i <;> fin_cases j <;>
      simp [q, hp01, hp01.symm, hp12, hp12.symm, hnp02, hnp20,
        hyp2, hyp2.symm, hnyp0, hnp0y, hnyp1, hnp1y,
        hcy, hcy.symm, hncp0, hnp0c, hncp1, hnp1c, hncp2, hnp2c]
  · intro i; fin_cases i <;> simp [q, hxy_adj, hcx.symm]
    · exact hxa
    · exact (hx_iff ⟨1, by omega⟩).mpr (by dsimp only; omega)
    · exact (hx_iff ⟨2, by omega⟩).mpr (by dsimp only; omega)
  · intro i; fin_cases i <;> simp [q, hp23.symm, hnp30, hnp31, hnp3y, hnp3c]

private lemma classify_kill_y1 {n r : ℕ} {H : SimpleGraph (Fin n)}
    (hch : IsChordal H)
    (hmin : ∀ v : Fin n, ATFree (H.induce ({v}ᶜ : Set (Fin n))))
    {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hnab : ¬ H.Adj a b) (hnbc : ¬ H.Adj b c) (hnca : ¬ H.Adj c a)
    (P : H.Walk a b) (hr : P.length = r) (hr3 : 3 ≤ r)
    (hP_av : AvoidsClosedNbhd H c P)
    (hP_min : ∀ w : H.Walk a b, AvoidsClosedNbhd H c w → P.length ≤ w.length)
    (hp : IsInducedPath H r (fun i : Fin (r + 1) => P.getVert i.1))
    (Qb : H.Walk c b) (hQb_av : AvoidsClosedNbhd H a Qb)
    (hQb_min : ∀ w : H.Walk c b, AvoidsClosedNbhd H a w → Qb.length ≤ w.length)
    (hQb_le : Qb.length ≤ P.length)
    (x : Fin n) (hcx : H.Adj c x) (hx_av_b : x ≠ b ∧ ¬ H.Adj x b)
    (hx_left : H.Adj x a ∨ H.Adj x (P.getVert 1))
    (hy_only1 : ∀ i : Fin (P.length + 1), H.Adj (Qb.getVert 1) (P.getVert i.1) ↔ i.1 = 1) :
    False := by
  classical
  let p : Fin (r + 1) → Fin n := fun i => P.getVert i.1
  have hp0 : p ⟨0, by omega⟩ = a := SimpleGraph.Walk.getVert_zero P
  have hpr : p ⟨r, by omega⟩ = b := by
    change P.getVert r = b; rw [← hr]; exact SimpleGraph.Walk.getVert_length P
  have hc_notP : ∀ i : Fin (r + 1), c ≠ p i ∧ ¬ H.Adj c (p i) := fun i =>
    let h := hP_av (p i) (P.getVert_mem_support i.1); ⟨h.1.symm, fun h' => h.2 h'.symm⟩
  have hx_notP : ∀ i : Fin (r + 1), x ≠ p i := fun i heq => (hc_notP i).2 (heq ▸ hcx)
  have hQb_ge2 : 2 ≤ Qb.length := by
    by_contra hlt
    have hle1 : Qb.length ≤ 1 := by omega
    cases Qb with
    | nil => exact hbc rfl
    | cons hadj tail =>
      cases tail with
      | nil => exact hnbc hadj.symm
      | cons _ _ => simp at hle1
  have hcy : H.Adj c (Qb.getVert 1) := by simpa using Qb.adj_getVert_succ (show 0 < Qb.length by omega)
  have hy_notPsup : Qb.getVert 1 ∉ P.support := fun h => (hP_av _ h).2 hcy.symm
  obtain ⟨⟨W', hW'_av, hp2_notW'⟩, hp2_notQb⟩ :=
    p1_shortcut_lemma hch P hP_av hP_min (by omega) Qb hQb_av hQb_min hQb_le hy_notPsup hy_only1
  have hWca_miss : ∃ Wca : H.Walk c a, AvoidsClosedNbhd H b Wca ∧ P.getVert 2 ∉ Wca.support := by
    rcases hx_left with hxa | hxp1
    · refine ⟨SimpleGraph.Walk.cons hcx (SimpleGraph.Walk.cons hxa .nil), ?_, ?_⟩
      · intro u hu
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact ⟨hbc.symm, fun h => hnbc h.symm⟩
        · exact hx_av_b
        · exact ⟨hab, hnab⟩
      · intro hm
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h
        · exact (hc_notP ⟨2, by omega⟩).1 h.symm
        · exact hx_notP ⟨2, by omega⟩ h.symm
        · have := congrArg Fin.val (hp.1 (a₁ := ⟨2, by omega⟩) (a₂ := ⟨0, by omega⟩) (h.trans hp0.symm))
          dsimp only at this; omega
    · have hp1a : H.Adj (p ⟨1, by omega⟩) a := by
        have h := (hp.2 ⟨1, by omega⟩ ⟨0, by omega⟩).mpr (Or.inr rfl); change H.Adj (p ⟨1, by omega⟩) (p ⟨0, by omega⟩) at h; rwa [hp0] at h
      refine ⟨SimpleGraph.Walk.cons hcx (SimpleGraph.Walk.cons hxp1 (SimpleGraph.Walk.cons hp1a .nil)), ?_, ?_⟩
      · intro u hu
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact ⟨hbc.symm, fun h => hnbc h.symm⟩
        · exact hx_av_b
        · exact ⟨fun h => by have := congrArg Fin.val (hp.1 (a₁ := ⟨1, by omega⟩) (a₂ := ⟨r, by omega⟩) (h.trans hpr.symm)); dsimp only at this; omega,
            fun h => by have h' : H.Adj (p ⟨1, by omega⟩) (p ⟨r, by omega⟩) := by rw [hpr]; exact h
                        have := (hp.2 ⟨1, by omega⟩ ⟨r, by omega⟩).mp h'; dsimp only at this; omega⟩
        · exact ⟨hab, hnab⟩
      · intro hm
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h
        · exact (hc_notP ⟨2, by omega⟩).1 h.symm
        · exact hx_notP ⟨2, by omega⟩ h.symm
        · have := congrArg Fin.val (hp.1 (a₁ := ⟨2, by omega⟩) (a₂ := ⟨1, by omega⟩) h); dsimp only at this; omega
        · have := congrArg Fin.val (hp.1 (a₁ := ⟨2, by omega⟩) (a₂ := ⟨0, by omega⟩) (h.trans hp0.symm))
          dsimp only at this; omega
  obtain ⟨Wca, hWca_av, hp2_notWca⟩ := hWca_miss
  have hcov := minimal_AT_cover hmin hab hbc hca hnab hnbc hnca W' hW'_av
    Qb.reverse (fun u hu => hQb_av u (by simpa using hu)) Wca hWca_av (P.getVert 2)
  rcases hcov with h | h | h
  · exact hp2_notW' h
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h; exact hp2_notQb h
  · exact hp2_notWca h

/-- Lekkerkerker-Boland Theorem 2: Every minimal chordal AT graph on Fin n is one of
    T_2, Umbrella, Net_r (r >= 3), or Tent_{r-1} (r >= 2). -/
private lemma minimal_chordal_AT_classify {n : ℕ} (H : SimpleGraph (Fin n))
    (hch : IsChordal H)
    (hAT : ¬ ATFree H)
    (hmin : ∀ v : Fin n, ATFree (H.induce ({v}ᶜ : Set (Fin n)))) :
    IsT2Like H ∨ IsUmbrellaLike H ∨ IsNetLike H ∨ IsTentLike H := by
  classical
  unfold ATFree at hAT; push Not at hAT
  rcases hAT with ⟨a0, b0, c0, hab0, hbc0, hca0, hnab0, hnbc0, hnca0, ex_ab0, ex_bc0, ex_ca0⟩
  obtain ⟨w_ab0, hw_ab0, hmin_ab0⟩ := exists_shortest_avoid_walk ex_ab0
  obtain ⟨w_bc0, hw_bc0, hmin_bc0⟩ := exists_shortest_avoid_walk ex_bc0
  obtain ⟨w_ca0, hw_ca0, hmin_ca0⟩ := exists_shortest_avoid_walk ex_ca0
  have hreord : ∃ (a b c : Fin n)
      (P : H.Walk a b) (Qa : H.Walk c a) (Qb : H.Walk c b),
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ ¬ H.Adj a b ∧ ¬ H.Adj b c ∧ ¬ H.Adj c a ∧
      AvoidsClosedNbhd H c P ∧ (∀ w : H.Walk a b, AvoidsClosedNbhd H c w → P.length ≤ w.length) ∧
      AvoidsClosedNbhd H b Qa ∧ (∀ w : H.Walk c a, AvoidsClosedNbhd H b w → Qa.length ≤ w.length) ∧
      AvoidsClosedNbhd H a Qb ∧ (∀ w : H.Walk c b, AvoidsClosedNbhd H a w → Qb.length ≤ w.length) ∧
      Qa.length ≤ P.length ∧ Qb.length ≤ P.length := by
    have hrev_min : ∀ {u v z : Fin n} (w : H.Walk u v),
        (∀ w' : H.Walk u v, AvoidsClosedNbhd H z w' → w.length ≤ w'.length) →
        ∀ w' : H.Walk v u, AvoidsClosedNbhd H z w' → w.reverse.length ≤ w'.length := by
      intro u v z w hm w' hw'
      rw [SimpleGraph.Walk.length_reverse]
      have := hm w'.reverse (fun x hx => hw' x (by simpa using hx))
      simpa using this
    by_cases h1 : w_bc0.length ≤ w_ab0.length ∧ w_ca0.length ≤ w_ab0.length
    · exact ⟨a0, b0, c0, w_ab0, w_ca0, w_bc0.reverse,
        hab0, hbc0, hca0, hnab0, hnbc0, hnca0,
        hw_ab0, hmin_ab0, hw_ca0, hmin_ca0,
        fun x hx => hw_bc0 x (by simpa using hx), hrev_min w_bc0 hmin_bc0,
        h1.2, by simpa using h1.1⟩
    · by_cases h2 : w_ab0.length ≤ w_bc0.length ∧ w_ca0.length ≤ w_bc0.length
      · exact ⟨b0, c0, a0, w_bc0, w_ab0, w_ca0.reverse,
          hbc0, hca0, hab0, hnbc0, hnca0, hnab0,
          hw_bc0, hmin_bc0, hw_ab0, hmin_ab0,
          fun x hx => hw_ca0 x (by simpa using hx), hrev_min w_ca0 hmin_ca0,
          h2.1, by simpa using h2.2⟩
      · have h3 : w_ab0.length ≤ w_ca0.length ∧ w_bc0.length ≤ w_ca0.length := by omega
        exact ⟨c0, a0, b0, w_ca0, w_bc0, w_ab0.reverse,
          hca0, hab0, hbc0, hnca0, hnab0, hnbc0,
          hw_ca0, hmin_ca0, hw_bc0, hmin_bc0,
          fun x hx => hw_ab0 x (by simpa using hx), hrev_min w_ab0 hmin_ab0,
          h3.2, by simpa using h3.1⟩
  obtain ⟨a, b, c, P, Qa, Qb, hab, hbc, hca, hnab, hnbc, hnca,
    hP_av, hP_min, hQa_av, hQa_min, hQb_av, hQb_min, hQa_le, hQb_le⟩ := hreord
  have hr_ge2 : 2 ≤ P.length := by
    by_contra hlt
    have hle1 : P.length ≤ 1 := by omega
    cases P with
    | nil => exact hab rfl
    | cons hadj tail =>
      cases tail with
      | nil => exact hnab hadj
      | cons _ _ => simp at hle1
  have hQa_ge2 : 2 ≤ Qa.length := by
    by_contra hlt
    have hle1 : Qa.length ≤ 1 := by omega
    cases Qa with
    | nil => exact hca rfl
    | cons hadj tail =>
      cases tail with
      | nil => exact hnca hadj
      | cons _ _ => simp at hle1
  have hQb_ge2 : 2 ≤ Qb.length := by
    by_contra hlt
    have hle1 : Qb.length ≤ 1 := by omega
    cases Qb with
    | nil => exact hbc rfl
    | cons hadj tail =>
      cases tail with
      | nil => exact hnbc hadj.symm
      | cons _ _ => simp at hle1
  have hp0_ind := shortest_avoid_isInducedPath P hP_av hP_min
  by_cases hr2 : P.length = 2
  · right; right; right
    have hp2 : IsInducedPath H 2 (fun i : Fin 3 => P.getVert i.1) := by
      refine ⟨fun i j hij => ?_, fun i j => ?_⟩
      · have := hp0_ind.1 (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
        exact Fin.ext (congrArg (Fin.val : Fin (P.length + 1) → ℕ) this)
      · exact hp0_ind.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    exact classify_r2 hch hmin hab hbc hca hnab hnbc hnca P hP_av hr2 hp2
      Qa hQa_av (by omega) Qb hQb_av (by omega)
  generalize hr_eq : P.length = r
  have hr3 : 3 ≤ r := by omega
  have hp : IsInducedPath H r (fun i : Fin (r + 1) => P.getVert i.1) := hr_eq ▸ hp0_ind
  let p : Fin (r + 1) → Fin n := fun i => P.getVert i.1
  have hp0 : p ⟨0, by omega⟩ = a := SimpleGraph.Walk.getVert_zero P
  have hpr : p ⟨r, by omega⟩ = b := by
    change P.getVert r = b; rw [← hr_eq]; exact SimpleGraph.Walk.getVert_length P
  obtain ⟨hx_nbhdP, hy_nbhdP⟩ := minimal_AT_first_step_hits_P hch hmin hab hbc hca hnab hnbc hnca
    P hP_av hP_min Qa hQa_av hQa_min Qb hQb_av hQb_min
  let x := Qa.getVert 1
  let y := Qb.getVert 1
  have hcx : H.Adj c x := by simpa [x] using Qa.adj_getVert_succ (show 0 < Qa.length by omega)
  have hcy : H.Adj c y := by simpa [y] using Qb.adj_getVert_succ (show 0 < Qb.length by omega)
  have hx_av_b := hQa_av x (Qa.getVert_mem_support 1)
  have hy_av_a := hQb_av y (Qb.getVert_mem_support 1)
  have hc_notP : ∀ i : Fin (r + 1), c ≠ p i ∧ ¬ H.Adj c (p i) := fun i =>
    let h := hP_av (p i) (P.getVert_mem_support i.1); ⟨h.1.symm, fun h' => h.2 h'.symm⟩
  have hx_notP : ∀ i : Fin (r + 1), x ≠ p i := fun i heq => (hc_notP i).2 (heq ▸ hcx)
  have hy_notP : ∀ i : Fin (r + 1), y ≠ p i := fun i heq => (hc_notP i).2 (heq ▸ hcy)
  let Sx := Finset.univ.filter (fun i : Fin (r + 1) => H.Adj x (p i))
  let Sy := Finset.univ.filter (fun i : Fin (r + 1) => H.Adj y (p i))
  have hSx_ne : Sx.Nonempty := by
    rcases hx_nbhdP with ⟨u, hu, hxu⟩
    rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu with ⟨k, rfl, hk⟩
    exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩⟩
  have hSy_ne : Sy.Nonempty := by
    rcases hy_nbhdP with ⟨u, hu, hyu⟩
    rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu with ⟨k, rfl, hk⟩
    exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyu⟩⟩
  obtain ⟨Lx, hLxmem, hLxmin⟩ := Finset.exists_min_image Sx Fin.val hSx_ne
  obtain ⟨Rx, hRxmem, hRxmax⟩ := Finset.exists_max_image Sx Fin.val hSx_ne
  obtain ⟨Ly, hLymem, hLymin⟩ := Finset.exists_min_image Sy Fin.val hSy_ne
  obtain ⟨Ry, hRymem, hRymax⟩ := Finset.exists_max_image Sy Fin.val hSy_ne
  have hx_iff : ∀ i : Fin (r + 1), H.Adj x (p i) ↔ Lx.1 ≤ i.1 ∧ i.1 ≤ Rx.1 := by
    intro i; constructor
    · intro h; exact ⟨hLxmin i (by simp [Sx, h]), hRxmax i (by simp [Sx, h])⟩
    · rintro ⟨h1, h2⟩
      by_cases hiL : i.1 = Lx.1
      · exact (Fin.ext hiL) ▸ (Finset.mem_filter.mp hLxmem).2
      · by_cases hiR : i.1 = Rx.1
        · exact (Fin.ext hiR) ▸ (Finset.mem_filter.mp hRxmem).2
        · exact chordal_adj_interval_on_path hch p hp x hx_notP (by omega) (by omega)
            (Finset.mem_filter.mp hLxmem).2 (Finset.mem_filter.mp hRxmem).2
  have hy_iff : ∀ i : Fin (r + 1), H.Adj y (p i) ↔ Ly.1 ≤ i.1 ∧ i.1 ≤ Ry.1 := by
    intro i; constructor
    · intro h; exact ⟨hLymin i (by simp [Sy, h]), hRymax i (by simp [Sy, h])⟩
    · rintro ⟨h1, h2⟩
      by_cases hiL : i.1 = Ly.1
      · exact (Fin.ext hiL) ▸ (Finset.mem_filter.mp hLymem).2
      · by_cases hiR : i.1 = Ry.1
        · exact (Fin.ext hiR) ▸ (Finset.mem_filter.mp hRymem).2
        · exact chordal_adj_interval_on_path hch p hp y hy_notP (by omega) (by omega)
            (Finset.mem_filter.mp hLymem).2 (Finset.mem_filter.mp hRymem).2
  have hLx_le_Rx : Lx.1 ≤ Rx.1 := hLxmin Rx hRxmem
  have hLy_le_Ry : Ly.1 ≤ Ry.1 := hLymin Ry hRymem
  have hRx_lt_r : Rx.1 < r := by
    by_contra hge
    have hRx_lt : Rx.1 < r + 1 := Rx.isLt
    have hreq : Rx = ⟨r, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hxb := (Finset.mem_filter.mp hRxmem).2
    rw [hreq, hpr] at hxb; exact hx_av_b.2 hxb
  have hLy_gt_0 : 0 < Ly.1 := by
    by_contra hle
    have hLy_lt : Ly.1 < r + 1 := Ly.isLt
    have h0eq : Ly = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hya := (Finset.mem_filter.mp hLymem).2
    rw [h0eq, hp0] at hya; exact hy_av_a.2 hya
  by_cases hx_int : 1 ≤ Lx.1 ∧ Lx.1 ≤ r - 2 ∧ 2 ≤ Rx.1 ∧ Rx.1 ≤ r - 1
  · rcases classify_interior_bridge hmin hab hbc hca hnab hnbc hnca P hr_eq hr3 hP_av hp
        x Lx Rx hcx hx_notP hx_iff hx_int.1 hx_int.2.1 hx_int.2.2.1 hx_int.2.2.2 hLx_le_Rx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  by_cases hy_int : 1 ≤ Ly.1 ∧ Ly.1 ≤ r - 2 ∧ 2 ≤ Ry.1 ∧ Ry.1 ≤ r - 1
  · rcases classify_interior_bridge hmin hab hbc hca hnab hnbc hnca P hr_eq hr3 hP_av hp
        y Ly Ry hcy hy_notP hy_iff hy_int.1 hy_int.2.1 hy_int.2.2.1 hy_int.2.2.2 hLy_le_Ry with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  by_cases hboth : Lx.1 = 0 ∧ Ry.1 = r
  · right; right; right
    exact classify_both_endpoints hch hmin hab hbc hca hnab hnbc hnca P hr_eq hr3 hP_av hp
      x y hcx hcy hx_av_b hy_av_a Rx Ly hRx_lt_r hLy_gt_0
      (fun i => by rw [hx_iff i, hboth.1]; simp)
      (fun i => by rw [hy_iff i, hboth.2]; exact ⟨And.left, fun h => ⟨h, by omega⟩⟩)
  have hx_cases : Lx.1 = 0 ∨ (Lx.1 = 1 ∧ Rx.1 = 1) ∨ (Lx.1 = r - 1 ∧ Rx.1 = r - 1) := by
    by_cases h0 : Lx.1 = 0
    · exact Or.inl h0
    · by_cases hR1 : Rx.1 = 1
      · exact Or.inr (Or.inl ⟨by omega, hR1⟩)
      · by_cases hLr1 : Lx.1 = r - 1
        · exact Or.inr (Or.inr ⟨hLr1, by omega⟩)
        · exfalso; exact hx_int ⟨by omega, by omega, by omega, by omega⟩
  have hy_cases : Ry.1 = r ∨ (Ly.1 = 1 ∧ Ry.1 = 1) ∨ (Ly.1 = r - 1 ∧ Ry.1 = r - 1) := by
    by_cases hr_y : Ry.1 = r
    · exact Or.inl hr_y
    · by_cases hR1 : Ry.1 = 1
      · exact Or.inr (Or.inl ⟨by omega, hR1⟩)
      · by_cases hLr1 : Ly.1 = r - 1
        · exact Or.inr (Or.inr ⟨hLr1, by omega⟩)
        · exfalso; exact hy_int ⟨by omega, by omega, by omega, by omega⟩
  let P' : H.Walk b a := P.reverse
  have hP'_len : P'.length = r := by rw [SimpleGraph.Walk.length_reverse, hr_eq]
  have hP'_get : ∀ i : Fin (r + 1), P'.getVert i.1 = p ⟨r - i.1, by omega⟩ := fun i => by
    simpa [P', p, hr_eq] using SimpleGraph.Walk.getVert_reverse P i.1
  have hP'_av : AvoidsClosedNbhd H c P' := fun u hu => hP_av u (by simpa [P'] using hu)
  have hP'_min : ∀ w : H.Walk b a, AvoidsClosedNbhd H c w → P'.length ≤ w.length := fun w hw => by
    rw [SimpleGraph.Walk.length_reverse]
    have := hP_min w.reverse (fun u hu => hw u (by simpa using hu)); simpa using this
  have hp' : IsInducedPath H r (fun i : Fin (r + 1) => P'.getVert i.1) := by
    refine ⟨fun i j hij => ?_, fun i j => ?_⟩
    · dsimp only at hij
      rw [hP'_get i, hP'_get j] at hij
      have := congrArg Fin.val (hp.1 hij); dsimp only at this; exact Fin.ext (by omega)
    · dsimp only
      rw [hP'_get i, hP'_get j, hp.2]; dsimp only; omega
  rcases hx_cases with hLx0 | ⟨hLx1, hRx1⟩ | ⟨hLxr1, hRxr1⟩
  · rcases hy_cases with hRyr | ⟨hLy1, hRy1⟩ | ⟨hLyr1, hRyr1⟩
    · exact (hboth ⟨hLx0, hRyr⟩).elim
    · exfalso
      have hxa : H.Adj x a := by have h := (hx_iff ⟨0, by omega⟩).mpr (by dsimp only; omega); rwa [hp0] at h
      exact classify_kill_y1 hch hmin hab hbc hca hnab hnbc hnca P hr_eq hr3 hP_av hP_min hp
        Qb hQb_av hQb_min hQb_le x hcx hx_av_b (Or.inl hxa)
        (fun i => by
          have hi : i.1 ≤ r := by omega
          have := hy_iff ⟨i.1, by omega⟩
          change H.Adj (Qb.getVert 1) (P.getVert i.1) ↔ _ at this
          rw [this, hLy1, hRy1]; dsimp only; omega)
    · exact Or.inr (Or.inl (classify_umbrella_left hch hmin hab hbc hca hnab hnbc hnca
        P hr_eq hr3 hP_av hp x y hcx hcy hx_av_b hy_av_a Rx hRx_lt_r
        (fun i => by rw [hx_iff i, hLx0]; simp)
        (fun i => by rw [hy_iff i, hLyr1, hRyr1]; omega)))
  · rcases hy_cases with hRyr | ⟨hLy1, hRy1⟩ | ⟨hLyr1, hRyr1⟩
    · exact Or.inr (Or.inl (classify_umbrella_left hch hmin hab.symm hca.symm hbc.symm
        (fun h => hnab h.symm) (fun h => hnca h.symm) (fun h => hnbc h.symm)
        P' hP'_len hr3 hP'_av hp' y x hcy hcx hy_av_a hx_av_b ⟨r - Ly.1, by omega⟩ (by dsimp only; omega)
        (fun i => by rw [hP'_get i, hy_iff ⟨r - i.1, by omega⟩, hRyr]; dsimp only; omega)
        (fun i => by rw [hP'_get i, hx_iff ⟨r - i.1, by omega⟩, hLx1, hRx1]; dsimp only; omega)))
    · exfalso
      have hxp1 : H.Adj x (P.getVert 1) := (hx_iff ⟨1, by omega⟩).mpr (by dsimp only; omega)
      exact classify_kill_y1 hch hmin hab hbc hca hnab hnbc hnca P hr_eq hr3 hP_av hP_min hp
        Qb hQb_av hQb_min hQb_le x hcx hx_av_b (Or.inr hxp1)
        (fun i => by
          have hi : i.1 ≤ r := by omega
          have := hy_iff ⟨i.1, by omega⟩
          change H.Adj (Qb.getVert 1) (P.getVert i.1) ↔ _ at this
          rw [this, hLy1, hRy1]; dsimp only; omega)
    · exfalso
      have hxy_ne : x ≠ y := fun h => by
        have := (hy_iff ⟨r - 1, by omega⟩).mpr (by dsimp only; omega)
        rw [← h] at this; have := ((hx_iff ⟨r - 1, by omega⟩).mp this).2; dsimp only at this; omega
      have hpair := chordal_pair_nbhd_on_path hch p hp c x y hxy_ne hc_notP hx_notP hy_notP
        hcx hcy Rx Ly (Finset.mem_filter.mp hRxmem).2 (Finset.mem_filter.mp hLymem).2
        (fun i hi => hRxmax i (by simp [Sx, hi])) (fun i hi => hLymin i (by simp [Sy, hi]))
      omega
  · rcases hy_cases with hRyr | ⟨hLy1, hRy1⟩ | ⟨hLyr1, hRyr1⟩
    · exfalso
      have hyb : H.Adj y b := by have h := (hy_iff ⟨r, by omega⟩).mpr (by dsimp only; omega); rwa [hpr] at h
      exact classify_kill_y1 hch hmin hab.symm hca.symm hbc.symm
        (fun h => hnab h.symm) (fun h => hnca h.symm) (fun h => hnbc h.symm)
        P' hP'_len hr3 hP'_av hP'_min hp' Qa hQa_av hQa_min (by omega) y hcy hy_av_a (Or.inl hyb)
        (fun i => by
          have hi : i.1 ≤ r := by omega
          rw [hP'_get ⟨i.1, by omega⟩]
          have := hx_iff ⟨r - i.1, by omega⟩
          change H.Adj (Qa.getVert 1) (p ⟨r - i.1, by omega⟩) ↔ _ at this
          rw [this, hLxr1, hRxr1]; dsimp only; omega)
    · exfalso
      have hxy_ne : x ≠ y := fun h => by
        have := (hy_iff ⟨1, by omega⟩).mpr (by dsimp only; omega)
        rw [← h] at this; have := ((hx_iff ⟨1, by omega⟩).mp this).1; dsimp only at this; omega
      have hpair := chordal_pair_nbhd_on_path hch p hp c y x hxy_ne.symm hc_notP hy_notP hx_notP
        hcy hcx Ry Lx (Finset.mem_filter.mp hRymem).2 (Finset.mem_filter.mp hLxmem).2
        (fun i hi => hRymax i (by simp [Sy, hi])) (fun i hi => hLxmin i (by simp [Sx, hi]))
      omega
    · exfalso
      have hyp'1 : H.Adj y (P'.getVert 1) := by
        rw [hP'_get ⟨1, by omega⟩]; exact (hy_iff ⟨r - 1, by omega⟩).mpr (by dsimp only; omega)
      exact classify_kill_y1 hch hmin hab.symm hca.symm hbc.symm
        (fun h => hnab h.symm) (fun h => hnca h.symm) (fun h => hnbc h.symm)
        P' hP'_len hr3 hP'_av hP'_min hp' Qa hQa_av hQa_min (by omega) y hcy hy_av_a (Or.inr hyp'1)
        (fun i => by
          have hi : i.1 ≤ r := by omega
          rw [hP'_get ⟨i.1, by omega⟩]
          have := hx_iff ⟨r - i.1, by omega⟩
          change H.Adj (Qa.getVert 1) (p ⟨r - i.1, by omega⟩) ↔ _ at this
          rw [this, hLxr1, hRxr1]; dsimp only; omega)

/- ### Section 6: Excluding All 4 Chordal Minimal Non-Interval Families -/

private lemma cardIsoOfSymm {n : ℕ} {G H : SimpleGraph (Fin n)} (σ : Fin n ≃ Fin n)
    (cards : ∀ v : Fin n, Nonempty (G.induce ({v}ᶜ : Set (Fin n)) ≃g H.induce ({σ v}ᶜ : Set (Fin n))))
    (w : Fin n) :
    Nonempty (G.induce ({σ.symm w}ᶜ : Set (Fin n)) ≃g H.induce ({w}ᶜ : Set (Fin n))) := by
  have h := cards (σ.symm w)
  rw [Equiv.apply_symm_apply] at h
  exact h

private lemma deg_of_symm {n : ℕ} {G H : SimpleGraph (Fin n)} (σ : Fin n ≃ Fin n)
    (hdeg_eq : ∀ v : Fin n, G.degree v = H.degree (σ v)) (w : Fin n) :
    G.degree (σ.symm w) = H.degree w := by
  rw [hdeg_eq (σ.symm w), Equiv.apply_symm_apply]

private lemma del_deg_eq {n : ℕ} (K : SimpleGraph (Fin n)) (v w : Fin n) (hw : w ≠ v) :
    (K.induce ({v}ᶜ : Set (Fin n))).degree ⟨w, hw⟩ =
    if K.Adj w v then K.degree w - 1 else K.degree w := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hbij : ((K.induce ({v}ᶜ : Set (Fin n))).neighborFinset ⟨w, hw⟩).card =
      ((K.neighborFinset w).erase v).card := by
    refine Finset.card_bij (fun z _ => z.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      exact Finset.mem_erase.mpr ⟨z.2, (SimpleGraph.mem_neighborFinset K w z.1).mpr hz⟩
    · intro z hz
      rcases Finset.mem_erase.mp hz with ⟨hzv, hzw⟩
      have hadj : K.Adj w z := (SimpleGraph.mem_neighborFinset K w z).mp hzw
      exact ⟨⟨z, hzv⟩, (SimpleGraph.mem_neighborFinset (K.induce ({v}ᶜ : Set (Fin n))) ⟨w, hw⟩ ⟨z, hzv⟩).mpr hadj, rfl⟩
  rw [hbij]
  split_ifs with hadj
  · exact Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset K w v).mpr hadj)
  · rw [Finset.erase_eq_of_notMem (fun h => hadj ((SimpleGraph.mem_neighborFinset K w v).mp h))]

/-- Kill T_2: if H is T2-like and hypomorphic to connected interval G, contradiction. -/
private lemma kill_T2Like {n : ℕ} (G H : SimpleGraph (Fin n))
    (hG : IsInterval G) (hconnG : G.Connected)
    (σ : Fin n ≃ Fin n)
    (cards : ∀ v : Fin n, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (hdeg_eq : ∀ v : Fin n, G.degree v = H.degree (σ v))
    (hT2 : IsT2Like H) : False := by
  classical
  rcases hT2 with ⟨hn7, c, hdeg_c, hdeg_lt, hdel_deg1⟩
  let x := σ.symm c
  have hdeg_x : G.degree x = 3 := (deg_of_symm σ hdeg_eq c).trans hdeg_c
  rcases cardIsoOfSymm σ cards c with ⟨φ⟩
  have hGdel_deg1 : ∀ u : ({x}ᶜ : Set (Fin n)), (G.induce ({x}ᶜ : Set (Fin n))).degree u = 1 :=
    fun u => (φ.degree_eq u).symm.trans (hdel_deg1 (φ u))
  have hmate_ex : ∀ u : Fin n, u ≠ x → ∃! v : Fin n, v ≠ x ∧ G.Adj u v := by
    intro u hu
    have hcard1 : ((G.induce ({x}ᶜ : Set (Fin n))).neighborFinset ⟨u, hu⟩).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hGdel_deg1 ⟨u, hu⟩
    obtain ⟨⟨v, hv⟩, hvset⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨v, ⟨hv, ?_⟩, fun w ⟨hw, huw⟩ => ?_⟩
    · have hmem : (⟨v, hv⟩ : ({x}ᶜ : Set (Fin n))) ∈ (G.induce ({x}ᶜ : Set (Fin n))).neighborFinset ⟨u, hu⟩ := by
        rw [hvset]; simp
      exact (SimpleGraph.mem_neighborFinset (G.induce ({x}ᶜ : Set (Fin n))) ⟨u, hu⟩ ⟨v, hv⟩).mp hmem
    · have hmem : (⟨w, hw⟩ : ({x}ᶜ : Set (Fin n))) ∈ (G.induce ({x}ᶜ : Set (Fin n))).neighborFinset ⟨u, hu⟩ :=
        (SimpleGraph.mem_neighborFinset (G.induce ({x}ᶜ : Set (Fin n))) ⟨u, hu⟩ ⟨w, hw⟩).mpr huw
      rw [hvset, Finset.mem_singleton] at hmem
      exact congrArg Subtype.val hmem
  have hpair_adj_x : ∀ u v : Fin n, u ≠ x → v ≠ x → G.Adj u v → G.Adj x u ∨ G.Adj x v := by
    intro u v hu hv huv
    by_contra hnot
    push Not at hnot
    have hclosed : ∀ z ∈ ({u, v} : Finset (Fin n)), ∀ w : Fin n, G.Adj z w → w ∈ ({u, v} : Finset (Fin n)) := by
      intro z hz w hzw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with hz | hz
      · subst z
        have hwx : w ≠ x := fun h => hnot.1 (h ▸ hzw.symm)
        obtain ⟨v', _, huniq⟩ := hmate_ex u hu
        have h1 : v = v' := huniq v ⟨hv, huv⟩
        have h2 : w = v' := huniq w ⟨hwx, hzw⟩
        right; exact h2.trans h1.symm
      · subst z
        have hwx : w ≠ x := fun h => hnot.2 (h ▸ hzw.symm)
        obtain ⟨u', _, huniq⟩ := hmate_ex v hv
        have h1 : u = u' := huniq u ⟨hu, huv.symm⟩
        have h2 : w = u' := huniq w ⟨hwx, hzw⟩
        left; exact h2.trans h1.symm
    obtain ⟨p⟩ := hconnG u x
    have hstay : ∀ {a b : Fin n} (w : G.Walk a b), a ∈ ({u, v} : Finset (Fin n)) → b ∈ ({u, v} : Finset (Fin n)) := by
      intro a b w; induction w with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hclosed _ ha _ hadj)
    have hx_in := hstay p (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
    rcases hx_in with h | h
    · exact hu h.symm
    · exact hv h.symm
  have hpick : ∀ (F : Finset (Fin n)), x ∈ F → F.card < 7 →
      (∀ z ∈ F, z ≠ x → ∀ w : Fin n, w ≠ x → G.Adj z w → w ∈ F) →
      ∃ a b : Fin n, a ∉ F ∧ b ∉ F ∧ a ≠ b ∧ G.Adj a b ∧ G.Adj x a := by
    intro F hxF hFlt hFclosed
    have hsub_ne : (Finset.univ \ F).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp [hn7]; omega
    obtain ⟨u, hu⟩ := hsub_ne
    have huF : u ∉ F := (Finset.mem_sdiff.mp hu).2
    have hux : u ≠ x := fun h => huF (h ▸ hxF)
    obtain ⟨v, ⟨hvx, huv⟩, _⟩ := hmate_ex u hux
    have hvF : v ∉ F := fun hvF => huF (hFclosed v hvF hvx u hux huv.symm)
    rcases hpair_adj_x u v hux hvx huv with hxu | hxv
    · exact ⟨u, v, huF, hvF, G.ne_of_adj huv, huv, hxu⟩
    · exact ⟨v, u, hvF, huF, (G.ne_of_adj huv).symm, huv.symm, hxv⟩
  obtain ⟨a1, b1, ha1, hb1, hab1, hadj1, hxa1⟩ := hpick {x} (by simp) (by simp) (fun z hz hzx => by simp at hz; exact (hzx hz).elim)
  have hF1_closed : ∀ z ∈ ({x, a1, b1} : Finset (Fin n)), z ≠ x → ∀ w, w ≠ x → G.Adj z w → w ∈ ({x, a1, b1} : Finset (Fin n)) := by
    intro z hz hzx w hwx hzw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with hz | hz | hz
    · exact (hzx hz).elim
    · subst z
      obtain ⟨_, _, huniq⟩ := hmate_ex a1 (by simpa using ha1)
      have : w = b1 := (huniq w ⟨hwx, hzw⟩).trans (huniq b1 ⟨by simpa using hb1, hadj1⟩).symm
      exact Or.inr (Or.inr this)
    · subst z
      obtain ⟨_, _, huniq⟩ := hmate_ex b1 (by simpa using hb1)
      have : w = a1 := (huniq w ⟨hwx, hzw⟩).trans (huniq a1 ⟨by simpa using ha1, hadj1.symm⟩).symm
      exact Or.inr (Or.inl this)
  have hcardF1 : ({x, a1, b1} : Finset (Fin n)).card < 7 := by
    have := Finset.card_insert_le x ({a1, b1} : Finset (Fin n))
    have := Finset.card_le_two (a := a1) (b := b1); omega
  obtain ⟨a2, b2, ha2, hb2, hab2, hadj2, hxa2⟩ := hpick {x, a1, b1} (by simp) hcardF1 hF1_closed
  have hF2_closed : ∀ z ∈ ({x, a1, b1, a2, b2} : Finset (Fin n)), z ≠ x → ∀ w, w ≠ x → G.Adj z w → w ∈ ({x, a1, b1, a2, b2} : Finset (Fin n)) := by
    intro z hz hzx w hwx hzw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    have ha1x : a1 ≠ x := by simpa using ha1
    have hb1x : b1 ≠ x := by simpa using hb1
    have ha2x : a2 ≠ x := fun h => ha2 (by simp [h])
    have hb2x : b2 ≠ x := fun h => hb2 (by simp [h])
    rcases hz with hz | hz | hz | hz | hz
    · exact (hzx hz).elim
    · subst z
      obtain ⟨_, _, huniq⟩ := hmate_ex a1 ha1x
      have : w = b1 := (huniq w ⟨hwx, hzw⟩).trans (huniq b1 ⟨hb1x, hadj1⟩).symm
      tauto
    · subst z
      obtain ⟨_, _, huniq⟩ := hmate_ex b1 hb1x
      have : w = a1 := (huniq w ⟨hwx, hzw⟩).trans (huniq a1 ⟨ha1x, hadj1.symm⟩).symm
      tauto
    · subst z
      obtain ⟨_, _, huniq⟩ := hmate_ex a2 ha2x
      have : w = b2 := (huniq w ⟨hwx, hzw⟩).trans (huniq b2 ⟨hb2x, hadj2⟩).symm
      tauto
    · subst z
      obtain ⟨_, _, huniq⟩ := hmate_ex b2 hb2x
      have : w = a2 := (huniq w ⟨hwx, hzw⟩).trans (huniq a2 ⟨ha2x, hadj2.symm⟩).symm
      tauto
  have hcardF2 : ({x, a1, b1, a2, b2} : Finset (Fin n)).card < 7 := by
    have h1 := Finset.card_insert_le x ({a1, b1, a2, b2} : Finset (Fin n))
    have h2 := Finset.card_insert_le a1 ({b1, a2, b2} : Finset (Fin n))
    have h3 := Finset.card_insert_le b1 ({a2, b2} : Finset (Fin n))
    have h4 := Finset.card_le_two (a := a2) (b := b2); omega
  obtain ⟨a3, b3, ha3, hb3, hab3, hadj3, hxa3⟩ := hpick {x, a1, b1, a2, b2} (by simp) hcardF2 hF2_closed
  have ha12 : a1 ≠ a2 := fun h => ha2 (by simp [h])
  have ha23 : a2 ≠ a3 := fun h => ha3 (by simp [h])
  have ha31 : a3 ≠ a1 := fun h => ha3 (by simp [h])
  have hSsub : ({a1, a2, a3} : Finset (Fin n)) ⊆ G.neighborFinset x := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rw [SimpleGraph.mem_neighborFinset]
    rcases hu with rfl | rfl | rfl <;> assumption
  have hScard3 : ({a1, a2, a3} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [ha12, ha31.symm]), Finset.card_pair ha23]
  have hSx_eq : G.neighborFinset x = {a1, a2, a3} := by
    apply (Finset.eq_of_subset_of_card_le hSsub ?_).symm
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_x, hScard3]
  have hnb1 : ∀ u, G.Adj u b1 ↔ u = a1 := by
    intro u; constructor
    · intro hu
      by_cases hux : u = x
      · subst hux
        have hmem : b1 ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x b1).mpr hu
        rw [hSx_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact (hab1 h.symm).elim
        · exact (ha2 (by simp [h])).elim
        · exact (ha3 (by simp [h])).elim
      · obtain ⟨_, _, huniq⟩ := hmate_ex b1 (by simpa using hb1)
        exact (huniq u ⟨hux, hu.symm⟩).trans (huniq a1 ⟨by simpa using ha1, hadj1.symm⟩).symm
    · rintro rfl; exact hadj1
  have hnb2 : ∀ u, G.Adj u b2 ↔ u = a2 := by
    intro u; constructor
    · intro hu
      by_cases hux : u = x
      · subst hux
        have hmem : b2 ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x b2).mpr hu
        rw [hSx_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact (hb2 (by simp [h])).elim
        · exact (hab2 h.symm).elim
        · exact (ha3 (by simp [h])).elim
      · obtain ⟨_, _, huniq⟩ := hmate_ex b2 (fun h => hb2 (by simp [h]))
        exact (huniq u ⟨hux, hu.symm⟩).trans (huniq a2 ⟨fun h => ha2 (by simp [h]), hadj2.symm⟩).symm
    · rintro rfl; exact hadj2
  have hnb3 : ∀ u, G.Adj u b3 ↔ u = a3 := by
    intro u; constructor
    · intro hu
      by_cases hux : u = x
      · subst hux
        have hmem : b3 ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x b3).mpr hu
        rw [hSx_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact (hb3 (by simp [h])).elim
        · exact (hb3 (by simp [h])).elim
        · exact (hab3 h.symm).elim
      · obtain ⟨_, _, huniq⟩ := hmate_ex b3 (fun h => hb3 (by simp [h]))
        exact (huniq u ⟨hux, hu.symm⟩).trans (huniq a3 ⟨fun h => ha3 (by simp [h]), hadj3.symm⟩).symm
    · rintro rfl; exact hadj3
  have hb12 : b1 ≠ b2 := fun h => hb2 (by simp [h])
  have hb23 : b2 ≠ b3 := fun h => hb3 (by simp [h])
  have hb31 : b3 ≠ b1 := fun h => hb3 (by simp [h])
  apply interval_atFree hG b1 b2 b3
  refine ⟨hb12, hb23, hb31,
    fun h => by rw [hnb2] at h; exact ha2 (by simp [h]),
    fun h => by rw [hnb3] at h; exact ha3 (by simp [h]),
    fun h => by rw [hnb1] at h; exact hb3 (by simp [h]),
    ⟨SimpleGraph.Walk.cons hadj1.symm (SimpleGraph.Walk.cons hxa1.symm
      (SimpleGraph.Walk.cons hxa2 (SimpleGraph.Walk.cons hadj2 .nil))), fun u hu => by
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · exact ⟨hb31.symm, fun h => by rw [hnb3] at h; exact ha3 (by simp [h])⟩
      · exact ⟨fun h => hb3 (by simp [h]), fun h => by rw [hnb3] at h; exact ha31 h.symm⟩
      · exact ⟨fun h => hb3 (by simp [h]), fun h => by rw [hnb3] at h; exact ha3 (by simp [h])⟩
      · exact ⟨fun h => hb3 (by simp [h]), fun h => by rw [hnb3] at h; exact ha23 h⟩
      · exact ⟨hb23, fun h => by rw [hnb3] at h; exact ha3 (by simp [h])⟩⟩,
    ⟨SimpleGraph.Walk.cons hadj2.symm (SimpleGraph.Walk.cons hxa2.symm
      (SimpleGraph.Walk.cons hxa3 (SimpleGraph.Walk.cons hadj3 .nil))), fun u hu => by
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · exact ⟨hb12.symm, fun h => by rw [hnb1] at h; exact hb2 (by simp [h])⟩
      · exact ⟨fun h => ha2 (by simp [h]), fun h => by rw [hnb1] at h; exact ha12 h.symm⟩
      · exact ⟨fun h => hb1 (by simp [h]), fun h => by rw [hnb1] at h; exact ha1 (by simp [h])⟩
      · exact ⟨fun h => ha3 (by simp [h]), fun h => by rw [hnb1] at h; exact ha31 h⟩
      · exact ⟨hb31, fun h => by rw [hnb1] at h; exact hb3 (by simp [h])⟩⟩,
    ⟨SimpleGraph.Walk.cons hadj3.symm (SimpleGraph.Walk.cons hxa3.symm
      (SimpleGraph.Walk.cons hxa1 (SimpleGraph.Walk.cons hadj1 .nil))), fun u hu => by
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · exact ⟨hb23.symm, fun h => by rw [hnb2] at h; exact hb3 (by simp [h])⟩
      · exact ⟨fun h => ha3 (by simp [h]), fun h => by rw [hnb2] at h; exact ha23 h.symm⟩
      · exact ⟨fun h => hb2 (by simp [h]), fun h => by rw [hnb2] at h; exact ha2 (by simp [h])⟩
      · exact ⟨fun h => hb2 (by simp [h]), fun h => by rw [hnb2] at h; exact ha12 h⟩
      · exact ⟨hb12, fun h => by rw [hnb2] at h; exact ha2 (by simp [h])⟩⟩⟩

/-- Kill Umbrella: if H is Umbrella-like and hypomorphic to interval G without isolated vertices, contradiction. -/
private lemma kill_UmbrellaLike {n : ℕ} (G H : SimpleGraph (Fin n))
    (hG : IsInterval G)
    (hnoisoG : ∀ v : Fin n, ∃ u, G.Adj v u)
    (σ : Fin n ≃ Fin n)
    (cards : ∀ v : Fin n, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (hdeg_eq : ∀ v : Fin n, G.degree v = H.degree (σ v))
    (hUmb : IsUmbrellaLike H) : False := by
  classical
  rcases hUmb with ⟨hn7, p, x, y, hp_inj, hx_ne, hy_ne, hxy_ne, hcov, hp_adj, hx_adj, hnxy, hy_adj⟩
  have hnyx : ¬ H.Adj y x := fun h => hnxy h.symm
  have hdeg_y : H.degree y = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : H.neighborFinset y = {p 2} := by
      ext u; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      rcases hcov u with ⟨i, rfl⟩ | rfl | rfl
      · rw [hy_adj]; constructor
        · intro hi; exact congrArg p (Fin.ext hi)
        · intro h; exact congrArg Fin.val (hp_inj h)
      · simp [hnyx, hx_ne 2]
      · simp [hy_ne 2]
    rw [hset, Finset.card_singleton]
  have hdeg_x : H.degree x = 5 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : H.neighborFinset x = Finset.univ.image p := by
      ext u; rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
      rcases hcov u with ⟨i, rfl⟩ | rfl | rfl
      · simp [hx_adj]
      · simp only [H.loopless.irrefl, false_iff, not_exists]; exact fun i h => hx_ne i h.2.symm
      · simp only [hnxy, false_iff, not_exists]; exact fun i h => hy_ne i h.2.symm
    rw [hset, Finset.card_image_of_injective _ hp_inj]; simp
  have hdeg_p2 : H.degree (p 2) = 4 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : H.neighborFinset (p 2) = {p 1, p 3, x, y} := by
      ext u; rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hcov u with ⟨i, rfl⟩ | rfl | rfl
      · rw [hp_adj]; constructor
        · intro h; fin_cases i <;> simp at h ⊢
        · rintro (h | h | h | h)
          · have := congrArg Fin.val (hp_inj h); omega
          · have := congrArg Fin.val (hp_inj h); omega
          · exact (hx_ne i h.symm).elim
          · exact (hy_ne i h.symm).elim
      · simp [(hx_adj 2).symm]
      · simp [((hy_adj 2).mpr rfl).symm]
    rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy_ne]
    · simp [(hx_ne 3).symm, (hy_ne 3).symm]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by have := congrArg Fin.val (hp_inj h); omega, (hx_ne 1).symm, (hy_ne 1).symm⟩
  have hdeg_other : ∀ i : Fin 5, i ≠ 2 → H.degree (p i) = 2 ∨ H.degree (p i) = 3 := by
    intro i hi2
    have hne : H.degree (p i) ≤ 3 ∧ 2 ≤ H.degree (p i) := by
      have hnb_sub : H.neighborFinset (p i) ⊆ {p ⟨i.1 - 1, by omega⟩, p ⟨min (i.1 + 1) 4, by omega⟩, x} := by
        intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hcov u with ⟨j, rfl⟩ | rfl | rfl
        · rw [hp_adj] at hu
          rcases hu with h | h
          · right; left; exact congrArg p (Fin.ext (by dsimp only; omega))
          · left; exact congrArg p (Fin.ext (by dsimp only; omega))
        · right; right; rfl
        · exfalso; have := (hy_adj i).mp hu.symm; exact hi2 (Fin.ext this)
      have hle : H.degree (p i) ≤ 3 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact (Finset.card_le_card hnb_sub).trans
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1))
      have hge : 2 ≤ H.degree (p i) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        let j : Fin 5 := if i.1 = 0 then 1 else ⟨i.1 - 1, by omega⟩
        have hij : H.Adj (p i) (p j) := by
          rw [hp_adj]; dsimp only [j]
          split_ifs with h0
          · left; change i.1 + 1 = 1; omega
          · right; dsimp only; omega
        have hsub2 : ({p j, x} : Finset (Fin n)) ⊆ H.neighborFinset (p i) := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rw [SimpleGraph.mem_neighborFinset]
          rcases hu with rfl | rfl
          · exact hij
          · exact (hx_adj i).symm
        have hcard2 : ({p j, x} : Finset (Fin n)).card = 2 := Finset.card_pair (hx_ne j).symm
        exact hcard2 ▸ Finset.card_le_card hsub2
      exact ⟨hle, hge⟩
    omega
  have huniq_y : ∀ v : Fin n, H.degree v = 1 → v = y := by
    intro v hv
    rcases hcov v with ⟨i, rfl⟩ | rfl | rfl
    · by_cases hi2 : i = 2
      · subst hi2; omega
      · rcases hdeg_other i hi2 with h | h <;> omega
    · omega
    · rfl
  have huniq_p2 : ∀ v : Fin n, H.degree v = 4 → v = p 2 := by
    intro v hv
    rcases hcov v with ⟨i, rfl⟩ | rfl | rfl
    · by_cases hi2 : i = 2
      · subst hi2; rfl
      · rcases hdeg_other i hi2 with h | h <;> omega
    · omega
    · omega
  have hAT_H : IsAT H (p 0) (p 4) y := by
    have hp01 : H.Adj (p 0) (p 1) := (hp_adj 0 1).mpr (Or.inl rfl)
    have hp12 : H.Adj (p 1) (p 2) := (hp_adj 1 2).mpr (Or.inl rfl)
    have hp23 : H.Adj (p 2) (p 3) := (hp_adj 2 3).mpr (Or.inl rfl)
    have hp34 : H.Adj (p 3) (p 4) := (hp_adj 3 4).mpr (Or.inl rfl)
    have hyp2 : H.Adj y (p 2) := (hy_adj 2).mpr rfl
    refine ⟨fun h => by have := congrArg Fin.val (hp_inj h); omega,
      (hy_ne 4).symm, hy_ne 0,
      by rw [hp_adj]; decide,
      fun h => by have := (hy_adj 4).mp h.symm; omega,
      fun h => by have := (hy_adj 0).mp h; omega,
      ⟨SimpleGraph.Walk.cons (hx_adj 0).symm (SimpleGraph.Walk.cons (hx_adj 4) .nil), fun u hu => by
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact ⟨(hy_ne 0).symm, fun h => by have := (hy_adj 0).mp h.symm; omega⟩
        · exact ⟨hxy_ne, hnxy⟩
        · exact ⟨(hy_ne 4).symm, fun h => by have := (hy_adj 4).mp h.symm; omega⟩⟩,
      ⟨SimpleGraph.Walk.cons hp34.symm (SimpleGraph.Walk.cons hp23.symm (SimpleGraph.Walk.cons hyp2.symm .nil)), fun u hu => by
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact ⟨fun h => by have := congrArg Fin.val (hp_inj h); omega, by rw [hp_adj]; decide⟩
        · exact ⟨fun h => by have := congrArg Fin.val (hp_inj h); omega, by rw [hp_adj]; decide⟩
        · exact ⟨fun h => by have := congrArg Fin.val (hp_inj h); omega, by rw [hp_adj]; decide⟩
        · exact ⟨hy_ne 0, fun h => by have := (hy_adj 0).mp h; omega⟩⟩,
      ⟨SimpleGraph.Walk.cons hyp2 (SimpleGraph.Walk.cons hp12.symm (SimpleGraph.Walk.cons hp01.symm .nil)), fun u hu => by
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact ⟨hy_ne 4, fun h => by have := (hy_adj 4).mp h; omega⟩
        · exact ⟨fun h => by have := congrArg Fin.val (hp_inj h); omega, by rw [hp_adj]; decide⟩
        · exact ⟨fun h => by have := congrArg Fin.val (hp_inj h); omega, by rw [hp_adj]; decide⟩
        · exact ⟨fun h => by have := congrArg Fin.val (hp_inj h); omega, by rw [hp_adj]; decide⟩⟩⟩
  let x' := σ.symm x
  let c' := σ.symm (p 2)
  let y' := σ.symm y
  have hdeg_x' : G.degree x' = 5 := (deg_of_symm σ hdeg_eq x).trans hdeg_x
  have hdeg_c' : G.degree c' = 4 := (deg_of_symm σ hdeg_eq (p 2)).trans hdeg_p2
  have hdeg_y' : G.degree y' = 1 := (deg_of_symm σ hdeg_eq y).trans hdeg_y
  have hG_uniq_y' : ∀ v : Fin n, G.degree v = 1 → v = y' := by
    intro v hv
    have hσv : σ v = y := huniq_y (σ v) (by rw [← hdeg_eq v]; exact hv)
    exact σ.injective (by simpa [y'] using hσv)
  have hy'_ne_x' : y' ≠ x' := fun h => by rw [h] at hdeg_y'; omega
  have hc'_ne_x' : c' ≠ x' := fun h => by rw [h] at hdeg_c'; omega
  have hy'_ne_c' : y' ≠ c' := fun h => by rw [h] at hdeg_y'; omega
  rcases cardIsoOfSymm σ cards x with ⟨φ⟩
  have hHx_pos : ∀ u : ({x}ᶜ : Set (Fin n)), 1 ≤ (H.induce ({x}ᶜ : Set (Fin n))).degree u := by
    intro ⟨u, hu⟩
    rw [del_deg_eq H x u hu]
    rcases hcov u with ⟨i, rfl⟩ | rfl | rfl
    · by_cases hi2 : i = 2
      · subst hi2; rw [if_pos (hx_adj 2).symm, hdeg_p2]; omega
      · rw [if_pos (hx_adj i).symm]; rcases hdeg_other i hi2 with h | h <;> omega
    · exact (hu rfl).elim
    · rw [if_neg hnyx, hdeg_y]
  have hnx'y' : ¬ G.Adj x' y' := by
    intro hadj
    have hdeg0 : (G.induce ({x'}ᶜ : Set (Fin n))).degree ⟨y', hy'_ne_x'⟩ = 0 := by
      rw [del_deg_eq G x' y' hy'_ne_x', if_pos hadj.symm, hdeg_y']
    have hpos := hHx_pos (φ ⟨y', hy'_ne_x'⟩)
    have hdeg_img : (H.induce ({x}ᶜ : Set (Fin n))).degree (φ ⟨y', hy'_ne_x'⟩) = 0 := by
      rw [φ.degree_eq, hdeg0]
    omega
  have hx'_all : ∀ v : Fin n, v ≠ x' → (G.Adj x' v ↔ v ≠ y') := by
    intro v hvx'
    have hsub : G.neighborFinset x' ⊆ (Finset.univ.erase x').erase y' := by
      intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu
      exact Finset.mem_erase.mpr ⟨fun h => hnx'y' (h ▸ hu),
        Finset.mem_erase.mpr ⟨(G.ne_of_adj hu).symm, Finset.mem_univ _⟩⟩
    have hcard_rhs : ((Finset.univ.erase x').erase y').card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy'_ne_x', Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp [hn7]
    have heq : G.neighborFinset x' = (Finset.univ.erase x').erase y' := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_x', hcard_rhs]
    rw [← SimpleGraph.mem_neighborFinset, heq, Finset.mem_erase, Finset.mem_erase]
    simp [hvx']
  rcases cardIsoOfSymm σ cards (p 2) with ⟨ψ⟩
  have hHy_deg0 : (H.induce ({p 2}ᶜ : Set (Fin n))).degree ⟨y, hy_ne 2⟩ = 0 := by
    rw [del_deg_eq H (p 2) y (hy_ne 2), if_pos ((hy_adj 2).mpr rfl), hdeg_y]
  let w_sub : ({c'}ᶜ : Set (Fin n)) := ψ.symm ⟨y, hy_ne 2⟩
  have hw_deg0 : (G.induce ({c'}ᶜ : Set (Fin n))).degree w_sub = 0 := by
    dsimp only [w_sub]; rw [ψ.symm.degree_eq, hHy_deg0]
  have hc'y' : G.Adj c' y' := by
    rw [del_deg_eq G c' w_sub.1 w_sub.2] at hw_deg0
    have hw_pos : 1 ≤ G.degree w_sub.1 := by
      obtain ⟨u, hu⟩ := hnoisoG w_sub.1
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr hu⟩
    split_ifs at hw_deg0 with hadj
    · have hw1 : G.degree w_sub.1 = 1 := by omega
      have hwy' : w_sub.1 = y' := hG_uniq_y' w_sub.1 hw1
      exact hwy' ▸ hadj.symm
    · omega
  have hφ_c' : (φ ⟨c', hc'_ne_x'⟩).1 = p 2 := by
    have hdeg_Gc' : (G.induce ({x'}ᶜ : Set (Fin n))).degree ⟨c', hc'_ne_x'⟩ = 3 := by
      rw [del_deg_eq G x' c' hc'_ne_x', if_pos ((hx'_all c' hc'_ne_x').mpr hy'_ne_c'.symm).symm, hdeg_c']
    have hdeg_img : (H.induce ({x}ᶜ : Set (Fin n))).degree (φ ⟨c', hc'_ne_x'⟩) = 3 := by
      rw [φ.degree_eq, hdeg_Gc']
    have h1 := del_deg_eq H x (φ ⟨c', hc'_ne_x'⟩).1 (φ ⟨c', hc'_ne_x'⟩).2
    rw [hdeg_img] at h1
    rcases hcov (φ ⟨c', hc'_ne_x'⟩).1 with ⟨i, hi⟩ | hxe | hye
    · by_cases hi2 : i = 2
      · subst hi2; exact hi
      · rw [hi, if_pos (hx_adj i).symm] at h1
        rcases hdeg_other i hi2 with h | h <;> omega
    · exact ((φ ⟨c', hc'_ne_x'⟩).2 hxe).elim
    · rw [hye, if_neg hnyx, hdeg_y] at h1; omega
  have hφ_y' : (φ ⟨y', hy'_ne_x'⟩).1 = y := by
    have hdeg_Gy' : (G.induce ({x'}ᶜ : Set (Fin n))).degree ⟨y', hy'_ne_x'⟩ = 1 := by
      rw [del_deg_eq G x' y' hy'_ne_x', if_neg (fun h => hnx'y' h.symm), hdeg_y']
    have hdeg_img : (H.induce ({x}ᶜ : Set (Fin n))).degree (φ ⟨y', hy'_ne_x'⟩) = 1 := by
      rw [φ.degree_eq, hdeg_Gy']
    have hadj_img : H.Adj (p 2) (φ ⟨y', hy'_ne_x'⟩).1 := by
      have := φ.map_rel_iff.mpr (show (G.induce ({x'}ᶜ : Set (Fin n))).Adj ⟨c', hc'_ne_x'⟩ ⟨y', hy'_ne_x'⟩ from hc'y')
      change H.Adj (φ ⟨c', hc'_ne_x'⟩).1 (φ ⟨y', hy'_ne_x'⟩).1 at this
      rwa [hφ_c'] at this
    have h1 := del_deg_eq H x (φ ⟨y', hy'_ne_x'⟩).1 (φ ⟨y', hy'_ne_x'⟩).2
    rw [hdeg_img] at h1
    rcases hcov (φ ⟨y', hy'_ne_x'⟩).1 with ⟨i, hi⟩ | hxe | hye
    · rw [hi] at hadj_img h1
      have hi13 : i = 1 ∨ i = 3 := by
        rw [hp_adj] at hadj_img; fin_cases i <;> simp at hadj_img ⊢
      have hdeg3 : H.degree (p i) = 3 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        rcases hi13 with rfl | rfl
        · have hsub : ({p 0, p 2, x} : Finset (Fin n)) ⊆ H.neighborFinset (p 1) := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rw [SimpleGraph.mem_neighborFinset]
            rcases hu with rfl | rfl | rfl
            · exact (hp_adj 1 0).mpr (Or.inr rfl)
            · exact (hp_adj 1 2).mpr (Or.inl rfl)
            · exact (hx_adj 1).symm
          have hc3 : ({p 0, p 2, x} : Finset (Fin n)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair (hx_ne 2).symm]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => by have := congrArg Fin.val (hp_inj h); omega, (hx_ne 0).symm⟩
          have hge : 3 ≤ (H.neighborFinset (p 1)).card := hc3 ▸ Finset.card_le_card hsub
          have hle : (H.neighborFinset (p 1)).card ≤ 3 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            rcases hdeg_other 1 (by decide) with h | h <;> omega
          omega
        · have hsub : ({p 2, p 4, x} : Finset (Fin n)) ⊆ H.neighborFinset (p 3) := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rw [SimpleGraph.mem_neighborFinset]
            rcases hu with rfl | rfl | rfl
            · exact (hp_adj 3 2).mpr (Or.inr rfl)
            · exact (hp_adj 3 4).mpr (Or.inl rfl)
            · exact (hx_adj 3).symm
          have hc3 : ({p 2, p 4, x} : Finset (Fin n)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair (hx_ne 4).symm]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => by have := congrArg Fin.val (hp_inj h); omega, (hx_ne 2).symm⟩
          have hge : 3 ≤ (H.neighborFinset (p 3)).card := hc3 ▸ Finset.card_le_card hsub
          have hle : (H.neighborFinset (p 3)).card ≤ 3 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            rcases hdeg_other 3 (by decide) with h | h <;> omega
          omega
      rw [if_pos (hx_adj i).symm, hdeg3] at h1; omega
    · exact ((φ ⟨y', hy'_ne_x'⟩).2 hxe).elim
    · exact hye
  let fwd : Fin n → Fin n := fun v => if h : v = x' then x else (φ ⟨v, h⟩).1
  let bwd : Fin n → Fin n := fun w => if h : w = x then x' else (φ.symm ⟨w, h⟩).1
  have hΦ_iso : G ≃g H := {
    toFun := fwd
    invFun := bwd
    left_inv := fun v => by
      dsimp only [fwd, bwd]
      by_cases h : v = x'
      · simp [h]
      · simp only [h, ↓reduceDIte]
        rw [dif_neg (show (φ ⟨v, h⟩).1 ≠ x from (φ ⟨v, h⟩).2)]
        exact congrArg Subtype.val (φ.symm_apply_apply ⟨v, h⟩)
    right_inv := fun w => by
      dsimp only [fwd, bwd]
      by_cases h : w = x
      · simp [h]
      · simp only [h, ↓reduceDIte]
        rw [dif_neg (show (φ.symm ⟨w, h⟩).1 ≠ x' from (φ.symm ⟨w, h⟩).2)]
        exact congrArg Subtype.val (φ.apply_symm_apply ⟨w, h⟩)
    map_rel_iff' := fun {u v} => by
      change H.Adj (fwd u) (fwd v) ↔ G.Adj u v
      dsimp only [fwd]
      have hx_H : ∀ w : Fin n, w ≠ x → (H.Adj x w ↔ w ≠ y) := fun w hwx => by
        rcases hcov w with ⟨i, rfl⟩ | rfl | rfl
        · simp [hx_adj i, (hy_ne i).symm]
        · exact (hwx rfl).elim
        · simp [hnxy]
      by_cases hu : u = x' <;> by_cases hv : v = x'
      · subst hu; subst hv; simp
      · subst hu; rw [dif_pos rfl, dif_neg hv]
        rw [hx_H _ (φ ⟨v, hv⟩).2, hx'_all v hv]
        constructor
        · intro hne heq; subst heq; exact hne hφ_y'
        · intro hne heq; exact hne (congrArg Subtype.val (φ.injective (Subtype.ext (heq.trans hφ_y'.symm))))
      · subst hv; rw [dif_neg hu, dif_pos rfl]
        rw [H.adj_comm, G.adj_comm, hx_H _ (φ ⟨u, hu⟩).2, hx'_all u hu]
        constructor
        · intro hne heq; subst heq; exact hne hφ_y'
        · intro hne heq; exact hne (congrArg Subtype.val (φ.injective (Subtype.ext (heq.trans hφ_y'.symm))))
      · rw [dif_neg hu, dif_neg hv]
        exact φ.map_rel_iff
  }
  exact interval_atFree hG _ _ _ (isAT_iso hΦ_iso.symm hAT_H)

/-- Kill Net_r (r >= 3): r = 3 via Kelly triangle count; r >= 4 via card of unique deg-r vertex c. -/
private lemma kill_NetLike {n : ℕ} (hn : 4 ≤ n) (G H : SimpleGraph (Fin n))
    (hG : IsInterval G)
    (hnoisoG : ∀ v : Fin n, ∃ u, G.Adj v u)
    (σ : Fin n ≃ Fin n)
    (cards : ∀ v : Fin n, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (hdeg_eq : ∀ v : Fin n, G.degree v = H.degree (σ v))
    (hNet : IsNetLike H) : False := by
  classical
  rcases hNet with ⟨r, p, c, d, hr3, hnr3, hp_inj, hc_ne, hd_ne, hcd_ne, hcov, hp_adj, hc_adj, hcd, hnd_p⟩
  have hdeg_d : H.degree d = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : H.neighborFinset d = {c} := by
      ext u; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      rcases hcov u with ⟨i, rfl⟩ | rfl | rfl
      · simp [hnd_p i, (hc_ne i).symm]
      · simp [hcd.symm]
      · simp [hcd_ne.symm]
    rw [hset, Finset.card_singleton]
  have hdeg_p0 : H.degree (p ⟨0, by omega⟩) = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnp0c : ¬ H.Adj (p ⟨0, by omega⟩) c := fun h => by have := ((hc_adj ⟨0, by omega⟩).mp h.symm).1; dsimp only at this; omega
    have hnp0d : ¬ H.Adj (p ⟨0, by omega⟩) d := fun h => hnd_p ⟨0, by omega⟩ h.symm
    have hset : H.neighborFinset (p ⟨0, by omega⟩) = {p ⟨1, by omega⟩} := by
      ext u; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      rcases hcov u with ⟨i, hu⟩ | hu | hu
      · rw [hu, hp_adj]; constructor
        · intro h; exact congrArg p (Fin.ext (by dsimp only at h ⊢; omega))
        · intro h; have h1 := congrArg Fin.val (hp_inj h); dsimp only at h1 ⊢; omega
      · rw [hu]; simp only [hnp0c, hc_ne ⟨1, by omega⟩, iff_self]
      · rw [hu]; simp only [hnp0d, hd_ne ⟨1, by omega⟩, iff_self]
    rw [hset, Finset.card_singleton]
  have hdeg_pr : H.degree (p ⟨r, by omega⟩) = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnprc : ¬ H.Adj (p ⟨r, by omega⟩) c := fun h => by have := ((hc_adj ⟨r, by omega⟩).mp h.symm).2; dsimp only at this; omega
    have hnprd : ¬ H.Adj (p ⟨r, by omega⟩) d := fun h => hnd_p ⟨r, by omega⟩ h.symm
    have hset : H.neighborFinset (p ⟨r, by omega⟩) = {p ⟨r - 1, by omega⟩} := by
      ext u; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      rcases hcov u with ⟨i, hu⟩ | hu | hu
      · rw [hu, hp_adj]; constructor
        · intro h; exact congrArg p (Fin.ext (by dsimp only at h ⊢; omega))
        · intro h; have h1 := congrArg Fin.val (hp_inj h); dsimp only at h1 ⊢; omega
      · rw [hu]; simp [hnprc, hc_ne ⟨r - 1, by omega⟩]
      · rw [hu]; simp [hnprd, hd_ne ⟨r - 1, by omega⟩]
    rw [hset, Finset.card_singleton]
  have hdeg_pint : ∀ i : Fin (r + 1), 1 ≤ i.1 → i.1 ≤ r - 1 → H.degree (p i) = 3 := by
    intro i hi1 hi2
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnpid : ¬ H.Adj (p i) d := fun h => hnd_p i h.symm
    have hset : H.neighborFinset (p i) = {p ⟨i.1 - 1, by omega⟩, p ⟨i.1 + 1, by omega⟩, c} := by
      ext u; rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hcov u with ⟨j, rfl⟩ | rfl | rfl
      · rw [hp_adj]; constructor
        · intro h; rcases h with h | h
          · right; left; exact congrArg p (Fin.ext (by dsimp only; omega))
          · left; exact congrArg p (Fin.ext (by dsimp only; omega))
        · rintro (h | h | h)
          · have := congrArg Fin.val (hp_inj h); dsimp only at this; omega
          · have := congrArg Fin.val (hp_inj h); dsimp only at this; omega
          · exact (hc_ne j h.symm).elim
      · simp [((hc_adj i).mpr ⟨hi1, hi2⟩).symm]
      · simp [hnpid, hd_ne ⟨i.1 - 1, by omega⟩, hd_ne ⟨i.1 + 1, by omega⟩, hcd_ne.symm]
    rw [hset, Finset.card_insert_of_notMem, Finset.card_pair (hc_ne _).symm]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => by have := congrArg Fin.val (hp_inj h); dsimp only at this; omega, (hc_ne _).symm⟩
  have hdeg_c : H.degree c = r := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let S_int := (Finset.univ.filter (fun i : Fin (r + 1) => 1 ≤ i.1 ∧ i.1 ≤ r - 1)).image p
    have hset : H.neighborFinset c = insert d S_int := by
      ext u; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert]
      simp only [S_int, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hcov u with ⟨i, rfl⟩ | rfl | rfl
      · rw [hc_adj]; constructor
        · intro hi; right; exact ⟨i, hi, rfl⟩
        · rintro (h | ⟨j, hj, heq⟩)
          · exact (hd_ne i h.symm).elim
          · exact hp_inj heq ▸ hj
      · simp only [H.loopless.irrefl, false_iff, not_or, not_exists, not_and]
        exact ⟨hcd_ne, fun i _ h => hc_ne i h.symm⟩
      · simp [hcd]
    have hd_notS : d ∉ S_int := by
      simp only [S_int, Finset.mem_image]; rintro ⟨i, _, hi⟩; exact hd_ne i hi.symm
    have hcard_filt : (Finset.univ.filter (fun i : Fin (r + 1) => 1 ≤ i.1 ∧ i.1 ≤ r - 1)).card = r - 1 := by
      have hcompl : Finset.univ.filter (fun i : Fin (r + 1) => 1 ≤ i.1 ∧ i.1 ≤ r - 1) =
          (Finset.univ.erase ⟨0, by omega⟩).erase ⟨r, by omega⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq, Fin.ext_iff]
        have hi : i.1 < r + 1 := i.isLt
        constructor <;> (rintro ⟨h1, h2⟩; refine ⟨?_, ?_⟩ <;> omega)
      rw [hcompl, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp
    rw [hset, Finset.card_insert_of_notMem hd_notS, Finset.card_image_of_injective _ hp_inj, hcard_filt]
    omega
  by_cases hr_eq3 : r = 3
  · have hH_tri_pos : 0 < (Finset.univ.filter (fun t : Fin n × Fin n × Fin n =>
        H.Adj t.1 t.2.1 ∧ H.Adj t.2.1 t.2.2 ∧ H.Adj t.2.2 t.1)).card := by
      refine Finset.card_pos.mpr ⟨(c, p ⟨1, by omega⟩, p ⟨2, by omega⟩), ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(hc_adj ⟨1, by omega⟩).mpr (by dsimp only; omega), (hp_adj _ _).mpr (Or.inl rfl),
        ((hc_adj ⟨2, by omega⟩).mpr (by dsimp only; omega)).symm⟩
    have hG_tri_pos : 0 < (Finset.univ.filter (fun t : Fin n × Fin n × Fin n =>
        G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1)).card := by
      rw [kelly_triangles_eq hn G H σ cards]; exact hH_tri_pos
    obtain ⟨⟨u1, u2, u3⟩, htmem⟩ := Finset.card_pos.mp hG_tri_pos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htmem
    obtain ⟨hu12, hu23, hu31⟩ := htmem
    have hne12 : u1 ≠ u2 := G.ne_of_adj hu12
    have hne23 : u2 ≠ u3 := G.ne_of_adj hu23
    have hne31 : u3 ≠ u1 := G.ne_of_adj hu31
    have hdeg_13 : ∀ v : Fin n, G.degree v = 1 ∨ G.degree v = 3 := by
      intro v; rw [hdeg_eq v]
      rcases hcov (σ v) with ⟨i, hi⟩ | h | h
      · rw [hi]
        by_cases hi0 : i.1 = 0
        · left; rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact hdeg_p0
        · by_cases hir : i.1 = r
          · left; rw [show i = ⟨r, by omega⟩ from Fin.ext hir]; exact hdeg_pr
          · right; exact hdeg_pint i (by omega) (by omega)
      · right; rw [h, hdeg_c, hr_eq3]
      · left; rw [h, hdeg_d]
    have hdeg_ge2_of_tri : ∀ a b e : Fin n, G.Adj a b → G.Adj a e → b ≠ e → G.degree a = 3 := by
      intro a b e hab hae hbe
      have hge2 : 2 ≤ G.degree a := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : ({b, e} : Finset (Fin n)) ⊆ G.neighborFinset a := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption
        exact Finset.card_pair hbe ▸ Finset.card_le_card hsub
      rcases hdeg_13 a with h | h <;> omega
    have hdu1 : G.degree u1 = 3 := hdeg_ge2_of_tri u1 u2 u3 hu12 hu31.symm hne23
    have hdu2 : G.degree u2 = 3 := hdeg_ge2_of_tri u2 u1 u3 hu12.symm hu23 hne31.symm
    have hdu3 : G.degree u3 = 3 := hdeg_ge2_of_tri u3 u1 u2 hu31 hu23.symm hne12
    have hcnt3 : (Finset.univ.filter (fun v : Fin n => G.degree v = 3)).card = 3 := by
      have hbij : (Finset.univ.filter (fun v : Fin n => G.degree v = 3)).card =
          (Finset.univ.filter (fun w : Fin n => H.degree w = 3)).card := by
        refine Finset.card_bij (fun v _ => σ v) ?_ (fun _ _ _ _ h => σ.injective h) ?_
        · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          rw [← hdeg_eq v]; exact hv
        · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact ⟨σ.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (deg_of_symm σ hdeg_eq w).trans hw⟩,
            σ.apply_symm_apply w⟩
      rw [hbij]
      have hset3 : Finset.univ.filter (fun w : Fin n => H.degree w = 3) = {c, p ⟨1, by omega⟩, p ⟨2, by omega⟩} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        rcases hcov w with ⟨i, rfl⟩ | rfl | rfl
        · have : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by omega
          rcases this with hi | hi | hi | hi
          · have h1 : H.degree (p i) = 1 := by rw [show i = ⟨0, by omega⟩ from Fin.ext hi]; exact hdeg_p0
            simp only [h1, OfNat.one_ne_ofNat, false_iff, not_or]
            exact ⟨(hc_ne i).symm,
              fun h => by have := congrArg Fin.val (hp_inj h); dsimp only at this; omega,
              fun h => by have := congrArg Fin.val (hp_inj h); dsimp only at this; omega⟩
          · have h3 : H.degree (p i) = 3 := hdeg_pint i (by omega) (by omega)
            simp only [h3, true_iff]; right; left; exact congrArg p (Fin.ext hi)
          · have h3 : H.degree (p i) = 3 := hdeg_pint i (by omega) (by omega)
            simp only [h3, true_iff]; right; right; exact congrArg p (Fin.ext hi)
          · have h1 : H.degree (p i) = 1 := by rw [show i = ⟨r, by omega⟩ from Fin.ext (by dsimp only; omega)]; exact hdeg_pr
            simp only [h1, OfNat.one_ne_ofNat, false_iff, not_or]
            exact ⟨(hc_ne i).symm,
              fun h => by have := congrArg Fin.val (hp_inj h); dsimp only at this; omega,
              fun h => by have := congrArg Fin.val (hp_inj h); dsimp only at this; omega⟩
        · simp [hdeg_c, hr_eq3]
        · simp [hdeg_d, hcd_ne.symm, hd_ne ⟨1, by omega⟩, hd_ne ⟨2, by omega⟩]
      rw [hset3, Finset.card_insert_of_notMem (by simp [hc_ne ⟨1, by omega⟩, hc_ne ⟨2, by omega⟩]),
        Finset.card_pair (fun h => by have := congrArg Fin.val (hp_inj h); dsimp only at this; omega)]
    have hG3_eq : Finset.univ.filter (fun v : Fin n => G.degree v = 3) = {u1, u2, u3} := by
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hv with rfl | rfl | rfl <;> assumption
      · rw [hcnt3, Finset.card_insert_of_notMem (by simp [hne12, hne31.symm]), Finset.card_pair hne23]
    have hdeg1_out : ∀ v : Fin n, v ≠ u1 → v ≠ u2 → v ≠ u3 → G.degree v = 1 := by
      intro v h1 h2 h3
      rcases hdeg_13 v with hd1 | hd3
      · exact hd1
      · exfalso
        have hmem : v ∈ ({u1, u2, u3} : Finset (Fin n)) := by
          rw [← hG3_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd3⟩
        simp [h1, h2, h3] at hmem
    have hex_leaf : ∀ (ui uj uk : Fin n), ({ui, uj, uk} : Finset (Fin n)) = {u1, u2, u3} →
        uj ≠ uk → G.Adj ui uj → G.Adj ui uk → G.degree ui = 3 →
        ∃ a : Fin n, a ∉ ({u1, u2, u3} : Finset (Fin n)) ∧ G.Adj ui a := by
      intro ui uj uk hperm hjk hadj1 hadj2 hdeg
      have hsub : ({uj, uk} : Finset (Fin n)) ⊆ G.neighborFinset ui := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption
      have hcard1 : ((G.neighborFinset ui) \ {uj, uk}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, SimpleGraph.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hjk]
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard1
      have ha_mem : a ∈ (G.neighborFinset ui) \ {uj, uk} := by rw [ha_eq]; simp
      rcases Finset.mem_sdiff.mp ha_mem with ⟨ha_nb, ha_notjk⟩
      have huia : G.Adj ui a := (SimpleGraph.mem_neighborFinset _ _ _).mp ha_nb
      refine ⟨a, fun h => ?_, huia⟩
      rw [← hperm] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with ha | ha | ha
      · rw [ha] at huia; exact G.loopless.irrefl ui huia
      · rw [ha] at ha_notjk; exact ha_notjk (by simp)
      · rw [ha] at ha_notjk; exact ha_notjk (by simp)
    obtain ⟨a1, ha1_out, hu1a1⟩ := hex_leaf u1 u2 u3 rfl hne23 hu12 hu31.symm hdu1
    obtain ⟨a2, ha2_out, hu2a2⟩ := hex_leaf u2 u1 u3 (by ext z; simp; tauto) hne31.symm hu12.symm hu23 hdu2
    obtain ⟨a3, ha3_out, hu3a3⟩ := hex_leaf u3 u1 u2 (by ext z; simp; tauto) hne12 hu31 hu23.symm hdu3
    have hdeg_a : ∀ a : Fin n, a ∉ ({u1, u2, u3} : Finset (Fin n)) → G.degree a = 1 := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      exact hdeg1_out a ha.1 ha.2.1 ha.2.2
    have hnb_a : ∀ (a ui : Fin n), a ∉ ({u1, u2, u3} : Finset (Fin n)) → G.Adj ui a →
        ∀ z, G.Adj z a ↔ z = ui := by
      intro a ui ha huia z; constructor
      · intro hza
        have h1 : (G.neighborFinset a).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg_a a ha
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
        have hz1 : z ∈ ({w} : Finset (Fin n)) := hw ▸ (SimpleGraph.mem_neighborFinset G a z).mpr hza.symm
        have hui1 : ui ∈ ({w} : Finset (Fin n)) := hw ▸ (SimpleGraph.mem_neighborFinset G a ui).mpr huia.symm
        simp at hz1 hui1; exact hz1.trans hui1.symm
      · rintro rfl; exact huia
    have hnb1 := hnb_a a1 u1 ha1_out hu1a1
    have hnb2 := hnb_a a2 u2 ha2_out hu2a2
    have hnb3 := hnb_a a3 u3 ha3_out hu3a3
    have ha12 : a1 ≠ a2 := fun h => hne12 ((hnb2 u1).mp (h ▸ hu1a1))
    have ha23 : a2 ≠ a3 := fun h => hne23 ((hnb3 u2).mp (h ▸ hu2a2))
    have ha31 : a3 ≠ a1 := fun h => hne31 ((hnb1 u3).mp (h ▸ hu3a3))
    have hna12 : ¬ G.Adj a1 a2 := fun h => ha1_out (by have h' := (hnb2 a1).mp h; rw [h']; simp)
    have hna23 : ¬ G.Adj a2 a3 := fun h => ha2_out (by have h' := (hnb3 a2).mp h; rw [h']; simp)
    have hna31 : ¬ G.Adj a3 a1 := fun h => ha3_out (by have h' := (hnb1 a3).mp h; rw [h']; simp)
    apply interval_atFree hG a1 a2 a3
    refine ⟨ha12, ha23, ha31, hna12, hna23, hna31,
      ⟨SimpleGraph.Walk.cons hu1a1.symm (SimpleGraph.Walk.cons hu12 (SimpleGraph.Walk.cons hu2a2 .nil)), fun u hu => by
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hu
        rcases hu with hu | hu | hu | hu <;> subst u
        · exact ⟨ha31.symm, fun h => hna31 h.symm⟩
        · exact ⟨fun h => ha3_out (by rw [← h]; simp), fun h => hne31 ((hnb3 u1).mp h).symm⟩
        · exact ⟨fun h => ha3_out (by rw [← h]; simp), fun h => hne23 ((hnb3 u2).mp h)⟩
        · exact ⟨ha23, hna23⟩⟩,
      ⟨SimpleGraph.Walk.cons hu2a2.symm (SimpleGraph.Walk.cons hu23 (SimpleGraph.Walk.cons hu3a3 .nil)), fun u hu => by
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hu
        rcases hu with hu | hu | hu | hu <;> subst u
        · exact ⟨ha12.symm, fun h => hna12 h.symm⟩
        · exact ⟨fun h => ha1_out (by rw [← h]; simp), fun h => hne12 ((hnb1 u2).mp h).symm⟩
        · exact ⟨fun h => ha1_out (by rw [← h]; simp), fun h => hne31 ((hnb1 u3).mp h)⟩
        · exact ⟨ha31, hna31⟩⟩,
      ⟨SimpleGraph.Walk.cons hu3a3.symm (SimpleGraph.Walk.cons hu31 (SimpleGraph.Walk.cons hu1a1 .nil)), fun u hu => by
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hu
        rcases hu with hu | hu | hu | hu <;> subst u
        · exact ⟨ha23.symm, fun h => hna23 h.symm⟩
        · exact ⟨fun h => ha2_out (by rw [← h]; simp), fun h => hne23 ((hnb2 u3).mp h).symm⟩
        · exact ⟨fun h => ha2_out (by rw [← h]; simp), fun h => hne12 ((hnb2 u1).mp h)⟩
        · exact ⟨ha12, hna12⟩⟩⟩
  · have hr4 : 4 ≤ r := by omega
    let c' := σ.symm c
    have hdeg_c' : G.degree c' = r := (deg_of_symm σ hdeg_eq c).trans hdeg_c
    have hno_deg2 : ∀ v : Fin n, G.degree v ≠ 2 := by
      intro v; rw [hdeg_eq v]
      rcases hcov (σ v) with ⟨i, hi⟩ | h | h
      · rw [hi]
        by_cases hi0 : i.1 = 0
        · have h1 : H.degree (p i) = 1 := by rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact hdeg_p0
          omega
        · by_cases hir : i.1 = r
          · have h1 : H.degree (p i) = 1 := by rw [show i = ⟨r, by omega⟩ from Fin.ext hir]; exact hdeg_pr
            omega
          · have h3 : H.degree (p i) = 3 := hdeg_pint i (by omega) (by omega)
            omega
      · rw [h, hdeg_c]; omega
      · rw [h, hdeg_d]; omega
    rcases cardIsoOfSymm σ cards c with ⟨φ⟩
    let q : Fin (r + 1) → Fin n := fun i => (φ.symm ⟨p i, (hc_ne i).symm⟩).1
    let d' : Fin n := (φ.symm ⟨d, hcd_ne.symm⟩).1
    have hq_ne_c' : ∀ i : Fin (r + 1), q i ≠ c' := fun i => (φ.symm ⟨p i, (hc_ne i).symm⟩).2
    have hd'_ne_c' : d' ≠ c' := (φ.symm ⟨d, hcd_ne.symm⟩).2
    have hq_inj : Function.Injective q := fun i j hij =>
      hp_inj (congrArg Subtype.val (φ.symm.injective (Subtype.ext hij)))
    have hd'_ne_q : ∀ i : Fin (r + 1), d' ≠ q i := fun i heq =>
      hd_ne i (congrArg Subtype.val (φ.symm.injective (Subtype.ext heq)))
    have hq_adj : ∀ i j : Fin (r + 1), G.Adj (q i) (q j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
      intro i j
      change (G.induce ({c'}ᶜ : Set (Fin n))).Adj (φ.symm ⟨p i, (hc_ne i).symm⟩) (φ.symm ⟨p j, (hc_ne j).symm⟩) ↔ _
      rw [φ.symm.map_rel_iff]; exact hp_adj i j
    have hnd'_q : ∀ i : Fin (r + 1), ¬ G.Adj d' (q i) := by
      intro i hadj
      have h1 : (G.induce ({c'}ᶜ : Set (Fin n))).Adj (φ.symm ⟨d, hcd_ne.symm⟩) (φ.symm ⟨p i, (hc_ne i).symm⟩) := hadj
      rw [φ.symm.map_rel_iff] at h1; exact hnd_p i h1
    have hc'd' : G.Adj c' d' := by
      have hHd0 : (H.induce ({c}ᶜ : Set (Fin n))).degree ⟨d, hcd_ne.symm⟩ = 0 := by
        rw [del_deg_eq H c d hcd_ne.symm, if_pos hcd.symm, hdeg_d]
      have hGd0 : (G.induce ({c'}ᶜ : Set (Fin n))).degree ⟨d', hd'_ne_c'⟩ = 0 := by
        change (G.induce ({c'}ᶜ : Set (Fin n))).degree (φ.symm ⟨d, hcd_ne.symm⟩) = 0
        rw [φ.symm.degree_eq, hHd0]
      rw [del_deg_eq G c' d' hd'_ne_c'] at hGd0
      split_ifs at hGd0 with hadj
      · exact hadj.symm
      · exfalso
        obtain ⟨u, hu⟩ := hnoisoG d'
        have : 0 < G.degree d' := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr hu⟩
        omega
    have hc'q_int : ∀ i : Fin (r + 1), 1 ≤ i.1 → i.1 ≤ r - 1 → G.Adj c' (q i) := by
      intro i hi1 hi2
      have hHp2 : (H.induce ({c}ᶜ : Set (Fin n))).degree ⟨p i, (hc_ne i).symm⟩ = 2 := by
        rw [del_deg_eq H c (p i) (hc_ne i).symm, if_pos ((hc_adj i).mpr ⟨hi1, hi2⟩).symm, hdeg_pint i hi1 hi2]
      have hGq2 : (G.induce ({c'}ᶜ : Set (Fin n))).degree ⟨q i, hq_ne_c' i⟩ = 2 := by
        change (G.induce ({c'}ᶜ : Set (Fin n))).degree (φ.symm ⟨p i, (hc_ne i).symm⟩) = 2
        rw [φ.symm.degree_eq, hHp2]
      rw [del_deg_eq G c' (q i) (hq_ne_c' i)] at hGq2
      split_ifs at hGq2 with hadj
      · exact hadj.symm
      · exact (hno_deg2 (q i) hGq2).elim
    let S_nb := insert d' ((Finset.univ.filter (fun i : Fin (r + 1) => 1 ≤ i.1 ∧ i.1 ≤ r - 1)).image q)
    have hS_sub : S_nb ⊆ G.neighborFinset c' := by
      intro u hu; rw [SimpleGraph.mem_neighborFinset]
      simp only [S_nb, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with rfl | ⟨i, ⟨hi1, hi2⟩, rfl⟩
      · exact hc'd'
      · exact hc'q_int i hi1 hi2
    have hS_card : S_nb.card = r := by
      have hd'_not : d' ∉ (Finset.univ.filter (fun i : Fin (r + 1) => 1 ≤ i.1 ∧ i.1 ≤ r - 1)).image q := by
        simp only [Finset.mem_image]; rintro ⟨i, _, hi⟩; exact hd'_ne_q i hi.symm
      have hcf : (Finset.univ.filter (fun i : Fin (r + 1) => 1 ≤ i.1 ∧ i.1 ≤ r - 1)).card = r - 1 := by
        have hcompl : Finset.univ.filter (fun i : Fin (r + 1) => 1 ≤ i.1 ∧ i.1 ≤ r - 1) =
            (Finset.univ.erase ⟨0, by omega⟩).erase ⟨r, by omega⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq, Fin.ext_iff]
          have hi : i.1 < r + 1 := i.isLt
          constructor <;> (rintro ⟨h1, h2⟩; refine ⟨?_, ?_⟩ <;> omega)
        rw [hcompl, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
      rw [Finset.card_insert_of_notMem hd'_not, Finset.card_image_of_injective _ hq_inj, hcf]; omega
    have hnb_c' : G.neighborFinset c' = S_nb := by
      apply (Finset.eq_of_subset_of_card_le hS_sub ?_).symm
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_c', hS_card]
    have hnc'q0 : ¬ G.Adj c' (q ⟨0, by omega⟩) := by
      intro h; have hmem : q ⟨0, by omega⟩ ∈ S_nb := hnb_c' ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr h
      simp only [S_nb, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with h | ⟨j, ⟨hj1, _⟩, heq⟩
      · exact hd'_ne_q ⟨0, by omega⟩ h.symm
      · have := congrArg Fin.val (hq_inj heq); dsimp only at this; omega
    have hnc'qr : ¬ G.Adj c' (q ⟨r, by omega⟩) := by
      intro h; have hmem : q ⟨r, by omega⟩ ∈ S_nb := hnb_c' ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr h
      simp only [S_nb, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with h | ⟨j, ⟨_, hj2⟩, heq⟩
      · exact hd'_ne_q ⟨r, by omega⟩ h.symm
      · have := congrArg Fin.val (hq_inj heq); dsimp only at this; omega
    obtain ⟨wP, _, hwP_sup⟩ := walk_of_path_le q (fun i => (hq_adj _ _).mpr (Or.inl rfl)) 0 r (Nat.zero_le _) (le_refl r)
    have hq01 : G.Adj (q ⟨0, by omega⟩) (q ⟨1, by omega⟩) := (hq_adj _ _).mpr (Or.inl rfl)
    have hqr1 : G.Adj (q ⟨r, by omega⟩) (q ⟨r - 1, by omega⟩) := (hq_adj _ _).mpr (Or.inr (by dsimp only; omega))
    have hc'qr1 : G.Adj c' (q ⟨r - 1, by omega⟩) := hc'q_int ⟨r - 1, by omega⟩ (by dsimp only; omega) (le_refl _)
    have hc'q1 : G.Adj c' (q ⟨1, by omega⟩) := hc'q_int ⟨1, by omega⟩ (le_refl _) (by dsimp only; omega)
    apply interval_atFree hG (q ⟨0, by omega⟩) (q ⟨r, by omega⟩) d'
    refine ⟨fun h => by have := congrArg Fin.val (hq_inj h); dsimp only at this; omega,
      (hd'_ne_q ⟨r, by omega⟩).symm, hd'_ne_q ⟨0, by omega⟩,
      by rw [hq_adj]; dsimp only; omega,
      fun h => hnd'_q ⟨r, by omega⟩ h.symm, hnd'_q ⟨0, by omega⟩,
      ⟨wP, fun u hu => by
        obtain ⟨k, _, _, rfl⟩ := hwP_sup u hu
        exact ⟨(hd'_ne_q k).symm, fun h => hnd'_q k h.symm⟩⟩,
      ⟨SimpleGraph.Walk.cons hqr1 (SimpleGraph.Walk.cons hc'qr1.symm (SimpleGraph.Walk.cons hc'd' .nil)), fun u hu => by
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact ⟨fun h => by have := congrArg Fin.val (hq_inj h); dsimp only at this; omega,
            by rw [hq_adj]; dsimp only; omega⟩
        · exact ⟨fun h => by have := congrArg Fin.val (hq_inj h); dsimp only at this; omega,
            by rw [hq_adj]; dsimp only; omega⟩
        · exact ⟨(hq_ne_c' ⟨0, by omega⟩).symm, hnc'q0⟩
        · exact ⟨hd'_ne_q ⟨0, by omega⟩, hnd'_q ⟨0, by omega⟩⟩⟩,
      ⟨SimpleGraph.Walk.cons hc'd'.symm (SimpleGraph.Walk.cons hc'q1 (SimpleGraph.Walk.cons hq01.symm .nil)), fun u hu => by
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact ⟨hd'_ne_q ⟨r, by omega⟩, hnd'_q ⟨r, by omega⟩⟩
        · exact ⟨(hq_ne_c' ⟨r, by omega⟩).symm, hnc'qr⟩
        · exact ⟨fun h => by have := congrArg Fin.val (hq_inj h); dsimp only at this; omega,
            by rw [hq_adj]; dsimp only; omega⟩
        · exact ⟨fun h => by have := congrArg Fin.val (hq_inj h); dsimp only at this; omega,
            by rw [hq_adj]; dsimp only; omega⟩⟩⟩

/-- Kill Tent_1 (r = 2, n = 6, degree sequence [2,2,2,4,4,4]). -/
private lemma kill_TentLike_r2 {n : ℕ} (hn6 : n = 6) (G : SimpleGraph (Fin n))
    (hG : IsInterval G)
    (hdeg_24 : ∀ v : Fin n, G.degree v = 2 ∨ G.degree v = 4)
    (hcnt2 : (Finset.univ.filter (fun v : Fin n => G.degree v = 2)).card = 3) : False := by
  let A := Finset.univ.filter (fun v : Fin n => G.degree v = 2)
  let X := Finset.univ.filter (fun v : Fin n => G.degree v = 4)
  have hXcard : X.card = 3 := by
    have hdisj : Disjoint A X := by
      rw [Finset.disjoint_left]; intro v hvA hvX
      simp only [A, X, Finset.mem_filter] at hvA hvX; omega
    have hunion : A ∪ X = Finset.univ := by
      ext v; simp only [A, X, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hdeg_24 v
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcnt2] at htot; simp [hn6] at htot; omega
  have hmiss_ex : ∀ u ∈ X, ∃! m : Fin n, m ≠ u ∧ ¬ G.Adj u m := by
    intro u hu
    have hdu : G.degree u = 4 := (Finset.mem_filter.mp hu).2
    have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun z hz =>
      Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hz)).symm, Finset.mem_univ _⟩
    have hcard1 : ((Finset.univ.erase u) \ G.neighborFinset u).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
        SimpleGraph.card_neighborFinset_eq_degree, hdu]; simp [hn6]
    obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hcard1
    have hm_mem : m ∈ (Finset.univ.erase u) \ G.neighborFinset u := by rw [hm_eq]; simp
    rcases Finset.mem_sdiff.mp hm_mem with ⟨hmu, hnm⟩
    refine ⟨m, ⟨(Finset.mem_erase.mp hmu).1, fun h => hnm ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)⟩,
      fun w ⟨hwu, hnw⟩ => ?_⟩
    have hw_mem : w ∈ ({m} : Finset (Fin n)) := hm_eq ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ _⟩, fun h => hnw ((SimpleGraph.mem_neighborFinset _ _ _).mp h)⟩
    exact Finset.mem_singleton.mp hw_mem
  obtain ⟨u1, u2, u3, hu12, hu13, hu23, hXeq⟩ := Finset.card_eq_three.mp hXcard
  have hu1X : u1 ∈ X := by rw [hXeq]; simp
  have hu2X : u2 ∈ X := by rw [hXeq]; simp
  have hu3X : u3 ∈ X := by rw [hXeq]; simp
  have hX_clique : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → G.Adj a b := by
    intro a ha b hb hab
    by_contra hnab
    have hex_c : ∃ e ∈ X, e ≠ a ∧ e ≠ b := by
      have hpos : 0 < (X \ {a, b}).card := by
        rw [Finset.card_sdiff_of_subset (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption),
          hXcard, Finset.card_pair hab]; omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      rcases Finset.mem_sdiff.mp he with ⟨heX, heab⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at heab
      exact ⟨e, heX, heab.1, heab.2⟩
    obtain ⟨e, heX, hea, heb⟩ := hex_c
    have hA_nb : ∀ z ∈ A, G.neighborFinset z = {a, b} := by
      intro z hz
      have hza : z ≠ a := fun h => by
        have := (Finset.mem_filter.mp hz).2; have := (Finset.mem_filter.mp ha).2; rw [h] at *; omega
      have hzb : z ≠ b := fun h => by
        have := (Finset.mem_filter.mp hz).2; have := (Finset.mem_filter.mp hb).2; rw [h] at *; omega
      have haz : G.Adj a z := by
        by_contra hn
        obtain ⟨_, _, huniq⟩ := hmiss_ex a ha
        exact hzb ((huniq z ⟨hza, hn⟩).trans (huniq b ⟨hab.symm, hnab⟩).symm)
      have hbz : G.Adj b z := by
        by_contra hn
        obtain ⟨_, _, huniq⟩ := hmiss_ex b hb
        exact hza ((huniq z ⟨hzb, hn⟩).trans (huniq a ⟨hab, fun h => hnab h.symm⟩).symm)
      have hsub : ({a, b} : Finset (Fin n)) ⊆ G.neighborFinset z := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [SimpleGraph.mem_neighborFinset]
        rcases hw with rfl | rfl
        · exact haz.symm
        · exact hbz.symm
      apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hz).2, Finset.card_pair hab]
    have he_sub : G.neighborFinset e ⊆ {a, b} := by
      intro z hz; rw [SimpleGraph.mem_neighborFinset] at hz
      by_cases hzA : z ∈ A
      · have he_in : e ∈ ({a, b} : Finset (Fin n)) :=
          (hA_nb z hzA) ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hz.symm
        simp [hea, heb] at he_in
      · have hzX : z ∈ X := by
          simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hdeg_24 z with h2 | h4
          · exact (hzA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)).elim
          · exact h4
        have hne_ze : z ≠ e := (G.ne_of_adj hz).symm
        have hXabe : X = {a, b, e} := by
          apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> assumption
          · rw [hXcard, Finset.card_insert_of_notMem (by simp [hab, hea.symm]), Finset.card_pair heb.symm]
        rw [hXabe] at hzX
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzX ⊢
        rcases hzX with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact (hne_ze h).elim
    have hle2 : G.degree e ≤ 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card he_sub).trans Finset.card_le_two
    have h4 := (Finset.mem_filter.mp heX).2; omega
  obtain ⟨a1, ⟨ha1_ne, hnu1a1⟩, huniq1⟩ := hmiss_ex u1 hu1X
  obtain ⟨a2, ⟨ha2_ne, hnu2a2⟩, huniq2⟩ := hmiss_ex u2 hu2X
  obtain ⟨a3, ⟨ha3_ne, hnu3a3⟩, huniq3⟩ := hmiss_ex u3 hu3X
  have ha1A : a1 ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hdeg_24 a1 with h2 | h4
    · exact h2
    · exfalso; exact hnu1a1 (hX_clique u1 hu1X a1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩) ha1_ne.symm)
  have ha2A : a2 ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hdeg_24 a2 with h2 | h4
    · exact h2
    · exfalso; exact hnu2a2 (hX_clique u2 hu2X a2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩) ha2_ne.symm)
  have ha3A : a3 ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hdeg_24 a3 with h2 | h4
    · exact h2
    · exfalso; exact hnu3a3 (hX_clique u3 hu3X a3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩) ha3_ne.symm)
  have hA_not_all3 : ∀ z ∈ A, z = a1 ∨ z = a2 ∨ z = a3 := by
    intro z hz
    by_contra hnot; push Not at hnot
    have hzu1 : z ≠ u1 := fun h => by have := (Finset.mem_filter.mp hz).2; have := (Finset.mem_filter.mp hu1X).2; rw [h] at *; omega
    have hzu2 : z ≠ u2 := fun h => by have := (Finset.mem_filter.mp hz).2; have := (Finset.mem_filter.mp hu2X).2; rw [h] at *; omega
    have hzu3 : z ≠ u3 := fun h => by have := (Finset.mem_filter.mp hz).2; have := (Finset.mem_filter.mp hu3X).2; rw [h] at *; omega
    have h1 : G.Adj z u1 := by by_contra hn; exact hnot.1 (huniq1 z ⟨hzu1, fun h => hn h.symm⟩)
    have h2 : G.Adj z u2 := by by_contra hn; exact hnot.2.1 (huniq2 z ⟨hzu2, fun h => hn h.symm⟩)
    have h3 : G.Adj z u3 := by by_contra hn; exact hnot.2.2 (huniq3 z ⟨hzu3, fun h => hn h.symm⟩)
    have hsub : X ⊆ G.neighborFinset z := by
      rw [hXeq]; intro w hw; simp at hw; rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl | rfl <;> assumption
    have hge3 : 3 ≤ G.degree z := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hXcard]; exact Finset.card_le_card hsub
    have h2z := (Finset.mem_filter.mp hz).2; omega
  have hAeq : A = {a1, a2, a3} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hA_not_all3 z, fun h => by rcases h with rfl | rfl | rfl <;> assumption⟩
  have hcard_a : ({a1, a2, a3} : Finset (Fin n)).card = 3 := hAeq ▸ hcnt2
  have ha12 : a1 ≠ a2 := by
    intro h; rw [h, Finset.insert_idem] at hcard_a
    have := Finset.card_le_two (a := a2) (b := a3); omega
  have ha23 : a2 ≠ a3 := by
    intro h; rw [h, Finset.pair_eq_singleton] at hcard_a
    have := Finset.card_le_two (a := a1) (b := a3); omega
  have ha31 : a3 ≠ a1 := by
    intro h; rw [h] at hcard_a
    have hle : ({a1, a2, a1} : Finset (Fin n)).card ≤ 2 := by
      have : ({a1, a2, a1} : Finset (Fin n)) = {a1, a2} := by ext z; simp; tauto
      rw [this]; exact Finset.card_le_two
    omega
  have hne_AX : ∀ a ∈ A, ∀ u ∈ X, a ≠ u := fun a ha u hu h => by
    have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hu).2; rw [h] at *; omega
  have ha1_u2 : G.Adj a1 u2 := by by_contra hn; exact ha12 (huniq2 a1 ⟨hne_AX a1 ha1A u2 hu2X, fun h => hn h.symm⟩)
  have ha1_u3 : G.Adj a1 u3 := by by_contra hn; exact ha31.symm (huniq3 a1 ⟨hne_AX a1 ha1A u3 hu3X, fun h => hn h.symm⟩)
  have ha2_u1 : G.Adj a2 u1 := by by_contra hn; exact ha12.symm (huniq1 a2 ⟨hne_AX a2 ha2A u1 hu1X, fun h => hn h.symm⟩)
  have ha2_u3 : G.Adj a2 u3 := by by_contra hn; exact ha23 (huniq3 a2 ⟨hne_AX a2 ha2A u3 hu3X, fun h => hn h.symm⟩)
  have ha3_u1 : G.Adj a3 u1 := by by_contra hn; exact ha31 (huniq1 a3 ⟨hne_AX a3 ha3A u1 hu1X, fun h => hn h.symm⟩)
  have ha3_u2 : G.Adj a3 u2 := by by_contra hn; exact ha23.symm (huniq2 a3 ⟨hne_AX a3 ha3A u2 hu2X, fun h => hn h.symm⟩)
  have hnb_ai : ∀ (a ui uj : Fin n), a ∈ A → ui ≠ uj → G.Adj a ui → G.Adj a uj →
      ∀ z, G.Adj z a ↔ z = ui ∨ z = uj := by
    intro a ui uj ha hij h1 h2 z
    have hsub : ({ui, uj} : Finset (Fin n)) ⊆ G.neighborFinset a := by
      intro w hw; simp at hw; rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl <;> assumption
    have heq : G.neighborFinset a = {ui, uj} := by
      apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp ha).2, Finset.card_pair hij]
    rw [G.adj_comm, ← SimpleGraph.mem_neighborFinset, heq, Finset.mem_insert, Finset.mem_singleton]
  have hnb1 := hnb_ai a1 u2 u3 ha1A hu23 ha1_u2 ha1_u3
  have hnb2 := hnb_ai a2 u1 u3 ha2A hu13 ha2_u1 ha2_u3
  have hnb3 := hnb_ai a3 u1 u2 ha3A hu12 ha3_u1 ha3_u2
  apply interval_atFree hG a1 a2 a3
  refine ⟨ha12, ha23, ha31,
    fun h => by rcases (hnb2 a1).mp h with h | h <;> exact hne_AX a1 ha1A _ (by simp [hXeq]) h,
    fun h => by rcases (hnb3 a2).mp h with h | h <;> exact hne_AX a2 ha2A _ (by simp [hXeq]) h,
    fun h => by rcases (hnb1 a3).mp h with h | h <;> exact hne_AX a3 ha3A _ (by simp [hXeq]) h,
    ⟨SimpleGraph.Walk.cons ha1_u3 (SimpleGraph.Walk.cons ha2_u3.symm .nil), fun u hu => by
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hu
      rcases hu with hu | hu | hu <;> subst u
      · exact ⟨ha31.symm, fun h => by rcases (hnb3 a1).mp h with h | h <;> exact hne_AX a1 ha1A _ (by simp [hXeq]) h⟩
      · exact ⟨(hne_AX a3 ha3A u3 hu3X).symm, fun h => by rcases (hnb3 u3).mp h with h | h; exact hu13.symm h; exact hu23.symm h⟩
      · exact ⟨ha23, fun h => by rcases (hnb3 a2).mp h with h | h <;> exact hne_AX a2 ha2A _ (by simp [hXeq]) h⟩⟩,
    ⟨SimpleGraph.Walk.cons ha2_u1 (SimpleGraph.Walk.cons ha3_u1.symm .nil), fun u hu => by
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hu
      rcases hu with hu | hu | hu <;> subst u
      · exact ⟨ha12.symm, fun h => by rcases (hnb1 a2).mp h with h | h <;> exact hne_AX a2 ha2A _ (by simp [hXeq]) h⟩
      · exact ⟨(hne_AX a1 ha1A u1 hu1X).symm, fun h => by rcases (hnb1 u1).mp h with h | h; exact hu12 h; exact hu13 h⟩
      · exact ⟨ha31, fun h => by rcases (hnb1 a3).mp h with h | h <;> exact hne_AX a3 ha3A _ (by simp [hXeq]) h⟩⟩,
    ⟨SimpleGraph.Walk.cons ha3_u2 (SimpleGraph.Walk.cons ha1_u2.symm .nil), fun u hu => by
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hu
      rcases hu with hu | hu | hu <;> subst u
      · exact ⟨ha23.symm, fun h => by rcases (hnb2 a3).mp h with h | h <;> exact hne_AX a3 ha3A _ (by simp [hXeq]) h⟩
      · exact ⟨(hne_AX a2 ha2A u2 hu2X).symm, fun h => by rcases (hnb2 u2).mp h with h | h; exact hu12.symm h; exact hu23 h⟩
      · exact ⟨ha12, fun h => by rcases (hnb2 a1).mp h with h | h <;> exact hne_AX a1 ha1A _ (by simp [hXeq]) h⟩⟩⟩

/-- Part 2 of kill_TentLike_ge3: Handshaking parity on G - {x', y'} forces a path from u to v
    avoiding N[z'], contradicting the interval representation of G. -/
private lemma kill_TentLike_ge3_handshaking {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsInterval G)
    (x' y' u v z' : Fin n)
    (hx'y'_ne : x' ≠ y') (hu_ne_x' : u ≠ x') (hu_ne_y' : u ≠ y')
    (hv_ne_x' : v ≠ x') (hv_ne_y' : v ≠ y') (huv_ne : u ≠ v)
    (hnx'u : ¬ G.Adj x' u) (hny'v : ¬ G.Adj y' v)
    (hu_uniq : ∀ w : Fin n, w ≠ x' ∧ ¬ G.Adj x' w → w = u)
    (hv_uniq : ∀ w : Fin n, w ≠ y' ∧ ¬ G.Adj y' w → w = v)
    (hdeg_other_G : ∀ w : Fin n, w ≠ x' → w ≠ y' → G.degree w = 2 ∨ G.degree w = 4)
    (hz'_ne_u : z' ≠ u) (hz'_ne_v : z' ≠ v) (hz'_ne_x' : z' ≠ x') (hz'_ne_y' : z' ≠ y')
    (hx'z' : G.Adj x' z') (hy'z' : G.Adj y' z')
    (hnb_z' : ∀ w : Fin n, G.Adj w z' ↔ w = x' ∨ w = y') : False := by
  let Sxy : Set (Fin n) := ({x', y'} : Set (Fin n))ᶜ
  let K := G.induce Sxy
  have huS : u ∈ Sxy := by simp [Sxy, hu_ne_x', hu_ne_y']
  have hvS : v ∈ Sxy := by simp [Sxy, hv_ne_x', hv_ne_y']
  have hK_deg : ∀ w : Sxy,
      K.degree w = G.degree w.1 - (if G.Adj w.1 x' then 1 else 0) - (if G.Adj w.1 y' then 1 else 0) := by
    intro ⟨w, hw⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : (K.neighborFinset ⟨w, hw⟩).card = (((G.neighborFinset w).erase x').erase y').card := by
      refine Finset.card_bij (fun z _ => z.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro z hz; rw [SimpleGraph.mem_neighborFinset] at hz
        have hzS : z.1 ≠ x' ∧ z.1 ≠ y' := by
          have hmem : z.1 ∈ Sxy := z.2
          simp only [Sxy, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
          exact hmem
        have hzx : z.1 ≠ x' := hzS.1
        have hzy : z.1 ≠ y' := hzS.2
        exact Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, (SimpleGraph.mem_neighborFinset G w z.1).mpr hz⟩⟩
      · intro z hz
        rcases Finset.mem_erase.mp hz with ⟨hzy, hz1⟩
        rcases Finset.mem_erase.mp hz1 with ⟨hzx, hzw⟩
        have hadj : G.Adj w z := (SimpleGraph.mem_neighborFinset G w z).mp hzw
        have hzS : z ∈ Sxy := by simp [Sxy, hzx, hzy]
        exact ⟨⟨z, hzS⟩, (SimpleGraph.mem_neighborFinset K ⟨w, hw⟩ ⟨z, hzS⟩).mpr hadj, rfl⟩
    rw [hbij]
    by_cases h1 : G.Adj w x' <;> by_cases h2 : G.Adj w y'
    · simp only [h1, h2, ↓reduceIte]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx'y'_ne.symm, (SimpleGraph.mem_neighborFinset G w y').mpr h2⟩),
        Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G w x').mpr h1)]
    · simp only [h1, h2, ↓reduceIte, Nat.sub_zero]
      rw [Finset.erase_eq_of_notMem (fun h => h2 ((SimpleGraph.mem_neighborFinset G w y').mp (Finset.mem_of_mem_erase h))),
        Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G w x').mpr h1)]
    · simp only [h1, h2, ↓reduceIte, Nat.sub_zero]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx'y'_ne.symm, (SimpleGraph.mem_neighborFinset G w y').mpr h2⟩),
        Finset.erase_eq_of_notMem (fun h => h1 ((SimpleGraph.mem_neighborFinset G w x').mp h))]
    · simp only [h1, h2, ↓reduceIte, Nat.sub_zero]
      rw [Finset.erase_eq_of_notMem (fun h => h2 ((SimpleGraph.mem_neighborFinset G w y').mp (Finset.mem_of_mem_erase h))),
        Finset.erase_eq_of_notMem (fun h => h1 ((SimpleGraph.mem_neighborFinset G w x').mp h))]
  have hK_parity : ∀ w : Sxy, Odd (K.degree w) ↔ w.1 = u ∨ w.1 = v := by
    intro ⟨w, hw⟩
    have hwx' : w ≠ x' := by simp [Sxy] at hw; exact hw.1
    have hwy' : w ≠ y' := by simp [Sxy] at hw; exact hw.2
    have hG_even : G.degree w = 2 ∨ G.degree w = 4 := hdeg_other_G w hwx' hwy'
    have hwx'_iff : G.Adj w x' ↔ w ≠ u := ⟨fun h heq => hnx'u (heq ▸ h.symm),
      fun hne => by by_contra hn; exact hne (hu_uniq w ⟨hwx', fun h => hn h.symm⟩)⟩
    have hwy'_iff : G.Adj w y' ↔ w ≠ v := ⟨fun h heq => hny'v (heq ▸ h.symm),
      fun hne => by by_contra hn; exact hne (hv_uniq w ⟨hwy', fun h => hn h.symm⟩)⟩
    rw [hK_deg ⟨w, hw⟩]
    by_cases hwu : w = u
    · have h1 : ¬ G.Adj w x' := by rw [hwu]; exact fun h => hnx'u h.symm
      have h2 : G.Adj w y' := hwy'_iff.mpr (hwu.symm ▸ huv_ne)
      simp only [h1, h2, ↓reduceIte]
      simp only [hwu, true_or, iff_true]
      rcases hG_even with h | h <;> rw [h] <;> decide
    · by_cases hwv : w = v
      · have h1 : G.Adj w x' := hwx'_iff.mpr (hwv.symm ▸ huv_ne.symm)
        have h2 : ¬ G.Adj w y' := by rw [hwv]; exact fun h => hny'v h.symm
        simp only [h1, h2, ↓reduceIte]
        simp only [hwv, or_true, iff_true]
        rcases hG_even with h | h <;> rw [h] <;> decide
      · have h1 : G.Adj w x' := hwx'_iff.mpr hwu
        have h2 : G.Adj w y' := hwy'_iff.mpr hwv
        simp only [h1, h2, ↓reduceIte, hwu, hwv, or_self, iff_false]
        rcases hG_even with h | h <;> rw [h] <;> decide
  have hK_reach : K.Reachable ⟨u, huS⟩ ⟨v, hvS⟩ := by
    by_contra hnr
    let Cu : Finset Sxy := Finset.univ.filter (fun w : Sxy => K.Reachable ⟨u, huS⟩ w)
    have huCu : ⟨u, huS⟩ ∈ Cu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
    have hv_notCu : ⟨v, hvS⟩ ∉ Cu := fun h => hnr (Finset.mem_filter.mp h).2
    let KCu := K.induce (Cu : Set Sxy)
    have hdeg_KCu : ∀ w : (Cu : Set Sxy), KCu.degree w = K.degree w.1 := by
      intro ⟨w, hw⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun z _ => z.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro z hz
        have hadj : K.Adj w z.1 := (SimpleGraph.mem_neighborFinset KCu ⟨w, hw⟩ z).mp hz
        exact (SimpleGraph.mem_neighborFinset K w z.1).mpr hadj
      · intro z hz
        have hwz : K.Adj w z := (SimpleGraph.mem_neighborFinset K w z).mp hz
        have hzCu : z ∈ Cu := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hw).2.trans (SimpleGraph.Adj.reachable hwz)⟩
        exact ⟨⟨z, hzCu⟩, (SimpleGraph.mem_neighborFinset KCu ⟨w, hw⟩ ⟨z, hzCu⟩).mpr hwz, rfl⟩
    have hhand : Even (∑ w : (Cu : Set Sxy), KCu.degree w) := by
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
      exact even_two_mul _
    have hsum_eq : ∑ w : (Cu : Set Sxy), KCu.degree w =
        K.degree ⟨u, huS⟩ + ∑ w ∈ (Finset.univ : Finset (Cu : Set Sxy)).erase ⟨⟨u, huS⟩, huCu⟩, K.degree w.1 := by
      have h1 : ∑ w : (Cu : Set Sxy), KCu.degree w = ∑ w : (Cu : Set Sxy), K.degree w.1 :=
        Finset.sum_congr rfl (fun w _ => hdeg_KCu w)
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨⟨u, huS⟩, huCu⟩)]
    have hrest_even : Even (∑ w ∈ (Finset.univ : Finset (Cu : Set Sxy)).erase ⟨⟨u, huS⟩, huCu⟩, K.degree w.1) := by
      apply Finset.even_sum
      intro w hw
      have hne_u : w.1.1 ≠ u := fun h => (Finset.mem_erase.mp hw).1 (Subtype.ext (Subtype.ext h))
      have hne_v : w.1.1 ≠ v := fun h => hv_notCu (by rw [show (⟨v, hvS⟩ : Sxy) = w.1 from Subtype.ext h.symm]; exact w.2)
      rw [← Nat.not_odd_iff_even]
      intro hodd
      rcases (hK_parity w.1).mp hodd with h | h
      · exact hne_u h
      · exact hne_v h
    have hu_odd : Odd (K.degree ⟨u, huS⟩) := (hK_parity ⟨u, huS⟩).mpr (Or.inl rfl)
    rw [hsum_eq, Nat.even_add] at hhand
    have hu_even : Even (K.degree ⟨u, huS⟩) := hhand.mpr hrest_even
    exact (Nat.not_odd_iff_even.mpr hu_even) hu_odd
  obtain ⟨wK⟩ := hK_reach
  let wG : G.Walk u v := wK.map (SimpleGraph.Embedding.induce Sxy).toHom
  have hwG_av : AvoidsClosedNbhd G z' wG := by
    intro t ht
    rcases mem_support_map_induce_val wK ht with ⟨⟨t', ht'⟩, ht'sup, rfl⟩
    have ht'_ne_x' : t' ≠ x' := by simp [Sxy] at ht'; exact ht'.1
    have ht'_ne_y' : t' ≠ y' := by simp [Sxy] at ht'; exact ht'.2
    have hnt'z' : ¬ G.Adj t' z' := fun h => by rcases (hnb_z' t').mp h with h | h; exact ht'_ne_x' h; exact ht'_ne_y' h
    refine ⟨?_, hnt'z'⟩
    intro heq; dsimp only at heq; subst t'
    rcases SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ht'sup with ⟨idx, hidx_eq, hidx_le⟩
    by_cases hi0 : idx = 0
    · rw [hi0, SimpleGraph.Walk.getVert_zero] at hidx_eq
      exact hz'_ne_u (congrArg Subtype.val hidx_eq.symm)
    · have hadj := wK.adj_getVert_succ (show idx - 1 < wK.length by omega)
      rw [show idx - 1 + 1 = idx by omega, hidx_eq] at hadj
      have hstepG : G.Adj (wK.getVert (idx - 1)).1 z' := hadj
      rcases (hnb_z' _).mp hstepG with h | h
      · have := (wK.getVert (idx - 1)).2; simp [Sxy, h] at this
      · have := (wK.getVert (idx - 1)).2; simp [Sxy, h] at this
  rcases hG with ⟨l, rt, hlr, hadj⟩
  have hdisj : ∀ a b : Fin n, a ≠ b → ¬ G.Adj a b → rt a < l b ∨ rt b < l a := by
    intro a b hab hnab; by_contra h; push Not at h
    exact hnab ((hadj a b).mpr ⟨hab, h.2, h.1⟩)
  have hx'v : G.Adj x' v := by by_contra hn; exact huv_ne (hu_uniq v ⟨hv_ne_x', hn⟩).symm
  have hy'u : G.Adj y' u := by by_contra hn; exact huv_ne.symm (hv_uniq u ⟨hu_ne_y', hn⟩).symm
  have h1 := (hadj x' v).mp hx'v
  have h2 := (hadj y' u).mp hy'u
  have h3 := (hadj x' z').mp hx'z'
  have h4 := (hadj y' z').mp hy'z'
  have hnu_z' : ¬ G.Adj u z' := fun h => by rcases (hnb_z' u).mp h with h | h; exact hu_ne_x' h; exact hu_ne_y' h
  have hnv_z' : ¬ G.Adj v z' := fun h => by rcases (hnb_z' v).mp h with h | h; exact hv_ne_x' h; exact hv_ne_y' h
  have hside : (rt u < l z' ∧ rt z' < l v) ∨ (rt v < l z' ∧ rt z' < l u) := by
    rcases hdisj u x' hu_ne_x' (fun h => hnx'u h.symm) with hux | hxu <;>
    rcases hdisj v y' hv_ne_y' (fun h => hny'v h.symm) with hvy | hyv
    · exfalso; linarith
    · left
      have huz' : rt u < l z' := by
        rcases hdisj u z' hz'_ne_u.symm hnu_z' with h | h
        · exact h
        · exfalso; have := hlr u; linarith
      have hz'v : rt z' < l v := by
        rcases hdisj v z' hz'_ne_v.symm hnv_z' with h | h
        · exfalso; have := hlr v; linarith
        · exact h
      exact ⟨huz', hz'v⟩
    · right
      have hvz' : rt v < l z' := by
        rcases hdisj v z' hz'_ne_v.symm hnv_z' with h | h
        · exact h
        · exfalso; have := hlr v; linarith
      have hz'u : rt z' < l u := by
        rcases hdisj u z' hz'_ne_u.symm hnu_z' with h | h
        · exfalso; have := hlr u; linarith
        · exact h
      exact ⟨hvz', hz'u⟩
    · exfalso; linarith
  rcases hside with ⟨huz', hz'v⟩ | ⟨hvz', hz'u⟩
  · obtain ⟨t, ht, hhit⟩ := interval_walk_hits_closedNbhd l rt hlr hadj wG huz' hz'v
    rcases hhit with rfl | hadj_tz
    · exact (hwG_av t ht).1 rfl
    · exact (hwG_av t ht).2 hadj_tz
  · obtain ⟨t, ht, hhit⟩ := interval_walk_hits_closedNbhd l rt hlr hadj wG.reverse hvz' hz'u
    have ht' : t ∈ wG.support := by simpa using ht
    rcases hhit with rfl | hadj_tz
    · exact (hwG_av t ht').1 rfl
    · exact (hwG_av t ht').2 hadj_tz


/-- Kill Tent_{r-1} for r >= 3 via universal vertices in cards + Handshaking Lemma on G - {x', y'} + interval crossing. -/
private lemma kill_TentLike_ge3 {n r : ℕ} (hr3 : 3 ≤ r) (hnr4 : n = r + 4)
    (G H : SimpleGraph (Fin n)) (hG : IsInterval G)
    (σ : Fin n ≃ Fin n)
    (cards : ∀ v : Fin n, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (hdeg_eq : ∀ v : Fin n, G.degree v = H.degree (σ v))
    (p : Fin (r + 1) → Fin n) (x y c : Fin n)
    (hp_inj : Function.Injective p)
    (hxy_ne : x ≠ y)
    (hcov : ∀ v : Fin n, (∃ i, v = p i) ∨ v = x ∨ v = y ∨ v = c)
    (hx_adj : ∀ i : Fin (r + 1), H.Adj x (p i) ↔ i.1 ≤ r - 1)
    (hy_adj : ∀ i : Fin (r + 1), H.Adj y (p i) ↔ 1 ≤ i.1)
    (hxy : H.Adj x y) (hcx : H.Adj c x) (hcy : H.Adj c y)
    (hdeg_x : H.degree x = n - 2) (hdeg_y : H.degree y = n - 2)
    (hdeg_other_H : ∀ w : Fin n, w ≠ x → w ≠ y → H.degree w = 2 ∨ H.degree w = 4)
    (hcnt2 : (Finset.univ.filter (fun v : Fin n => G.degree v = 2)).card = 3) : False := by
  have hn7 : 7 ≤ n := by omega
  let x' := σ.symm x
  let y' := σ.symm y
  have hx'y'_ne : x' ≠ y' := σ.symm.injective.ne hxy_ne
  have hdeg_x' : G.degree x' = n - 2 := (deg_of_symm σ hdeg_eq x).trans hdeg_x
  have hdeg_y' : G.degree y' = n - 2 := (deg_of_symm σ hdeg_eq y).trans hdeg_y
  have hdeg_other_G : ∀ w : Fin n, w ≠ x' → w ≠ y' → G.degree w = 2 ∨ G.degree w = 4 := by
    intro w hwx' hwy'
    rw [hdeg_eq w]
    exact hdeg_other_H (σ w) (fun h => hwx' (by simpa [x'] using congrArg σ.symm h))
      (fun h => hwy' (by simpa [y'] using congrArg σ.symm h))
  have hx'y' : G.Adj x' y' := by
    by_contra hnot
    rcases cardIsoOfSymm σ cards x with ⟨φ⟩
    have hdeg_Gy' : (G.induce ({x'}ᶜ : Set (Fin n))).degree ⟨y', hx'y'_ne.symm⟩ = n - 2 := by
      rw [del_deg_eq G x' y' hx'y'_ne.symm, if_neg (fun h => hnot h.symm), hdeg_y']
    let w_img := φ ⟨y', hx'y'_ne.symm⟩
    have hdeg_img : (H.induce ({x}ᶜ : Set (Fin n))).degree w_img = n - 2 := by
      dsimp only [w_img]; rw [φ.degree_eq, hdeg_Gy']
    rw [del_deg_eq H x w_img.1 w_img.2] at hdeg_img
    by_cases hwy : w_img.1 = y
    · rw [hwy, if_pos hxy.symm, hdeg_y] at hdeg_img; omega
    · rcases hdeg_other_H w_img.1 w_img.2 hwy with h2 | h4 <;> split_ifs at hdeg_img <;> omega
  have hmiss : ∀ (a : Fin n), G.degree a = n - 2 → ∃! m : Fin n, m ≠ a ∧ ¬ G.Adj a m := by
    intro a hda
    have hsub : G.neighborFinset a ⊆ Finset.univ.erase a := fun z hz =>
      Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hz)).symm, Finset.mem_univ _⟩
    have hcard1 : ((Finset.univ.erase a) \ G.neighborFinset a).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
        SimpleGraph.card_neighborFinset_eq_degree, hda]; simp; omega
    obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hcard1
    have hm_mem : m ∈ (Finset.univ.erase a) \ G.neighborFinset a := by rw [hm_eq]; simp
    rcases Finset.mem_sdiff.mp hm_mem with ⟨hma, hnm⟩
    refine ⟨m, ⟨(Finset.mem_erase.mp hma).1, fun h => hnm ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)⟩,
      fun w ⟨hwa, hnw⟩ => ?_⟩
    have hw_mem : w ∈ ({m} : Finset (Fin n)) := hm_eq ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨hwa, Finset.mem_univ _⟩, fun h => hnw ((SimpleGraph.mem_neighborFinset _ _ _).mp h)⟩
    exact Finset.mem_singleton.mp hw_mem
  obtain ⟨u, ⟨hu_ne_x', hnx'u⟩, hu_uniq⟩ := hmiss x' hdeg_x'
  obtain ⟨v, ⟨hv_ne_y', hny'v⟩, hv_uniq⟩ := hmiss y' hdeg_y'
  have hu_ne_y' : u ≠ y' := fun h => hnx'u (h ▸ hx'y')
  have hv_ne_x' : v ≠ x' := fun h => hny'v (h ▸ hx'y'.symm)
  have huv_ne : u ≠ v := by
    intro heq; subst heq
    rcases cards u with ⟨φ⟩
    have hdx : (G.induce ({u}ᶜ : Set (Fin n))).degree ⟨x', hu_ne_x'.symm⟩ = n - 2 := by
      rw [del_deg_eq G u x' hu_ne_x'.symm, if_neg hnx'u, hdeg_x']
    have hdy : (G.induce ({u}ᶜ : Set (Fin n))).degree ⟨y', hu_ne_y'.symm⟩ = n - 2 := by
      rw [del_deg_eq G u y' hu_ne_y'.symm, if_neg hny'v, hdeg_y']
    let w1 := φ ⟨x', hu_ne_x'.symm⟩
    let w2 := φ ⟨y', hu_ne_y'.symm⟩
    have hw12 : w1.1 ≠ w2.1 := fun h => hx'y'_ne (congrArg Subtype.val (φ.injective (Subtype.ext h)))
    have hdw1 : (H.induce ({σ u}ᶜ : Set (Fin n))).degree w1 = n - 2 := by dsimp only [w1]; rw [φ.degree_eq, hdx]
    have hdw2 : (H.induce ({σ u}ᶜ : Set (Fin n))).degree w2 = n - 2 := by dsimp only [w2]; rw [φ.degree_eq, hdy]
    have hmust : ∀ z : ({σ u}ᶜ : Set (Fin n)), (H.induce ({σ u}ᶜ : Set (Fin n))).degree z = n - 2 →
        (z.1 = x ∧ σ u = p ⟨r, by omega⟩) ∨ (z.1 = y ∧ σ u = p ⟨0, by omega⟩) := by
      intro z hdz
      rw [del_deg_eq H (σ u) z.1 z.2] at hdz
      by_cases hzx : z.1 = x
      · left; refine ⟨hzx, ?_⟩
        rw [hzx, hdeg_x] at hdz
        have hnxσ : ¬ H.Adj x (σ u) := fun hadj => by rw [if_pos hadj] at hdz; omega
        rcases hcov (σ u) with ⟨i, hi⟩ | h | h | h
        · rw [hi, hx_adj] at hnxσ
          rw [hi]; exact congrArg p (Fin.ext (by dsimp only; omega))
        · exact (z.2 (hzx.trans h.symm)).elim
        · exact (hnxσ (h ▸ hxy)).elim
        · exact (hnxσ (h ▸ hcx.symm)).elim
      · by_cases hzy : z.1 = y
        · right; refine ⟨hzy, ?_⟩
          rw [hzy, hdeg_y] at hdz
          have hnyσ : ¬ H.Adj y (σ u) := fun hadj => by rw [if_pos hadj] at hdz; omega
          rcases hcov (σ u) with ⟨i, hi⟩ | h | h | h
          · rw [hi, hy_adj] at hnyσ
            rw [hi]; exact congrArg p (Fin.ext (by dsimp only; omega))
          · exact (hnyσ (h ▸ hxy.symm)).elim
          · exact (z.2 (hzy.trans h.symm)).elim
          · exact (hnyσ (h ▸ hcy.symm)).elim
        · rcases hdeg_other_H z.1 hzx hzy with h2 | h4
          · by_cases hadj : H.Adj z.1 (σ u) <;> (simp only [hadj, ↓reduceIte, h2] at hdz; clear * - hdz hn7; omega)
          · by_cases hadj : H.Adj z.1 (σ u) <;> (simp only [hadj, ↓reduceIte, h4] at hdz; clear * - hdz hn7; omega)
    rcases hmust w1 hdw1 with ⟨h1x, hσr⟩ | ⟨h1y, hσ0⟩ <;>
    rcases hmust w2 hdw2 with ⟨h2x, hσr'⟩ | ⟨h2y, hσ0'⟩
    · exact hw12 (h1x.trans h2x.symm)
    · have := congrArg Fin.val (hp_inj (hσr.symm.trans hσ0')); dsimp only at this; omega
    · have := congrArg Fin.val (hp_inj (hσ0.symm.trans hσr')); dsimp only at this; omega
    · exact hw12 (h1y.trans h2y.symm)
  have hex_z' : ∃ z' : Fin n, G.degree z' = 2 ∧ z' ≠ u ∧ z' ≠ v := by
    have hpos : 0 < ((Finset.univ.filter (fun w : Fin n => G.degree w = 2)) \ {u, v}).card := by
      have hle := Finset.card_sdiff_add_card_inter (Finset.univ.filter (fun w : Fin n => G.degree w = 2)) {u, v}
      have hinter : ((Finset.univ.filter (fun w : Fin n => G.degree w = 2)) ∩ {u, v}).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
      omega
    obtain ⟨z', hz'⟩ := Finset.card_pos.mp hpos
    rcases Finset.mem_sdiff.mp hz' with ⟨hz2, hzuv⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzuv
    exact ⟨z', (Finset.mem_filter.mp hz2).2, hzuv.1, hzuv.2⟩
  obtain ⟨z', hdeg_z', hz'_ne_u, hz'_ne_v⟩ := hex_z'
  have hz'_ne_x' : z' ≠ x' := fun h => by rw [h] at hdeg_z'; omega
  have hz'_ne_y' : z' ≠ y' := fun h => by rw [h] at hdeg_z'; omega
  have hx'z' : G.Adj x' z' := by by_contra hn; exact hz'_ne_u (hu_uniq z' ⟨hz'_ne_x', hn⟩)
  have hy'z' : G.Adj y' z' := by by_contra hn; exact hz'_ne_v (hv_uniq z' ⟨hz'_ne_y', hn⟩)
  have hnb_z' : ∀ w : Fin n, G.Adj w z' ↔ w = x' ∨ w = y' := by
    intro w
    have hsub : ({x', y'} : Finset (Fin n)) ⊆ G.neighborFinset z' := by
      intro t ht; simp at ht; rw [SimpleGraph.mem_neighborFinset]
      rcases ht with rfl | rfl; exact hx'z'.symm; exact hy'z'.symm
    have heq : G.neighborFinset z' = {x', y'} := by
      apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_z', Finset.card_pair hx'y'_ne]
    rw [G.adj_comm, ← SimpleGraph.mem_neighborFinset, heq, Finset.mem_insert, Finset.mem_singleton]
  exact kill_TentLike_ge3_handshaking G hG x' y' u v z' hx'y'_ne hu_ne_x' hu_ne_y'
    hv_ne_x' hv_ne_y' huv_ne hnx'u hny'v hu_uniq hv_uniq hdeg_other_G
    hz'_ne_u hz'_ne_v hz'_ne_x' hz'_ne_y' hx'z' hy'z' hnb_z'

/-- Kill Tent_{r-1} (r >= 2): dispatches to kill_TentLike_r2 and kill_TentLike_ge3. -/
private lemma kill_TentLike {n : ℕ} (G H : SimpleGraph (Fin n))
    (hG : IsInterval G)
    (σ : Fin n ≃ Fin n)
    (cards : ∀ v : Fin n, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ))
    (hdeg_eq : ∀ v : Fin n, G.degree v = H.degree (σ v))
    (hTent : IsTentLike H) : False := by
  rcases hTent with ⟨r, p, x, y, c, hr2, hnr4, hp_inj, hx_ne, hy_ne, hc_ne, hxy_ne, hxc_ne, hyc_ne,
    hcov, hp_adj, hx_adj, hy_adj, hxy, hcx, hcy, hnc_p⟩
  have hdeg_c : H.degree c = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : H.neighborFinset c = {x, y} := by
      ext u; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases hcov u with ⟨i, rfl⟩ | rfl | rfl | rfl
      · simp [hnc_p i, (hx_ne i).symm, (hy_ne i).symm]
      · simp [hcx]
      · simp [hcy]
      · simp [hxc_ne.symm, hyc_ne.symm]
    rw [hset, Finset.card_pair hxy_ne]
  have hdeg_p0 : H.degree (p ⟨0, by omega⟩) = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnp0y : ¬ H.Adj (p ⟨0, by omega⟩) y := fun h => by have := (hy_adj ⟨0, by omega⟩).mp h.symm; dsimp only at this; omega
    have hnp0c : ¬ H.Adj (p ⟨0, by omega⟩) c := fun h => hnc_p ⟨0, by omega⟩ h.symm
    have hset : H.neighborFinset (p ⟨0, by omega⟩) = {p ⟨1, by omega⟩, x} := by
      ext u; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases hcov u with ⟨i, hu⟩ | hu | hu | hu
      · rw [hu, hp_adj]; constructor
        · intro h; left; exact congrArg p (Fin.ext (by dsimp only at h ⊢; omega))
        · rintro (h | h)
          · have h1 := congrArg Fin.val (hp_inj h); dsimp only at h1 ⊢; omega
          · exact (hx_ne i h.symm).elim
      · rw [hu]; simp only [((hx_adj ⟨0, by omega⟩).mpr (by dsimp only; omega)).symm, or_true]
      · rw [hu]; simp only [hnp0y, hy_ne ⟨1, by omega⟩, hxy_ne.symm, or_self]
      · rw [hu]; simp only [hnp0c, hc_ne ⟨1, by omega⟩, hxc_ne.symm, or_self]
    rw [hset, Finset.card_pair (hx_ne _).symm]
  have hdeg_pr : H.degree (p ⟨r, by omega⟩) = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnprx : ¬ H.Adj (p ⟨r, by omega⟩) x := fun h => by have := (hx_adj ⟨r, by omega⟩).mp h.symm; dsimp only at this; omega
    have hnprc : ¬ H.Adj (p ⟨r, by omega⟩) c := fun h => hnc_p ⟨r, by omega⟩ h.symm
    have hset : H.neighborFinset (p ⟨r, by omega⟩) = {p ⟨r - 1, by omega⟩, y} := by
      ext u; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases hcov u with ⟨i, hu⟩ | hu | hu | hu
      · rw [hu, hp_adj]; constructor
        · intro h; left; exact congrArg p (Fin.ext (by dsimp only at h ⊢; omega))
        · rintro (h | h)
          · have h1 := congrArg Fin.val (hp_inj h); dsimp only at h1 ⊢; omega
          · exact (hy_ne i h.symm).elim
      · rw [hu]; simp [hnprx, hx_ne ⟨r - 1, by omega⟩, hxy_ne]
      · rw [hu]; simp [((hy_adj ⟨r, by omega⟩).mpr (by dsimp only; omega)).symm]
      · rw [hu]; simp [hnprc, hc_ne ⟨r - 1, by omega⟩, hyc_ne.symm]
    rw [hset, Finset.card_pair (hy_ne _).symm]
  have hdeg_pint : ∀ i : Fin (r + 1), 1 ≤ i.1 → i.1 ≤ r - 1 → H.degree (p i) = 4 := by
    intro i hi1 hi2
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnpic : ¬ H.Adj (p i) c := fun h => hnc_p i h.symm
    have hset : H.neighborFinset (p i) = {p ⟨i.1 - 1, by omega⟩, p ⟨i.1 + 1, by omega⟩, x, y} := by
      ext u; rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hcov u with ⟨j, rfl⟩ | rfl | rfl | rfl
      · rw [hp_adj]; constructor
        · intro h; rcases h with h | h
          · right; left; exact congrArg p (Fin.ext (by dsimp only; omega))
          · left; exact congrArg p (Fin.ext (by dsimp only; omega))
        · rintro (h | h | h | h)
          · have := congrArg Fin.val (hp_inj h); dsimp only at this; omega
          · have := congrArg Fin.val (hp_inj h); dsimp only at this; omega
          · exact (hx_ne j h.symm).elim
          · exact (hy_ne j h.symm).elim
      · simp [((hx_adj i).mpr hi2).symm]
      · simp [((hy_adj i).mpr hi1).symm]
      · simp [hnpic, hc_ne ⟨i.1 - 1, by omega⟩, hc_ne ⟨i.1 + 1, by omega⟩, hxc_ne.symm, hyc_ne.symm]
    rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hxy_ne]
    · simp [(hx_ne _).symm, (hy_ne _).symm]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by have := congrArg Fin.val (hp_inj h); dsimp only at this; omega,
        (hx_ne _).symm, (hy_ne _).symm⟩
  have hdeg_x : H.degree x = n - 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : H.neighborFinset x = (Finset.univ.erase x).erase (p ⟨r, by omega⟩) := by
      ext u; rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_erase]
      simp only [Finset.mem_univ, and_true]
      rcases hcov u with ⟨i, hu⟩ | hu | hu | hu
      · rw [hu, hx_adj]; constructor
        · intro h; exact ⟨fun heq => by have := congrArg Fin.val (hp_inj heq); dsimp only at this; omega, (hx_ne i).symm⟩
        · rintro ⟨hne, _⟩; by_contra hgt
          exact hne (congrArg p (Fin.ext (by dsimp only; omega)))
      · rw [hu]; simp
      · rw [hu]; simp [hxy, hxy_ne.symm, hy_ne ⟨r, by omega⟩]
      · rw [hu]; simp [hcx.symm, hxc_ne.symm, hc_ne ⟨r, by omega⟩]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(hx_ne _).symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _)]; simp; omega
  have hdeg_y : H.degree y = n - 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : H.neighborFinset y = (Finset.univ.erase y).erase (p ⟨0, by omega⟩) := by
      ext u; rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_erase]
      simp only [Finset.mem_univ, and_true]
      rcases hcov u with ⟨i, hu⟩ | hu | hu | hu
      · rw [hu, hy_adj]; constructor
        · intro h; exact ⟨fun heq => by have := congrArg Fin.val (hp_inj heq); dsimp only at this; omega, (hy_ne i).symm⟩
        · rintro ⟨hne, _⟩; by_contra hlt
          exact hne (congrArg p (Fin.ext (by dsimp only; omega)))
      · rw [hu]; exact ⟨fun _ => ⟨hx_ne ⟨0, by omega⟩, hxy_ne⟩, fun _ => hxy.symm⟩
      · rw [hu]; exact ⟨fun h => (H.loopless.irrefl y h).elim, fun h => (h.2 rfl).elim⟩
      · rw [hu]; exact ⟨fun _ => ⟨hc_ne ⟨0, by omega⟩, hyc_ne.symm⟩, fun _ => hcy.symm⟩
    rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(hy_ne _).symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _)]; simp; omega
  have hcnt2 : (Finset.univ.filter (fun v : Fin n => G.degree v = 2)).card = 3 := by
    have hbij : (Finset.univ.filter (fun v : Fin n => G.degree v = 2)).card =
        (Finset.univ.filter (fun w : Fin n => H.degree w = 2)).card := by
      refine Finset.card_bij (fun v _ => σ v) ?_ (fun _ _ _ _ h => σ.injective h) ?_
      · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [← hdeg_eq v]; exact hv
      · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact ⟨σ.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (deg_of_symm σ hdeg_eq w).trans hw⟩,
          σ.apply_symm_apply w⟩
    rw [hbij]
    have hset2 : Finset.univ.filter (fun w : Fin n => H.degree w = 2) = {p ⟨0, by omega⟩, p ⟨r, by omega⟩, c} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      rcases hcov w with ⟨i, rfl⟩ | rfl | rfl | rfl
      · by_cases hi0 : i.1 = 0
        · have h2 : H.degree (p i) = 2 := by rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact hdeg_p0
          simp only [h2, true_iff]; left; exact congrArg p (Fin.ext hi0)
        · by_cases hir : i.1 = r
          · have h2 : H.degree (p i) = 2 := by rw [show i = ⟨r, by omega⟩ from Fin.ext hir]; exact hdeg_pr
            simp only [h2, true_iff]; right; left; exact congrArg p (Fin.ext hir)
          · have h4 : H.degree (p i) = 4 := hdeg_pint i (by omega) (by omega)
            simp only [h4, show (4 : ℕ) ≠ 2 by decide, false_iff, not_or]
            exact ⟨fun h => by have := congrArg Fin.val (hp_inj h); dsimp only at this; omega,
              fun h => by have := congrArg Fin.val (hp_inj h); dsimp only at this; omega,
              (hc_ne i).symm⟩
      · simp only [hdeg_x, show n - 2 ≠ 2 by omega, false_iff, not_or]
        exact ⟨hx_ne ⟨0, by omega⟩, hx_ne ⟨r, by omega⟩, hxc_ne⟩
      · simp only [hdeg_y, show n - 2 ≠ 2 by omega, false_iff, not_or]
        exact ⟨hy_ne ⟨0, by omega⟩, hy_ne ⟨r, by omega⟩, hyc_ne⟩
      · simp [hdeg_c]
    rw [hset2, Finset.card_insert_of_notMem, Finset.card_pair (hc_ne _).symm]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => by have := congrArg Fin.val (hp_inj h); dsimp only at this; omega, (hc_ne _).symm⟩
  have hdeg_other_H : ∀ w : Fin n, w ≠ x → w ≠ y → H.degree w = 2 ∨ H.degree w = 4 := by
    intro w hwx hwy
    rcases hcov w with ⟨i, rfl⟩ | rfl | rfl | rfl
    · by_cases hi0 : i.1 = 0
      · left; rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact hdeg_p0
      · by_cases hir : i.1 = r
        · left; rw [show i = ⟨r, by omega⟩ from Fin.ext hir]; exact hdeg_pr
        · right; exact hdeg_pint i (by omega) (by omega)
    · exact (hwx rfl).elim
    · exact (hwy rfl).elim
    · left; exact hdeg_c
  by_cases hr_eq2 : r = 2
  · have hn6 : n = 6 := by omega
    have hdeg_24 : ∀ v : Fin n, G.degree v = 2 ∨ G.degree v = 4 := by
      intro v; rw [hdeg_eq v]
      by_cases hvx : σ v = x
      · right; rw [hvx, hdeg_x]; omega
      · by_cases hvy : σ v = y
        · right; rw [hvy, hdeg_y]; omega
        · exact hdeg_other_H (σ v) hvx hvy
    exact kill_TentLike_r2 hn6 G hG hdeg_24 hcnt2
  · exact kill_TentLike_ge3 (by omega) hnr4 G H hG σ cards hdeg_eq p x y c hp_inj hxy_ne hcov
      hx_adj hy_adj hxy hcx hcy hdeg_x hdeg_y hdeg_other_H hcnt2

end OMA_VonRimscha_R2_H1

open OMA_VonRimscha_R2_H1

theorem OMA.solution :
    OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R2.H1 := by
  intro n hn G H hG hconnG hregG hhyp
  classical
  have hconnH : H.Connected := connected_of_hypomorphic (by omega) G H hconnG hhyp
  have hchH : IsChordal H := H_isChordal hn G H hG hconnG hhyp
  by_cases hatH : ATFree H
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact chordal_atFree_isInterval H hconnH hchH hatH
  · exfalso
    rcases hhyp with ⟨σ, cards⟩
    have hdeg_eq : ∀ v : Fin n, G.degree v = H.degree (σ v) := kelly_degrees_eq (by omega) G H σ cards
    have hminH : ∀ w : Fin n, ATFree (H.induce ({w}ᶜ : Set (Fin n))) := by
      intro w
      rcases cardIsoOfSymm σ cards w with ⟨f⟩
      exact interval_atFree (isInterval_iso f (isInterval_induce _ hG))
    rcases minimal_chordal_AT_classify H hchH hatH hminH with hT2 | hUmb | hNet | hTent
    · exact kill_T2Like G H hG hconnG σ cards hdeg_eq hT2
    · exact kill_UmbrellaLike G H hG (fun v => (hregG v).1) σ cards hdeg_eq hUmb
    · exact kill_NetLike hn G H hG (fun v => (hregG v).1) σ cards hdeg_eq hNet
    · exact kill_TentLike G H hG σ cards hdeg_eq hTent
