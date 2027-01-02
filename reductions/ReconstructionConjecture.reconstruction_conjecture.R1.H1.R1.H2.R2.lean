import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1
import Mathlib

-- Credit: I. Heinrich, M. Kiyomi, Y. Otachi, P. Schweitzer,
-- Interval Graphs are Reconstructible (arXiv:2504.02353, 2025);
-- M. von Rimscha, Reconstructibility and perfect graphs (Discrete Math. 47, 1983).

/-
HKOS (2025) flank decomposition for connected interval graphs on Fin n (4 <= n)
without isolated or universal vertices.

Unconditionally proves:
1. Kelly degree-correspondence (for 3 <= n, hypomorphic graphs have matching degrees
   under the deck bijection, preserving absence of isolated and universal vertices).
2. Connectedness recognizability (for 3 <= n, every connected graph has at least two
   connected cards via farthest vertices in shortest-path trees, while any graph with
   two connected cards is connected).
3. Maximum-degree <= 2 reconstruction (every connected interval graph on n >= 4 with
   max degree <= 2 has a simplicial vertex of degree 1, hence both G and H are paths
   of order n and are isomorphic).
4. Interval reflection symmetry (reversing endpoints exchanges left and right flanks).

Splits the remaining connected interval-graph reconstruction (Delta(G) >= 3) cleanly
along Von Rimscha (1983) and HKOS (2025) Sections 6-10 into four zero-over-strengthening
hypotheses:
- H1: Recognizability of connected interval graphs without universal vertices.
- H2: Two nonempty flanks (HKOS Sections 6-7).
- H3: No flanks (HKOS Sections 8-9).
- H4: Exactly one nonempty flank, WLOG right flank by reflection (HKOS Section 10).
-/

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R2

open SimpleGraph ReconstructionConjecture Finset
open scoped Classical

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

private lemma induce_connected_of_max_dist' {n : ℕ} (G : SimpleGraph (Fin n)) (hconn : G.Connected)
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
    let p' : (G.induce ({u}ᶜ : Set (Fin n))).Walk ⟨r, hru⟩ ⟨z, hz⟩ :=
      p.induce ({u}ᶜ : Set (Fin n)) (fun w hw => by
        intro heq
        subst heq
        exact hnotmem hw)
    exact ⟨p'⟩
  exact (hreach x hx).symm.trans (hreach y hy)

private lemma exists_two_connected_cards {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hconn : G.Connected) :
    ∃ u v : Fin n, u ≠ v ∧
      (G.induce ({u}ᶜ : Set (Fin n))).Connected ∧
      (G.induce ({v}ᶜ : Set (Fin n))).Connected := by
  classical
  let r0 : Fin n := ⟨0, by omega⟩
  obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ (fun x => G.dist r0 x)
    ⟨r0, Finset.mem_univ r0⟩
  have hr0_ne_u : r0 ≠ u := by
    intro heq
    subst heq
    let r1 : Fin n := ⟨1, by omega⟩
    have hne : r0 ≠ r1 := by intro h; simp [r0, r1] at h
    have hpos : 0 < G.dist r0 r1 := (hconn r0 r1).pos_dist_of_ne hne
    have hle := hu_max r1 (Finset.mem_univ r1)
    rw [SimpleGraph.dist_self] at hle
    omega
  obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ (fun x => G.dist u x)
    ⟨u, Finset.mem_univ u⟩
  have hu_ne_v : u ≠ v := by
    intro heq
    subst heq
    have hpos : 0 < G.dist u r0 := (hconn u r0).pos_dist_of_ne hr0_ne_u.symm
    have hle := hv_max r0 (Finset.mem_univ r0)
    rw [SimpleGraph.dist_self] at hle
    omega
  exact ⟨u, v, hu_ne_v,
    induce_connected_of_max_dist' G hconn r0 u hr0_ne_u (fun x => hu_max x (Finset.mem_univ x)),
    induce_connected_of_max_dist' G hconn u v hu_ne_v (fun x => hv_max x (Finset.mem_univ x))⟩

private lemma connected_of_two_connected_cards {n : ℕ} (hn : 3 ≤ n) (H : SimpleGraph (Fin n))
    {u v : Fin n} (huv : u ≠ v)
    (hu : (H.induce ({u}ᶜ : Set (Fin n))).Connected)
    (hv : (H.induce ({v}ᶜ : Set (Fin n))).Connected) :
    H.Connected := by
  classical
  have hw_ex : ∃ w : Fin n, w ≠ u ∧ w ≠ v := by
    have hcard : 0 < (Finset.univ \ ({u, v} : Finset (Fin n))).card := by
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({u, v} : Finset (Fin n)))
      have hpair : ({u, v} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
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
    by_cases hzu : z = u
    · subst hzu
      obtain ⟨p⟩ := hv ⟨w, hwv⟩ ⟨z, huv⟩
      exact ⟨p.map (SimpleGraph.Embedding.induce ({v}ᶜ : Set (Fin n))).toHom⟩
    · obtain ⟨p⟩ := hu ⟨w, hwu⟩ ⟨z, hzu⟩
      exact ⟨p.map (SimpleGraph.Embedding.induce ({u}ᶜ : Set (Fin n))).toHom⟩
  exact (hreach_w x).symm.trans (hreach_w y)

private lemma connected_of_hypomorphic {n : ℕ} (hn : 3 ≤ n) (G H : SimpleGraph (Fin n))
    (hG : G.Connected) (hhyp : Hypomorphic G H) : H.Connected := by
  rcases hhyp with ⟨σ, cards⟩
  obtain ⟨u, v, huv, hu, hv⟩ := exists_two_connected_cards (by omega) G hG
  rcases cards u with ⟨fu⟩
  rcases cards v with ⟨fv⟩
  have huH : (H.induce ({σ u}ᶜ : Set (Fin n))).Connected := fu.connected_iff.mp hu
  have hvH : (H.induce ({σ v}ᶜ : Set (Fin n))).Connected := fv.connected_iff.mp hv
  exact connected_of_two_connected_cards hn H (σ.injective.ne huv) huH hvH

private lemma interval_has_deg_le_one_of_max_deg_le_two {n : ℕ} (hn : 4 ≤ n)
    (G : SimpleGraph (Fin n)) (left right : Fin n → ℝ)
    (hlr : ∀ v, left v ≤ right v)
    (hadj : ∀ x y, G.Adj x y ↔ x ≠ y ∧ left x ≤ right y ∧ left y ≤ right x)
    (hconn : G.Connected) (hdeg2 : ∀ v, G.degree v ≤ 2) :
    ∃ v : Fin n, G.degree v = 1 := by
  classical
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
    -- Now {v0, a, b} is a closed connected component of size 3, contradicting n >= 4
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

private def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun i h => by omega⟩

private lemma iso_pathGraph_of_deg_le_two {n : ℕ} (_hn : 2 ≤ n) (K : SimpleGraph (Fin n))
    (hconn : K.Connected) (hdeg2 : ∀ v, K.degree v ≤ 2) (v0 : Fin n) (hv0 : K.degree v0 = 1) :
    Nonempty (K ≃g pathGraph n) := by
  classical
  -- Inductively build a longest simple path starting from v0; since deg <= 2 and K is connected,
  -- every vertex lies on it at its unique distance from v0!
  have hdist_inj : ∀ x y : Fin n, K.dist v0 x = K.dist v0 y → x = y := by
    intro x y hxy
    have hstep : ∀ d : ℕ, ∀ a b : Fin n, K.dist v0 a = d → K.dist v0 b = d → a = b := by
      intro d
      induction d with
      | zero =>
        intro a b ha hb
        have ha' : v0 = a := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp ha).resolve_right
          (not_not.mpr (hconn v0 a))
        have hb' : v0 = b := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hb).resolve_right
          (not_not.mpr (hconn v0 b))
        exact ha'.symm.trans hb'
      | succ d ih =>
        intro a b ha hb
        obtain ⟨pa, hpa⟩ := (hconn v0 a).exists_walk_length_eq_dist
        obtain ⟨pb, hpb⟩ := (hconn v0 b).exists_walk_length_eq_dist
        rw [ha] at hpa
        rw [hb] at hpb
        -- Take the penultimate vertices of pa and pb
        have hpa_rev : pa.reverse.length = d + 1 := by simp [hpa]
        have hpb_rev : pb.reverse.length = d + 1 := by simp [hpb]
        cases hpa_eq : pa.reverse with
        | nil => rw [hpa_eq] at hpa_rev; simp at hpa_rev
        | @cons _ a' _ hadj_a qa =>
          cases hpb_eq : pb.reverse with
          | nil => rw [hpb_eq] at hpb_rev; simp at hpb_rev
          | @cons _ b' _ hadj_b qb =>
            have hqa_len : qa.length = d := by rw [hpa_eq] at hpa_rev; simp at hpa_rev; omega
            have hqb_len : qb.length = d := by rw [hpb_eq] at hpb_rev; simp at hpb_rev; omega
            have hda' : K.dist v0 a' = d := by
              have hle : K.dist v0 a' ≤ d := by
                have := SimpleGraph.dist_le qa.reverse
                rw [SimpleGraph.Walk.length_reverse] at this
                omega
              have hge : d + 1 ≤ K.dist v0 a' + 1 := by
                rw [← ha]
                calc K.dist v0 a ≤ K.dist v0 a' + K.dist a' a := hconn.dist_triangle
                  _ ≤ K.dist v0 a' + 1 := by
                    have : K.dist a' a ≤ 1 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj_a.symm .nil)
                    omega
              omega
            have hdb' : K.dist v0 b' = d := by
              have hle : K.dist v0 b' ≤ d := by
                have := SimpleGraph.dist_le qb.reverse
                rw [SimpleGraph.Walk.length_reverse] at this
                omega
              have hge : d + 1 ≤ K.dist v0 b' + 1 := by
                rw [← hb]
                calc K.dist v0 b ≤ K.dist v0 b' + K.dist b' b := hconn.dist_triangle
                  _ ≤ K.dist v0 b' + 1 := by
                    have : K.dist b' b ≤ 1 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj_b.symm .nil)
                    omega
              omega
            have hab' : a' = b' := ih a' b' hda' hdb'
            subst hab'
            cases d with
            | zero =>
              have ha'0 : a' = v0 := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hda').resolve_right
                (not_not.mpr (hconn v0 a')) |>.symm
              rw [ha'0] at hadj_a hadj_b
              have h1 : (K.neighborFinset v0).card = 1 := by
                rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hv0
              rw [Finset.card_eq_one] at h1
              obtain ⟨u, hu⟩ := h1
              have ha_u : a = u := Finset.mem_singleton.mp (hu ▸ (SimpleGraph.mem_neighborFinset K v0 a).mpr hadj_a.symm)
              have hb_u : b = u := Finset.mem_singleton.mp (hu ▸ (SimpleGraph.mem_neighborFinset K v0 b).mpr hadj_b.symm)
              exact ha_u.trans hb_u.symm
            | succ d' =>
              -- a' has a neighbor c with dist v0 c = d', plus a and b with dist v0 = d'+2;
              -- since deg(a') <= 2, a = b!
              cases hqa_eq : qa with
              | nil => rw [hqa_eq] at hqa_len; simp at hqa_len
              | @cons _ c _ hadj_c qc =>
                have hdc : K.dist v0 c = d' := by
                  have hqc_len : qc.length = d' := by rw [hqa_eq] at hqa_len; simp at hqa_len; omega
                  have hle : K.dist v0 c ≤ d' := by
                    have := SimpleGraph.dist_le qc.reverse
                    rw [SimpleGraph.Walk.length_reverse] at this
                    omega
                  have hge : d' + 1 ≤ K.dist v0 c + 1 := by
                    rw [← hda']
                    calc K.dist v0 a' ≤ K.dist v0 c + K.dist c a' := hconn.dist_triangle
                      _ ≤ K.dist v0 c + 1 := by
                        have : K.dist c a' ≤ 1 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj_c.symm .nil)
                        omega
                  omega
                by_contra hab_ne
                have hac : a ≠ c := fun h => by rw [h, hdc] at ha; omega
                have hbc : b ≠ c := fun h => by rw [h, hdc] at hb; omega
                have hsub : ({a, b, c} : Finset (Fin n)) ⊆ K.neighborFinset a' := by
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rw [SimpleGraph.mem_neighborFinset]
                  rcases hz with rfl | rfl | rfl
                  · exact hadj_a.symm
                  · exact hadj_b.symm
                  · exact hadj_c
                have hcard3 : ({a, b, c} : Finset (Fin n)).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac]), Finset.card_pair hbc]
                have hle2 : (K.neighborFinset a').card ≤ 2 := by
                  rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg2 a'
                have h3le := Finset.card_le_card hsub
                omega
    exact hstep (K.dist v0 x) x y rfl hxy.symm
  have hdist_lt : ∀ x : Fin n, K.dist v0 x < n := by
    intro x
    obtain ⟨p, hp⟩ := (hconn v0 x).exists_walk_length_eq_dist
    have hsp : p.IsPath := p.isPath_of_length_eq_dist hp
    have hlen : p.length < n := by
      have hnd := hsp.support_nodup
      have hsub : p.support.toFinset ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd, SimpleGraph.Walk.length_support] at hcard
      simp at hcard
      omega
    omega
  let f : Fin n → Fin n := fun x => ⟨K.dist v0 x, hdist_lt x⟩
  have hf_inj : Function.Injective f := fun x y h =>
    hdist_inj x y (congrArg Fin.val h)
  let e : Fin n ≃ Fin n := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
  refine ⟨⟨e, ?_⟩⟩
  intro x y
  constructor
  · intro hpath
    change K.dist v0 x + 1 = K.dist v0 y ∨ K.dist v0 y + 1 = K.dist v0 x at hpath
    have hdir : ∀ a b : Fin n, K.dist v0 a + 1 = K.dist v0 b → K.Adj a b := by
      intro a b hab
      obtain ⟨p, hp⟩ := (hconn v0 b).exists_walk_length_eq_dist
      have hrev : p.reverse.length = K.dist v0 a + 1 := by simp [hp, ← hab]
      cases hp_eq : p.reverse with
      | nil => rw [hp_eq] at hrev; simp at hrev
      | @cons _ b' _ hadj_b q =>
        have hq_len : q.length = K.dist v0 a := by rw [hp_eq] at hrev; simp at hrev; omega
        have hdb' : K.dist v0 b' = K.dist v0 a := by
          have hle : K.dist v0 b' ≤ K.dist v0 a := by
            have := SimpleGraph.dist_le q.reverse
            rw [SimpleGraph.Walk.length_reverse] at this
            omega
          have hge : K.dist v0 a + 1 ≤ K.dist v0 b' + 1 := by
            rw [hab]
            calc K.dist v0 b ≤ K.dist v0 b' + K.dist b' b := hconn.dist_triangle
              _ ≤ K.dist v0 b' + 1 := by
                have : K.dist b' b ≤ 1 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj_b.symm .nil)
                omega
          omega
        have heq : b' = a := hdist_inj b' a hdb'
        exact heq ▸ hadj_b.symm
    rcases hpath with h | h
    · exact hdir x y h
    · exact (hdir y x h).symm
  · intro hxy
    have h1 : K.dist v0 y ≤ K.dist v0 x + 1 := by
      calc K.dist v0 y ≤ K.dist v0 x + K.dist x y := hconn.dist_triangle
        _ ≤ K.dist v0 x + 1 := by
          have : K.dist x y ≤ 1 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hxy .nil)
          omega
    have h2 : K.dist v0 x ≤ K.dist v0 y + 1 := by
      calc K.dist v0 x ≤ K.dist v0 y + K.dist y x := hconn.dist_triangle
        _ ≤ K.dist v0 y + 1 := by
          have : K.dist y x ≤ 1 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hxy.symm .nil)
          omega
    have hne : K.dist v0 x ≠ K.dist v0 y := fun heq => K.ne_of_adj hxy (hdist_inj x y heq)
    change K.dist v0 x + 1 = K.dist v0 y ∨ K.dist v0 y + 1 = K.dist v0 x
    omega

/-- H1 (Von Rimscha 1983): Recognizability of connected interval graphs without universal vertices. -/
def H1 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (G H : SimpleGraph (Fin n)),
    (∃ left right : Fin n → ℝ, (∀ v, left v ≤ right v) ∧
      ∀ x y, G.Adj x y ↔ x ≠ y ∧ left x ≤ right y ∧ left y ≤ right x) →
    G.Connected →
    (∀ v : Fin n, (∃ u, G.Adj v u) ∧ (∃ u, u ≠ v ∧ ¬ G.Adj v u)) →
    Hypomorphic G H →
    ∃ left right : Fin n → ℝ, (∀ v, left v ≤ right v) ∧
      ∀ x y, H.Adj x y ↔ x ≠ y ∧ left x ≤ right y ∧ left y ≤ right x

/-- H2 (HKOS 2025, Sections 6-7): Connected interval graphs with Delta(G) >= 3 and two nonempty flanks. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (G H : SimpleGraph (Fin n)) (left right : Fin n → ℝ),
    (∀ v, left v ≤ right v) →
    (∀ x y, G.Adj x y ↔ x ≠ y ∧ left x ≤ right y ∧ left y ≤ right x) →
    (∃ leftH rightH : Fin n → ℝ, (∀ v, leftH v ≤ rightH v) ∧
      ∀ x y, H.Adj x y ↔ x ≠ y ∧ leftH x ≤ rightH y ∧ leftH y ≤ rightH x) →
    G.Connected → H.Connected →
    (∀ v : Fin n, (∃ u, G.Adj v u) ∧ (∃ u, u ≠ v ∧ ¬ G.Adj v u)) →
    (∀ v : Fin n, (∃ u, H.Adj v u) ∧ (∃ u, u ≠ v ∧ ¬ H.Adj v u)) →
    (∃ v : Fin n, 3 ≤ G.degree v) →
    (∃ u : Fin n, ∀ s : Fin n, (∀ t, G.degree t ≤ G.degree s) → right u < left s) →
    (∃ w : Fin n, ∀ s : Fin n, (∀ t, G.degree t ≤ G.degree s) → right s < left w) →
    Hypomorphic G H → Nonempty (G ≃g H)

/-- H3 (HKOS 2025, Sections 8-9): Connected interval graphs with Delta(G) >= 3 and no flanks. -/
def H3 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (G H : SimpleGraph (Fin n)) (left right : Fin n → ℝ),
    (∀ v, left v ≤ right v) →
    (∀ x y, G.Adj x y ↔ x ≠ y ∧ left x ≤ right y ∧ left y ≤ right x) →
    (∃ leftH rightH : Fin n → ℝ, (∀ v, leftH v ≤ rightH v) ∧
      ∀ x y, H.Adj x y ↔ x ≠ y ∧ leftH x ≤ rightH y ∧ leftH y ≤ rightH x) →
    G.Connected → H.Connected →
    (∀ v : Fin n, (∃ u, G.Adj v u) ∧ (∃ u, u ≠ v ∧ ¬ G.Adj v u)) →
    (∀ v : Fin n, (∃ u, H.Adj v u) ∧ (∃ u, u ≠ v ∧ ¬ H.Adj v u)) →
    (∃ v : Fin n, 3 ≤ G.degree v) →
    (¬ ∃ u : Fin n, ∀ s : Fin n, (∀ t, G.degree t ≤ G.degree s) → right u < left s) →
    (¬ ∃ w : Fin n, ∀ s : Fin n, (∀ t, G.degree t ≤ G.degree s) → right s < left w) →
    Hypomorphic G H → Nonempty (G ≃g H)

/-- H4 (HKOS 2025, Section 10): Connected interval graphs with Delta(G) >= 3 and exactly one flank
(oriented WLOG as the right flank by reflection). -/
def H4 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (G H : SimpleGraph (Fin n)) (left right : Fin n → ℝ),
    (∀ v, left v ≤ right v) →
    (∀ x y, G.Adj x y ↔ x ≠ y ∧ left x ≤ right y ∧ left y ≤ right x) →
    (∃ leftH rightH : Fin n → ℝ, (∀ v, leftH v ≤ rightH v) ∧
      ∀ x y, H.Adj x y ↔ x ≠ y ∧ leftH x ≤ rightH y ∧ leftH y ≤ rightH x) →
    G.Connected → H.Connected →
    (∀ v : Fin n, (∃ u, G.Adj v u) ∧ (∃ u, u ≠ v ∧ ¬ G.Adj v u)) →
    (∀ v : Fin n, (∃ u, H.Adj v u) ∧ (∃ u, u ≠ v ∧ ¬ H.Adj v u)) →
    (∃ v : Fin n, 3 ≤ G.degree v) →
    (¬ ∃ u : Fin n, ∀ s : Fin n, (∀ t, G.degree t ≤ G.degree s) → right u < left s) →
    (∃ w : Fin n, ∀ s : Fin n, (∀ t, G.degree t ≤ G.degree s) → right s < left w) →
    Hypomorphic G H → Nonempty (G ≃g H)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3 h4 n hn G H hintG hconnG hregG hhyp
  have hconnH : H.Connected := connected_of_hypomorphic (by omega) G H hconnG hhyp
  rcases hhyp with ⟨σ, cards⟩
  have hdeg_eq : ∀ v : Fin n, G.degree v = H.degree (σ v) :=
    kelly_degrees_eq (by omega) G H σ cards
  have hhyp' : Hypomorphic G H := ⟨σ, cards⟩
  have hregH : ∀ w : Fin n, (∃ u, H.Adj w u) ∧ (∃ u, u ≠ w ∧ ¬ H.Adj w u) := by
    intro w
    let v := σ.symm w
    have hdv : G.degree v = H.degree w := by
      have := hdeg_eq v
      rwa [show σ v = w from σ.apply_symm_apply w] at this
    rcases hregG v with ⟨⟨u1, hu1⟩, ⟨u2, hu2_ne, hu2_na⟩⟩
    refine ⟨?_, ?_⟩
    · have hpos : 0 < H.degree w := by
        rw [← hdv, ← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u1, (SimpleGraph.mem_neighborFinset G v u1).mpr hu1⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hpos
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      exact ⟨u, (SimpleGraph.mem_neighborFinset H w u).mp hu⟩
    · have hlt : G.degree v < n - 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : G.neighborFinset v ⊆ (Finset.univ.erase v).erase u2 := by
          intro x hx
          have hax := (SimpleGraph.mem_neighborFinset G v x).mp hx
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨G.ne_of_adj hax |>.symm, Finset.mem_univ x⟩⟩
          intro hxu; subst hxu; exact hu2_na hax
        have hle := Finset.card_le_card hsub
        have hcard : ((Finset.univ.erase v).erase u2 : Finset (Fin n)).card = n - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu2_ne, Finset.mem_univ u2⟩),
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
          omega
        omega
      by_contra hall
      push Not at hall
      have hsub : Finset.univ.erase w ⊆ H.neighborFinset w := by
        intro x hx
        rw [SimpleGraph.mem_neighborFinset]
        exact hall x (Finset.mem_erase.mp hx).1
      have hle := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ w),
        Finset.card_univ, Fintype.card_fin] at hle
      omega
  rcases hintG with ⟨left, right, hlr, hadj⟩
  by_cases hdeg3 : ∃ v : Fin n, 3 ≤ G.degree v
  · have hintH := h1 n hn G H ⟨left, right, hlr, hadj⟩ hconnG hregG hhyp'
    by_cases hL : ∃ u : Fin n, ∀ s : Fin n, (∀ t, G.degree t ≤ G.degree s) → right u < left s
    · by_cases hR : ∃ w : Fin n, ∀ s : Fin n, (∀ t, G.degree t ≤ G.degree s) → right s < left w
      · exact h2 n hn G H left right hlr hadj hintH hconnG hconnH hregG hregH hdeg3 hL hR hhyp'
      · -- Reflect endpoints: left' v = -right v, right' v = -left v
        let left' : Fin n → ℝ := fun v => -right v
        let right' : Fin n → ℝ := fun v => -left v
        have hlr' : ∀ v, left' v ≤ right' v := fun v => neg_le_neg (hlr v)
        have hadj' : ∀ x y, G.Adj x y ↔ x ≠ y ∧ left' x ≤ right' y ∧ left' y ≤ right' x := by
          intro x y
          rw [hadj]
          dsimp only [left', right']
          constructor <;> rintro ⟨hne, h1', h2'⟩ <;> exact ⟨hne, by linarith, by linarith⟩
        have hL' : ¬ ∃ u : Fin n, ∀ s : Fin n, (∀ t, G.degree t ≤ G.degree s) → right' u < left' s := by
          rintro ⟨u, hu⟩
          exact hR ⟨u, fun s hs => by have := hu s hs; dsimp only [left', right'] at this; linarith⟩
        have hR' : ∃ w : Fin n, ∀ s : Fin n, (∀ t, G.degree t ≤ G.degree s) → right' s < left' w := by
          rcases hL with ⟨u, hu⟩
          exact ⟨u, fun s hs => by have := hu s hs; dsimp only [left', right']; linarith⟩
        exact h4 n hn G H left' right' hlr' hadj' hintH hconnG hconnH hregG hregH hdeg3 hL' hR' hhyp'
    · by_cases hR : ∃ w : Fin n, ∀ s : Fin n, (∀ t, G.degree t ≤ G.degree s) → right s < left w
      · exact h4 n hn G H left right hlr hadj hintH hconnG hconnH hregG hregH hdeg3 hL hR hhyp'
      · exact h3 n hn G H left right hlr hadj hintH hconnG hconnH hregG hregH hdeg3 hL hR hhyp'
  · push Not at hdeg3
    have hdeg2G : ∀ v : Fin n, G.degree v ≤ 2 := fun v => by have := hdeg3 v; omega
    have hdeg2H : ∀ w : Fin n, H.degree w ≤ 2 := by
      intro w
      have := hdeg2G (σ.symm w)
      have heq := hdeg_eq (σ.symm w)
      rw [σ.apply_symm_apply] at heq
      omega
    obtain ⟨v0, hv0⟩ := interval_has_deg_le_one_of_max_deg_le_two hn G left right hlr hadj hconnG hdeg2G
    have hw0 : H.degree (σ v0) = 1 := (hdeg_eq v0).symm.trans hv0
    obtain ⟨fG⟩ := iso_pathGraph_of_deg_le_two (by omega) G hconnG hdeg2G v0 hv0
    obtain ⟨fH⟩ := iso_pathGraph_of_deg_le_two (by omega) H hconnH hdeg2H (σ v0) hw0
    exact ⟨fG.trans fH.symm⟩

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R2
