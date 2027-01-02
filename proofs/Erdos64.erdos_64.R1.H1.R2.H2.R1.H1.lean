import OMAReductions.R_Erdos64_erdos_64_R1_H1_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos64.erdos_64.R1.H1.R2.H2.R1.H1

Every 3-regular finite simple graph on at most 10 vertices whose independent sets of size at least 2
satisfy |N(A)| ≥ |A| + 3 contains a 4-cycle (hence a cycle of length 2^k with k ≥ 2).

Proof outline:
1. Assuming no 4-cycle, no vertex's neighborhood is a clique (else K_4 gives C_4), so every vertex
   has two non-adjacent neighbors.
2. Expansion on any independent set A with |A| ≥ 2 gives 2|A| + 3 ≤ |V|.
   Hence |V| ≥ 7, and by handshaking (3|V| = 2|E|), |V| ∈ {8, 10}.
3. For |V| = 8: the 4 non-neighbors R of any vertex v must form a K_4 (else {v, x, y} is an
   independent set of size 3, forcing |V| ≥ 9), giving a C_4.
4. For |V| = 10: pick u with non-adjacent neighbors a, b. We show G \ {a, b} is connected
   (otherwise a 4+4 split forces ≥ 8 edges to {a, b}, contradicting deg a + deg b = 6),
   then greedily 3-color G by setting color(a) = color(b) = 0 and coloring G \ {a, b} in reverse
   distance order from u. By pigeonhole, some color class is an independent set of size ≥ 4,
   forcing |V| ≥ 11, contradiction.
-/
-- PROVENANCE by Pope Grok, source erdos64/proofs/Erdos64.erdos_64.R1.H1.R2.H2.R1.H1.lean, 2026-12-31

open SimpleGraph Finset

namespace PopeGrokR1Leaf1

private lemma no_c4_of_no_pow2 {V : Type} {G : SimpleGraph V}
    (hno : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have hba : b ≠ a := hab.ne.symm
  have had : a ≠ d := hda.ne.symm
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hw_cyc : w.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.isTrail_def]
      simp [w, hab.ne, hbc.ne, hcd.ne, hda.ne, hba, had, hac, hac.symm, hbd]
    · simp [w]
    · simp [w, hbc.ne, hcd.ne, hda.ne, hba, hac.symm, hbd]
  exact hno ⟨2, a, w, le_rfl, hw_cyc, rfl⟩

/-- Any Finset of Fin 3 with card ≤ 2 misses some color in Fin 3. -/
private lemma exists_free_color3 {s : Finset (Fin 3)} (hs : s.card ≤ 2) :
    ∃ c : Fin 3, c ∉ s := by
  have hlt : s.card < (univ : Finset (Fin 3)).card := by simp; omega
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨c, hc⟩

/-- Any 4-vertex C4-free set has sum of internal degrees at most 8 (cannot have ≥ 5 edges). -/
private lemma c4free_four_deg_sum_le_eight {V : Type} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V]
    (hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False)
    {S : Finset V} (hScard : S.card = 4) :
    ∑ x ∈ S, (G.neighborFinset x ∩ S).card ≤ 8 := by
  obtain ⟨v0, v1, v2, v3, h01, h02, h03, h12, h13, h23, rfl⟩ := Finset.card_eq_four.mp hScard
  by_contra hgt
  push Not at hgt
  have hsum :
      ∑ x ∈ ({v0, v1, v2, v3} : Finset V), (G.neighborFinset x ∩ {v0, v1, v2, v3}).card =
      2 * ((if G.Adj v0 v1 then 1 else 0) + (if G.Adj v0 v2 then 1 else 0) +
           (if G.Adj v0 v3 then 1 else 0) + (if G.Adj v1 v2 then 1 else 0) +
           (if G.Adj v1 v3 then 1 else 0) + (if G.Adj v2 v3 then 1 else 0)) := by
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      h01, h02, h03, h12, h13, h23, or_self, not_false_eq_true]
    have hcard_each : ∀ x : V,
        (G.neighborFinset x ∩ {v0, v1, v2, v3}).card =
        (if G.Adj x v0 then 1 else 0) + (if G.Adj x v1 then 1 else 0) +
        (if G.Adj x v2 then 1 else 0) + (if G.Adj x v3 then 1 else 0) := by
      intro x
      have hsub : G.neighborFinset x ∩ {v0, v1, v2, v3} =
          ({v0, v1, v2, v3} : Finset V).filter (fun y => G.Adj x y) := by
        ext y; simp [and_comm]
      rw [hsub]
      simp only [Finset.filter_insert, Finset.filter_singleton]
      split_ifs <;> simp [h01, h02, h03, h12, h13, h23]
    rw [hcard_each v0, hcard_each v1, hcard_each v2, hcard_each v3]
    simp only [G.loopless.irrefl, ite_false]
    have s01 : G.Adj v1 v0 ↔ G.Adj v0 v1 := G.adj_comm v1 v0
    have s02 : G.Adj v2 v0 ↔ G.Adj v0 v2 := G.adj_comm v2 v0
    have s03 : G.Adj v3 v0 ↔ G.Adj v0 v3 := G.adj_comm v3 v0
    have s12 : G.Adj v2 v1 ↔ G.Adj v1 v2 := G.adj_comm v2 v1
    have s13 : G.Adj v3 v1 ↔ G.Adj v1 v3 := G.adj_comm v3 v1
    have s23 : G.Adj v3 v2 ↔ G.Adj v2 v3 := G.adj_comm v3 v2
    simp only [s01, s02, s03, s12, s13, s23]
    omega
  rw [hsum] at hgt
  by_cases e01 : G.Adj v0 v1 <;> by_cases e02 : G.Adj v0 v2 <;> by_cases e03 : G.Adj v0 v3 <;>
    by_cases e12 : G.Adj v1 v2 <;> by_cases e13 : G.Adj v1 v3 <;> by_cases e23 : G.Adj v2 v3
  all_goals simp only [e01, e02, e03, e12, e13, e23, ite_true, ite_false] at hgt
  all_goals try omega
  all_goals first
    | exact hno4 v0 v1 v2 v3 e01 e12 e23 e03.symm h02 h13
    | exact hno4 v0 v1 v3 v2 e01 e13 e23.symm e02.symm h03 h12
    | exact hno4 v0 v2 v1 v3 e02 e12.symm e13 e03.symm h01 h23

/-- Expansion bound on Finsets: any independent set A with |A| ≥ 2 satisfies 2|A| + 3 ≤ |V|. -/
private lemma indep_bound {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V]
    (hexp : ∀ (A : Set V), 2 ≤ A.ncard → (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
      A.ncard + 3 ≤ {v : V | ∃ a ∈ A, G.Adj a v}.ncard)
    {A : Finset V} (hA2 : 2 ≤ A.card) (hind : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) :
    2 * A.card + 3 ≤ Fintype.card V := by
  let N : Finset V := univ.filter (fun v => ∃ a ∈ A, G.Adj a v)
  have hncardA : (A : Set V).ncard = A.card := Set.ncard_coe_finset A
  have hNset : {v : V | ∃ a ∈ (A : Set V), G.Adj a v} = (N : Set V) := by
    ext v; simp [N]
  have hncardN : {v : V | ∃ a ∈ (A : Set V), G.Adj a v}.ncard = N.card := by
    rw [hNset, Set.ncard_coe_finset]
  have hNA : A.card + 3 ≤ N.card := by
    have h := hexp (A : Set V) (by rw [hncardA]; exact hA2) (by intro a ha b hb; exact hind a ha b hb)
    rw [hncardA, hncardN] at h
    exact h
  have hdisj : Disjoint A N := by
    rw [Finset.disjoint_left]
    intro x hxA hxN
    simp only [N, mem_filter, mem_univ, true_and] at hxN
    rcases hxN with ⟨a, haA, hax⟩
    exact hind a haA x hxA hax
  have hle : (A ∪ N).card ≤ Fintype.card V := Finset.card_le_univ (A ∪ N)
  rw [Finset.card_union_of_disjoint hdisj] at hle
  omega

/-- Every vertex in a 3-regular C4-free graph has two non-adjacent neighbors. -/
private lemma exists_nonadj_neighbors {V : Type} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V]
    (hreg : ∀ v, G.degree v = 3)
    (hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False)
    (u : V) :
    ∃ a b : V, G.Adj u a ∧ G.Adj u b ∧ a ≠ b ∧ ¬ G.Adj a b := by
  have hcard : (G.neighborFinset u).card = 3 := by simpa using hreg u
  obtain ⟨a, b, c, hab, hac, hbc, heq⟩ := Finset.card_eq_three.mp hcard
  have hua : G.Adj u a := by rw [← G.mem_neighborFinset, heq]; simp
  have hub : G.Adj u b := by rw [← G.mem_neighborFinset, heq]; simp
  have huc : G.Adj u c := by rw [← G.mem_neighborFinset, heq]; simp
  by_cases h1 : G.Adj a b
  · by_cases h2 : G.Adj b c
    · exact absurd (hno4 u a b c hua h1 h2 huc.symm hub.ne hac) id
    · exact ⟨b, c, hub, huc, hbc, h2⟩
  · exact ⟨a, b, hua, hub, hab, h1⟩

/-- Reachability inside a subset S of vertices. -/
private def ReachIn {V : Type} (G : SimpleGraph V) (S : Finset V) (x y : V) : Prop :=
  ∃ p : G.Walk x y, ∀ v ∈ p.support, v ∈ S

/-- In a 10-vertex 3-regular C4-free graph, removing two non-adjacent neighbors a, b of u
    leaves a connected graph (every v ∈ univ \ {a, b} is ReachIn (univ \ {a, b}) from u). -/
private lemma delete_ab_connected {V : Type} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V]
    (h10 : Fintype.card V = 10)
    (hreg : ∀ v, G.degree v = 3)
    (hno4 : ∀ p q r s : V, G.Adj p q → G.Adj q r → G.Adj r s → G.Adj s p → p ≠ r → q ≠ s → False)
    {u a b : V} (hua : G.Adj u a) (hub : G.Adj u b) (hab : a ≠ b) :
    ∀ v ∈ ((univ : Finset V) \ {a, b}), ReachIn G ((univ : Finset V) \ {a, b}) v u := by
  classical
  let U : Finset V := (univ : Finset V) \ {a, b}
  have huU : u ∈ U := by simp [U, hua.ne, hub.ne]
  let S0 : Finset V := U.filter (fun v => ReachIn G U v u)
  let K : Finset V := U \ S0
  have hS0sub : S0 ⊆ U := Finset.filter_subset _ _
  have huS0 : u ∈ S0 := by
    simp only [S0, mem_filter]
    exact ⟨huU, ⟨.nil, fun v hv => by
      have hvu : v = u := by simpa using hv
      rw [hvu]; exact huU⟩⟩
  have hno_edge_S0_K : ∀ x ∈ S0, ∀ y ∈ K, ¬ G.Adj x y := by
    intro x hx y hy hxy
    simp only [K, mem_sdiff] at hy
    simp only [S0, mem_filter] at hx
    apply hy.2
    simp only [S0, mem_filter]
    refine ⟨hy.1, ?_⟩
    rcases hx.2 with ⟨p, hp⟩
    refine ⟨.cons hxy.symm p, fun z hz => ?_⟩
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hy.1
    · exact hp z hz
  have hle1_ab : ∀ v ∈ U, v ≠ u → (G.neighborFinset v ∩ {a, b}).card ≤ 1 := by
    intro v hv hvu
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [mem_inter, mem_neighborFinset, mem_insert, mem_singleton] at hx hy
    by_contra hxy
    rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
    · exact hxy rfl
    · exact hno4 u _ v _ hua hx.1.symm hy.1 hub.symm hvu.symm hab
    · exact hno4 u _ v _ hua hy.1.symm hx.1 hub.symm hvu.symm hab
    · exact hxy rfl
  by_contra hnot
  push Not at hnot
  obtain ⟨v0, hv0U, hv0not⟩ := hnot
  have hv0K : v0 ∈ K := by
    simp only [K, mem_sdiff, S0, mem_filter]
    exact ⟨hv0U, fun h => hv0not h.2⟩
  have hK_deg : ∀ x ∈ K, 2 ≤ (G.neighborFinset x ∩ K).card := by
    intro x hx
    have hxU : x ∈ U := (mem_sdiff.mp hx).1
    have hxu : x ≠ u := fun h => (mem_sdiff.mp hx).2 (h ▸ huS0)
    have hpart : G.neighborFinset x ⊆ (G.neighborFinset x ∩ K) ∪ (G.neighborFinset x ∩ {a, b}) := by
      intro y hy
      simp only [mem_union, mem_inter, mem_neighborFinset] at hy ⊢
      by_cases yab : y ∈ ({a, b} : Finset V)
      · exact Or.inr ⟨hy, yab⟩
      · have hyU : y ∈ U := by simp [U, yab]
        by_cases hyS0 : y ∈ S0
        · exact absurd hy.symm (hno_edge_S0_K y hyS0 x hx)
        · exact Or.inl ⟨hy, mem_sdiff.mpr ⟨hyU, hyS0⟩⟩
    have h1 := Finset.card_le_card hpart
    have h2 := Finset.card_union_le (G.neighborFinset x ∩ K) (G.neighborFinset x ∩ {a, b})
    have h3 : (G.neighborFinset x).card = 3 := by simpa using hreg x
    have h4 := hle1_ab x hxU hxu
    omega
  have hK_ge3 : 3 ≤ K.card := by
    have h2 := hK_deg v0 hv0K
    have hsub : G.neighborFinset v0 ∩ K ⊆ K.erase v0 := by
      intro y hy
      simp only [mem_inter, mem_neighborFinset, mem_erase] at hy ⊢
      exact ⟨hy.1.ne.symm, hy.2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv0K] at hle
    omega
  have hK_ne3 : K.card ≠ 3 := by
    intro hK3
    obtain ⟨x, y, z, hxy, hxz, hyz, hKeq⟩ := Finset.card_eq_three.mp hK3
    have hxK : x ∈ K := by rw [hKeq]; simp
    have hyK : y ∈ K := by rw [hKeq]; simp
    have hzK : z ∈ K := by rw [hKeq]; simp
    have hadj_xy : G.Adj x y := by
      have h2 := hK_deg x hxK
      by_contra hn
      have hsub : G.neighborFinset x ∩ K ⊆ {z} := by
        intro w hw; simp only [mem_inter, mem_neighborFinset, hKeq, mem_insert, mem_singleton] at hw ⊢
        rcases hw.2 with rfl | rfl | rfl
        · exact absurd hw.1 (G.loopless.irrefl _)
        · exact absurd hw.1 hn
        · rfl
      have := Finset.card_le_card hsub; simp at this; omega
    have hadj_xz : G.Adj x z := by
      have h2 := hK_deg x hxK
      by_contra hn
      have hsub : G.neighborFinset x ∩ K ⊆ {y} := by
        intro w hw; simp only [mem_inter, mem_neighborFinset, hKeq, mem_insert, mem_singleton] at hw ⊢
        rcases hw.2 with rfl | rfl | rfl
        · exact absurd hw.1 (G.loopless.irrefl _)
        · rfl
        · exact absurd hw.1 hn
      have := Finset.card_le_card hsub; simp at this; omega
    have hadj_yz : G.Adj y z := by
      have h2 := hK_deg y hyK
      by_contra hn
      have hsub : G.neighborFinset y ∩ K ⊆ {x} := by
        intro w hw; simp only [mem_inter, mem_neighborFinset, hKeq, mem_insert, mem_singleton] at hw ⊢
        rcases hw.2 with rfl | rfl | rfl
        · rfl
        · exact absurd hw.1 (G.loopless.irrefl _)
        · exact absurd hw.1 hn
      have := Finset.card_le_card hsub; simp at this; omega
    have hex_ab : ∀ w ∈ K, G.Adj w a ∨ G.Adj w b := by
      intro w hw
      have h3 : (G.neighborFinset w).card = 3 := by simpa using hreg w
      have hsub_K : (G.neighborFinset w ∩ K).card ≤ 2 := by
        have hs : G.neighborFinset w ∩ K ⊆ K.erase w := by
          intro t ht; simp only [mem_inter, mem_neighborFinset, mem_erase] at ht ⊢
          exact ⟨ht.1.ne.symm, ht.2⟩
        have := Finset.card_le_card hs; rw [Finset.card_erase_of_mem hw, hK3] at this; omega
      by_contra hnone; push Not at hnone
      have hsub : G.neighborFinset w ⊆ G.neighborFinset w ∩ K := by
        intro t ht
        simp only [mem_inter, mem_neighborFinset] at ht ⊢
        refine ⟨ht, ?_⟩
        by_cases tab : t ∈ ({a, b} : Finset V)
        · simp only [mem_insert, mem_singleton] at tab
          rcases tab with rfl | rfl
          · exact absurd ht hnone.1
          · exact absurd ht hnone.2
        · have htU : t ∈ U := by simp [U, tab]
          by_cases htS0 : t ∈ S0
          · exact absurd ht.symm (hno_edge_S0_K t htS0 w hw)
          · exact mem_sdiff.mpr ⟨htU, htS0⟩
      have := Finset.card_le_card hsub; omega
    have hxa_ne : a ≠ x := fun h => by have := (mem_sdiff.mp hxK).1; simp [U, h] at this
    have hya_ne : a ≠ y := fun h => by have := (mem_sdiff.mp hyK).1; simp [U, h] at this
    have hza_ne : a ≠ z := fun h => by have := (mem_sdiff.mp hzK).1; simp [U, h] at this
    have hxb_ne : b ≠ x := fun h => by have := (mem_sdiff.mp hxK).1; simp [U, h] at this
    have hyb_ne : b ≠ y := fun h => by have := (mem_sdiff.mp hyK).1; simp [U, h] at this
    have hzb_ne : b ≠ z := fun h => by have := (mem_sdiff.mp hzK).1; simp [U, h] at this
    rcases hex_ab x hxK with hxa | hxb <;> rcases hex_ab y hyK with hya | hyb <;>
      rcases hex_ab z hzK with hza | hzb
    · exact hno4 a x z y hxa.symm hadj_xz hadj_yz.symm hya hza_ne hxy
    · exact hno4 a x z y hxa.symm hadj_xz hadj_yz.symm hya hza_ne hxy
    · exact hno4 a x y z hxa.symm hadj_xy hadj_yz hza hya_ne hxz
    · exact hno4 b y x z hyb.symm hadj_xy.symm hadj_xz hzb hxb_ne hyz
    · exact hno4 a y x z hya.symm hadj_xy.symm hadj_xz hza hxa_ne hyz
    · exact hno4 b x y z hxb.symm hadj_xy hadj_yz hzb hyb_ne hxz
    · exact hno4 b x z y hxb.symm hadj_xz hadj_yz.symm hyb hzb_ne hxy
    · exact hno4 b x z y hxb.symm hadj_xz hadj_yz.symm hyb hzb_ne hxy
  have hK_ge4 : 4 ≤ K.card := by omega
  have hUcard : U.card = 8 := by
    have hsub : ({a, b} : Finset V) ⊆ univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, h10, Finset.card_pair hab]
  have hS0K : S0.card + K.card = 8 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hS0sub
    change K.card + S0.card = U.card at h1
    omega
  have hS0_deg : ∀ x ∈ S0, x ≠ u → 2 ≤ (G.neighborFinset x ∩ S0).card := by
    intro x hx hxu
    have hxU : x ∈ U := hS0sub hx
    have hpart : G.neighborFinset x ⊆ (G.neighborFinset x ∩ S0) ∪ (G.neighborFinset x ∩ {a, b}) := by
      intro y hy
      simp only [mem_union, mem_inter, mem_neighborFinset] at hy ⊢
      by_cases yab : y ∈ ({a, b} : Finset V)
      · exact Or.inr ⟨hy, yab⟩
      · have hyU : y ∈ U := by simp [U, yab]
        by_cases hyS0 : y ∈ S0
        · exact Or.inl ⟨hy, hyS0⟩
        · exact absurd hy (hno_edge_S0_K x hx y (mem_sdiff.mpr ⟨hyU, hyS0⟩))
    have h1 := Finset.card_le_card hpart
    have h2 := Finset.card_union_le (G.neighborFinset x ∩ S0) (G.neighborFinset x ∩ {a, b})
    have h3 : (G.neighborFinset x).card = 3 := by simpa using hreg x
    have h4 := hle1_ab x hxU hxu
    omega
  have hu_S0_deg : (G.neighborFinset u ∩ S0).card = 1 := by
    have hpart : G.neighborFinset u = (G.neighborFinset u ∩ S0) ∪ {a, b} := by
      ext y
      simp only [mem_union, mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
      constructor
      · intro hy
        by_cases yab : y = a ∨ y = b
        · exact Or.inr yab
        · have hyU : y ∈ U := by simp [U, not_or.mp yab]
          have hyS0 : y ∈ S0 := by
            simp only [S0, mem_filter]
            refine ⟨hyU, ⟨.cons hy.symm .nil, fun z hz => ?_⟩⟩
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl
            · exact hyU
            · exact huU
          exact Or.inl ⟨hy, hyS0⟩
      · rintro (⟨hy, _⟩ | rfl | rfl)
        · exact hy
        · exact hua
        · exact hub
    have hdisj : Disjoint (G.neighborFinset u ∩ S0) {a, b} := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have hyU := hS0sub (mem_inter.mp hy1).2
      simp [U] at hyU
      simp only [mem_insert, mem_singleton] at hy2
      rcases hy2 with rfl | rfl <;> tauto
    have h3 : (G.neighborFinset u).card = 3 := by simpa using hreg u
    rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_pair hab] at h3
    omega
  have hS0_ge4 : 4 ≤ S0.card := by
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ S0).card)
    have hcu : c ≠ u := ((G.mem_neighborFinset u c).mp (mem_inter.mp hc).1).ne.symm
    have hcS0 : c ∈ S0 := (mem_inter.mp hc).2
    have hc2 := hS0_deg c hcS0 hcu
    have hne_d : ((G.neighborFinset c ∩ S0).erase u).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub1 : G.neighborFinset c ∩ S0 ⊆ {u} := by
        intro y hy
        by_contra hyu
        have : y ∈ (G.neighborFinset c ∩ S0).erase u := mem_erase.mpr ⟨by simpa using hyu, hy⟩
        rw [hemp] at this; exact Finset.notMem_empty y this
      have := Finset.card_le_card hsub1; simp at this; omega
    obtain ⟨d, hd⟩ := hne_d
    have hdu : d ≠ u := (mem_erase.mp hd).1
    have hd_adj_c : G.Adj c d := (G.mem_neighborFinset c d).mp (mem_inter.mp (mem_erase.mp hd).2).1
    have hdc : d ≠ c := hd_adj_c.ne.symm
    have hdS0 : d ∈ S0 := (mem_inter.mp (mem_erase.mp hd).2).2
    have hd_not_u : ¬ G.Adj d u := by
      intro hdu_adj
      have hd_in : d ∈ G.neighborFinset u ∩ S0 := mem_inter.mpr ⟨(G.mem_neighborFinset u d).mpr hdu_adj.symm, hdS0⟩
      have heq1 : G.neighborFinset u ∩ S0 = {c} := Finset.card_eq_one.mp hu_S0_deg |>.elim fun w hw => by
        have hcw : c = w := by rw [hw, mem_singleton] at hc; exact hc
        rw [← hcw] at hw; exact hw
      rw [heq1, mem_singleton] at hd_in
      exact hdc hd_in
    have hd2 := hS0_deg d hdS0 hdu
    have hsub_d : G.neighborFinset d ∩ S0 ⊆ (S0.erase u).erase d := by
      intro y hy
      simp only [mem_inter, mem_neighborFinset, mem_erase] at hy ⊢
      refine ⟨hy.1.ne.symm, ?_, hy.2⟩
      intro hyu; subst hyu; exact hd_not_u hy.1
    have hle := Finset.card_le_card hsub_d
    have hd_in_er : d ∈ S0.erase u := mem_erase.mpr ⟨hdu, hdS0⟩
    rw [Finset.card_erase_of_mem hd_in_er, Finset.card_erase_of_mem huS0] at hle
    omega
  have hK4 : K.card = 4 := by omega
  have hS04 : S0.card = 4 := by omega
  have hK_int : ∑ x ∈ K, (G.neighborFinset x ∩ K).card ≤ 8 :=
    c4free_four_deg_sum_le_eight hno4 hK4
  have hS0_int : ∑ x ∈ S0, (G.neighborFinset x ∩ S0).card ≤ 8 :=
    c4free_four_deg_sum_le_eight hno4 hS04
  have hK_ext : ∀ x ∈ K, (G.neighborFinset x ∩ K).card + (G.neighborFinset x ∩ {a, b}).card = 3 := by
    intro x hx
    have hdisj : Disjoint (G.neighborFinset x ∩ K) (G.neighborFinset x ∩ {a, b}) := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      have hyU := (mem_sdiff.mp (mem_inter.mp hy1).2).1
      have hyab := (mem_inter.mp hy2).2
      simp [U] at hyU; simp only [mem_insert, mem_singleton] at hyab
      rcases hyab with rfl | rfl <;> tauto
    have hunion : (G.neighborFinset x ∩ K) ∪ (G.neighborFinset x ∩ {a, b}) = G.neighborFinset x := by
      ext y; simp only [mem_union, mem_inter, mem_neighborFinset]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases yab : y ∈ ({a, b} : Finset V)
        · exact Or.inr ⟨h, yab⟩
        · have hyU : y ∈ U := by simp [U, yab]
          by_cases hyS0 : y ∈ S0
          · exact absurd h.symm (hno_edge_S0_K y hyS0 x hx)
          · exact Or.inl ⟨h, mem_sdiff.mpr ⟨hyU, hyS0⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simpa using hreg x
  have hS0_ext : ∀ x ∈ S0, (G.neighborFinset x ∩ S0).card + (G.neighborFinset x ∩ {a, b}).card = 3 := by
    intro x hx
    have hdisj : Disjoint (G.neighborFinset x ∩ S0) (G.neighborFinset x ∩ {a, b}) := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      have hyU := hS0sub (mem_inter.mp hy1).2
      have hyab := (mem_inter.mp hy2).2
      simp [U] at hyU; simp only [mem_insert, mem_singleton] at hyab
      rcases hyab with rfl | rfl <;> tauto
    have hunion : (G.neighborFinset x ∩ S0) ∪ (G.neighborFinset x ∩ {a, b}) = G.neighborFinset x := by
      ext y; simp only [mem_union, mem_inter, mem_neighborFinset]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases yab : y ∈ ({a, b} : Finset V)
        · exact Or.inr ⟨h, yab⟩
        · have hyU : y ∈ U := by simp [U, yab]
          by_cases hyS0 : y ∈ S0
          · exact Or.inl ⟨h, hyS0⟩
          · exact absurd h (hno_edge_S0_K x hx y (mem_sdiff.mpr ⟨hyU, hyS0⟩))
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simpa using hreg x
  have hsumK : ∑ x ∈ K, (G.neighborFinset x ∩ {a, b}).card ≥ 4 := by
    have h1 := Finset.sum_congr rfl hK_ext
    rw [Finset.sum_add_distrib, Finset.sum_const, hK4] at h1
    simp at h1; omega
  have hsumS0 : ∑ x ∈ S0, (G.neighborFinset x ∩ {a, b}).card ≥ 4 := by
    have h1 := Finset.sum_congr rfl hS0_ext
    rw [Finset.sum_add_distrib, Finset.sum_const, hS04] at h1
    simp at h1; omega
  have hdisjSK : Disjoint S0 K := Finset.disjoint_sdiff
  have hunionSK : S0 ∪ K = U := Finset.union_sdiff_of_subset hS0sub
  have hsumU : ∑ x ∈ U, (G.neighborFinset x ∩ {a, b}).card ≥ 8 := by
    rw [← hunionSK, Finset.sum_union hdisjSK]; omega
  have hsumU_le : ∑ x ∈ U, (G.neighborFinset x ∩ {a, b}).card ≤ 6 := by
    have hrew : ∀ x ∈ U, (G.neighborFinset x ∩ {a, b}).card =
        (if G.Adj a x then 1 else 0) + (if G.Adj b x then 1 else 0) := by
      intro x _
      have hf : G.neighborFinset x ∩ {a, b} = ({a, b} : Finset V).filter (fun y => G.Adj x y) := by
        ext y; simp [and_comm]
      rw [hf, Finset.filter_insert, Finset.filter_singleton]
      have sa : G.Adj x a ↔ G.Adj a x := G.adj_comm x a
      have sb : G.Adj x b ↔ G.Adj b x := G.adj_comm x b
      simp only [sa, sb]
      split_ifs <;> simp [hab]
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
    have ha_le : ∑ x ∈ U, (if G.Adj a x then 1 else 0) ≤ (G.neighborFinset a).card := by
      rw [← Finset.card_filter]
      exact Finset.card_le_card (fun x hx => by
        simp only [mem_filter, mem_neighborFinset] at hx ⊢; exact hx.2)
    have hb_le : ∑ x ∈ U, (if G.Adj b x then 1 else 0) ≤ (G.neighborFinset b).card := by
      rw [← Finset.card_filter]
      exact Finset.card_le_card (fun x hx => by
        simp only [mem_filter, mem_neighborFinset] at hx ⊢; exact hx.2)
    have hda : (G.neighborFinset a).card = 3 := by simpa using hreg a
    have hdb : (G.neighborFinset b).card = 3 := by simpa using hreg b
    omega
  omega

/-- Greedy 3-coloring: given S ⊆ univ \ {a, b} with u ∈ S, every v ∈ S reachable from u inside S,
    and a proper 3-coloring f on Sᶜ with f a = 0 and f b = 0, extends to a total proper 3-coloring. -/
private lemma greedy_three_color {V : Type} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V]
    (hreg : ∀ v, G.degree v = 3)
    {u a b : V} (hua : G.Adj u a) (hub : G.Adj u b) (hab : a ≠ b) :
    ∀ (n : ℕ) (S : Finset V), S.card = n →
      u ∈ S → a ∉ S → b ∉ S →
      (∀ v ∈ S, ReachIn G S v u) →
      ∀ (f : V → Fin 3),
        f a = 0 → f b = 0 →
        (∀ x ∉ S, ∀ y ∉ S, G.Adj x y → f x ≠ f y) →
        ∃ g : V → Fin 3, ∀ x y, G.Adj x y → g x ≠ g y := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hSn huS haS hbS hreach f hfa hfb hfprop
    by_cases hS1 : S.card = 1
    · have hSeq : S = {u} := by
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hS1
        have huw : u = w := by rw [hw, mem_singleton] at huS; exact huS
        rw [← huw] at hw; exact hw
      have hnu_card : (G.neighborFinset u).card = 3 := by simpa using hreg u
      have hab_sub : ({a, b} : Finset V) ⊆ G.neighborFinset u := by
        intro x hx; simp only [mem_insert, mem_singleton, mem_neighborFinset] at hx ⊢
        rcases hx with rfl | rfl <;> assumption
      have hrem_card : (G.neighborFinset u \ {a, b}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hab_sub, hnu_card, Finset.card_pair hab]
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hrem_card
      have hcol_exists : ∃ col : Fin 3, col ≠ 0 ∧ col ≠ f c := by
        obtain ⟨col, hcol⟩ := exists_free_color3 (s := ({0, f c} : Finset (Fin 3))) (by
          have := Finset.card_insert_le (0 : Fin 3) {f c}; simp at this; omega)
        simp only [mem_insert, mem_singleton, not_or] at hcol
        exact ⟨col, hcol.1, hcol.2⟩
      obtain ⟨col, hcol0, hcolc⟩ := hcol_exists
      refine ⟨Function.update f u col, fun x y hxy => ?_⟩
      by_cases hxu : x = u
      · subst hxu
        have hyu : y ≠ x := hxy.ne.symm
        simp only [Function.update_self, Function.update_of_ne hyu]
        by_cases hya : y = a
        · subst hya; rw [hfa]; exact hcol0
        · by_cases hyb : y = b
          · subst hyb; rw [hfb]; exact hcol0
          · have hyc : y ∈ G.neighborFinset x \ {a, b} := by
              simp [mem_sdiff, mem_neighborFinset, hxy, hya, hyb]
            rw [hc, mem_singleton] at hyc
            subst hyc; exact hcolc
      · by_cases hyu : y = u
        · subst hyu
          simp only [Function.update_self, Function.update_of_ne hxu]
          by_cases hxa : x = a
          · subst hxa; rw [hfa]; exact hcol0.symm
          · by_cases hxb : x = b
            · subst hxb; rw [hfb]; exact hcol0.symm
            · have hxc : x ∈ G.neighborFinset y \ {a, b} := by
                simp [mem_sdiff, mem_neighborFinset, hxy.symm, hxa, hxb]
              rw [hc, mem_singleton] at hxc
              subst hxc; exact hcolc.symm
        · simp only [Function.update_of_ne hxu, Function.update_of_ne hyu]
          have hxS : x ∉ S := by rw [hSeq, mem_singleton]; exact hxu
          have hyS : y ∉ S := by rw [hSeq, mem_singleton]; exact hyu
          exact hfprop x hxS y hyS hxy
    · classical
      have hdist_ex : ∀ v ∈ S, ∃ d : ℕ, ∃ p : G.Walk v u, p.length = d ∧ ∀ z ∈ p.support, z ∈ S := by
        intro v hv
        rcases hreach v hv with ⟨p, hp⟩
        exact ⟨p.length, p, rfl, hp⟩
      let dist : V → ℕ := fun v =>
        if hv : v ∈ S then Nat.find (hdist_ex v hv) else 0
      have hSer_ne : (S.erase u).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : S ⊆ {u} := fun x hx => by
          by_contra hxu
          have : x ∈ S.erase u := mem_erase.mpr ⟨by simpa using hxu, hx⟩
          rw [hemp] at this; exact Finset.notMem_empty x this
        have hle := Finset.card_le_card hsub; simp at hle
        have hge : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, huS⟩
        omega
      obtain ⟨w, hw_er, hw_max⟩ := Finset.exists_max_image (S.erase u) dist hSer_ne
      have hwu : w ≠ u := (mem_erase.mp hw_er).1
      have hwS : w ∈ S := (mem_erase.mp hw_er).2
      let S' : Finset V := S.erase w
      have huS' : u ∈ S' := mem_erase.mpr ⟨hwu.symm, huS⟩
      have haS' : a ∉ S' := fun h => haS (mem_erase.mp h).2
      have hbS' : b ∉ S' := fun h => hbS (mem_erase.mp h).2
      have hw_spec := Nat.find_spec (hdist_ex w hwS)
      rcases hw_spec with ⟨pw, hpw_len, hpw_sup⟩
      have hw_nbr_S' : ∃ w' ∈ S', G.Adj w w' := by
        cases pw with
        | nil => exact absurd rfl hwu
        | @cons _ w' _ hadj q =>
          have hw'S : w' ∈ S := hpw_sup w' (by simp)
          have hw'w : w' ≠ w := hadj.ne.symm
          exact ⟨w', mem_erase.mpr ⟨hw'w, hw'S⟩, hadj⟩
      have hreach' : ∀ v ∈ S', ReachIn G S' v u := by
        intro v hv'
        have hvS : v ∈ S := (mem_erase.mp hv').2
        have hvw : v ≠ w := (mem_erase.mp hv').1
        by_cases hvu : v = u
        · subst hvu
          exact ⟨.nil, fun z hz => by
            have hzv : z = v := by simpa using hz
            rw [hzv]; exact huS'⟩
        · rcases Nat.find_spec (hdist_ex v hvS) with ⟨pv, hpv_len, hpv_sup⟩
          refine ⟨pv, fun z hz => mem_erase.mpr ⟨?_, hpv_sup z hz⟩⟩
          intro hzw; subst hzw
          have hsub_len : (pv.dropUntil z hz).length < pv.length := by
            have h1 := Walk.take_spec pv hz
            have hlen_eq : (pv.takeUntil z hz).length + (pv.dropUntil z hz).length = pv.length := by
              rw [← Walk.length_append, h1]
            have hpos : 0 < (pv.takeUntil z hz).length := by
              cases ht : pv.takeUntil z hz with
              | nil => exact absurd rfl hvw
              | cons _ _ => simp
            omega
          have hdrop_sup : ∀ t ∈ (pv.dropUntil z hz).support, t ∈ S := fun t ht =>
            hpv_sup t (Walk.support_dropUntil_subset_support pv hz ht)
          have hdw_le : dist z ≤ (pv.dropUntil z hz).length := by
            simp only [dist, dif_pos hwS]
            exact Nat.find_min' (hdist_ex z hwS) ⟨pv.dropUntil z hz, rfl, hdrop_sup⟩
          have hdv_eq : dist v = pv.length := by
            simp only [dist, dif_pos hvS, hpv_len]
          have hmax_v : dist v ≤ dist z := hw_max v (mem_erase.mpr ⟨hvu, hvS⟩)
          omega
      obtain ⟨w', hw'S', hww'⟩ := hw_nbr_S'
      have hbad_card : ((G.neighborFinset w \ S).image f).card ≤ 2 := by
        have h1 := Finset.card_image_le (s := G.neighborFinset w \ S) (f := f)
        have hw'S : w' ∈ S := (mem_erase.mp hw'S').2
        have hsub : G.neighborFinset w \ S ⊆ (G.neighborFinset w).erase w' := by
          intro y hy
          simp only [mem_sdiff, mem_erase] at hy ⊢
          exact ⟨fun h => hy.2 (h ▸ hw'S), hy.1⟩
        have h2 := Finset.card_le_card hsub
        have hw'_in : w' ∈ G.neighborFinset w := (G.mem_neighborFinset w w').mpr hww'
        rw [Finset.card_erase_of_mem hw'_in] at h2
        have h3 : (G.neighborFinset w).card = 3 := by simpa using hreg w
        omega
      obtain ⟨col, hcol⟩ := exists_free_color3 hbad_card
      have hwa : w ≠ a := fun h => haS (h ▸ hwS)
      have hwb : w ≠ b := fun h => hbS (h ▸ hwS)
      let f' : V → Fin 3 := Function.update f w col
      have hfa' : f' a = 0 := by simp [f', Function.update_of_ne hwa.symm, hfa]
      have hfb' : f' b = 0 := by simp [f', Function.update_of_ne hwb.symm, hfb]
      have hf'prop : ∀ x ∉ S', ∀ y ∉ S', G.Adj x y → f' x ≠ f' y := by
        intro x hx y hy hxy
        by_cases hxw : x = w
        · subst hxw
          have hyw : y ≠ x := hxy.ne.symm
          have hyS : y ∉ S := fun h => hy (mem_erase.mpr ⟨hyw, h⟩)
          simp only [f', Function.update_self, Function.update_of_ne hyw]
          intro heq
          apply hcol
          exact Finset.mem_image.mpr ⟨y, mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, hyS⟩, heq.symm⟩
        · by_cases hyw : y = w
          · subst hyw
            have hxS : x ∉ S := fun h => hx (mem_erase.mpr ⟨hxw, h⟩)
            simp only [f', Function.update_self, Function.update_of_ne hxw]
            intro heq
            apply hcol
            exact Finset.mem_image.mpr ⟨x, mem_sdiff.mpr ⟨(G.mem_neighborFinset y x).mpr hxy.symm, hxS⟩, heq⟩
          · have hxS : x ∉ S := fun h => hx (mem_erase.mpr ⟨hxw, h⟩)
            have hyS : y ∉ S := fun h => hy (mem_erase.mpr ⟨hyw, h⟩)
            simp only [f', Function.update_of_ne hxw, Function.update_of_ne hyw]
            exact hfprop x hxS y hyS hxy
      have hlt : S'.card < n := by rw [← hSn]; exact Finset.card_erase_lt_of_mem hwS
      exact ih S'.card hlt S' rfl huS' haS' hbS' hreach' f' hfa' hfb' hf'prop

theorem leaf1_main :
    ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      Fintype.card V ≤ 10 → Nonempty V → (∀ v, G.degree v = 3) →
      (∀ (A : Set V), 2 ≤ A.ncard → (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
        A.ncard + 3 ≤ {v : V | ∃ a ∈ A, G.Adj a v}.ncard) →
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  intro V G _ _ hcard hne hreg hexp
  classical
  by_contra hno
  have hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False :=
    fun a b c d hab hbc hcd hda hac hbd => no_c4_of_no_pow2 hno hab hbc hcd hda hac hbd
  obtain ⟨u0⟩ := hne
  obtain ⟨a0, b0, hua0, hub0, hab0, hnab0⟩ := exists_nonadj_neighbors hreg hno4 u0
  have hge7 : 7 ≤ Fintype.card V := by
    have h := indep_bound hexp (A := {a0, b0}) (by rw [Finset.card_pair hab0]) (by
      intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact G.loopless.irrefl _ hxy
      · exact hnab0 hxy
      · exact hnab0 hxy.symm
      · exact G.loopless.irrefl _ hxy)
    rw [Finset.card_pair hab0] at h
    omega
  have heven : Even (Fintype.card V) := by
    have hhs := G.sum_degrees_eq_twice_card_edges
    have hsum3 : ∑ v : V, G.degree v = 3 * Fintype.card V := by
      simp [hreg, mul_comm]
    rw [hsum3] at hhs
    exact ⟨G.edgeFinset.card - Fintype.card V, by omega⟩
  rcases heven with ⟨m, hm⟩
  have h8or10 : Fintype.card V = 8 ∨ Fintype.card V = 10 := by omega
  rcases h8or10 with h8 | h10
  · let R : Finset V := (univ : Finset V) \ insert u0 (G.neighborFinset u0)
    have hRcard : R.card = 4 := by
      have hsub : insert u0 (G.neighborFinset u0) ⊆ univ := Finset.subset_univ _
      have hu_not : u0 ∉ G.neighborFinset u0 := by simp
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, h8, Finset.card_insert_of_notMem hu_not]
      have hd : (G.neighborFinset u0).card = 3 := by simpa using hreg u0
      omega
    have hRclique : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      by_contra hnxy
      have hxu : x ≠ u0 := by
        intro h; subst h; simp [R] at hx
      have hyu : y ≠ u0 := by
        intro h; subst h; simp [R] at hy
      have hnux : ¬ G.Adj u0 x := by
        intro h; simp [R] at hx; exact hx.2 h
      have hnuy : ¬ G.Adj u0 y := by
        intro h; simp [R] at hy; exact hy.2 h
      have hcard3 : ({u0, x, y} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
        simp [hxu.symm, hyu.symm]
      have h9 := indep_bound hexp (A := {u0, x, y}) (by omega) (by
        intro p hp q hq hpq
        simp only [mem_insert, mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        · exact G.loopless.irrefl _ hpq
        · exact hnux hpq
        · exact hnuy hpq
        · exact hnux hpq.symm
        · exact G.loopless.irrefl _ hpq
        · exact hnxy hpq
        · exact hnuy hpq.symm
        · exact hnxy hpq.symm
        · exact G.loopless.irrefl _ hpq)
      omega
    obtain ⟨r0, r1, r2, r3, h01, h02, h03, h12, h13, h23, hReq⟩ := Finset.card_eq_four.mp hRcard
    have hr0 : r0 ∈ R := by rw [hReq]; simp
    have hr1 : r1 ∈ R := by rw [hReq]; simp
    have hr2 : r2 ∈ R := by rw [hReq]; simp
    have hr3 : r3 ∈ R := by rw [hReq]; simp
    exact hno4 r0 r1 r2 r3 (hRclique r0 hr0 r1 hr1 h01) (hRclique r1 hr1 r2 hr2 h12)
      (hRclique r2 hr2 r3 hr3 h23) (hRclique r3 hr3 r0 hr0 h03.symm) h02 h13
  · have hconn := delete_ab_connected h10 hreg hno4 hua0 hub0 hab0
    let S : Finset V := (univ : Finset V) \ {a0, b0}
    have huS : u0 ∈ S := by simp [S, hua0.ne, hub0.ne]
    have haS : a0 ∉ S := by simp [S]
    have hbS : b0 ∉ S := by simp [S]
    obtain ⟨g, hg⟩ := greedy_three_color hreg hua0 hub0 hab0 S.card S rfl huS haS hbS hconn
      (fun _ => 0) rfl rfl (by
        intro x hx y hy hxy
        have hx' : x = a0 ∨ x = b0 := by
          by_cases h : x = a0
          · exact Or.inl h
          · exact Or.inr (by simpa [S, h] using hx)
        have hy' : y = a0 ∨ y = b0 := by
          by_cases h : y = a0
          · exact Or.inl h
          · exact Or.inr (by simpa [S, h] using hy)
        rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
        · exact absurd hxy (G.loopless.irrefl _)
        · exact absurd hxy hnab0
        · exact absurd hxy.symm hnab0
        · exact absurd hxy (G.loopless.irrefl _))
    have hsum_col : ∑ c : Fin 3, ((univ : Finset V).filter (fun v => g v = c)).card = 10 := by
      have hbi : (univ.biUnion (fun c : Fin 3 => (univ : Finset V).filter (fun v => g v = c))).card =
          ∑ c : Fin 3, ((univ : Finset V).filter (fun v => g v = c)).card :=
        Finset.card_biUnion (fun c1 _ c2 _ hne => by
          simp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          simp only [mem_filter] at hv1 hv2
          exact hne (hv1.2.symm.trans hv2.2))
      have heq : univ.biUnion (fun c : Fin 3 => (univ : Finset V).filter (fun v => g v = c)) = univ := by
        ext v; simp
      rw [heq, Finset.card_univ, h10] at hbi
      exact hbi.symm
    have hex4 : ∃ c : Fin 3, 4 ≤ ((univ : Finset V).filter (fun v => g v = c)).card := by
      by_contra hall
      push Not at hall
      have hle : ∑ c : Fin 3, ((univ : Finset V).filter (fun v => g v = c)).card ≤ ∑ _c : Fin 3, 3 :=
        Finset.sum_le_sum (fun c _ => Nat.le_of_lt_succ (hall c))
      simp at hle; omega
    obtain ⟨c, hc4⟩ := hex4
    let A : Finset V := (univ : Finset V).filter (fun v => g v = c)
    have hA4 : 4 ≤ A.card := hc4
    have hindA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
      intro x hx y hy hxy
      simp only [A, mem_filter] at hx hy
      exact hg x y hxy (hx.2.trans hy.2.symm)
    have h11 := indep_bound hexp (A := A) (by omega) hindA
    omega

end PopeGrokR1Leaf1


theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R2_H2_R1.H1 :=
  PopeGrokR1Leaf1.leaf1_main
