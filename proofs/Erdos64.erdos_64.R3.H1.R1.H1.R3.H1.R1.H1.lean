import OMAReductions.R_Erdos64_erdos_64_R3_H1_R1_H1_R3_H1_R1
import Mathlib

/-!
# Proof of Erdos64.erdos_64.R3.H1.R1.H1.R3.H1.R1.H1

Every finite simple graph on at most 10 vertices with minimum degree at least 3, whose high-degree
vertices H = {x | deg x ≥ 4} form an independent set with |H| ≤ |V|/3 (and satisfying the
remaining hypotheses of H1), contains either a 4-cycle or an 8-cycle.

Proof outline:
1. Assuming no C_4 and no C_8, any two distinct vertices in H share at most 1 neighbor in V_3.
   Together with 2|V| ≤ 3|V_3| and |V| ≤ 10, this forces |H| ≤ 2.
2. Case |H| = 1: let h ∈ H have degree d ≥ 4, N = N(h), R = V \ ({h} ∪ N). Counting N–R edges
   gives 4 ≤ d ≤ |R| and 1 + d + |R| ≤ 10, so d = 4 and |R| ∈ {4, 5}.
   |R| = 4 forces R to be 2-regular on 4 vertices (a C_4); |R| = 5 gives degree sum 31 (odd).
3. Case |H| = 2: |V_3| ≥ d_1 + d_2 - 1 ≥ 7 forces |V| ∈ {9, 10}. |V| = 9 gives degree sum 29 (odd).
   For |V| = 10, handshaking forces d_1 = d_2 = 4. If N(h_1) ∩ N(h_2) = {c}, the remaining vertex r
   must be adjacent to c and some a_0 ∈ N(h_1) \ {c}, giving C_4 (h_1–c–r–a_0–h_1).
   If N(h_1) ∩ N(h_2) = ∅, every vertex in A = N(h_1) and B = N(h_2) has internal degree 1 and
   cross-degree 1, yielding an explicit C_8: h_1–a_0–b_0–b_1–h_2–b_3–b_2–a_1–h_1.
4. Case |H| = 0 (3-regular): handshaking gives |V| ∈ {4, 6, 8, 10}.
   |V| = 4 (K_4), |V| = 6 (pigeonhole on N(v) → R), and |V| = 8 (2-regular R of size 4) all give C_4.
   For |V| = 10: if triangle-free, the graph is forced to be Petersen, yielding an explicit C_8;
   if it has a triangle T = {x, y, z}, its outside neighbors M = {x', y', z'} are independent and
   send 6 edges to S = V \ (T ∪ M) (|S| = 4), yielding an explicit C_8 in both degree profiles
   (3,1,1,1) and (2,2,1,1).
-/
-- PROVENANCE by Pope Grok, source erdos64/proofs/Erdos64.erdos_64.R3.H1.R1.H1.R3.H1.R1.H1.lean, 2026-12-31

open SimpleGraph Finset

namespace PopeGrokR3Leaf2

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

private lemma no_c8_of_no_pow2 {V : Type} {G : SimpleGraph V}
    (hno : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e67 : G.Adj v6 v7) (e70 : G.Adj v7 v0)
    (hnd : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup) : False := by
  let w : G.Walk v0 v0 :=
    .cons e01 (.cons e12 (.cons e23 (.cons e34 (.cons e45 (.cons e56 (.cons e67 (.cons e70 .nil)))))))
  have hw_cyc : w.IsCycle := by
    rw [Walk.isCycle_def]
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true, ← ne_eq] at hnd
    rcases hnd with ⟨⟨h01, h02, h03, h04, h05, h06, h07⟩, ⟨h12, h13, h14, h15, h16, h17⟩,
      ⟨h23, h24, h25, h26, h27⟩, ⟨h34, h35, h36, h37⟩, ⟨h45, h46, h47⟩, ⟨h56, h57⟩, h67⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.isTrail_def]
      simp [w, h01, h02, h03, h04, h05, h06, h07, h12, h13, h14, h15, h16, h17,
        h23, h24, h25, h26, h27, h34, h35, h36, h37, h45, h46, h47, h56, h57, h67,
        h01.symm, h02.symm, h03.symm, h04.symm, h05.symm, h06.symm, h07.symm]
    · simp [w]
    · simp [w, h12, h13, h14, h15, h16, h17, h23, h24, h25, h26, h27,
        h34, h35, h36, h37, h45, h46, h47, h56, h57, h67,
        h01.symm, h02.symm, h03.symm, h04.symm, h05.symm, h06.symm, h07.symm]
  exact hno ⟨3, v0, w, by omega, hw_cyc, rfl⟩

/-- Any two distinct vertices in a C4-free graph share at most 1 common neighbor. -/
private lemma common_nbr_le_one {V : Type} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V]
    (hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False)
    {u v : V} (huv : u ≠ v) :
    (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hxy
  simp only [mem_inter, mem_neighborFinset] at hx hy
  exact hno4 u x v y hx.1 hx.2.symm hy.2 hy.1.symm huv hxy

/-- In a C4-free graph, every neighbor of u has at most 1 other neighbor inside N(u). -/
private lemma nbr_in_nbr_le_one {V : Type} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V]
    (hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False)
    {u x : V} (hux : G.Adj u x) :
    (G.neighborFinset x ∩ G.neighborFinset u).card ≤ 1 :=
  common_nbr_le_one hno4 hux.ne.symm

/-- In a C4-free graph, no 4-vertex set S can have every vertex with ≥ 2 neighbors inside S. -/
private lemma c4free_four_not_min_deg_two {V : Type} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V]
    (hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False)
    {S : Finset V} (hScard : S.card = 4) (h2 : ∀ x ∈ S, 2 ≤ (G.neighborFinset x ∩ S).card) :
    False := by
  obtain ⟨v0, v1, v2, v3, h01, h02, h03, h12, h13, h23, rfl⟩ := Finset.card_eq_four.mp hScard
  have hd : ∀ x ∈ ({v0, v1, v2, v3} : Finset V),
      2 ≤ (if G.Adj x v0 then 1 else 0) + (if G.Adj x v1 then 1 else 0) +
          (if G.Adj x v2 then 1 else 0) + (if G.Adj x v3 then 1 else 0) := by
    intro x hx
    have hsub : G.neighborFinset x ∩ {v0, v1, v2, v3} =
        ({v0, v1, v2, v3} : Finset V).filter (fun y => G.Adj x y) := by
      ext y; simp [and_comm]
    have h := h2 x hx
    rw [hsub] at h
    simp only [Finset.filter_insert, Finset.filter_singleton] at h
    split_ifs at h ⊢ <;> simp [h01, h02, h03, h12, h13, h23] at h ⊢
  have d0 := hd v0 (by simp)
  have d1 := hd v1 (by simp)
  have d2 := hd v2 (by simp)
  have d3 := hd v3 (by simp)
  simp only [G.loopless.irrefl, ite_false] at d0 d1 d2 d3
  have s01 : G.Adj v1 v0 ↔ G.Adj v0 v1 := G.adj_comm v1 v0
  have s02 : G.Adj v2 v0 ↔ G.Adj v0 v2 := G.adj_comm v2 v0
  have s03 : G.Adj v3 v0 ↔ G.Adj v0 v3 := G.adj_comm v3 v0
  have s12 : G.Adj v2 v1 ↔ G.Adj v1 v2 := G.adj_comm v2 v1
  have s13 : G.Adj v3 v1 ↔ G.Adj v1 v3 := G.adj_comm v3 v1
  have s23 : G.Adj v3 v2 ↔ G.Adj v2 v3 := G.adj_comm v3 v2
  simp only [s01, s02, s03, s12, s13, s23] at d0 d1 d2 d3
  by_cases e01 : G.Adj v0 v1 <;> by_cases e02 : G.Adj v0 v2 <;> by_cases e03 : G.Adj v0 v3 <;>
    by_cases e12 : G.Adj v1 v2 <;> by_cases e13 : G.Adj v1 v3 <;> by_cases e23 : G.Adj v2 v3
  all_goals simp only [e01, e02, e03, e12, e13, e23, ite_true, ite_false] at d0 d1 d2 d3
  all_goals try omega
  all_goals first
    | exact hno4 v0 v1 v2 v3 e01 e12 e23 e03.symm h02 h13
    | exact hno4 v0 v1 v3 v2 e01 e13 e23.symm e02.symm h03 h12
    | exact hno4 v0 v2 v1 v3 e02 e12.symm e13 e03.symm h01 h23

/-- Double counting of edges between two Finsets A and B. -/
private lemma sum_inter_comm {V : Type} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have h1 : ∀ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
    intro a _
    rw [← Finset.card_filter]
    congr 1; ext b; simp [and_comm]
  have h2 : ∀ b ∈ B, (G.neighborFinset b ∩ A).card = ∑ a ∈ A, if G.Adj a b then 1 else 0 := by
    intro b _
    rw [← Finset.card_filter]
    congr 1; ext a; simp [and_comm, G.adj_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

/-- Case |H| = 2, n = 10, d1 = d2 = 4, N(h1) ∩ N(h2) = ∅: explicit C8! -/
private lemma case_H2_disjoint {V : Type} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V]
    (h10 : Fintype.card V = 10)
    (hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False)
    (hno8 : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : V,
      G.Adj v0 v1 → G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v4 →
      G.Adj v4 v5 → G.Adj v5 v6 → G.Adj v6 v7 → G.Adj v7 v0 →
      [v0, v1, v2, v3, v4, v5, v6, v7].Nodup → False)
    {h1 h2 : V} (hh12 : h1 ≠ h2) (hnh : ¬ G.Adj h1 h2)
    (hd1 : G.degree h1 = 4) (hd2 : G.degree h2 = 4)
    (hdeg3 : ∀ x, x ≠ h1 → x ≠ h2 → G.degree x = 3)
    (hdisj : Disjoint (G.neighborFinset h1) (G.neighborFinset h2)) : False := by
  let A : Finset V := G.neighborFinset h1
  let B : Finset V := G.neighborFinset h2
  have hA4 : A.card = 4 := by simpa [A] using hd1
  have hB4 : B.card = 4 := by simpa [B] using hd2
  have hh1A : h1 ∉ A := by simp [A]
  have hh2B : h2 ∉ B := by simp [B]
  have hh1B : h1 ∉ B := by simp [B, G.adj_comm, hnh]
  have hh2A : h2 ∉ A := by simp [A, hnh]
  -- Partition of univ: {h1, h2} ∪ A ∪ B = univ (card 2 + 4 + 4 = 10)
  have hpart : ∀ x : V, x = h1 ∨ x = h2 ∨ x ∈ A ∨ x ∈ B := by
    let U : Finset V := ({h1, h2} : Finset V) ∪ (A ∪ B)
    have hd_ab : Disjoint A B := hdisj
    have hd_h : Disjoint ({h1, h2} : Finset V) (A ∪ B) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_insert, mem_singleton] at hx1
      simp only [mem_union] at hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact hh1A h
      · exact hh1B h
      · exact hh2A h
      · exact hh2B h
    have hUcard : U.card = 10 := by
      simp only [U]
      rw [Finset.card_union_of_disjoint hd_h, Finset.card_union_of_disjoint hd_ab,
        Finset.card_pair hh12, hA4, hB4]
    have hUeq : U = univ := Finset.eq_univ_of_card U (by rw [hUcard, h10])
    intro x
    have hx : x ∈ U := hUeq ▸ mem_univ x
    simp only [U, mem_union, mem_insert, mem_singleton] at hx
    tauto
  -- Every a ∈ A has exactly 1 neighbor in A and 1 neighbor in B!
  have hA_one : ∀ a ∈ A, (G.neighborFinset a ∩ A).card = 1 ∧ (G.neighborFinset a ∩ B).card = 1 := by
    intro a ha
    have ha1 : a ≠ h1 := ((G.mem_neighborFinset h1 a).mp ha).ne.symm
    have ha2 : a ≠ h2 := fun h => hh2A (h ▸ ha)
    have hna2 : ¬ G.Adj a h2 := fun h => Finset.disjoint_left.mp hdisj ha ((G.mem_neighborFinset h2 a).mpr h.symm)
    have hsub : G.neighborFinset a ⊆ insert h1 ((G.neighborFinset a ∩ A) ∪ (G.neighborFinset a ∩ B)) := by
      intro y hy
      have hay : G.Adj a y := (G.mem_neighborFinset a y).mp hy
      simp only [mem_insert, mem_union, mem_inter, mem_neighborFinset]
      rcases hpart y with rfl | rfl | hyA | hyB
      · exact Or.inl rfl
      · exact absurd hay hna2
      · exact Or.inr (Or.inl ⟨hay, hyA⟩)
      · exact Or.inr (Or.inr ⟨hay, hyB⟩)
    have hle1 : (G.neighborFinset a ∩ A).card ≤ 1 := nbr_in_nbr_le_one hno4 ((G.mem_neighborFinset h1 a).mp ha)
    have hle2 : (G.neighborFinset a ∩ B).card ≤ 1 := common_nbr_le_one hno4 ha2
    have h3 : (G.neighborFinset a).card = 3 := by simpa using hdeg3 a ha1 ha2
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_insert_le h1 ((G.neighborFinset a ∩ A) ∪ (G.neighborFinset a ∩ B))
    have hc3 := Finset.card_union_le (G.neighborFinset a ∩ A) (G.neighborFinset a ∩ B)
    omega
  -- Every b ∈ B has exactly 1 neighbor in B and 1 neighbor in A!
  have hB_one : ∀ b ∈ B, (G.neighborFinset b ∩ B).card = 1 ∧ (G.neighborFinset b ∩ A).card = 1 := by
    intro b hb
    have hb2 : b ≠ h2 := ((G.mem_neighborFinset h2 b).mp hb).ne.symm
    have hb1 : b ≠ h1 := fun h => hh1B (h ▸ hb)
    have hnb1 : ¬ G.Adj b h1 := fun h => Finset.disjoint_left.mp hdisj ((G.mem_neighborFinset h1 b).mpr h.symm) hb
    have hsub : G.neighborFinset b ⊆ insert h2 ((G.neighborFinset b ∩ B) ∪ (G.neighborFinset b ∩ A)) := by
      intro y hy
      have hby : G.Adj b y := (G.mem_neighborFinset b y).mp hy
      simp only [mem_insert, mem_union, mem_inter, mem_neighborFinset]
      rcases hpart y with rfl | rfl | hyA | hyB
      · exact absurd hby hnb1
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hby, hyA⟩)
      · exact Or.inr (Or.inl ⟨hby, hyB⟩)
    have hle1 : (G.neighborFinset b ∩ B).card ≤ 1 := nbr_in_nbr_le_one hno4 ((G.mem_neighborFinset h2 b).mp hb)
    have hle2 : (G.neighborFinset b ∩ A).card ≤ 1 := common_nbr_le_one hno4 hb1
    have h3 : (G.neighborFinset b).card = 3 := by simpa using hdeg3 b hb1 hb2
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_insert_le h2 ((G.neighborFinset b ∩ B) ∪ (G.neighborFinset b ∩ A))
    have hc3 := Finset.card_union_le (G.neighborFinset b ∩ B) (G.neighborFinset b ∩ A)
    omega
  -- Pick a0 ∈ A, its A-mate a1, its B-mate b0, b0's B-mate b1, a1's B-mate b2, b2's B-mate b3
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨a1, ha1_in⟩ := Finset.card_pos.mp (by rw [(hA_one a0 ha0).1]; omega)
  have ha0a1 : G.Adj a0 a1 := (G.mem_neighborFinset a0 a1).mp (mem_inter.mp ha1_in).1
  have ha1 : a1 ∈ A := (mem_inter.mp ha1_in).2
  obtain ⟨b0, hb0_in⟩ := Finset.card_pos.mp (by rw [(hA_one a0 ha0).2]; omega)
  have ha0b0 : G.Adj a0 b0 := (G.mem_neighborFinset a0 b0).mp (mem_inter.mp hb0_in).1
  have hb0 : b0 ∈ B := (mem_inter.mp hb0_in).2
  obtain ⟨b1, hb1_in⟩ := Finset.card_pos.mp (by rw [(hB_one b0 hb0).1]; omega)
  have hb0b1 : G.Adj b0 b1 := (G.mem_neighborFinset b0 b1).mp (mem_inter.mp hb1_in).1
  have hb1 : b1 ∈ B := (mem_inter.mp hb1_in).2
  obtain ⟨b2, hb2_in⟩ := Finset.card_pos.mp (by rw [(hA_one a1 ha1).2]; omega)
  have ha1b2 : G.Adj a1 b2 := (G.mem_neighborFinset a1 b2).mp (mem_inter.mp hb2_in).1
  have hb2 : b2 ∈ B := (mem_inter.mp hb2_in).2
  obtain ⟨b3, hb3_in⟩ := Finset.card_pos.mp (by rw [(hB_one b2 hb2).1]; omega)
  have hb2b3 : G.Adj b2 b3 := (G.mem_neighborFinset b2 b3).mp (mem_inter.mp hb3_in).1
  have hb3 : b3 ∈ B := (mem_inter.mp hb3_in).2
  -- Distinctness of all 8 vertices: h1, a0, b0, b1, h2, b3, b2, a1
  have hab_disj : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy h => Finset.disjoint_left.mp hdisj hx (h ▸ hy)
  have hb2_ne_b0 : b2 ≠ b0 := by
    intro h; subst h
    -- b0 has only 1 neighbor in A, yet both a0 and a1 are adj to b0!
    have h1 := (hB_one b2 hb2).2
    have hsub : ({a0, a1} : Finset V) ⊆ G.neighborFinset b2 ∩ A := by
      intro x hx; simp only [mem_insert, mem_singleton, mem_inter, mem_neighborFinset] at hx ⊢
      rcases hx with rfl | rfl
      · exact ⟨ha0b0.symm, ha0⟩
      · exact ⟨ha1b2.symm, ha1⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair ha0a1.ne] at this; omega
  have hb2_ne_b1 : b2 ≠ b1 := by
    intro h; subst h
    exact hno4 a0 a1 b2 b0 ha0a1 ha1b2 hb0b1.symm ha0b0.symm (hab_disj a0 ha0 b2 hb2) (hab_disj a1 ha1 b0 hb0)
  have hb3_ne_b0 : b3 ≠ b0 := by
    intro h; subst h
    -- b0 has only 1 neighbor in B (namely b1), so b2 = b1, contradiction!
    have h1 := (hB_one b3 hb3).1
    have hsub : ({b1, b2} : Finset V) ⊆ G.neighborFinset b3 ∩ B := by
      intro x hx; simp only [mem_insert, mem_singleton, mem_inter, mem_neighborFinset] at hx ⊢
      rcases hx with rfl | rfl
      · exact ⟨hb0b1, hb1⟩
      · exact ⟨hb2b3.symm, hb2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hb2_ne_b1.symm] at this; omega
  have hb3_ne_b1 : b3 ≠ b1 := by
    intro h; subst h
    -- b1 has only 1 neighbor in B (namely b0), so b2 = b0, contradiction!
    have h1 := (hB_one b3 hb3).1
    have hsub : ({b0, b2} : Finset V) ⊆ G.neighborFinset b3 ∩ B := by
      intro x hx; simp only [mem_insert, mem_singleton, mem_inter, mem_neighborFinset] at hx ⊢
      rcases hx with rfl | rfl
      · exact ⟨hb0b1.symm, hb0⟩
      · exact ⟨hb2b3.symm, hb2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hb2_ne_b0.symm] at this; omega
  have hnd : [h1, a0, b0, b1, h2, b3, b2, a1].Nodup := by
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true]
    refine ⟨⟨fun h => hh1A (h ▸ ha0), fun h => hh1B (h ▸ hb0), fun h => hh1B (h ▸ hb1),
             hh12, fun h => hh1B (h ▸ hb3), fun h => hh1B (h ▸ hb2), fun h => hh1A (h ▸ ha1)⟩,
            ⟨hab_disj a0 ha0 b0 hb0, hab_disj a0 ha0 b1 hb1, fun h => hh2A (h ▸ ha0),
             hab_disj a0 ha0 b3 hb3, hab_disj a0 ha0 b2 hb2, ha0a1.ne⟩,
            ⟨hb0b1.ne, fun h => hh2B (h ▸ hb0), hb3_ne_b0.symm, hb2_ne_b0.symm, (hab_disj a1 ha1 b0 hb0).symm⟩,
            ⟨fun h => hh2B (h ▸ hb1), hb3_ne_b1.symm, hb2_ne_b1.symm, (hab_disj a1 ha1 b1 hb1).symm⟩,
            ⟨fun h => hh2B (h ▸ hb3), fun h => hh2B (h ▸ hb2), fun h => hh2A (h ▸ ha1)⟩,
            ⟨hb2b3.ne.symm, (hab_disj a1 ha1 b3 hb3).symm⟩,
            (hab_disj a1 ha1 b2 hb2).symm⟩
  exact hno8 h1 a0 b0 b1 h2 b3 b2 a1
    ((G.mem_neighborFinset h1 a0).mp ha0) ha0b0 hb0b1 ((G.mem_neighborFinset h2 b1).mp hb1).symm
    ((G.mem_neighborFinset h2 b3).mp hb3) hb2b3.symm ha1b2.symm ((G.mem_neighborFinset h1 a1).mp ha1).symm hnd

/-- Case |H| = 0, n = 10, 3-regular, triangle-free (Petersen): explicit C8! -/
private lemma case_cubic10_trifree {V : Type} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V]
    (h10 : Fintype.card V = 10) (hreg : ∀ v, G.degree v = 3)
    (hnotri : ∀ x y z : V, G.Adj x y → G.Adj y z → G.Adj z x → False)
    (hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False)
    (hno8 : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : V,
      G.Adj v0 v1 → G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v4 →
      G.Adj v4 v5 → G.Adj v5 v6 → G.Adj v6 v7 → G.Adj v7 v0 →
      [v0, v1, v2, v3, v4, v5, v6, v7].Nodup → False) : False := by
  obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hNv0 : (G.neighborFinset v0).card = 3 := by simpa using hreg v0
  obtain ⟨a, b, c, hab, hac, hbc, hNv0_eq⟩ := Finset.card_eq_three.mp hNv0
  have hva : G.Adj v0 a := by rw [← G.mem_neighborFinset, hNv0_eq]; simp
  have hvb : G.Adj v0 b := by rw [← G.mem_neighborFinset, hNv0_eq]; simp
  have hvc : G.Adj v0 c := by rw [← G.mem_neighborFinset, hNv0_eq]; simp
  let Na : Finset V := (G.neighborFinset a).erase v0
  let Nb : Finset V := (G.neighborFinset b).erase v0
  let Nc : Finset V := (G.neighborFinset c).erase v0
  have hNa2 : Na.card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a v0).mpr hva.symm)]; have := hreg a; simp at this ⊢; omega
  have hNb2 : Nb.card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset b v0).mpr hvb.symm)]; have := hreg b; simp at this ⊢; omega
  have hNc2 : Nc.card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset c v0).mpr hvc.symm)]; have := hreg c; simp at this ⊢; omega
  obtain ⟨a1, a2, ha12, hNa_eq⟩ := Finset.card_eq_two.mp hNa2
  obtain ⟨b1, b2, hb12, hNb_eq⟩ := Finset.card_eq_two.mp hNb2
  obtain ⟨c1, c2, hc12, hNc_eq⟩ := Finset.card_eq_two.mp hNc2
  have ha_a1 : G.Adj a a1 := (G.mem_neighborFinset a a1).mp (mem_erase.mp (by rw [hNa_eq]; simp : a1 ∈ Na)).2
  have ha_a2 : G.Adj a a2 := (G.mem_neighborFinset a a2).mp (mem_erase.mp (by rw [hNa_eq]; simp : a2 ∈ Na)).2
  have hb_b1 : G.Adj b b1 := (G.mem_neighborFinset b b1).mp (mem_erase.mp (by rw [hNb_eq]; simp : b1 ∈ Nb)).2
  have hb_b2 : G.Adj b b2 := (G.mem_neighborFinset b b2).mp (mem_erase.mp (by rw [hNb_eq]; simp : b2 ∈ Nb)).2
  have hc_c1 : G.Adj c c1 := (G.mem_neighborFinset c c1).mp (mem_erase.mp (by rw [hNc_eq]; simp : c1 ∈ Nc)).2
  have hc_c2 : G.Adj c c2 := (G.mem_neighborFinset c c2).mp (mem_erase.mp (by rw [hNc_eq]; simp : c2 ∈ Nc)).2
  -- All 10 vertices v0, a, b, c, a1, a2, b1, b2, c1, c2 are pairwise distinct!
  have hdisj_ab : Disjoint Na Nb := by
    rw [Finset.disjoint_left]; intro x hxa hxb
    simp only [Na, Nb, mem_erase, mem_neighborFinset] at hxa hxb
    exact hno4 v0 a x b hva hxa.2 hxb.2.symm hvb.symm hxa.1.symm hab
  have hdisj_ac : Disjoint Na Nc := by
    rw [Finset.disjoint_left]; intro x hxa hxc
    simp only [Na, Nc, mem_erase, mem_neighborFinset] at hxa hxc
    exact hno4 v0 a x c hva hxa.2 hxc.2.symm hvc.symm hxa.1.symm hac
  have hdisj_bc : Disjoint Nb Nc := by
    rw [Finset.disjoint_left]; intro x hxb hxc
    simp only [Nb, Nc, mem_erase, mem_neighborFinset] at hxb hxc
    exact hno4 v0 b x c hvb hxb.2 hxc.2.symm hvc.symm hxb.1.symm hbc
  have hnot_in_N0 : ∀ x, x ∈ Na ∨ x ∈ Nb ∨ x ∈ Nc → x ≠ v0 ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c := by
    intro x hx
    rcases hx with h | h | h <;> simp only [Na, Nb, Nc, mem_erase, mem_neighborFinset] at h
    · exact ⟨h.1, h.2.ne.symm, fun heq => hnotri v0 a b hva (heq ▸ h.2) hvb.symm,
             fun heq => hnotri v0 a c hva (heq ▸ h.2) hvc.symm⟩
    · exact ⟨h.1, fun heq => hnotri v0 b a hvb (heq ▸ h.2) hva.symm, h.2.ne.symm,
             fun heq => hnotri v0 b c hvb (heq ▸ h.2) hvc.symm⟩
    · exact ⟨h.1, fun heq => hnotri v0 c a hvc (heq ▸ h.2) hva.symm,
             fun heq => hnotri v0 c b hvc (heq ▸ h.2) hvb.symm, h.2.ne.symm⟩
  -- Every vertex is one of the 10 vertices
  have hpart10 : ∀ x : V, x = v0 ∨ x = a ∨ x = b ∨ x = c ∨ x ∈ Na ∨ x ∈ Nb ∨ x ∈ Nc := by
    let T0 : Finset V := insert v0 (G.neighborFinset v0)
    let U : Finset V := T0 ∪ (Na ∪ (Nb ∪ Nc))
    have hT0 : T0.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp), hNv0]
    have hdisj_T : Disjoint T0 (Na ∪ (Nb ∪ Nc)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [T0, hNv0_eq, mem_insert, mem_singleton] at hx1
      simp only [mem_union] at hx2
      have hne := hnot_in_N0 x (by tauto)
      rcases hx1 with rfl | rfl | rfl | rfl <;> tauto
    have hUcard : U.card = 10 := by
      simp only [U]
      rw [Finset.card_union_of_disjoint hdisj_T,
        Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_ab, hdisj_ac⟩),
        Finset.card_union_of_disjoint hdisj_bc, hT0, hNa2, hNb2, hNc2]
    have hUeq : U = univ := Finset.eq_univ_of_card U (by rw [hUcard, h10])
    intro x
    have hx : x ∈ U := hUeq ▸ mem_univ x
    simp only [U, T0, hNv0_eq, mem_union, mem_insert, mem_singleton] at hx
    tauto
  -- Helper: any x ∈ Na has 1 neighbor in Nb and 1 neighbor in Nc!
  have hNa_nbrs : ∀ x ∈ Na, (G.neighborFinset x ∩ Nb).card = 1 ∧ (G.neighborFinset x ∩ Nc).card = 1 := by
    intro x hx
    have hx_ax : G.Adj a x := (G.mem_neighborFinset a x).mp (mem_erase.mp hx).2
    have hne := hnot_in_N0 x (Or.inl hx)
    have hsub : G.neighborFinset x ⊆ insert a ((G.neighborFinset x ∩ Nb) ∪ (G.neighborFinset x ∩ Nc)) := by
      intro y hy
      have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
      simp only [mem_insert, mem_union, mem_inter, mem_neighborFinset]
      rcases hpart10 y with hy | hy | hy | hy | hyA | hyB | hyC
      · rw [hy] at hxy; exact absurd hxy (fun h => hnotri v0 a x hva hx_ax h)
      · exact Or.inl hy
      · rw [hy] at hxy; exact absurd hxy (fun h => hno4 v0 a x b hva hx_ax h hvb.symm hne.1.symm hab)
      · rw [hy] at hxy; exact absurd hxy (fun h => hno4 v0 a x c hva hx_ax h hvc.symm hne.1.symm hac)
      · exact absurd hxy (fun h => hnotri a x y hx_ax h ((G.mem_neighborFinset a y).mp (mem_erase.mp hyA).2).symm)
      · exact Or.inr (Or.inl ⟨hxy, hyB⟩)
      · exact Or.inr (Or.inr ⟨hxy, hyC⟩)
    have hle1 : (G.neighborFinset x ∩ Nb).card ≤ 1 := by
      have hs : G.neighborFinset x ∩ Nb ⊆ G.neighborFinset x ∩ G.neighborFinset b := fun w hw => by
        simp only [mem_inter, Nb, mem_erase] at hw ⊢; exact ⟨hw.1, hw.2.2⟩
      exact (Finset.card_le_card hs).trans (common_nbr_le_one hno4 hne.2.2.1)
    have hle2 : (G.neighborFinset x ∩ Nc).card ≤ 1 := by
      have hs : G.neighborFinset x ∩ Nc ⊆ G.neighborFinset x ∩ G.neighborFinset c := fun w hw => by
        simp only [mem_inter, Nc, mem_erase] at hw ⊢; exact ⟨hw.1, hw.2.2⟩
      exact (Finset.card_le_card hs).trans (common_nbr_le_one hno4 hne.2.2.2)
    have h3 : (G.neighborFinset x).card = 3 := by simpa using hreg x
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_insert_le a ((G.neighborFinset x ∩ Nb) ∪ (G.neighborFinset x ∩ Nc))
    have hc3 := Finset.card_union_le (G.neighborFinset x ∩ Nb) (G.neighborFinset x ∩ Nc)
    omega
  -- Similarly any y ∈ Nb has 1 neighbor in Na and 1 neighbor in Nc!
  have hNb_nbrs : ∀ y ∈ Nb, (G.neighborFinset y ∩ Na).card = 1 ∧ (G.neighborFinset y ∩ Nc).card = 1 := by
    intro y hy
    have hy_by : G.Adj b y := (G.mem_neighborFinset b y).mp (mem_erase.mp hy).2
    have hne := hnot_in_N0 y (Or.inr (Or.inl hy))
    have hsub : G.neighborFinset y ⊆ insert b ((G.neighborFinset y ∩ Na) ∪ (G.neighborFinset y ∩ Nc)) := by
      intro z hz
      have hyz : G.Adj y z := (G.mem_neighborFinset y z).mp hz
      simp only [mem_insert, mem_union, mem_inter, mem_neighborFinset]
      rcases hpart10 z with hz | hz | hz | hz | hzA | hzB | hzC
      · rw [hz] at hyz; exact absurd hyz (fun h => hnotri v0 b y hvb hy_by h)
      · rw [hz] at hyz; exact absurd hyz (fun h => hno4 v0 b y a hvb hy_by h hva.symm hne.1.symm hab.symm)
      · exact Or.inl hz
      · rw [hz] at hyz; exact absurd hyz (fun h => hno4 v0 b y c hvb hy_by h hvc.symm hne.1.symm hbc)
      · exact Or.inr (Or.inl ⟨hyz, hzA⟩)
      · exact absurd hyz (fun h => hnotri b y z hy_by h ((G.mem_neighborFinset b z).mp (mem_erase.mp hzB).2).symm)
      · exact Or.inr (Or.inr ⟨hyz, hzC⟩)
    have hle1 : (G.neighborFinset y ∩ Na).card ≤ 1 := by
      have hs : G.neighborFinset y ∩ Na ⊆ G.neighborFinset y ∩ G.neighborFinset a := fun w hw => by
        simp only [mem_inter, Na, mem_erase] at hw ⊢; exact ⟨hw.1, hw.2.2⟩
      exact (Finset.card_le_card hs).trans (common_nbr_le_one hno4 hne.2.1)
    have hle2 : (G.neighborFinset y ∩ Nc).card ≤ 1 := by
      have hs : G.neighborFinset y ∩ Nc ⊆ G.neighborFinset y ∩ G.neighborFinset c := fun w hw => by
        simp only [mem_inter, Nc, mem_erase] at hw ⊢; exact ⟨hw.1, hw.2.2⟩
      exact (Finset.card_le_card hs).trans (common_nbr_le_one hno4 hne.2.2.2)
    have h3 : (G.neighborFinset y).card = 3 := by simpa using hreg y
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_insert_le b ((G.neighborFinset y ∩ Na) ∪ (G.neighborFinset y ∩ Nc))
    have hc3 := Finset.card_union_le (G.neighborFinset y ∩ Na) (G.neighborFinset y ∩ Nc)
    omega
  -- Pick the unique b-neighbor y1 of a1, the OTHER b-vertex y2, the unique c-neighbor z2 of a2!
  have ha1Na : a1 ∈ Na := by rw [hNa_eq]; simp
  have ha2Na : a2 ∈ Na := by rw [hNa_eq]; simp
  obtain ⟨y1, hy1_in⟩ := Finset.card_pos.mp (by rw [(hNa_nbrs a1 ha1Na).1]; omega)
  have ha1y1 : G.Adj a1 y1 := (G.mem_neighborFinset a1 y1).mp (mem_inter.mp hy1_in).1
  have hy1Nb : y1 ∈ Nb := (mem_inter.mp hy1_in).2
  obtain ⟨y2, hy2_in⟩ := Finset.card_pos.mp (by rw [(hNa_nbrs a2 ha2Na).1]; omega)
  have ha2y2 : G.Adj a2 y2 := (G.mem_neighborFinset a2 y2).mp (mem_inter.mp hy2_in).1
  have hy2Nb : y2 ∈ Nb := (mem_inter.mp hy2_in).2
  have hy12 : y1 ≠ y2 := by
    intro h; subst h
    have hne := hnot_in_N0 y1 (Or.inr (Or.inl hy1Nb))
    exact hno4 a a1 y1 a2 ha_a1 ha1y1 ha2y2.symm ha_a2.symm hne.2.1.symm ha12
  obtain ⟨z1, hz1_in⟩ := Finset.card_pos.mp (by rw [(hNa_nbrs a1 ha1Na).2]; omega)
  have ha1z1 : G.Adj a1 z1 := (G.mem_neighborFinset a1 z1).mp (mem_inter.mp hz1_in).1
  have hz1Nc : z1 ∈ Nc := (mem_inter.mp hz1_in).2
  obtain ⟨z2, hz2_in⟩ := Finset.card_pos.mp (by rw [(hNa_nbrs a2 ha2Na).2]; omega)
  have ha2z2 : G.Adj a2 z2 := (G.mem_neighborFinset a2 z2).mp (mem_inter.mp hz2_in).1
  have hz2Nc : z2 ∈ Nc := (mem_inter.mp hz2_in).2
  have hz12 : z1 ≠ z2 := by
    intro h; subst h
    have hne := hnot_in_N0 z1 (Or.inr (Or.inr hz1Nc))
    exact hno4 a a1 z1 a2 ha_a1 ha1z1 ha2z2.symm ha_a2.symm hne.2.1.symm ha12
  -- y1 has a neighbor in Nc = {z1, z2}; cannot be z1 (else triangle a1-y1-z1), so G.Adj y1 z2!
  have hy1z2 : G.Adj y1 z2 := by
    obtain ⟨w, hw_in⟩ := Finset.card_pos.mp (by rw [(hNb_nbrs y1 hy1Nb).2]; omega)
    have hy1w : G.Adj y1 w := (G.mem_neighborFinset y1 w).mp (mem_inter.mp hw_in).1
    have hwNc : w ∈ Nc := (mem_inter.mp hw_in).2
    have hNc_eq' : Nc = {z1, z2} := by
      have hsub : ({z1, z2} : Finset V) ⊆ Nc := by
        intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hz12, hNc2])).symm
    rw [hNc_eq', mem_insert, mem_singleton] at hwNc
    rcases hwNc with rfl | rfl
    · exact absurd hy1w (fun h => hnotri a1 y1 w ha1y1 h ha1z1.symm)
    · exact hy1w
  -- Emit C8: v0 - a - a1 - y1 - z2 - a2 - y2 - b - v0!
  have hby2 : G.Adj b y2 := (G.mem_neighborFinset b y2).mp (mem_erase.mp hy2Nb).2
  have ha1_ne := hnot_in_N0 a1 (Or.inl ha1Na)
  have ha2_ne := hnot_in_N0 a2 (Or.inl ha2Na)
  have hy1_ne := hnot_in_N0 y1 (Or.inr (Or.inl hy1Nb))
  have hy2_ne := hnot_in_N0 y2 (Or.inr (Or.inl hy2Nb))
  have hz2_ne := hnot_in_N0 z2 (Or.inr (Or.inr hz2Nc))
  have hnd : [v0, a, a1, y1, z2, a2, y2, b].Nodup := by
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true]
    refine ⟨⟨hva.ne, ha1_ne.1.symm, hy1_ne.1.symm, hz2_ne.1.symm, ha2_ne.1.symm, hy2_ne.1.symm, hvb.ne⟩,
            ⟨ha1_ne.2.1.symm, hy1_ne.2.1.symm, hz2_ne.2.1.symm, ha2_ne.2.1.symm, hy2_ne.2.1.symm, hab⟩,
            ⟨fun h => Finset.disjoint_left.mp hdisj_ab ha1Na (h ▸ hy1Nb),
             fun h => Finset.disjoint_left.mp hdisj_ac ha1Na (h ▸ hz2Nc),
             ha12,
             fun h => Finset.disjoint_left.mp hdisj_ab ha1Na (h ▸ hy2Nb), ha1_ne.2.2.1⟩,
            ⟨fun h => Finset.disjoint_left.mp hdisj_bc hy1Nb (h ▸ hz2Nc),
             fun h => Finset.disjoint_left.mp hdisj_ab ha2Na (h ▸ hy1Nb),
             hy12, hy1_ne.2.2.1⟩,
            ⟨fun h => Finset.disjoint_left.mp hdisj_ac ha2Na (h ▸ hz2Nc),
             fun h => Finset.disjoint_left.mp hdisj_bc hy2Nb (h ▸ hz2Nc), hz2_ne.2.2.1⟩,
            ⟨fun h => Finset.disjoint_left.mp hdisj_ab ha2Na (h ▸ hy2Nb), ha2_ne.2.2.1⟩,
            hy2_ne.2.2.1⟩
  exact hno8 v0 a a1 y1 z2 a2 y2 b hva ha_a1 ha1y1 hy1z2 ha2z2.symm ha2y2 hby2.symm hvb.symm hnd

/-- Case |H| = 0, n = 10, 3-regular, has a triangle T = {x, y, z}: explicit C8! -/
private lemma case_cubic10_triangle {V : Type} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V]
    (h10 : Fintype.card V = 10) (hreg : ∀ v, G.degree v = 3)
    (hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False)
    (hno8 : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : V,
      G.Adj v0 v1 → G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v4 →
      G.Adj v4 v5 → G.Adj v5 v6 → G.Adj v6 v7 → G.Adj v7 v0 →
      [v0, v1, v2, v3, v4, v5, v6, v7].Nodup → False)
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : False := by
  have hxne : x ≠ y := hxy.ne
  have hyne : y ≠ z := hyz.ne
  have hzne : z ≠ x := hzx.ne
  -- Outside neighbors x', y', z' of x, y, z
  have hex_out : ∀ a b c : V, G.Adj a b → G.Adj a c → b ≠ c →
      ∃ a' : V, G.Adj a a' ∧ a' ≠ a ∧ a' ≠ b ∧ a' ≠ c := by
    intro a b c hab hac hbc
    have hsub : ({b, c} : Finset V) ⊆ G.neighborFinset a := by
      intro w hw; simp only [mem_insert, mem_singleton, mem_neighborFinset] at hw ⊢
      rcases hw with rfl | rfl <;> assumption
    have h1 : (G.neighborFinset a \ {b, c}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hbc]
      have := hreg a; simp at this ⊢; omega
    obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a \ {b, c}).card)
    simp only [mem_sdiff, mem_neighborFinset, mem_insert, mem_singleton, not_or] at ha'
    exact ⟨a', ha'.1, ha'.1.ne.symm, ha'.2.1, ha'.2.2⟩
  obtain ⟨x', hxx', hx'x, hx'y, hx'z⟩ := hex_out x y z hxy hzx.symm hyne
  obtain ⟨y', hyy', hy'y, hy'x, hy'z⟩ := hex_out y x z hxy.symm hyz hzne.symm
  obtain ⟨z', hzz', hz'z, hz'x, hz'y⟩ := hex_out z x y hzx hyz.symm hxne
  have hx'y' : x' ≠ y' := fun h => hno4 x x' y z hxx' (h ▸ hyy'.symm) hyz hzx hxne hx'z
  have hx'z' : x' ≠ z' := fun h => hno4 x x' z y hxx' (h ▸ hzz'.symm) hyz.symm hxy.symm hzne.symm hx'y
  have hy'z' : y' ≠ z' := fun h => hno4 y y' z x hyy' (h ▸ hzz'.symm) hzx hxy hyne hy'x
  let T : Finset V := {x, y, z}
  let M : Finset V := {x', y', z'}
  let S : Finset V := (univ : Finset V) \ (T ∪ M)
  have hT3 : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hyne]; simp [hxne, hzne.symm]
  have hM3 : M.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hy'z']; simp [hx'y', hx'z']
  have hdisjTM : Disjoint T M := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [T, M, mem_insert, mem_singleton] at hw1 hw2
    rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h | h
    · exact hx'x h.symm
    · exact hy'x h.symm
    · exact hz'x h.symm
    · exact hx'y h.symm
    · exact hy'y h.symm
    · exact hz'y h.symm
    · exact hx'z h.symm
    · exact hy'z h.symm
    · exact hz'z h.symm
  have hS4 : S.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h10,
      Finset.card_union_of_disjoint hdisjTM, hT3, hM3]
  -- M is independent!
  have hn_x'y' : ¬ G.Adj x' y' := fun h => hno4 x x' y' y hxx' h hyy'.symm hxy.symm hy'x.symm hx'y
  have hn_x'z' : ¬ G.Adj x' z' := fun h => hno4 x x' z' z hxx' h hzz'.symm hzx hz'x.symm hx'z
  have hn_y'z' : ¬ G.Adj y' z' := fun h => hno4 y y' z' z hyy' h hzz'.symm hyz.symm hz'y.symm hy'z
  -- No edges between T and S, and M's only T-neighbors are x'-x, y'-y, z'-z!
  have hx_only : ∀ w, G.Adj x w → w = y ∨ w = z ∨ w = x' := by
    intro w hw
    have hsub : ({y, z, x'} : Finset V) ⊆ G.neighborFinset x := by
      intro t ht; simp only [mem_insert, mem_singleton, mem_neighborFinset] at ht ⊢
      rcases ht with rfl | rfl | rfl
      · exact hxy
      · exact hzx.symm
      · exact hxx'
    have hc3 : ({y, z, x'} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hx'z.symm]; simp [hyne, hx'y.symm]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc3]; have := hreg x; simp at this ⊢; omega)
    have : w ∈ ({y, z, x'} : Finset V) := heq ▸ (G.mem_neighborFinset x w).mpr hw
    simpa using this
  have hy_only : ∀ w, G.Adj y w → w = x ∨ w = z ∨ w = y' := by
    intro w hw
    have hsub : ({x, z, y'} : Finset V) ⊆ G.neighborFinset y := by
      intro t ht; simp only [mem_insert, mem_singleton, mem_neighborFinset] at ht ⊢
      rcases ht with rfl | rfl | rfl
      · exact hxy.symm
      · exact hyz
      · exact hyy'
    have hc3 : ({x, z, y'} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hy'z.symm]; simp [hzne.symm, hy'x.symm]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc3]; have := hreg y; simp at this ⊢; omega)
    have : w ∈ ({x, z, y'} : Finset V) := heq ▸ (G.mem_neighborFinset y w).mpr hw
    simpa using this
  have hz_only : ∀ w, G.Adj z w → w = x ∨ w = y ∨ w = z' := by
    intro w hw
    have hsub : ({x, y, z'} : Finset V) ⊆ G.neighborFinset z := by
      intro t ht; simp only [mem_insert, mem_singleton, mem_neighborFinset] at ht ⊢
      rcases ht with rfl | rfl | rfl
      · exact hzx
      · exact hyz.symm
      · exact hzz'
    have hc3 : ({x, y, z'} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hz'y.symm]; simp [hxne, hz'x.symm]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc3]; have := hreg z; simp at this ⊢; omega)
    have : w ∈ ({x, y, z'} : Finset V) := heq ▸ (G.mem_neighborFinset z w).mpr hw
    simpa using this
  -- Every m ∈ M has exactly 2 neighbors in S!
  have hM_to_S : ∀ m ∈ M, (G.neighborFinset m ∩ S).card = 2 := by
    intro m hm
    have hdisj : ∀ w, G.Adj m w → w ∉ S → w = x ∧ m = x' ∨ w = y ∧ m = y' ∨ w = z ∧ m = z' := by
      intro w hmw hwS
      have hwTM : w ∈ T ∪ M := by
        by_contra h; exact hwS (mem_sdiff.mpr ⟨mem_univ w, h⟩)
      simp only [T, M, mem_union, mem_insert, mem_singleton] at hwTM hm
      rcases hm with hm | hm | hm <;> subst m <;> rcases hwTM with (hw | hw | hw) | (hw | hw | hw) <;> subst w
      · exact Or.inl ⟨rfl, rfl⟩
      · rcases hy_only x' hmw.symm with h | h | h
        · exact absurd h hx'x
        · exact absurd h hx'z
        · exact absurd h hx'y'
      · rcases hz_only x' hmw.symm with h | h | h
        · exact absurd h hx'x
        · exact absurd h hx'y
        · exact absurd h hx'z'
      · exact absurd hmw (G.loopless.irrefl _)
      · exact absurd hmw hn_x'y'
      · exact absurd hmw hn_x'z'
      · rcases hx_only y' hmw.symm with h | h | h
        · exact absurd h hy'y
        · exact absurd h hy'z
        · exact absurd h hx'y'.symm
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · rcases hz_only y' hmw.symm with h | h | h
        · exact absurd h hy'x
        · exact absurd h hy'y
        · exact absurd h hy'z'
      · exact absurd hmw.symm hn_x'y'
      · exact absurd hmw (G.loopless.irrefl _)
      · exact absurd hmw hn_y'z'
      · rcases hx_only z' hmw.symm with h | h | h
        · exact absurd h hz'y
        · exact absurd h hz'z
        · exact absurd h hx'z'.symm
      · rcases hy_only z' hmw.symm with h | h | h
        · exact absurd h hz'x
        · exact absurd h hz'z
        · exact absurd h hy'z'.symm
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact absurd hmw.symm hn_x'z'
      · exact absurd hmw.symm hn_y'z'
      · exact absurd hmw (G.loopless.irrefl _)
    simp only [M, mem_insert, mem_singleton] at hm
    rcases hm with hm | hm | hm <;> subst m
    · have heq : G.neighborFinset x' ∩ S = (G.neighborFinset x').erase x := by
        ext w; simp only [mem_inter, mem_neighborFinset, mem_erase]
        constructor
        · rintro ⟨hw, hwS⟩
          refine ⟨?_, hw⟩
          intro h; subst h; simp [S, T] at hwS
        · rintro ⟨hwx, hw⟩
          refine ⟨hw, ?_⟩
          by_contra hwS
          rcases hdisj w hw hwS with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
          · exact hwx rfl
          · exact hx'y' h
          · exact hx'z' h
      rw [heq, Finset.card_erase_of_mem ((G.mem_neighborFinset x' x).mpr hxx'.symm)]
      have := hreg x'; simp at this ⊢; omega
    · have heq : G.neighborFinset y' ∩ S = (G.neighborFinset y').erase y := by
        ext w; simp only [mem_inter, mem_neighborFinset, mem_erase]
        constructor
        · rintro ⟨hw, hwS⟩
          refine ⟨?_, hw⟩
          intro h; subst h; simp [S, T] at hwS
        · rintro ⟨hwy, hw⟩
          refine ⟨hw, ?_⟩
          by_contra hwS
          rcases hdisj w hw hwS with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, h⟩
          · exact hx'y'.symm h
          · exact hwy rfl
          · exact hy'z' h
      rw [heq, Finset.card_erase_of_mem ((G.mem_neighborFinset y' y).mpr hyy'.symm)]
      have := hreg y'; simp at this ⊢; omega
    · have heq : G.neighborFinset z' ∩ S = (G.neighborFinset z').erase z := by
        ext w; simp only [mem_inter, mem_neighborFinset, mem_erase]
        constructor
        · rintro ⟨hw, hwS⟩
          refine ⟨?_, hw⟩
          intro h; subst h; simp [S, T] at hwS
        · rintro ⟨hwz, hw⟩
          refine ⟨hw, ?_⟩
          by_contra hwS
          rcases hdisj w hw hwS with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
          · exact hx'z'.symm h
          · exact hy'z'.symm h
          · exact hwz rfl
      rw [heq, Finset.card_erase_of_mem ((G.mem_neighborFinset z' z).mpr hzz'.symm)]
      have := hreg z'; simp at this ⊢; omega
  -- Every s ∈ S has all 3 neighbors in M ∪ S (none in T!)
  have hS_split : ∀ s ∈ S, (G.neighborFinset s ∩ M).card + (G.neighborFinset s ∩ S).card = 3 := by
    intro s hs
    have hdisjMS : Disjoint (G.neighborFinset s ∩ M) (G.neighborFinset s ∩ S) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      have hwM := (mem_inter.mp h1).2
      have hwS := (mem_inter.mp h2).2
      simp only [S, mem_sdiff, mem_union] at hwS
      exact hwS.2 (Or.inr hwM)
    have hunion : (G.neighborFinset s ∩ M) ∪ (G.neighborFinset s ∩ S) = G.neighborFinset s := by
      ext w; simp only [mem_union, mem_inter, mem_neighborFinset]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hsw
        by_cases hwM : w ∈ M
        · exact Or.inl ⟨hsw, hwM⟩
        · by_cases hwT : w ∈ T
          · simp only [T, mem_insert, mem_singleton] at hwT
            rcases hwT with rfl | rfl | rfl
            · rcases hx_only s hsw.symm with rfl | rfl | rfl <;> simp [S, T, M] at hs
            · rcases hy_only s hsw.symm with rfl | rfl | rfl <;> simp [S, T, M] at hs
            · rcases hz_only s hsw.symm with rfl | rfl | rfl <;> simp [S, T, M] at hs
          · exact Or.inr ⟨hsw, mem_sdiff.mpr ⟨mem_univ w, by simp [hwT, hwM]⟩⟩
    rw [← Finset.card_union_of_disjoint hdisjMS, hunion]
    simpa using hreg s
  -- No s ∈ S can have (G.neighborFinset s ∩ M).card = 0 (else s is adj to all 3 other vertices of S,
  -- and x' has 2 neighbors in S \ {s}, forming a C4 with s!)
  have hS_M_pos : ∀ s ∈ S, 1 ≤ (G.neighborFinset s ∩ M).card := by
    intro s hs
    by_contra h0
    have hM0 : (G.neighborFinset s ∩ M).card = 0 := by omega
    have hS3 : (G.neighborFinset s ∩ S).card = 3 := by have := hS_split s hs; omega
    have hsub : G.neighborFinset s ∩ S ⊆ S.erase s := by
      intro w hw; simp only [mem_inter, mem_neighborFinset, mem_erase] at hw ⊢
      exact ⟨hw.1.ne.symm, hw.2⟩
    have heq : G.neighborFinset s ∩ S = S.erase s :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hs, hS4, hS3])
    have hx'S : (G.neighborFinset x' ∩ S).card = 2 := hM_to_S x' (by simp [M])
    obtain ⟨u1, u2, hu12, hux'⟩ := Finset.card_eq_two.mp hx'S
    have hu1_in : u1 ∈ G.neighborFinset x' ∩ S := by rw [hux']; simp
    have hu2_in : u2 ∈ G.neighborFinset x' ∩ S := by rw [hux']; simp
    have hx'u1 : G.Adj x' u1 := (G.mem_neighborFinset x' u1).mp (mem_inter.mp hu1_in).1
    have hx'u2 : G.Adj x' u2 := (G.mem_neighborFinset x' u2).mp (mem_inter.mp hu2_in).1
    have hu1s : u1 ≠ s := fun h => by
      subst h
      have : x' ∈ G.neighborFinset u1 ∩ M := mem_inter.mpr ⟨(G.mem_neighborFinset u1 x').mpr hx'u1.symm, by simp [M]⟩
      have := Finset.card_pos.mpr ⟨x', this⟩; omega
    have hu2s : u2 ≠ s := fun h => by
      subst h
      have : x' ∈ G.neighborFinset u2 ∩ M := mem_inter.mpr ⟨(G.mem_neighborFinset u2 x').mpr hx'u2.symm, by simp [M]⟩
      have := Finset.card_pos.mpr ⟨x', this⟩; omega
    have hsu1 : G.Adj s u1 := (G.mem_neighborFinset s u1).mp (mem_inter.mp (heq ▸ mem_erase.mpr ⟨hu1s, (mem_inter.mp hu1_in).2⟩)).1
    have hsu2 : G.Adj s u2 := (G.mem_neighborFinset s u2).mp (mem_inter.mp (heq ▸ mem_erase.mpr ⟨hu2s, (mem_inter.mp hu2_in).2⟩)).1
    have hx's : x' ≠ s := fun h => by simp [S, M, h] at hs
    exact hno4 x' u1 s u2 hx'u1 hsu1.symm hsu2 hx'u2.symm hx's hu12
  -- Helper: any s ∈ S is distinct from all of T ∪ M
  have hs_ne : ∀ s ∈ S, s ≠ x ∧ s ≠ y ∧ s ≠ z ∧ s ≠ x' ∧ s ≠ y' ∧ s ≠ z' := by
    intro s hs; simp only [S, T, M, mem_sdiff, mem_univ, true_and, mem_union, mem_insert, mem_singleton, not_or] at hs
    exact ⟨hs.1.1, hs.1.2.1, hs.1.2.2, hs.2.1, hs.2.2.1, hs.2.2.2⟩
  -- Split on whether ∃ s0 ∈ S with (N(s0) ∩ M).card = 3
  by_cases hhas3 : ∃ s0 ∈ S, (G.neighborFinset s0 ∩ M).card = 3
  · -- Subcase B1: s0 is adj to all of x', y', z'; S \ {s0} = {s1, s2, s3} is a triangle!
    obtain ⟨s0, hs0S, hs0M3⟩ := hhas3
    have hsubM : G.neighborFinset s0 ∩ M ⊆ M := Finset.inter_subset_right
    have heqM : G.neighborFinset s0 ∩ M = M := Finset.eq_of_subset_of_card_le hsubM (by rw [hM3, hs0M3])
    have hs0x' : G.Adj s0 x' := (G.mem_neighborFinset s0 x').mp (mem_inter.mp (heqM ▸ (by simp [M] : x' ∈ M))).1
    have hs0y' : G.Adj s0 y' := (G.mem_neighborFinset s0 y').mp (mem_inter.mp (heqM ▸ (by simp [M] : y' ∈ M))).1
    have hs0z' : G.Adj s0 z' := (G.mem_neighborFinset s0 z').mp (mem_inter.mp (heqM ▸ (by simp [M] : z' ∈ M))).1
    -- Each of x', y', z' has 1 other neighbor in S \ {s0}: s1, s2, s3, all distinct!
    have hex_s : ∀ m ∈ M, G.Adj m s0 → ∃ s ∈ S, s ≠ s0 ∧ G.Adj m s := by
      intro m hm hms0
      have h2 := hM_to_S m hm
      have h1 : ((G.neighborFinset m ∩ S).erase s0).card = 1 := by
        rw [Finset.card_erase_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset m s0).mpr hms0, hs0S⟩), h2]
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset m ∩ S).erase s0).card)
      simp only [mem_erase, mem_inter, mem_neighborFinset] at hs
      exact ⟨s, hs.2.2, hs.1, hs.2.1⟩
    obtain ⟨s1, hs1S, hs10, hx's1⟩ := hex_s x' (by simp [M]) hs0x'.symm
    obtain ⟨s2, hs2S, hs20, hy's2⟩ := hex_s y' (by simp [M]) hs0y'.symm
    obtain ⟨s3, hs3S, hs30, hz's3⟩ := hex_s z' (by simp [M]) hs0z'.symm
    have hs12 : s1 ≠ s2 := fun h => hno4 x' s0 y' s1 hs0x'.symm hs0y' (by rw [h]; exact hy's2) hx's1.symm hx'y' hs10.symm
    have hs13 : s1 ≠ s3 := fun h => hno4 x' s0 z' s1 hs0x'.symm hs0z' (by rw [h]; exact hz's3) hx's1.symm hx'z' hs10.symm
    have hs23 : s2 ≠ s3 := fun h => hno4 y' s0 z' s2 hs0y'.symm hs0z' (by rw [h]; exact hz's3) hy's2.symm hy'z' hs20.symm
    -- S \ {s0} = {s1, s2, s3}, and each of s1, s2, s3 has (N ∩ M).card = 1 (else C4 with s0),
    -- so each has (N ∩ S).card = 2 inside {s1, s2, s3}, hence {s1, s2, s3} is a triangle!
    have hS_eq : S.erase s0 = {s1, s2, s3} := by
      have hsub : ({s1, s2, s3} : Finset V) ⊆ S.erase s0 := by
        intro w hw; simp only [mem_insert, mem_singleton, mem_erase] at hw ⊢
        rcases hw with rfl | rfl | rfl
        · exact ⟨hs10, hs1S⟩
        · exact ⟨hs20, hs2S⟩
        · exact ⟨hs30, hs3S⟩
      have hc3 : ({s1, s2, s3} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hs23]; simp [hs12, hs13]
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc3, Finset.card_erase_of_mem hs0S, hS4])).symm
    have hns0_S : ∀ s ∈ S, ¬ G.Adj s s0 := by
      intro s hs hss0
      have h0 : (G.neighborFinset s0 ∩ S).card = 0 := by have := hS_split s0 hs0S; omega
      have : s ∈ G.neighborFinset s0 ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset s0 s).mpr hss0.symm, hs⟩
      have := Finset.card_pos.mpr ⟨s, this⟩; omega
    have hs1_M1 : (G.neighborFinset s1 ∩ M).card ≤ 1 := by
      rw [Finset.card_le_one]; intro m1 hm1 m2 hm2
      by_contra hne
      simp only [mem_inter, mem_neighborFinset] at hm1 hm2
      have hm1s0 : G.Adj m1 s0 := ((G.mem_neighborFinset s0 m1).mp (mem_inter.mp (heqM ▸ hm1.2)).1).symm
      have hm2s0 : G.Adj m2 s0 := ((G.mem_neighborFinset s0 m2).mp (mem_inter.mp (heqM ▸ hm2.2)).1).symm
      exact hno4 s1 m1 s0 m2 hm1.1 hm1s0 hm2s0.symm hm2.1.symm hs10 hne
    have hs2_M1 : (G.neighborFinset s2 ∩ M).card ≤ 1 := by
      rw [Finset.card_le_one]; intro m1 hm1 m2 hm2
      by_contra hne
      simp only [mem_inter, mem_neighborFinset] at hm1 hm2
      have hm1s0 : G.Adj m1 s0 := ((G.mem_neighborFinset s0 m1).mp (mem_inter.mp (heqM ▸ hm1.2)).1).symm
      have hm2s0 : G.Adj m2 s0 := ((G.mem_neighborFinset s0 m2).mp (mem_inter.mp (heqM ▸ hm2.2)).1).symm
      exact hno4 s2 m1 s0 m2 hm1.1 hm1s0 hm2s0.symm hm2.1.symm hs20 hne
    have hs1_S2 : 2 ≤ (G.neighborFinset s1 ∩ S).card := by have := hS_split s1 hs1S; omega
    have hs2_S2 : 2 ≤ (G.neighborFinset s2 ∩ S).card := by have := hS_split s2 hs2S; omega
    have hs1s3 : G.Adj s1 s3 := by
      by_contra hn
      have hsub : G.neighborFinset s1 ∩ S ⊆ {s2} := by
        intro w hw
        have hws0 : w ≠ s0 := fun h => hns0_S s1 hs1S (h ▸ (G.mem_neighborFinset s1 w).mp (mem_inter.mp hw).1)
        have hw_er : w ∈ S.erase s0 := mem_erase.mpr ⟨hws0, (mem_inter.mp hw).2⟩
        simp only [hS_eq, mem_insert, mem_singleton] at hw_er
        have h1w : G.Adj s1 w := (G.mem_neighborFinset s1 w).mp (mem_inter.mp hw).1
        rcases hw_er with rfl | rfl | rfl
        · exact absurd h1w (G.loopless.irrefl _)
        · simp
        · exact absurd h1w hn
      have := Finset.card_le_card hsub; simp at this; omega
    have hs2s3 : G.Adj s2 s3 := by
      by_contra hn
      have hsub : G.neighborFinset s2 ∩ S ⊆ {s1} := by
        intro w hw
        have hws0 : w ≠ s0 := fun h => hns0_S s2 hs2S (h ▸ (G.mem_neighborFinset s2 w).mp (mem_inter.mp hw).1)
        have hw_er : w ∈ S.erase s0 := mem_erase.mpr ⟨hws0, (mem_inter.mp hw).2⟩
        simp only [hS_eq, mem_insert, mem_singleton] at hw_er
        have h2w : G.Adj s2 w := (G.mem_neighborFinset s2 w).mp (mem_inter.mp hw).1
        rcases hw_er with rfl | rfl | rfl
        · simp
        · exact absurd h2w (G.loopless.irrefl _)
        · exact absurd h2w hn
      have := Finset.card_le_card hsub; simp at this; omega
    -- Emit C8: x - x' - s1 - s3 - s2 - y' - y - z - x!
    have h1 := hs_ne s1 hs1S; have h2 := hs_ne s2 hs2S; have h3 := hs_ne s3 hs3S
    have hnd : [x, x', s1, s3, s2, y', y, z].Nodup := by
      simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true]
      refine ⟨⟨hx'x.symm, h1.1.symm, h3.1.symm, h2.1.symm, hy'x.symm, hxne, hzne.symm⟩,
              ⟨h1.2.2.2.1.symm, h3.2.2.2.1.symm, h2.2.2.2.1.symm, hx'y', hx'y, hx'z⟩,
              ⟨hs13, hs12, h1.2.2.2.2.1, h1.2.1, h1.2.2.1⟩,
              ⟨hs23.symm, h3.2.2.2.2.1, h3.2.1, h3.2.2.1⟩,
              ⟨h2.2.2.2.2.1, h2.2.1, h2.2.2.1⟩,
              ⟨hy'y, hy'z⟩, hyne⟩
    exact hno8 x x' s1 s3 s2 y' y z hxx' hx's1 hs1s3 hs2s3.symm hy's2.symm hyy'.symm hyz hzx hnd
  · -- Subcase B2: every s ∈ S has (N(s) ∩ M).card ∈ {1, 2}, summing to 6!
    push Not at hhas3
    have hS_M_le2 : ∀ s ∈ S, (G.neighborFinset s ∩ M).card ≤ 2 := by
      intro s hs
      have hle3 : (G.neighborFinset s ∩ M).card ≤ 3 := by
        have := Finset.card_le_card (Finset.inter_subset_right : G.neighborFinset s ∩ M ⊆ M)
        omega
      have hne3 := hhas3 s hs
      omega
    have hsum_SM : ∑ s ∈ S, (G.neighborFinset s ∩ M).card = 6 := by
      rw [sum_inter_comm S M, Finset.sum_congr rfl hM_to_S, Finset.sum_const, hM3]; simp
    -- Since 4 numbers in {1, 2} sum to 6, exactly 2 of them are 2 and 2 of them are 1!
    let S2 : Finset V := S.filter (fun s => (G.neighborFinset s ∩ M).card = 2)
    let S1 : Finset V := S.filter (fun s => (G.neighborFinset s ∩ M).card = 1)
    have hpartS : S2 ∪ S1 = S := by
      ext s; simp only [S2, S1, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hs
        have hge := hS_M_pos s hs; have hle := hS_M_le2 s hs
        by_cases h2 : (G.neighborFinset s ∩ M).card = 2
        · exact Or.inl ⟨hs, h2⟩
        · exact Or.inr ⟨hs, by omega⟩
    have hdisjS : Disjoint S2 S1 := by
      rw [Finset.disjoint_left]; intro s h1 h2
      simp only [S2, S1, mem_filter] at h1 h2; omega
    have hS2_card : S2.card = 2 := by
      have hsum_split : ∑ s ∈ S, (G.neighborFinset s ∩ M).card = 2 * S2.card + S1.card := by
        rw [← hpartS, Finset.sum_union hdisjS]
        have hs2 : ∑ s ∈ S2, (G.neighborFinset s ∩ M).card = 2 * S2.card := by
          rw [Finset.sum_congr rfl (fun s hs => (mem_filter.mp hs).2), Finset.sum_const, smul_eq_mul, mul_comm]
        have hs1 : ∑ s ∈ S1, (G.neighborFinset s ∩ M).card = S1.card := by
          rw [Finset.sum_congr rfl (fun s hs => (mem_filter.mp hs).2), Finset.sum_const, smul_eq_mul, mul_one]
        rw [hs2, hs1]
      have hcard_split : S2.card + S1.card = 4 := by
        rw [← Finset.card_union_of_disjoint hdisjS, hpartS, hS4]
      omega
    have hS1_card : S1.card = 2 := by
      have hcard_split : S2.card + S1.card = 4 := by
        rw [← Finset.card_union_of_disjoint hdisjS, hpartS, hS4]
      omega
    obtain ⟨s0, s1, hs01, hS2_eq⟩ := Finset.card_eq_two.mp hS2_card
    obtain ⟨s2, s3, hs23, hS1_eq⟩ := Finset.card_eq_two.mp hS1_card
    have hs0S2 : s0 ∈ S2 := by rw [hS2_eq]; simp
    have hs1S2 : s1 ∈ S2 := by rw [hS2_eq]; simp
    have hs2S1 : s2 ∈ S1 := by rw [hS1_eq]; simp
    have hs3S1 : s3 ∈ S1 := by rw [hS1_eq]; simp
    have hs0S : s0 ∈ S := (mem_filter.mp hs0S2).1
    have hs1S : s1 ∈ S := (mem_filter.mp hs1S2).1
    have hs2S : s2 ∈ S := (mem_filter.mp hs2S1).1
    have hs3S : s3 ∈ S := (mem_filter.mp hs3S1).1
    have hs02 : s0 ≠ s2 := fun h => Finset.disjoint_left.mp hdisjS hs0S2 (h ▸ hs2S1)
    have hs03 : s0 ≠ s3 := fun h => Finset.disjoint_left.mp hdisjS hs0S2 (h ▸ hs3S1)
    have hs12 : s1 ≠ s2 := fun h => Finset.disjoint_left.mp hdisjS hs1S2 (h ▸ hs2S1)
    have hs13 : s1 ≠ s3 := fun h => Finset.disjoint_left.mp hdisjS hs1S2 (h ▸ hs3S1)
    have hS_eq4 : S = {s0, s1, s2, s3} := by
      rw [← hpartS, hS2_eq, hS1_eq]; ext w; simp; tauto
    -- Internal S-degrees: d_S(s0)=1, d_S(s1)=1, d_S(s2)=2, d_S(s3)=2
    have hdS0 : (G.neighborFinset s0 ∩ S).card = 1 := by
      have := hS_split s0 hs0S; have := (mem_filter.mp hs0S2).2; omega
    have hdS1 : (G.neighborFinset s1 ∩ S).card = 1 := by
      have := hS_split s1 hs1S; have := (mem_filter.mp hs1S2).2; omega
    have hdS2 : (G.neighborFinset s2 ∩ S).card = 2 := by
      have := hS_split s2 hs2S; have := (mem_filter.mp hs2S1).2; omega
    have hdS3 : (G.neighborFinset s3 ∩ S).card = 2 := by
      have := hS_split s3 hs3S; have := (mem_filter.mp hs3S1).2; omega
    -- Show there is a 3-edge path in S from s1 to s0 visiting s2 and s3!
    have hpathS : (G.Adj s1 s3 ∧ G.Adj s3 s2 ∧ G.Adj s2 s0) ∨ (G.Adj s1 s2 ∧ G.Adj s2 s3 ∧ G.Adj s3 s0) := by
      -- First: s2 and s3 must be adjacent (else s2 is adj to BOTH s0 and s1, and s3 is adj to BOTH s0 and s1 -> C4!)
      have hs2s3 : G.Adj s2 s3 := by
        by_contra hn
        have h2_sub : G.neighborFinset s2 ∩ S ⊆ {s0, s1} := by
          intro w hw; have h2w := (G.mem_neighborFinset s2 w).mp (mem_inter.mp hw).1
          have hwS := (mem_inter.mp hw).2; rw [hS_eq4] at hwS
          simp only [mem_insert, mem_singleton] at hwS ⊢
          rcases hwS with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd h2w (G.loopless.irrefl _)
          · exact absurd h2w hn
        have h3_sub : G.neighborFinset s3 ∩ S ⊆ {s0, s1} := by
          intro w hw; have h3w := (G.mem_neighborFinset s3 w).mp (mem_inter.mp hw).1
          have hwS := (mem_inter.mp hw).2; rw [hS_eq4] at hwS
          simp only [mem_insert, mem_singleton] at hwS ⊢
          rcases hwS with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd h3w.symm hn
          · exact absurd h3w (G.loopless.irrefl _)
        have h2_eq := Finset.eq_of_subset_of_card_le h2_sub (by rw [Finset.card_pair hs01, hdS2])
        have h3_eq := Finset.eq_of_subset_of_card_le h3_sub (by rw [Finset.card_pair hs01, hdS3])
        have h20 : G.Adj s2 s0 := (G.mem_neighborFinset s2 s0).mp (mem_inter.mp (h2_eq ▸ (by simp : s0 ∈ ({s0, s1} : Finset V)))).1
        have h21 : G.Adj s2 s1 := (G.mem_neighborFinset s2 s1).mp (mem_inter.mp (h2_eq ▸ (by simp : s1 ∈ ({s0, s1} : Finset V)))).1
        have h30 : G.Adj s3 s0 := (G.mem_neighborFinset s3 s0).mp (mem_inter.mp (h3_eq ▸ (by simp : s0 ∈ ({s0, s1} : Finset V)))).1
        have h31 : G.Adj s3 s1 := (G.mem_neighborFinset s3 s1).mp (mem_inter.mp (h3_eq ▸ (by simp : s1 ∈ ({s0, s1} : Finset V)))).1
        exact hno4 s2 s0 s3 s1 h20 h30.symm h31 h21.symm hs23 hs01
      -- Next: s2 has 1 neighbor in {s0, s1}, and s3 has 1 neighbor in {s0, s1}; they must be DIFFERENT
      -- (because d_S(s0) = 1 and d_S(s1) = 1, so neither s0 nor s1 can be adj to both s2 and s3!)
      have hex2 : G.Adj s2 s0 ∨ G.Adj s2 s1 := by
        have h1 : ((G.neighborFinset s2 ∩ S).erase s3).card = 1 := by
          rw [Finset.card_erase_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset s2 s3).mpr hs2s3, hs3S⟩), hdS2]
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset s2 ∩ S).erase s3).card)
        simp only [mem_erase, mem_inter, mem_neighborFinset] at hw
        have hwS := hw.2.2; rw [hS_eq4] at hwS; simp only [mem_insert, mem_singleton] at hwS
        rcases hwS with rfl | rfl | rfl | rfl
        · exact Or.inl hw.2.1
        · exact Or.inr hw.2.1
        · exact absurd hw.2.1 (G.loopless.irrefl _)
        · exact absurd rfl hw.1
      have hex3 : G.Adj s3 s0 ∨ G.Adj s3 s1 := by
        have h1 : ((G.neighborFinset s3 ∩ S).erase s2).card = 1 := by
          rw [Finset.card_erase_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset s3 s2).mpr hs2s3.symm, hs2S⟩), hdS3]
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset s3 ∩ S).erase s2).card)
        simp only [mem_erase, mem_inter, mem_neighborFinset] at hw
        have hwS := hw.2.2; rw [hS_eq4] at hwS; simp only [mem_insert, mem_singleton] at hwS
        rcases hwS with rfl | rfl | rfl | rfl
        · exact Or.inl hw.2.1
        · exact Or.inr hw.2.1
        · exact absurd rfl hw.1
        · exact absurd hw.2.1 (G.loopless.irrefl _)
      rcases hex2 with h20 | h21 <;> rcases hex3 with h30 | h31
      · -- Both adj to s0 -> d_S(s0) ≥ 2, contradiction!
        have hsub : ({s2, s3} : Finset V) ⊆ G.neighborFinset s0 ∩ S := by
          intro w hw; simp only [mem_insert, mem_singleton, mem_inter, mem_neighborFinset] at hw ⊢
          rcases hw with rfl | rfl
          · exact ⟨h20.symm, hs2S⟩
          · exact ⟨h30.symm, hs3S⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hs23, hdS0] at this; omega
      · exact Or.inl ⟨h31.symm, hs2s3.symm, h20⟩
      · exact Or.inr ⟨h21.symm, hs2s3, h30⟩
      · -- Both adj to s1 -> d_S(s1) ≥ 2, contradiction!
        have hsub : ({s2, s3} : Finset V) ⊆ G.neighborFinset s1 ∩ S := by
          intro w hw; simp only [mem_insert, mem_singleton, mem_inter, mem_neighborFinset] at hw ⊢
          rcases hw with rfl | rfl
          · exact ⟨h21.symm, hs2S⟩
          · exact ⟨h31.symm, hs3S⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hs23, hdS1] at this; omega
    -- Now find m1, m2 ∈ M (m1 ≠ m2) such that m1 is adj to BOTH s0 and s1, and m2 is adj to s0!
    -- Why? (N(s0) ∩ M).card = 2 and (N(s1) ∩ M).card = 2 inside M (card 3), so their intersection is nonempty!
    have hM_inter : ((G.neighborFinset s0 ∩ M) ∩ (G.neighborFinset s1 ∩ M)).Nonempty := by
      have h1 : (G.neighborFinset s0 ∩ M).card = 2 := (mem_filter.mp hs0S2).2
      have h2 : (G.neighborFinset s1 ∩ M).card = 2 := (mem_filter.mp hs1S2).2
      have hun : ((G.neighborFinset s0 ∩ M) ∪ (G.neighborFinset s1 ∩ M)).card ≤ 3 := by
        have hs : (G.neighborFinset s0 ∩ M) ∪ (G.neighborFinset s1 ∩ M) ⊆ M :=
          Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
        exact (Finset.card_le_card hs).trans (by omega)
      have hiu := Finset.card_union_add_card_inter (G.neighborFinset s0 ∩ M) (G.neighborFinset s1 ∩ M)
      exact Finset.card_pos.mp (by omega)
    obtain ⟨m1, hm1_both⟩ := hM_inter
    have hm1M : m1 ∈ M := (mem_inter.mp (mem_inter.mp hm1_both).1).2
    have hm1s0 : G.Adj m1 s0 := ((G.mem_neighborFinset s0 m1).mp (mem_inter.mp (mem_inter.mp hm1_both).1).1).symm
    have hm1s1 : G.Adj m1 s1 := ((G.mem_neighborFinset s1 m1).mp (mem_inter.mp (mem_inter.mp hm1_both).2).1).symm
    -- Pick the OTHER neighbor m2 ∈ M of s0 (m2 ≠ m1)
    have hm2_ex : ((G.neighborFinset s0 ∩ M).erase m1).Nonempty := by
      have h1 : (G.neighborFinset s0 ∩ M).card = 2 := (mem_filter.mp hs0S2).2
      rw [← Finset.card_pos, Finset.card_erase_of_mem (mem_inter.mp hm1_both).1, h1]; omega
    obtain ⟨m2, hm2_er⟩ := hm2_ex
    have hm2m1 : m2 ≠ m1 := (mem_erase.mp hm2_er).1
    have hm2M : m2 ∈ M := (mem_inter.mp (mem_erase.mp hm2_er).2).2
    have hm2s0 : G.Adj m2 s0 := ((G.mem_neighborFinset s0 m2).mp (mem_inter.mp (mem_erase.mp hm2_er).2).1).symm
    -- Map m1, m2 to their T-neighbors t1, t2 (which are distinct vertices in T, hence adjacent!)
    have hMT : ∀ m ∈ M, ∃ t ∈ T, G.Adj m t ∧ (∀ m' ∈ M, m' ≠ m → ∀ t' ∈ T, G.Adj m' t' → t ≠ t') := by
      intro m hm
      simp only [M, mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · refine ⟨x, by simp [T], hxx'.symm, fun m' hm' hne t' ht' hm't' => ?_⟩
        intro h; subst h
        rcases hx_only m' hm't'.symm with rfl | rfl | rfl
        · exact absurd hm' (by simp [M, hx'y.symm, hy'y.symm, hz'y.symm])
        · exact absurd hm' (by simp [M, hx'z.symm, hy'z.symm, hz'z.symm])
        · exact hne rfl
      · refine ⟨y, by simp [T], hyy'.symm, fun m' hm' hne t' ht' hm't' => ?_⟩
        intro h; subst h
        rcases hy_only m' hm't'.symm with rfl | rfl | rfl
        · exact absurd hm' (by simp [M, hx'x.symm, hy'x.symm, hz'x.symm])
        · exact absurd hm' (by simp [M, hx'z.symm, hy'z.symm, hz'z.symm])
        · exact hne rfl
      · refine ⟨z, by simp [T], hzz'.symm, fun m' hm' hne t' ht' hm't' => ?_⟩
        intro h; subst h
        rcases hz_only m' hm't'.symm with rfl | rfl | rfl
        · exact absurd hm' (by simp [M, hx'x.symm, hy'x.symm, hz'x.symm])
        · exact absurd hm' (by simp [M, hx'y.symm, hy'y.symm, hz'y.symm])
        · exact hne rfl
    obtain ⟨t1, ht1T, hm1t1, ht1_uniq⟩ := hMT m1 hm1M
    obtain ⟨t2, ht2T, hm2t2, _⟩ := hMT m2 hm2M
    have ht12 : t1 ≠ t2 := ht1_uniq m2 hm2M hm2m1 t2 ht2T hm2t2
    have ht1t2 : G.Adj t1 t2 := by
      simp only [T, mem_insert, mem_singleton] at ht1T ht2T
      rcases ht1T with rfl | rfl | rfl <;> rcases ht2T with rfl | rfl | rfl
      · exact absurd rfl ht12
      · exact hxy
      · exact hzx.symm
      · exact hxy.symm
      · exact absurd rfl ht12
      · exact hyz
      · exact hzx
      · exact hyz.symm
      · exact absurd rfl ht12
    -- Disjointness helpers for t1, t2, m1, m2, s0, s1, s2, s3
    have hTM : ∀ t ∈ T, ∀ m ∈ M, t ≠ m := fun t ht m hm h => Finset.disjoint_left.mp hdisjTM ht (h ▸ hm)
    have hTS : ∀ t ∈ T, ∀ s ∈ S, t ≠ s := fun t ht s hs h => by
      simp only [S, mem_sdiff, mem_union] at hs; exact hs.2 (Or.inl (h ▸ ht))
    have hMS : ∀ m ∈ M, ∀ s ∈ S, m ≠ s := fun m hm s hs h => by
      simp only [S, mem_sdiff, mem_union] at hs; exact hs.2 (Or.inr (h ▸ hm))
    -- Emit C8: t1 - m1 - s1 - [s3-s2 or s2-s3] - s0 - m2 - t2 - t1!
    rcases hpathS with ⟨hs13_e, hs32_e, hs20_e⟩ | ⟨hs12_e, hs23_e, hs30_e⟩
    · have hnd : [t1, m1, s1, s3, s2, s0, m2, t2].Nodup := by
        simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true]
        refine ⟨⟨hTM t1 ht1T m1 hm1M, hTS t1 ht1T s1 hs1S, hTS t1 ht1T s3 hs3S, hTS t1 ht1T s2 hs2S,
                 hTS t1 ht1T s0 hs0S, hTM t1 ht1T m2 hm2M, ht12⟩,
                ⟨hMS m1 hm1M s1 hs1S, hMS m1 hm1M s3 hs3S, hMS m1 hm1M s2 hs2S,
                 hMS m1 hm1M s0 hs0S, hm2m1.symm, (hTM t2 ht2T m1 hm1M).symm⟩,
                ⟨hs13, hs12, hs01.symm, (hMS m2 hm2M s1 hs1S).symm, (hTS t2 ht2T s1 hs1S).symm⟩,
                ⟨hs23.symm, hs03.symm, (hMS m2 hm2M s3 hs3S).symm, (hTS t2 ht2T s3 hs3S).symm⟩,
                ⟨hs02.symm, (hMS m2 hm2M s2 hs2S).symm, (hTS t2 ht2T s2 hs2S).symm⟩,
                ⟨(hMS m2 hm2M s0 hs0S).symm, (hTS t2 ht2T s0 hs0S).symm⟩,
                (hTM t2 ht2T m2 hm2M).symm⟩
      exact hno8 t1 m1 s1 s3 s2 s0 m2 t2 hm1t1.symm hm1s1 hs13_e hs32_e hs20_e hm2s0.symm hm2t2 ht1t2.symm hnd
    · have hnd : [t1, m1, s1, s2, s3, s0, m2, t2].Nodup := by
        simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true]
        refine ⟨⟨hTM t1 ht1T m1 hm1M, hTS t1 ht1T s1 hs1S, hTS t1 ht1T s2 hs2S, hTS t1 ht1T s3 hs3S,
                 hTS t1 ht1T s0 hs0S, hTM t1 ht1T m2 hm2M, ht12⟩,
                ⟨hMS m1 hm1M s1 hs1S, hMS m1 hm1M s2 hs2S, hMS m1 hm1M s3 hs3S,
                 hMS m1 hm1M s0 hs0S, hm2m1.symm, (hTM t2 ht2T m1 hm1M).symm⟩,
                ⟨hs12, hs13, hs01.symm, (hMS m2 hm2M s1 hs1S).symm, (hTS t2 ht2T s1 hs1S).symm⟩,
                ⟨hs23, hs02.symm, (hMS m2 hm2M s2 hs2S).symm, (hTS t2 ht2T s2 hs2S).symm⟩,
                ⟨hs03.symm, (hMS m2 hm2M s3 hs3S).symm, (hTS t2 ht2T s3 hs3S).symm⟩,
                ⟨(hMS m2 hm2M s0 hs0S).symm, (hTS t2 ht2T s0 hs0S).symm⟩,
                (hTM t2 ht2T m2 hm2M).symm⟩
      exact hno8 t1 m1 s1 s2 s3 s0 m2 t2 hm1t1.symm hm1s1 hs12_e hs23_e hs30_e hm2s0.symm hm2t2 ht1t2.symm hnd

theorem leaf2_main :
    ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      Fintype.card V ≤ 10 → 3 ≤ G.minDegree →
      (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
        ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
      (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
      (∀ x, G.degree x = 3 → ∃ y, G.Adj x y ∧ G.degree y = 3) →
      2 * Fintype.card V ≤ 3 * (univ.filter (fun x => G.degree x = 3)).card →
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  intro V G _ _ hcard hmin _ hhi _ hfrac
  classical
  by_contra hno
  have hno4 : ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False :=
    fun a b c d hab hbc hcd hda hac hbd => no_c4_of_no_pow2 hno hab hbc hcd hda hac hbd
  have hno8 : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : V,
      G.Adj v0 v1 → G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v4 →
      G.Adj v4 v5 → G.Adj v5 v6 → G.Adj v6 v7 → G.Adj v7 v0 →
      [v0, v1, v2, v3, v4, v5, v6, v7].Nodup → False :=
    fun v0 v1 v2 v3 v4 v5 v6 v7 e01 e12 e23 e34 e45 e56 e67 e70 hnd =>
      no_c8_of_no_pow2 hno e01 e12 e23 e34 e45 e56 e67 e70 hnd
  -- Every vertex has degree ≥ 3
  have hdeg_ge3 : ∀ x : V, 3 ≤ G.degree x := fun x => hmin.trans (G.minDegree_le_degree x)
  let V3 : Finset V := univ.filter (fun x => G.degree x = 3)
  let H : Finset V := univ.filter (fun x => 4 ≤ G.degree x)
  have hdisj_VH : Disjoint V3 H := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [V3, H, mem_filter] at h1 h2; omega
  have hunion_VH : V3 ∪ H = univ := by
    ext x; simp only [V3, H, mem_union, mem_filter, mem_univ, true_and, iff_true]
    have := hdeg_ge3 x; by_cases h3 : G.degree x = 3
    · exact Or.inl h3
    · exact Or.inr (by omega)
  have hcard_VH : V3.card + H.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj_VH, hunion_VH, Finset.card_univ]
  -- H is independent: every neighbor of h ∈ H lies in V3
  have hH_ind : ∀ a ∈ H, ∀ b ∈ H, ¬ G.Adj a b := by
    intro a ha b hb hab
    simp only [H, mem_filter] at ha hb
    rcases hhi a b hab with h | h <;> omega
  have hH_nbr_V3 : ∀ h ∈ H, G.neighborFinset h ⊆ V3 := by
    intro h hh x hx
    have hxh : G.Adj h x := (G.mem_neighborFinset h x).mp hx
    simp only [V3, mem_filter, mem_univ, true_and]
    simp only [H, mem_filter] at hh
    rcases hhi h x hxh with h' | h'
    · omega
    · exact h'
  -- From 2*|V| ≤ 3*|V3| and |V| ≤ 10: |H| ≤ 3
  have hfrac' : 2 * Fintype.card V ≤ 3 * V3.card := hfrac
  have hH_le3 : H.card ≤ 3 := by omega
  -- Rule out |H| = 3: three vertices in H need ≥ 4 + 3 + 2 = 9 vertices in V3, so |V| ≥ 12 > 10!
  have hH_ne3 : H.card ≠ 3 := by
    intro hH3
    obtain ⟨h1, h2, h3, h12, h13, h23, hHeq⟩ := Finset.card_eq_three.mp hH3
    have hh1 : h1 ∈ H := by rw [hHeq]; simp
    have hh2 : h2 ∈ H := by rw [hHeq]; simp
    have hh3 : h3 ∈ H := by rw [hHeq]; simp
    have hd1 : 4 ≤ (G.neighborFinset h1).card := by simpa using (mem_filter.mp hh1).2
    have hd2 : 4 ≤ (G.neighborFinset h2).card := by simpa using (mem_filter.mp hh2).2
    have hd3 : 4 ≤ (G.neighborFinset h3).card := by simpa using (mem_filter.mp hh3).2
    have hi12 : (G.neighborFinset h1 ∩ G.neighborFinset h2).card ≤ 1 := common_nbr_le_one hno4 h12
    have hi13 : (G.neighborFinset h1 ∩ G.neighborFinset h3).card ≤ 1 := common_nbr_le_one hno4 h13
    have hi23 : (G.neighborFinset h2 ∩ G.neighborFinset h3).card ≤ 1 := common_nbr_le_one hno4 h23
    have hu12 : 7 ≤ (G.neighborFinset h1 ∪ G.neighborFinset h2).card := by
      have := Finset.card_union_add_card_inter (G.neighborFinset h1) (G.neighborFinset h2); omega
    have hi12_3 : ((G.neighborFinset h1 ∪ G.neighborFinset h2) ∩ G.neighborFinset h3).card ≤ 2 := by
      rw [Finset.union_inter_distrib_right]
      have := Finset.card_union_le (G.neighborFinset h1 ∩ G.neighborFinset h3) (G.neighborFinset h2 ∩ G.neighborFinset h3)
      omega
    have hu123 : 9 ≤ ((G.neighborFinset h1 ∪ G.neighborFinset h2) ∪ G.neighborFinset h3).card := by
      have := Finset.card_union_add_card_inter (G.neighborFinset h1 ∪ G.neighborFinset h2) (G.neighborFinset h3)
      omega
    have hsub : (G.neighborFinset h1 ∪ G.neighborFinset h2) ∪ G.neighborFinset h3 ⊆ V3 :=
      Finset.union_subset (Finset.union_subset (hH_nbr_V3 h1 hh1) (hH_nbr_V3 h2 hh2)) (hH_nbr_V3 h3 hh3)
    have hV3_ge9 : 9 ≤ V3.card := hu123.trans (Finset.card_le_card hsub)
    omega
  have hH_cases : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 := by omega
  rcases hH_cases with hH0 | hH1 | hH2
  · -- CASE |H| = 0: G is 3-regular!
    have hreg : ∀ v : V, G.degree v = 3 := by
      intro v
      have hv : v ∉ H := fun h => by have := Finset.card_pos.mpr ⟨v, h⟩; omega
      have hv3 : v ∈ V3 := by
        have : v ∈ V3 ∪ H := hunion_VH ▸ mem_univ v
        exact (mem_union.mp this).resolve_right hv
      exact (mem_filter.mp hv3).2
    -- Note V must be nonempty (if V is empty then G.minDegree = 0 < 3!)
    have hne : Nonempty V := by
      by_contra h
      have h0 : G.minDegree = 0 := by
        have : IsEmpty V := not_nonempty_iff.mp h
        simp [SimpleGraph.minDegree]
      omega
    obtain ⟨v0⟩ := hne
    have hge4 : 4 ≤ Fintype.card V := by
      have h1 : (insert v0 (G.neighborFinset v0)).card ≤ Fintype.card V := Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem (by simp)] at h1
      have hd : (G.neighborFinset v0).card = 3 := by simpa using hreg v0
      omega
    have heven : Even (Fintype.card V) := by
      have hhs := G.sum_degrees_eq_twice_card_edges
      have hsum3 : ∑ v : V, G.degree v = 3 * Fintype.card V := by simp [hreg, mul_comm]
      rw [hsum3] at hhs
      exact ⟨G.edgeFinset.card - Fintype.card V, by omega⟩
    rcases heven with ⟨m, hm⟩
    have hn_cases : Fintype.card V = 4 ∨ Fintype.card V = 6 ∨ Fintype.card V = 8 ∨ Fintype.card V = 10 := by omega
    rcases hn_cases with h4 | h6 | h8 | h10
    · -- n = 4: K_4 has C_4!
      have h3 : (G.neighborFinset v0).card = 3 := by simpa using hreg v0
      obtain ⟨a, b, c, hab, hac, hbc, hNeq⟩ := Finset.card_eq_three.mp h3
      have hVeq : (univ : Finset V) = {v0, a, b, c} := by
        have hsub : ({v0, a, b, c} : Finset V) ⊆ univ := Finset.subset_univ _
        have hv0a : v0 ≠ a := ((G.mem_neighborFinset v0 a).mp (hNeq ▸ (by simp : a ∈ ({a, b, c} : Finset V)))).ne
        have hv0b : v0 ≠ b := ((G.mem_neighborFinset v0 b).mp (hNeq ▸ (by simp : b ∈ ({a, b, c} : Finset V)))).ne
        have hv0c : v0 ≠ c := ((G.mem_neighborFinset v0 c).mp (hNeq ▸ (by simp : c ∈ ({a, b, c} : Finset V)))).ne
        have hc4 : ({v0, a, b, c} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hbc]
          · simp [hab, hac]
          · simp [hv0a, hv0b, hv0c]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_univ, h4, hc4])).symm
      exact c4free_four_not_min_deg_two hno4 (by rw [Finset.card_univ, h4]) (fun x _ => by
        simp only [Finset.inter_univ]; have := hreg x; simp at this ⊢; omega)
    · -- n = 6: R = univ \ ({v0} ∪ N(v0)) has card 2; N(v0) has card 3 with internal deg ≤ 1 -> ≥ 4 edges to R -> C4!
      let N0 : Finset V := G.neighborFinset v0
      let R : Finset V := (univ : Finset V) \ insert v0 N0
      have hN03 : N0.card = 3 := by simpa [N0] using hreg v0
      have hR2 : R.card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h6,
          Finset.card_insert_of_notMem (by simp [N0]), hN03]
      -- Each x ∈ N0 has ≤ 1 neighbor in N0; sum of internal degrees in N0 is EVEN (or just: 3 vertices of max deg 1 have ≤ 2 total!)
      obtain ⟨a, b, c, hab, hac, hbc, hN0eq⟩ := Finset.card_eq_three.mp hN03
      have hN0_int_le2 : ∑ x ∈ N0, (G.neighborFinset x ∩ N0).card ≤ 2 := by
        have h1 : ∀ x ∈ N0, (G.neighborFinset x ∩ N0).card ≤ 1 := fun x hx =>
          nbr_in_nbr_le_one hno4 ((G.mem_neighborFinset v0 x).mp hx)
        have hsum_le3 : ∑ x ∈ N0, (G.neighborFinset x ∩ N0).card ≤ 3 := by
          have := Finset.sum_le_sum h1; rw [Finset.sum_const, hN03] at this; simp at this; exact this
        -- Actually sum is even (2 * #edges in N0): compute directly on {a, b, c}!
        have hev : ∑ x ∈ N0, (G.neighborFinset x ∩ N0).card =
            2 * ((if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) + (if G.Adj b c then 1 else 0)) := by
          rw [hN0eq]
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
            hab, hac, hbc, or_self, not_false_eq_true]
          have hc_each : ∀ x : V, (G.neighborFinset x ∩ {a, b, c}).card =
              (if G.Adj x a then 1 else 0) + (if G.Adj x b then 1 else 0) + (if G.Adj x c then 1 else 0) := by
            intro x
            have hs : G.neighborFinset x ∩ {a, b, c} = ({a, b, c} : Finset V).filter (fun y => G.Adj x y) := by
              ext y; simp [and_comm]
            rw [hs, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
            split_ifs <;> simp [hab, hac, hbc]
          rw [hc_each a, hc_each b, hc_each c]
          simp only [G.loopless.irrefl, ite_false, G.adj_comm b a, G.adj_comm c a, G.adj_comm c b]
          omega
        omega
      -- Every x ∈ N0 has 1 neighbor v0, so (N(x) ∩ N0).card + (N(x) ∩ R).card = 2
      have hN0_ext : ∀ x ∈ N0, (G.neighborFinset x ∩ N0).card + (G.neighborFinset x ∩ R).card = 2 := by
        intro x hx
        have hdisj : Disjoint (G.neighborFinset x ∩ N0) (G.neighborFinset x ∩ R) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          simp only [R, mem_inter, mem_sdiff, mem_insert] at h1 h2; exact h2.2.2 (Or.inr h1.2)
        have hun : (G.neighborFinset x ∩ N0) ∪ (G.neighborFinset x ∩ R) = (G.neighborFinset x).erase v0 := by
          ext w; simp only [mem_union, mem_inter, mem_neighborFinset, mem_erase]
          constructor
          · rintro (⟨h, hN⟩ | ⟨h, hR⟩)
            · exact ⟨fun heq => by subst heq; simp [N0] at hN, h⟩
            · exact ⟨fun heq => by subst heq; simp [R] at hR, h⟩
          · rintro ⟨hwv0, h⟩
            by_cases hwN : w ∈ N0
            · exact Or.inl ⟨h, hwN⟩
            · exact Or.inr ⟨h, mem_sdiff.mpr ⟨mem_univ w, by simp [hwv0, hwN]⟩⟩
        rw [← Finset.card_union_of_disjoint hdisj, hun,
          Finset.card_erase_of_mem ((G.mem_neighborFinset x v0).mpr ((G.mem_neighborFinset v0 x).mp hx).symm)]
        have := hreg x; simp at this ⊢; omega
      have hsum_NR : 4 ≤ ∑ x ∈ N0, (G.neighborFinset x ∩ R).card := by
        have h1 := Finset.sum_congr rfl hN0_ext
        rw [Finset.sum_add_distrib, Finset.sum_const, hN03] at h1; simp at h1; omega
      have hsum_RN : ∑ r ∈ R, (G.neighborFinset r ∩ N0).card ≤ 2 := by
        have h1 : ∀ r ∈ R, (G.neighborFinset r ∩ N0).card ≤ 1 := fun r hr =>
          common_nbr_le_one hno4 (fun h => by subst h; simp [R] at hr)
        have := Finset.sum_le_sum h1; rw [Finset.sum_const, hR2] at this; simp at this; exact this
      rw [sum_inter_comm N0 R] at hsum_NR
      omega
    · -- n = 8: R = univ \ ({v0} ∪ N(v0)) has card 4; every r ∈ R has ≤ 1 nbr in N(v0) so ≥ 2 in R -> C4!
      let N0 : Finset V := G.neighborFinset v0
      let R : Finset V := (univ : Finset V) \ insert v0 N0
      have hN03 : N0.card = 3 := by simpa [N0] using hreg v0
      have hR4 : R.card = 4 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h8,
          Finset.card_insert_of_notMem (by simp [N0]), hN03]
      exact c4free_four_not_min_deg_two hno4 hR4 (fun r hr => by
        have hrv0 : r ≠ v0 := fun h => by subst h; simp [R] at hr
        have hnr : ¬ G.Adj r v0 := fun h => by
          have : r ∈ N0 := (G.mem_neighborFinset v0 r).mpr h.symm
          simp [R, this] at hr
        have hsub : G.neighborFinset r ⊆ (G.neighborFinset r ∩ R) ∪ (G.neighborFinset r ∩ N0) := by
          intro w hw; simp only [mem_union, mem_inter, mem_neighborFinset] at hw ⊢
          by_cases hwN : w ∈ N0
          · exact Or.inr ⟨hw, hwN⟩
          · by_cases hwv : w = v0
            · subst hwv; exact absurd hw hnr
            · exact Or.inl ⟨hw, mem_sdiff.mpr ⟨mem_univ w, by simp [hwv, hwN]⟩⟩
        have hle1 : (G.neighborFinset r ∩ N0).card ≤ 1 := common_nbr_le_one hno4 hrv0
        have hc1 := Finset.card_le_card hsub
        have hc2 := Finset.card_union_le (G.neighborFinset r ∩ R) (G.neighborFinset r ∩ N0)
        have h3 : (G.neighborFinset r).card = 3 := by simpa using hreg r
        omega)
    · -- n = 10: split on triangle vs triangle-free!
      by_cases htri : ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x
      · obtain ⟨x, y, z, hxy, hyz, hzx⟩ := htri
        exact case_cubic10_triangle h10 hreg hno4 hno8 hxy hyz hzx
      · push Not at htri
        exact case_cubic10_trifree h10 hreg htri hno4 hno8
  · -- CASE |H| = 1: H = {h}, deg h = d ≥ 4, all other vertices deg 3!
    obtain ⟨h, hHeq⟩ := Finset.card_eq_one.mp hH1
    have hhH : h ∈ H := by rw [hHeq]; simp
    have hd4 : 4 ≤ G.degree h := (mem_filter.mp hhH).2
    have hdeg3 : ∀ x : V, x ≠ h → G.degree x = 3 := by
      intro x hxh
      have hxH : x ∉ H := by rw [hHeq, mem_singleton]; exact hxh
      have hxV3 : x ∈ V3 := (mem_union.mp (hunion_VH ▸ mem_univ x)).resolve_right hxH
      exact (mem_filter.mp hxV3).2
    let Nh : Finset V := G.neighborFinset h
    let R : Finset V := (univ : Finset V) \ insert h Nh
    have hNh_card : Nh.card = G.degree h := by simp [Nh]
    have hR_card : R.card + G.degree h + 1 = Fintype.card V := by
      have h1 : R.card = Fintype.card V - (G.degree h + 1) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_insert_of_notMem (by simp [Nh]), hNh_card]
      have hle : G.degree h + 1 ≤ Fintype.card V := by
        have := Finset.card_le_univ (insert h Nh)
        rw [Finset.card_insert_of_notMem (by simp [Nh]), hNh_card] at this; exact this
      omega
    -- Every x ∈ Nh has ≤ 1 nbr in Nh, 1 nbr h, so ≥ 1 nbr in R!
    have hNh_R : ∀ x ∈ Nh, 1 ≤ (G.neighborFinset x ∩ R).card := by
      intro x hx
      have hxh : x ≠ h := ((G.mem_neighborFinset h x).mp hx).ne.symm
      have hsub : (G.neighborFinset x).erase h ⊆ (G.neighborFinset x ∩ Nh) ∪ (G.neighborFinset x ∩ R) := by
        intro w hw; simp only [mem_erase, mem_union, mem_inter, mem_neighborFinset] at hw ⊢
        by_cases hwN : w ∈ Nh
        · exact Or.inl ⟨hw.2, hwN⟩
        · exact Or.inr ⟨hw.2, mem_sdiff.mpr ⟨mem_univ w, by simp [hw.1, hwN]⟩⟩
      have hle1 : (G.neighborFinset x ∩ Nh).card ≤ 1 := nbr_in_nbr_le_one hno4 ((G.mem_neighborFinset h x).mp hx)
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.card_union_le (G.neighborFinset x ∩ Nh) (G.neighborFinset x ∩ R)
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x h).mpr ((G.mem_neighborFinset h x).mp hx).symm)] at hc1
      have h3 : (G.neighborFinset x).card = 3 := by simpa using hdeg3 x hxh
      omega
    -- Every r ∈ R has ≤ 1 nbr in Nh (so ≥ 2 in R!)
    have hR_Nh : ∀ r ∈ R, (G.neighborFinset r ∩ Nh).card ≤ 1 := fun r hr =>
      common_nbr_le_one hno4 (fun heq => by subst heq; simp [R] at hr)
    -- Double count edges between Nh and R: G.degree h ≤ R.card
    have hd_le_R : G.degree h ≤ R.card := by
      have hlo : G.degree h ≤ ∑ x ∈ Nh, (G.neighborFinset x ∩ R).card := by
        have := Finset.sum_le_sum hNh_R; rw [Finset.sum_const, hNh_card] at this; simp at this; exact this
      have hhi' : ∑ r ∈ R, (G.neighborFinset r ∩ Nh).card ≤ R.card := by
        have := Finset.sum_le_sum hR_Nh; rw [Finset.sum_const] at this; simp at this; exact this
      rw [sum_inter_comm Nh R] at hlo; omega
    -- Hence G.degree h = 4 and R.card ∈ {4, 5}!
    have hd_eq4 : G.degree h = 4 := by omega
    have hR_45 : R.card = 4 ∨ R.card = 5 := by omega
    rcases hR_45 with hR4 | hR5
    · -- R.card = 4 -> every r ∈ R has ≥ 2 neighbors in R -> C4!
      exact c4free_four_not_min_deg_two hno4 hR4 (fun r hr => by
        have hrh : r ≠ h := fun heq => by subst heq; simp [R] at hr
        have hnr : ¬ G.Adj r h := fun hadj => by
          have : r ∈ Nh := (G.mem_neighborFinset h r).mpr hadj.symm; simp [R, this] at hr
        have hsub : G.neighborFinset r ⊆ (G.neighborFinset r ∩ R) ∪ (G.neighborFinset r ∩ Nh) := by
          intro w hw; simp only [mem_union, mem_inter, mem_neighborFinset] at hw ⊢
          by_cases hwN : w ∈ Nh
          · exact Or.inr ⟨hw, hwN⟩
          · by_cases hwh : w = h
            · subst hwh; exact absurd hw hnr
            · exact Or.inl ⟨hw, mem_sdiff.mpr ⟨mem_univ w, by simp [hwh, hwN]⟩⟩
        have hle1 := hR_Nh r hr
        have hc1 := Finset.card_le_card hsub
        have hc2 := Finset.card_union_le (G.neighborFinset r ∩ R) (G.neighborFinset r ∩ Nh)
        have h3 : (G.neighborFinset r).card = 3 := by simpa using hdeg3 r hrh
        omega)
    · -- R.card = 5 -> Fintype.card V = 10, degree sum = 4 + 9*3 = 31 (odd!), contradicting handshaking!
      have h10 : Fintype.card V = 10 := by omega
      have hhs := G.sum_degrees_eq_twice_card_edges
      have hsum : ∑ v : V, G.degree v = 31 := by
        rw [← Finset.add_sum_erase univ (fun v => G.degree v) (mem_univ h), hd_eq4]
        have hrest : ∑ v ∈ univ.erase h, G.degree v = 27 := by
          rw [Finset.sum_congr rfl (fun v hv => hdeg3 v (mem_erase.mp hv).1),
            Finset.sum_const, Finset.card_erase_of_mem (mem_univ h), Finset.card_univ, h10]; simp
        omega
      omega
  · -- CASE |H| = 2: H = {h1, h2}!
    obtain ⟨h1, h2, hh12, hHeq⟩ := Finset.card_eq_two.mp hH2
    have hh1 : h1 ∈ H := by rw [hHeq]; simp
    have hh2 : h2 ∈ H := by rw [hHeq]; simp
    have hd1_ge4 : 4 ≤ G.degree h1 := (mem_filter.mp hh1).2
    have hd2_ge4 : 4 ≤ G.degree h2 := (mem_filter.mp hh2).2
    have hnh : ¬ G.Adj h1 h2 := hH_ind h1 hh1 h2 hh2
    have hdeg3 : ∀ x : V, x ≠ h1 → x ≠ h2 → G.degree x = 3 := by
      intro x hx1 hx2
      have hxH : x ∉ H := by rw [hHeq]; simp [hx1, hx2]
      have hxV3 : x ∈ V3 := (mem_union.mp (hunion_VH ▸ mem_univ x)).resolve_right hxH
      exact (mem_filter.mp hxV3).2
    have hinter_le1 : (G.neighborFinset h1 ∩ G.neighborFinset h2).card ≤ 1 := common_nbr_le_one hno4 hh12
    have hun_sub : G.neighborFinset h1 ∪ G.neighborFinset h2 ⊆ V3 :=
      Finset.union_subset (hH_nbr_V3 h1 hh1) (hH_nbr_V3 h2 hh2)
    have hun_card : G.degree h1 + G.degree h2 ≤ V3.card + 1 := by
      have h1 := Finset.card_union_add_card_inter (G.neighborFinset h1) (G.neighborFinset h2)
      have h2 := Finset.card_le_card hun_sub
      simp only [SimpleGraph.card_neighborFinset_eq_degree] at h1
      omega
    -- Hence V3.card ∈ {7, 8} (i.e. |V| ∈ {9, 10})
    have hV3_78 : V3.card = 7 ∨ V3.card = 8 := by omega
    rcases hV3_78 with hV3_7 | hV3_8
    · -- |V| = 9, d1 = d2 = 4 -> degree sum = 4 + 4 + 7*3 = 29 (odd!)
      have hd1 : G.degree h1 = 4 := by omega
      have hd2 : G.degree h2 = 4 := by omega
      have hhs := G.sum_degrees_eq_twice_card_edges
      have hsum : ∑ v : V, G.degree v = 29 := by
        rw [← hunion_VH, Finset.sum_union hdisj_VH, hHeq, Finset.sum_pair hh12, hd1, hd2,
          Finset.sum_congr rfl (fun v hv => (mem_filter.mp hv).2), Finset.sum_const, hV3_7]; simp
      omega
    · -- |V| = 10: handshaking forces d1 + d2 even, and d1 + d2 ≤ 9, so d1 = d2 = 4!
      have h10 : Fintype.card V = 10 := by omega
      have hsum_deg : ∑ v : V, G.degree v = G.degree h1 + G.degree h2 + 24 := by
        rw [← hunion_VH, Finset.sum_union hdisj_VH, hHeq, Finset.sum_pair hh12,
          Finset.sum_congr rfl (fun v hv => (mem_filter.mp hv).2), Finset.sum_const, hV3_8]; simp; omega
      have hhs := G.sum_degrees_eq_twice_card_edges
      have hd1 : G.degree h1 = 4 := by omega
      have hd2 : G.degree h2 = 4 := by omega
      -- Split on |(N h1 ∩ N h2)| = 0 vs 1
      have hinter_01 : (G.neighborFinset h1 ∩ G.neighborFinset h2).card = 0 ∨
          (G.neighborFinset h1 ∩ G.neighborFinset h2).card = 1 := by omega
      rcases hinter_01 with h0 | h1_ov
      · exact case_H2_disjoint h10 hno4 hno8 hh12 hnh hd1 hd2 hdeg3
          (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0))
      · -- Overlap = 1: N(h1) ∩ N(h2) = {c}, and V3 \ (N(h1) ∪ N(h2)) = {r}!
        obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp h1_ov
        have hc1 : G.Adj h1 c := (G.mem_neighborFinset h1 c).mp (mem_inter.mp (hc_eq ▸ (by simp : c ∈ ({c} : Finset V)))).1
        have hc2 : G.Adj h2 c := (G.mem_neighborFinset h2 c).mp (mem_inter.mp (hc_eq ▸ (by simp : c ∈ ({c} : Finset V)))).2
        have hun7 : (G.neighborFinset h1 ∪ G.neighborFinset h2).card = 7 := by
          have := Finset.card_union_add_card_inter (G.neighborFinset h1) (G.neighborFinset h2)
          simp only [SimpleGraph.card_neighborFinset_eq_degree, hd1, hd2, h1_ov] at this; omega
        have hrem1 : (V3 \ (G.neighborFinset h1 ∪ G.neighborFinset h2)).card = 1 := by
          rw [Finset.card_sdiff_of_subset hun_sub, hV3_8, hun7]
        obtain ⟨r, hr_in⟩ := Finset.card_pos.mp (by omega : 0 < (V3 \ (G.neighborFinset h1 ∪ G.neighborFinset h2)).card)
        have hrV3 : r ∈ V3 := (mem_sdiff.mp hr_in).1
        have hr_not_un : r ∉ G.neighborFinset h1 ∪ G.neighborFinset h2 := (mem_sdiff.mp hr_in).2
        have hr1 : r ≠ h1 := fun h => by subst h; exact Finset.disjoint_left.mp hdisj_VH hrV3 hh1
        have hr2 : r ≠ h2 := fun h => by subst h; exact Finset.disjoint_left.mp hdisj_VH hrV3 hh2
        have hnr1 : ¬ G.Adj r h1 := fun h => hr_not_un (mem_union.mpr (Or.inl ((G.mem_neighborFinset h1 r).mpr h.symm)))
        have hnr2 : ¬ G.Adj r h2 := fun h => hr_not_un (mem_union.mpr (Or.inr ((G.mem_neighborFinset h2 r).mpr h.symm)))
        -- Every neighbor of r lies in N(h1) ∪ N(h2) (since r is the unique vertex in V3 \ (N h1 ∪ N h2), and r not adj to h1, h2!)
        have hr_sub : G.neighborFinset r ⊆ (G.neighborFinset r ∩ G.neighborFinset h1) ∪ (G.neighborFinset r ∩ G.neighborFinset h2) := by
          intro w hw
          have hrw : G.Adj r w := (G.mem_neighborFinset r w).mp hw
          simp only [mem_union, mem_inter, mem_neighborFinset]
          have hw_in : w ∈ V3 ∪ H := hunion_VH ▸ mem_univ w
          rcases mem_union.mp hw_in with hwV3 | hwH
          · by_cases hwU : w ∈ G.neighborFinset h1 ∪ G.neighborFinset h2
            · rcases mem_union.mp hwU with h | h
              · exact Or.inl ⟨hrw, (G.mem_neighborFinset h1 w).mp h⟩
              · exact Or.inr ⟨hrw, (G.mem_neighborFinset h2 w).mp h⟩
            · have hwr : w ∈ V3 \ (G.neighborFinset h1 ∪ G.neighborFinset h2) := mem_sdiff.mpr ⟨hwV3, hwU⟩
              have heq1 : V3 \ (G.neighborFinset h1 ∪ G.neighborFinset h2) = {r} :=
                Finset.card_eq_one.mp hrem1 |>.elim fun t ht => by
                  have hrt : r = t := by rw [ht, mem_singleton] at hr_in; exact hr_in
                  rw [← hrt] at ht; exact ht
              rw [heq1, mem_singleton] at hwr
              exact absurd (hwr ▸ hrw) (G.loopless.irrefl _)
          · rw [hHeq, mem_insert, mem_singleton] at hwH
            rcases hwH with rfl | rfl
            · exact absurd hrw hnr1
            · exact absurd hrw hnr2
        -- Wait: |(N r ∩ N h1)| ≤ 1 and |(N r ∩ N h2)| ≤ 1, so |(N r)| ≤ 2 < 3 = deg r! IMMEDIATE CONTRADICTION!!
        have hle1 := common_nbr_le_one hno4 hr1
        have hle2 := common_nbr_le_one hno4 hr2
        have hc1' := Finset.card_le_card hr_sub
        have hc2' := Finset.card_union_le (G.neighborFinset r ∩ G.neighborFinset h1) (G.neighborFinset r ∩ G.neighborFinset h2)
        have hd3r : (G.neighborFinset r).card = 3 := by simpa using (mem_filter.mp hrV3).2
        omega

end PopeGrokR3Leaf2


theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R3_H1_R1.H1 :=
  PopeGrokR3Leaf2.leaf2_main
