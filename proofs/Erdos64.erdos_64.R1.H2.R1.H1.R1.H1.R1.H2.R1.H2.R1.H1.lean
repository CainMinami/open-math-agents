import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open SimpleGraph
open scoped Classical

private lemma mkC8 {V : Type} {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 v5 v6 v7 : V)
    (hnd : [v1, v2, v3, v4, v5, v6, v7, v0].Nodup)
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4)
    (h45 : G.Adj v4 v5) (h56 : G.Adj v5 v6) (h67 : G.Adj v6 v7) (h70 : G.Adj v7 v0) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  let p : G.Walk v1 v0 :=
    SimpleGraph.Walk.cons h12
      (SimpleGraph.Walk.cons h23
        (SimpleGraph.Walk.cons h34
          (SimpleGraph.Walk.cons h45
            (SimpleGraph.Walk.cons h56
              (SimpleGraph.Walk.cons h67
                (SimpleGraph.Walk.cons h70 SimpleGraph.Walk.nil))))))
  refine ⟨3, v0, SimpleGraph.Walk.cons h01 p, by omega, ?_, by rfl⟩
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨by rw [SimpleGraph.Walk.isPath_def]; exact hnd, ?_⟩
  simp only [p, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
    List.not_mem_nil, or_false, Sym2.eq_iff, not_or, and_true]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  rcases hnd with ⟨⟨h12', h13', h14', h15', h16', h17', h10'⟩,
    ⟨h23', h24', h25', h26', h27', h20'⟩,
    ⟨h34', h35', h36', h37', h30'⟩,
    ⟨h45', h46', h47', h40'⟩,
    ⟨h56', h57', h50'⟩,
    ⟨h67', h60'⟩,
    h70'⟩
  refine ⟨⟨fun h => h10' h.1.symm, fun h => h20' h.symm⟩,
    ⟨fun h => h20' h.1.symm, fun h => h30' h.1.symm⟩,
    ⟨fun h => h30' h.1.symm, fun h => h40' h.1.symm⟩,
    ⟨fun h => h40' h.1.symm, fun h => h50' h.1.symm⟩,
    ⟨fun h => h50' h.1.symm, fun h => h60' h.1.symm⟩,
    ⟨fun h => h60' h.1.symm, fun h => h70' h.1.symm⟩,
    ⟨fun h => h70' h.1.symm, fun h => h17' h.2⟩⟩

private lemma card_eq_twelve {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hgt : 10 < Fintype.card V) (hle : Fintype.card V ≤ 12) (hreg : ∀ v, G.degree v = 3) :
    Fintype.card V = 12 := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have h3 : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    simp [hreg, mul_comm]
  rw [h3] at hsum
  omega

private lemma sum_inter_comm {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (X Y : Finset V) :
    ∑ x ∈ X, (G.neighborFinset x ∩ Y).card = ∑ y ∈ Y, (G.neighborFinset y ∩ X).card := by
  have h1 : ∀ x, (G.neighborFinset x ∩ Y).card = ∑ y ∈ Y, if G.Adj x y then 1 else 0 := by
    intro x
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext y
    simp [mem_neighborFinset, and_comm]
  have h2 : ∀ y, (G.neighborFinset y ∩ X).card = ∑ x ∈ X, if G.Adj x y then 1 else 0 := by
    intro y
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext x
    simp [mem_neighborFinset, adj_comm, and_comm]
  simp_rw [h1, h2]
  exact Finset.sum_comm

private lemma ext_neighbor_of_triangle {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hreg : ∀ v, G.degree v = 3) {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) :
    ∃ a : V, G.Adj u a ∧ a ≠ u ∧ a ≠ v ∧ a ≠ w ∧ G.neighborFinset u = {v, w, a} := by
  have hv : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr huv
  have hw : w ∈ G.neighborFinset u := (mem_neighborFinset G u w).mpr huw
  have hsub : ({v, w} : Finset V) ⊆ G.neighborFinset u := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard2 : ({v, w} : Finset V).card = 2 := Finset.card_pair hvw
  have hdiff : (G.neighborFinset u \ {v, w}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_neighborFinset_eq_degree, hreg u, hcard2]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdiff
  have ha_mem : a ∈ G.neighborFinset u \ {v, w} := by rw [ha]; simp
  rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at ha_mem
  refine ⟨a, ha_mem.1, (G.ne_of_adj ha_mem.1).symm, ha_mem.2.1, ha_mem.2.2, ?_⟩
  ext x
  constructor
  · intro hx
    by_cases hxw : x ∈ ({v, w} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxw ⊢
      tauto
    · have : x ∈ G.neighborFinset u \ {v, w} := Finset.mem_sdiff.mpr ⟨hx, hxw⟩
      rw [ha, Finset.mem_singleton] at this
      simp [this]
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hv
    · exact hw
    · exact (mem_neighborFinset G u x).mpr ha_mem.1

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro V G _ _ hgt hle _hconn hreg _hbr hc4 htri
  have hcard12 : Fintype.card V = 12 := card_eq_twelve G hgt hle hreg
  rcases htri with ⟨t0, t1, t2, ht01, ht12, ht20⟩
  have h01 : t0 ≠ t1 := G.ne_of_adj ht01
  have h12 : t1 ≠ t2 := G.ne_of_adj ht12
  have h20 : t2 ≠ t0 := G.ne_of_adj ht20
  obtain ⟨a0, hta0, ha0t0, ha0t1, ha0t2, hNt0⟩ :=
    ext_neighbor_of_triangle G hreg ht01 ht20.symm h12
  obtain ⟨a1, hta1, ha1t1, ha1t0, ha1t2, hNt1⟩ :=
    ext_neighbor_of_triangle G hreg ht01.symm ht12 h20.symm
  obtain ⟨a2, hta2, ha2t2, ha2t0, ha2t1, hNt2⟩ :=
    ext_neighbor_of_triangle G hreg ht20 ht12.symm h01
  have ha01 : a0 ≠ a1 := by
    intro h; subst h
    rcases hc4 t0 a0 t1 t2 hta0 hta1.symm ht12 ht20 with h | h
    · exact h01 h
    · exact ha0t2 h
  have ha02 : a0 ≠ a2 := by
    intro h; subst h
    rcases hc4 t0 a0 t2 t1 hta0 hta2.symm ht12.symm ht01.symm with h | h
    · exact h20.symm h
    · exact ha0t1 h
  have ha12 : a1 ≠ a2 := by
    intro h; subst h
    rcases hc4 t1 a1 t2 t0 hta1 hta2.symm ht20 ht01 with h | h
    · exact h12 h
    · exact ha1t0 h
  have hna01 : ¬ G.Adj a0 a1 := by
    intro h
    rcases hc4 t0 a0 a1 t1 hta0 h hta1.symm ht01.symm with h1 | h2
    · exact ha1t0.symm h1
    · exact ha0t1 h2
  have hna02 : ¬ G.Adj a0 a2 := by
    intro h
    rcases hc4 t0 a0 a2 t2 hta0 h hta2.symm ht20 with h1 | h2
    · exact ha2t0.symm h1
    · exact ha0t2 h2
  have hna12 : ¬ G.Adj a1 a2 := by
    intro h
    rcases hc4 t1 a1 a2 t2 hta1 h hta2.symm ht12.symm with h1 | h2
    · exact ha2t1.symm h1
    · exact ha1t2 h2
  let A : Finset V := {a0, a1, a2}
  let K : Finset V := {t0, t1, t2, a0, a1, a2}
  let R : Finset V := Finset.univ \ K
  have hKcard : K.card = 6 := by
    dsimp [K]
    rw [Finset.card_insert_of_notMem (by simp [h01, h20.symm, ha0t0.symm, ha1t0.symm, ha2t0.symm]),
      Finset.card_insert_of_notMem (by simp [h12, ha0t1.symm, ha1t1.symm, ha2t1.symm]),
      Finset.card_insert_of_notMem (by simp [ha0t2.symm, ha1t2.symm, ha2t2.symm]),
      Finset.card_insert_of_notMem (by simp [ha01, ha02]),
      Finset.card_insert_of_notMem (by simp [ha12]),
      Finset.card_singleton]
  have hRcard : R.card = 6 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ K), Finset.card_univ,
      hcard12, hKcard]
  have hR_not_K : ∀ x ∈ R, x ≠ t0 ∧ x ≠ t1 ∧ x ≠ t2 ∧ x ≠ a0 ∧ x ≠ a1 ∧ x ≠ a2 := by
    intro x hx
    simp only [R, K, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hx
    exact hx
  have hR_not_T : ∀ x ∈ R, ¬ G.Adj t0 x ∧ ¬ G.Adj t1 x ∧ ¬ G.Adj t2 x := by
    intro x hx
    have hnk := hR_not_K x hx
    refine ⟨?_, ?_, ?_⟩
    · intro h; have hx0 : x ∈ G.neighborFinset t0 := (mem_neighborFinset G t0 x).mpr h
      rw [hNt0] at hx0; simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
      rcases hx0 with rfl | rfl | rfl
      · exact hnk.2.1 rfl
      · exact hnk.2.2.1 rfl
      · exact hnk.2.2.2.1 rfl
    · intro h; have hx1 : x ∈ G.neighborFinset t1 := (mem_neighborFinset G t1 x).mpr h
      rw [hNt1] at hx1; simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with rfl | rfl | rfl
      · exact hnk.1 rfl
      · exact hnk.2.2.1 rfl
      · exact hnk.2.2.2.2.1 rfl
    · intro h; have hx2 : x ∈ G.neighborFinset t2 := (mem_neighborFinset G t2 x).mpr h
      rw [hNt2] at hx2; simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with rfl | rfl | rfl
      · exact hnk.1 rfl
      · exact hnk.2.1 rfl
      · exact hnk.2.2.2.2.2 rfl
  let S : Finset V := R.filter (fun x => G.Adj a0 x ∨ G.Adj a1 x ∨ G.Adj a2 x)
  have hSR : S ⊆ R := Finset.filter_subset _ _
  have hNa0S : G.neighborFinset a0 ∩ S = (G.neighborFinset a0).erase t0 := by
    ext x; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase, S,
      Finset.mem_filter, R, K, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨h1, ⟨⟨hxt0, _⟩, _⟩⟩; exact ⟨hxt0, h1⟩
    · rintro ⟨hxt0, h1⟩
      refine ⟨h1, ⟨⟨hxt0, ?_, ?_, (G.ne_of_adj h1).symm, ?_, ?_⟩, Or.inl h1⟩⟩
      · intro hx; rw [hx] at h1
        have hm : a0 ∈ G.neighborFinset t1 := (mem_neighborFinset G t1 a0).mpr h1.symm
        rw [hNt1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm | hm
        · exact ha0t0 hm
        · exact ha0t2 hm
        · exact ha01 hm
      · intro hx; rw [hx] at h1
        have hm : a0 ∈ G.neighborFinset t2 := (mem_neighborFinset G t2 a0).mpr h1.symm
        rw [hNt2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm | hm
        · exact ha0t0 hm
        · exact ha0t1 hm
        · exact ha02 hm
      · rintro rfl; exact hna01 h1
      · rintro rfl; exact hna02 h1
  have hNa1S : G.neighborFinset a1 ∩ S = (G.neighborFinset a1).erase t1 := by
    ext x; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase, S,
      Finset.mem_filter, R, K, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨h1, ⟨⟨_, hxt1, _⟩, _⟩⟩; exact ⟨hxt1, h1⟩
    · rintro ⟨hxt1, h1⟩
      refine ⟨h1, ⟨⟨?_, hxt1, ?_, ?_, (G.ne_of_adj h1).symm, ?_⟩, Or.inr (Or.inl h1)⟩⟩
      · intro hx; rw [hx] at h1
        have hm : a1 ∈ G.neighborFinset t0 := (mem_neighborFinset G t0 a1).mpr h1.symm
        rw [hNt0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm | hm
        · exact ha1t1 hm
        · exact ha1t2 hm
        · exact ha01.symm hm
      · intro hx; rw [hx] at h1
        have hm : a1 ∈ G.neighborFinset t2 := (mem_neighborFinset G t2 a1).mpr h1.symm
        rw [hNt2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm | hm
        · exact ha1t0 hm
        · exact ha1t1 hm
        · exact ha12 hm
      · rintro rfl; exact hna01 h1.symm
      · rintro rfl; exact hna12 h1
  have hNa2S : G.neighborFinset a2 ∩ S = (G.neighborFinset a2).erase t2 := by
    ext x; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase, S,
      Finset.mem_filter, R, K, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨h1, ⟨⟨_, _, hxt2, _⟩, _⟩⟩; exact ⟨hxt2, h1⟩
    · rintro ⟨hxt2, h1⟩
      refine ⟨h1, ⟨⟨?_, ?_, hxt2, ?_, ?_, (G.ne_of_adj h1).symm⟩, Or.inr (Or.inr h1)⟩⟩
      · intro hx; rw [hx] at h1
        have hm : a2 ∈ G.neighborFinset t0 := (mem_neighborFinset G t0 a2).mpr h1.symm
        rw [hNt0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm | hm
        · exact ha2t1 hm
        · exact ha2t2 hm
        · exact ha02.symm hm
      · intro hx; rw [hx] at h1
        have hm : a2 ∈ G.neighborFinset t1 := (mem_neighborFinset G t1 a2).mpr h1.symm
        rw [hNt1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm | hm
        · exact ha2t0 hm
        · exact ha2t2 hm
        · exact ha12.symm hm
      · rintro rfl; exact hna02 h1.symm
      · rintro rfl; exact hna12 h1.symm
  have hcard_a0S : (G.neighborFinset a0 ∩ S).card = 2 := by
    rw [hNa0S, Finset.card_erase_of_mem ((mem_neighborFinset G a0 t0).mpr hta0.symm),
      card_neighborFinset_eq_degree, hreg a0]
  have hcard_a1S : (G.neighborFinset a1 ∩ S).card = 2 := by
    rw [hNa1S, Finset.card_erase_of_mem ((mem_neighborFinset G a1 t1).mpr hta1.symm),
      card_neighborFinset_eq_degree, hreg a1]
  have hcard_a2S : (G.neighborFinset a2 ∩ S).card = 2 := by
    rw [hNa2S, Finset.card_erase_of_mem ((mem_neighborFinset G a2 t2).mpr hta2.symm),
      card_neighborFinset_eq_degree, hreg a2]
  by_cases hL2 : ∃ w ∈ R, ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ G.Adj w u ∧ G.Adj w v
  · rcases hL2 with ⟨w, hwR, u, huS, v, hvS, huv, hwu, hwv⟩
    have hwu_ne : w ≠ u := G.ne_of_adj hwu
    have hwv_ne : w ≠ v := G.ne_of_adj hwv
    have huR : u ∈ R := hSR huS
    have hvR : v ∈ R := hSR hvS
    have hwk := hR_not_K w hwR
    have huA : G.Adj a0 u ∨ G.Adj a1 u ∨ G.Adj a2 u := (Finset.mem_filter.mp huS).2
    have hvA : G.Adj a0 v ∨ G.Adj a1 v ∨ G.Adj a2 v := (Finset.mem_filter.mp hvS).2
    have mk_branch1 : ∀ {ai aj ti tj tk : V},
        G.Adj ai u → G.Adj aj v → G.Adj aj tj → G.Adj tj tk → G.Adj tk ti → G.Adj ti ai →
        [aj, tj, tk, ti, ai].Nodup →
        ai ∈ K → aj ∈ K → tj ∈ K → tk ∈ K → ti ∈ K →
        ∃ (k : ℕ) (x : V) (c : G.Walk x x), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
      intro ai aj ti tj tk haiu hajv hajtj htjk htki htiai hndK haiK hajK htjK htkK htiK
      have hneR : ∀ z ∈ K, z ≠ u ∧ z ≠ w ∧ z ≠ v := by
        intro z hz
        have h1 : u ∉ K := (Finset.mem_sdiff.mp huR).2
        have h2 : w ∉ K := (Finset.mem_sdiff.mp hwR).2
        have h3 : v ∉ K := (Finset.mem_sdiff.mp hvR).2
        exact ⟨fun h => h1 (h ▸ hz), fun h => h2 (h ▸ hz), fun h => h3 (h ▸ hz)⟩
      have h1 := hneR ai haiK
      have h2 := hneR aj hajK
      have h3 := hneR tj htjK
      have h4 := hneR tk htkK
      have h5 := hneR ti htiK
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
        and_true, List.nodup_nil] at hndK
      apply mkC8 ai u w v aj tj tk ti
      · simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
          and_true, List.nodup_nil]
        refine ⟨⟨hwu_ne.symm, huv, h2.1.symm, h3.1.symm, h4.1.symm, h5.1.symm, h1.1.symm⟩,
          ⟨hwv_ne, h2.2.1.symm, h3.2.1.symm, h4.2.1.symm, h5.2.1.symm, h1.2.1.symm⟩,
          ⟨h2.2.2.symm, h3.2.2.symm, h4.2.2.symm, h5.2.2.symm, h1.2.2.symm⟩,
          ⟨hndK.1.1, hndK.1.2.1, hndK.1.2.2.1, hndK.1.2.2.2⟩,
          ⟨hndK.2.1.1, hndK.2.1.2.1, hndK.2.1.2.2⟩,
          ⟨hndK.2.2.1.1, hndK.2.2.1.2⟩, hndK.2.2.2⟩
      · exact haiu
      · exact hwu.symm
      · exact hwv
      · exact hajv.symm
      · exact hajtj
      · exact htjk
      · exact htki
      · exact htiai
    have hK_a0 : a0 ∈ K := by simp [K]
    have hK_a1 : a1 ∈ K := by simp [K]
    have hK_a2 : a2 ∈ K := by simp [K]
    have hK_t0 : t0 ∈ K := by simp [K]
    have hK_t1 : t1 ∈ K := by simp [K]
    have hK_t2 : t2 ∈ K := by simp [K]
    rcases huA with ha0u | ha1u | ha2u <;> rcases hvA with ha0v | ha1v | ha2v
    · rcases hc4 a0 u w v ha0u hwu.symm hwv ha0v.symm with h | h
      · exact absurd h.symm hwk.2.2.2.1
      · exact absurd h huv
    · exact mk_branch1 ha0u ha1v hta1.symm ht12 ht20 hta0
        (by simp [List.nodup_cons, ha01.symm, ha0t1.symm, ha0t2.symm, ha0t0.symm, ha1t1, ha1t2, ha1t0, h12, h20, h01.symm])
        hK_a0 hK_a1 hK_t1 hK_t2 hK_t0
    · exact mk_branch1 ha0u ha2v hta2.symm ht12.symm ht01.symm hta0
        (by simp [List.nodup_cons, ha02.symm, ha0t2.symm, ha0t1.symm, ha0t0.symm, ha2t2, ha2t1, ha2t0, h12.symm, h01.symm, h20])
        hK_a0 hK_a2 hK_t2 hK_t1 hK_t0
    · exact mk_branch1 ha1u ha0v hta0.symm ht20.symm ht12.symm hta1
        (by simp [List.nodup_cons, ha01, ha1t0.symm, ha1t2.symm, ha1t1.symm, ha0t0, ha0t2, ha0t1, h20.symm, h12.symm, h01])
        hK_a1 hK_a0 hK_t0 hK_t2 hK_t1
    · rcases hc4 a1 u w v ha1u hwu.symm hwv ha1v.symm with h | h
      · exact absurd h.symm hwk.2.2.2.2.1
      · exact absurd h huv
    · exact mk_branch1 ha1u ha2v hta2.symm ht20 ht01 hta1
        (by simp [List.nodup_cons, ha12.symm, ha1t2.symm, ha1t0.symm, ha1t1.symm, ha2t2, ha2t0, ha2t1, h20, h01, h12.symm])
        hK_a1 hK_a2 hK_t2 hK_t0 hK_t1
    · exact mk_branch1 ha2u ha0v hta0.symm ht01 ht12 hta2
        (by simp [List.nodup_cons, ha02, ha2t0.symm, ha2t1.symm, ha2t2.symm, ha0t0, ha0t1, ha0t2, h01, h12, h20.symm])
        hK_a2 hK_a0 hK_t0 hK_t1 hK_t2
    · exact mk_branch1 ha2u ha1v hta1.symm ht01.symm ht20.symm hta2
        (by simp [List.nodup_cons, ha12, ha2t1.symm, ha2t0.symm, ha2t2.symm, ha1t1, ha1t0, ha1t2, h01.symm, h20.symm, h12])
        hK_a2 hK_a1 hK_t1 hK_t0 hK_t2
    · rcases hc4 a2 u w v ha2u hwu.symm hwv ha2v.symm with h | h
      · exact absurd h.symm hwk.2.2.2.2.2
      · exact absurd h huv
  · have hwS_le : ∀ w ∈ R, (G.neighborFinset w ∩ S).card ≤ 1 := by
      intro w hwR
      by_contra h
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset w ∩ S).card)
      rw [Finset.mem_inter, mem_neighborFinset] at hu hv
      exact hL2 ⟨w, hwR, u, hu.2, v, hv.2, huv, hu.1, hv.1⟩
    have hS_ge3 : 3 ≤ S.card := by
      have hne : G.neighborFinset a0 ∩ S ≠ G.neighborFinset a1 ∩ S := by
        intro heq
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset a0 ∩ S).card)
        have hx1 : x ∈ G.neighborFinset a1 ∩ S := heq ▸ hx
        have hy1 : y ∈ G.neighborFinset a1 ∩ S := heq ▸ hy
        rw [Finset.mem_inter, mem_neighborFinset] at hx hy hx1 hy1
        rcases hc4 a0 x a1 y hx.1 hx1.1.symm hy1.1 hy.1.symm with h | h
        · exact ha01 h
        · exact hxy h
      have hnot_sub : ¬ (G.neighborFinset a1 ∩ S ⊆ G.neighborFinset a0 ∩ S) := by
        intro hsub
        exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      rw [Finset.not_subset] at hnot_sub
      rcases hnot_sub with ⟨y, hy1, hy0⟩
      have hsub3 : insert y (G.neighborFinset a0 ∩ S) ⊆ S := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz0
        · exact (Finset.mem_inter.mp hy1).2
        · exact (Finset.mem_inter.mp hz0).2
      have hcard3 : (insert y (G.neighborFinset a0 ∩ S)).card = 3 := by
        rw [Finset.card_insert_of_notMem hy0, hcard_a0S]
      calc 3 = (insert y (G.neighborFinset a0 ∩ S)).card := hcard3.symm
        _ ≤ S.card := Finset.card_le_card hsub3
    have hsum_RS : ∑ s ∈ S, (G.neighborFinset s ∩ R).card ≤ 6 := by
      rw [sum_inter_comm]
      calc ∑ w ∈ R, (G.neighborFinset w ∩ S).card
          ≤ ∑ _w ∈ R, 1 := Finset.sum_le_sum hwS_le
        _ = R.card := by simp
        _ = 6 := hRcard
    have hsum_SA : ∑ s ∈ S, (G.neighborFinset s ∩ A).card = 6 := by
      rw [sum_inter_comm]
      simp only [A, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
        Finset.sum_singleton, ha01, ha02, ha12, not_false_eq_true, and_self]
      omega
    have hsum_split : ∑ s ∈ S, ((G.neighborFinset s ∩ R).card + (G.neighborFinset s ∩ A).card) = 3 * S.card := by
      have hpt : ∀ s ∈ S, (G.neighborFinset s ∩ R).card + (G.neighborFinset s ∩ A).card = 3 := by
        intro s hs
        have hsR : s ∈ R := hSR hs
        have hdisj : Disjoint (G.neighborFinset s ∩ R) (G.neighborFinset s ∩ A) := by
          rw [Finset.disjoint_left]
          intro x hxR hxA
          have hx1 := (Finset.mem_inter.mp hxR).2
          have hx2 := (Finset.mem_inter.mp hxA).2
          have hxk := hR_not_K x hx1
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx2
          rcases hx2 with rfl | rfl | rfl
          · exact hxk.2.2.2.1 rfl
          · exact hxk.2.2.2.2.1 rfl
          · exact hxk.2.2.2.2.2 rfl
        rw [← Finset.card_union_of_disjoint hdisj]
        have heq : (G.neighborFinset s ∩ R) ∪ (G.neighborFinset s ∩ A) = G.neighborFinset s := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h
            by_cases hxR : x ∈ R
            · exact Or.inl ⟨h, hxR⟩
            · right; refine ⟨h, ?_⟩
              simp only [R, K, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not,
                Finset.mem_insert, Finset.mem_singleton] at hxR
              have hnt := hR_not_T s hsR
              simp only [A, Finset.mem_insert, Finset.mem_singleton]
              rcases hxR with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd h.symm hnt.1
              · exact absurd h.symm hnt.2.1
              · exact absurd h.symm hnt.2.2
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
        rw [heq, card_neighborFinset_eq_degree, hreg s]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.sum_add_distrib, hsum_SA] at hsum_split
    have hS_le4 : S.card ≤ 4 := by omega
    let U : Finset V := R \ S
    have hUcard_eq : U.card = 6 - S.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSR, hRcard]
    have hU_nb : ∀ u ∈ U, (G.neighborFinset u ∩ U).card + (G.neighborFinset u ∩ S).card = 3 := by
      intro u hu
      have huR : u ∈ R := (Finset.mem_sdiff.mp hu).1
      have hunS : u ∉ S := (Finset.mem_sdiff.mp hu).2
      have hnt := hR_not_T u huR
      have hna : ¬ G.Adj a0 u ∧ ¬ G.Adj a1 u ∧ ¬ G.Adj a2 u := by
        simp only [S, Finset.mem_filter, huR, true_and, not_or] at hunS
        exact hunS
      have hdisj : Disjoint (G.neighborFinset u ∩ U) (G.neighborFinset u ∩ S) := by
        rw [Finset.disjoint_left]
        intro x hxU hxS
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hxU).2).2 (Finset.mem_inter.mp hxS).2
      rw [← Finset.card_union_of_disjoint hdisj]
      have heq : (G.neighborFinset u ∩ U) ∪ (G.neighborFinset u ∩ S) = G.neighborFinset u := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          have hxR : x ∈ R := by
            by_contra hxK
            simp only [R, K, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not,
              Finset.mem_insert, Finset.mem_singleton] at hxK
            rcases hxK with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hnt.1 h.symm
            · exact hnt.2.1 h.symm
            · exact hnt.2.2 h.symm
            · exact hna.1 h.symm
            · exact hna.2.1 h.symm
            · exact hna.2.2 h.symm
          by_cases hxS : x ∈ S
          · exact Or.inr ⟨h, hxS⟩
          · exact Or.inl ⟨h, Finset.mem_sdiff.mpr ⟨hxR, hxS⟩⟩
      rw [heq, card_neighborFinset_eq_degree, hreg u]
    have hU_sub : ∀ u ∈ U, G.neighborFinset u ∩ U ⊆ U.erase u := by
      intro u _ x hx
      rw [Finset.mem_inter, mem_neighborFinset] at hx
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hx.1).symm, hx.2⟩
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    have hu0_1 : (G.neighborFinset u0 ∩ U).card ≤ U.card - 1 := by
      calc (G.neighborFinset u0 ∩ U).card ≤ (U.erase u0).card := Finset.card_le_card (hU_sub u0 hu0)
        _ = U.card - 1 := Finset.card_erase_of_mem hu0
    have hu0_2 : (G.neighborFinset u0 ∩ S).card ≤ 1 := hwS_le u0 (Finset.mem_sdiff.mp hu0).1
    have hu0_sum := hU_nb u0 hu0
    have hScard : S.card = 3 := by omega
    have hUcard : U.card = 3 := by omega
    have hU_clique : ∀ u ∈ U, ∀ u' ∈ U, u ≠ u' → G.Adj u u' := by
      intro u hu u' hu' hne
      have h1 : (G.neighborFinset u ∩ U).card ≤ 2 := by
        calc (G.neighborFinset u ∩ U).card ≤ (U.erase u).card := Finset.card_le_card (hU_sub u hu)
          _ = 2 := by rw [Finset.card_erase_of_mem hu, hUcard]
      have h2 : (G.neighborFinset u ∩ S).card ≤ 1 := hwS_le u (Finset.mem_sdiff.mp hu).1
      have h3 := hU_nb u hu
      have heq : G.neighborFinset u ∩ U = U.erase u :=
        Finset.eq_of_subset_of_card_le (hU_sub u hu) (by rw [Finset.card_erase_of_mem hu, hUcard]; omega)
      have hmem : u' ∈ G.neighborFinset u ∩ U := by
        rw [heq]; exact Finset.mem_erase.mpr ⟨hne.symm, hu'⟩
      exact (mem_neighborFinset G u u').mp (Finset.mem_inter.mp hmem).1
    have hU_has_S : ∀ u ∈ U, ∃ s ∈ S, G.Adj u s := by
      intro u hu
      have h1 : (G.neighborFinset u ∩ U).card ≤ 2 := by
        calc (G.neighborFinset u ∩ U).card ≤ (U.erase u).card := Finset.card_le_card (hU_sub u hu)
          _ = 2 := by rw [Finset.card_erase_of_mem hu, hUcard]
      have h3 := hU_nb u hu
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u ∩ S).card)
      rw [Finset.mem_inter, mem_neighborFinset] at hs
      exact ⟨s, hs.2, hs.1⟩
    obtain ⟨u1, u2, u3, hu12, hu13, hu23, hUeq⟩ := Finset.card_eq_three.mp hUcard
    have hu1 : u1 ∈ U := by rw [hUeq]; simp
    have hu2 : u2 ∈ U := by rw [hUeq]; simp
    have hu3 : u3 ∈ U := by rw [hUeq]; simp
    obtain ⟨s1, hs1S, hus1⟩ := hU_has_S u1 hu1
    obtain ⟨s2, hs2S, hus2⟩ := hU_has_S u2 hu2
    obtain ⟨s3, hs3S, hus3⟩ := hU_has_S u3 hu3
    have hno_shared : ∀ {ua ub uc s : V}, ua ∈ U → ub ∈ U → uc ∈ U → s ∈ S →
        ua ≠ ub → ua ≠ uc → ub ≠ uc → G.Adj ua s → G.Adj ub s → False := by
      intro ua ub uc s hua hub huc hsS hab hac hbc h1 h2
      have hucS : s ≠ uc := fun h => (Finset.mem_sdiff.mp huc).2 (h ▸ hsS)
      rcases hc4 s ua uc ub h1.symm (hU_clique ua hua uc huc hac)
        (hU_clique uc huc ub hub hbc.symm) h2 with h | h
      · exact hucS h
      · exact hab h
    have hs12 : s1 ≠ s2 := fun h => hno_shared hu1 hu2 hu3 hs1S hu12 hu13 hu23 hus1 (h ▸ hus2)
    have hs13 : s1 ≠ s3 := fun h => hno_shared hu1 hu3 hu2 hs1S hu13 hu12 hu23.symm hus1 (h ▸ hus3)
    have hs23 : s2 ≠ s3 := fun h => hno_shared hu2 hu3 hu1 hs2S hu23 hu12.symm hu13.symm hus2 (h ▸ hus3)
    have hSeq : S = {s1, s2, s3} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · rw [hScard, Finset.card_insert_of_notMem (by simp [hs12, hs13]),
          Finset.card_insert_of_notMem (by simp [hs23]), Finset.card_singleton]
    have hS_has_U : ∀ s ∈ S, ∃ u ∈ U, G.Adj u s := by
      intro s hs
      rw [hSeq] at hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact ⟨u1, hu1, hus1⟩
      · exact ⟨u2, hu2, hus2⟩
      · exact ⟨u3, hu3, hus3⟩
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a0 ∩ S).card)
    have hy_pos : 0 < ((G.neighborFinset a1 ∩ S).erase x).card := by
      by_cases hxm : x ∈ G.neighborFinset a1 ∩ S
      · rw [Finset.card_erase_of_mem hxm, hcard_a1S]; omega
      · rw [Finset.erase_eq_of_notMem hxm, hcard_a1S]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hy_pos
    rw [Finset.mem_erase] at hy
    have hxy : x ≠ y := hy.1.symm
    rw [Finset.mem_inter, mem_neighborFinset] at hx
    have hy' := Finset.mem_inter.mp hy.2
    have ha1y : G.Adj a1 y := (mem_neighborFinset G a1 y).mp hy'.1
    have hxS : x ∈ S := hx.2
    have hyS : y ∈ S := hy'.2
    obtain ⟨ux, huxU, huxx⟩ := hS_has_U x hxS
    obtain ⟨uy, huyU, huyy⟩ := hS_has_U y hyS
    have huxy : ux ≠ uy := by
      intro h; subst h
      exact hL2 ⟨ux, (Finset.mem_sdiff.mp huxU).1, x, hxS, y, hyS, hxy, huxx, huyy⟩
    have huxuy : G.Adj ux uy := hU_clique ux huxU uy huyU huxy
    have hxk := hR_not_K x (hSR hxS)
    have hyk := hR_not_K y (hSR hyS)
    have huxk := hR_not_K ux (Finset.mem_sdiff.mp huxU).1
    have huyk := hR_not_K uy (Finset.mem_sdiff.mp huyU).1
    have hux_notS : ux ∉ S := (Finset.mem_sdiff.mp huxU).2
    have huy_notS : uy ∉ S := (Finset.mem_sdiff.mp huyU).2
    have hxux : x ≠ ux := fun h => hux_notS (h ▸ hxS)
    have hxuy : x ≠ uy := fun h => huy_notS (h ▸ hxS)
    have hyux : y ≠ ux := fun h => hux_notS (h ▸ hyS)
    have hyuy : y ≠ uy := fun h => huy_notS (h ▸ hyS)
    apply mkC8 a0 x ux uy y a1 t1 t0
    · simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
        and_true, List.nodup_nil]
      refine ⟨⟨hxux, hxuy, hxy, hxk.2.2.2.2.1, hxk.2.1, hxk.1, hxk.2.2.2.1⟩,
        ⟨huxy, hyux.symm, huxk.2.2.2.2.1, huxk.2.1, huxk.1, huxk.2.2.2.1⟩,
        ⟨hyuy.symm, huyk.2.2.2.2.1, huyk.2.1, huyk.1, huyk.2.2.2.1⟩,
        ⟨hyk.2.2.2.2.1, hyk.2.1, hyk.1, hyk.2.2.2.1⟩,
        ⟨ha1t1, ha1t0, ha01.symm⟩,
        ⟨h01.symm, ha0t1.symm⟩, ha0t0.symm⟩
    · exact hx.1
    · exact huxx.symm
    · exact huxuy
    · exact huyy
    · exact ha1y.symm
    · exact hta1.symm
    · exact ht01.symm
    · exact hta0
