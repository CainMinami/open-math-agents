import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R5_H1_R1
import Mathlib

open SimpleGraph Finset
open OMA.S_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs

section Helpers

private def cutCount {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  ∑ u ∈ U, ∑ v ∈ Finset.univ \ U, if G.Adj u v then 1 else 0

private lemma cutCount_sdiff {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    cutCount G (Finset.univ \ U) = cutCount G U := by
  unfold cutCount
  have hs : Finset.univ \ (Finset.univ \ U) = U := by ext x; simp
  rw [hs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp [G.adj_comm]

private lemma walk_crosses_cut {V : Type} [DecidableEq V]
    {G : SimpleGraph V} (U : Finset V) {a b : V} (p : G.Walk a b)
    (ha : a ∈ U) (hb : b ∉ U) :
    ∃ u ∈ U, ∃ v ∉ U, G.Adj u v := by
  induction p with
  | nil => exact absurd ha hb
  | @cons a x b hadj p' ih =>
    by_cases hx : x ∈ U
    · exact ih hx hb
    · exact ⟨a, ha, x, hx, hadj⟩

private lemma cutCount_pos {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (U : Finset V) (hU : U.Nonempty) (hUc : (Finset.univ \ U).Nonempty) :
    1 ≤ cutCount G U := by
  obtain ⟨a, ha⟩ := hU
  obtain ⟨b, hb⟩ := hUc
  have hbn : b ∉ U := (Finset.mem_sdiff.mp hb).2
  obtain ⟨p⟩ := hconn.preconnected a b
  obtain ⟨u, hu, v, hv, hadj⟩ := walk_crosses_cut U p ha hbn
  have hv' : v ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
  have hle1 : (if G.Adj u v then 1 else 0) ≤
      ∑ w ∈ Finset.univ \ U, if G.Adj u w then 1 else 0 :=
    Finset.single_le_sum (f := fun w => if G.Adj u w then 1 else 0)
      (fun _ _ => Nat.zero_le _) hv'
  have hle2 : (∑ w ∈ Finset.univ \ U, if G.Adj u w then 1 else 0) ≤ cutCount G U :=
    Finset.single_le_sum (f := fun x => ∑ w ∈ Finset.univ \ U, if G.Adj x w then 1 else 0)
      (fun _ _ => Nat.zero_le _) hu
  rw [if_pos hadj] at hle1
  exact hle1.trans hle2

private lemma sum_adj_eq_degree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (∑ v : V, if G.Adj u v then 1 else 0) = G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  have hfn : G.neighborFinset u = Finset.univ.filter (G.Adj u) := by ext v; simp
  rw [hfn, Finset.card_filter]

private lemma handshaking_subset {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v = 3)
    (U : Finset V) :
    3 * U.card = (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0) + cutCount G U := by
  unfold cutCount
  rw [← Finset.sum_add_distrib]
  have hsum : ∀ u ∈ U,
      (∑ v ∈ U, if G.Adj u v then 1 else 0) +
        (∑ v ∈ Finset.univ \ U, if G.Adj u v then 1 else 0) = 3 := by
    intro u _
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ U), sum_adj_eq_degree, hdeg u]
  calc
    3 * U.card = ∑ _u ∈ U, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ u ∈ U, ((∑ v ∈ U, if G.Adj u v then 1 else 0) +
          ∑ v ∈ Finset.univ \ U, if G.Adj u v then 1 else 0) :=
        Finset.sum_congr rfl (fun u hu => (hsum u hu).symm)

private lemma internal_even {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    Even (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0) := by
  let H := G.induce (U : Set V)
  have hhand := H.sum_degrees_eq_twice_card_edges
  have heq : (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0) = ∑ x : (U : Set V), H.degree x := by
    rw [← Finset.sum_coe_sort U]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← H.card_neighborFinset_eq_degree]
    have hx : H.neighborFinset x = (Finset.univ.filter fun y : (U : Set V) => G.Adj x.1 y.1) := by
      ext y; simp [H]
    rw [hx, Finset.card_filter]
    exact (Finset.sum_coe_sort U (fun y => if G.Adj x.1 y then 1 else 0)).symm
  rw [heq, hhand]
  exact ⟨#H.edgeFinset, by ring⟩

private lemma internal_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0) ≤ U.card * (U.card - 1) := by
  have hrow : ∀ u ∈ U, (∑ v ∈ U, if G.Adj u v then 1 else 0) ≤ U.card - 1 := by
    intro u hu
    have h0 : (if G.Adj u u then 1 else 0) = 0 := if_neg (G.loopless.irrefl u)
    have hsp := Finset.add_sum_erase U (fun v => if G.Adj u v then 1 else 0) hu
    rw [h0, zero_add] at hsp
    rw [← hsp]
    calc
      (∑ v ∈ U.erase u, if G.Adj u v then 1 else 0) ≤ ∑ _v ∈ U.erase u, 1 :=
        Finset.sum_le_sum fun v _ => by split_ifs <;> omega
      _ = (U.erase u).card := by simp
      _ = U.card - 1 := Finset.card_erase_of_mem hu
  calc
    (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0) ≤ ∑ _u ∈ U, (U.card - 1) :=
      Finset.sum_le_sum hrow
    _ = U.card * (U.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

private lemma cutCount_ge_two_le_four {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : ∀ v : V, G.degree v = 3) (hcard : Fintype.card V = 10)
    (U : Finset V) (h1 : 1 ≤ U.card) (h4 : U.card ≤ 4) :
    2 ≤ cutCount G U := by
  have hUc : (Finset.univ \ U).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hcard]
    omega
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have hpos := cutCount_pos G hconn U hU hUc
  have hhs := handshaking_subset G hdeg U
  have hle := internal_le G U
  have hev := internal_even G U
  rcases hev with ⟨m, hm⟩
  have hsz : U.card = 1 ∨ U.card = 2 ∨ U.card = 3 ∨ U.card = 4 := by omega
  rcases hsz with hc | hc | hc | hc <;> rw [hc] at hhs hle <;> omega

private lemma cutCount_eq_one_unique {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (h1 : cutCount G U = 1) :
    ∃ x ∈ U, ∃ y ∈ Finset.univ \ U, G.Adj x y ∧
      ∀ u ∈ U, ∀ v ∈ Finset.univ \ U, G.Adj u v → u = x ∧ v = y := by
  unfold cutCount at h1
  have hsum_card : (∑ u ∈ U, ∑ v ∈ Finset.univ \ U, if G.Adj u v then 1 else 0) =
      ((U ×ˢ (Finset.univ \ U)).filter (fun p => G.Adj p.1 p.2)).card := by
    rw [Finset.card_filter, Finset.sum_product]
  rw [hsum_card, Finset.card_eq_one] at h1
  obtain ⟨⟨x, y⟩, hxy⟩ := h1
  have hmem0 : (x, y) ∈ (U ×ˢ (Finset.univ \ U)).filter (fun p => G.Adj p.1 p.2) := by
    rw [hxy]; exact Finset.mem_singleton_self (x, y)
  simp only [Finset.mem_filter, Finset.mem_product] at hmem0
  refine ⟨x, hmem0.1.1, y, hmem0.1.2, hmem0.2, fun u hu v hv huv => ?_⟩
  have hmem : (u, v) ∈ (U ×ˢ (Finset.univ \ U)).filter (fun p => G.Adj p.1 p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩
  rw [hxy, Finset.mem_singleton] at hmem
  exact Prod.ext_iff.mp hmem

private lemma cutCount_map {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : G ≃g G) (U : Finset V) :
    cutCount G (U.map φ.toEquiv.toEmbedding) = cutCount G U := by
  unfold cutCount
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hs : Finset.univ \ U.map φ.toEquiv.toEmbedding =
      (Finset.univ \ U).map φ.toEquiv.toEmbedding := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, RelIso.coe_fn_toEquiv,
      Equiv.coe_toEmbedding, true_and]
    constructor
    · intro hv
      refine ⟨φ.symm v, ?_, φ.apply_symm_apply v⟩
      intro hmem
      exact hv ⟨φ.symm v, hmem, φ.apply_symm_apply v⟩
    · rintro ⟨w, hw, rfl⟩ ⟨w', hw', heq⟩
      exact hw (φ.injective heq ▸ hw')
  rw [hs, Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [φ.map_rel_iff]

private lemma cutCount_ge_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hvt : IsVertexTransitive G) (hdeg : ∀ v : V, G.degree v = 3)
    (hcard : Fintype.card V = 10)
    (U : Finset V) (hU : U.Nonempty) (hUc : (Finset.univ \ U).Nonempty) :
    2 ≤ cutCount G U := by
  have hUcard : 1 ≤ U.card ∧ U.card ≤ 9 := by
    have hp1 : 1 ≤ U.card := Finset.card_pos.mpr hU
    have hp2 : 1 ≤ (Finset.univ \ U).card := Finset.card_pos.mpr hUc
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hcard] at hp2
    omega
  by_cases h4 : U.card ≤ 4
  · exact cutCount_ge_two_le_four G hconn hdeg hcard U hUcard.1 h4
  · by_cases h6 : 6 ≤ U.card
    · have hc := cutCount_sdiff G U
      have hsc : (Finset.univ \ U).card ≤ 4 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hcard]; omega
      have hs1 : 1 ≤ (Finset.univ \ U).card := Finset.card_pos.mpr hUc
      rw [← hc]
      exact cutCount_ge_two_le_four G hconn hdeg hcard (Finset.univ \ U) hs1 hsc
    · have h5 : U.card = 5 := by omega
      have hpos := cutCount_pos G hconn U hU hUc
      by_contra! hlt
      have hcut1 : cutCount G U = 1 := by omega
      obtain ⟨x, hxU, y, hyUc, hxy, huniq⟩ := cutCount_eq_one_unique G U hcut1
      have hyU : y ∉ U := (Finset.mem_sdiff.mp hyUc).2
      have her : (U.erase x).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hxU, h5]; omega
      obtain ⟨z, hz⟩ := her
      have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
      have hzU : z ∈ U := (Finset.mem_erase.mp hz).2
      obtain ⟨φ, hφ⟩ := hvt x z
      let U' := U.map φ.toEquiv.toEmbedding
      have hcut' : cutCount G U' = 1 := (cutCount_map G φ U).trans hcut1
      obtain ⟨x', hx'U', y', hy'Uc', hx'y', huniq'⟩ := cutCount_eq_one_unique G U' hcut'
      have hx'eq : x' = z := by
        have hzU' : z ∈ U' := Finset.mem_map.mpr ⟨x, hxU, hφ⟩
        have hφyU' : φ y ∈ Finset.univ \ U' := by
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, ?_⟩
          intro hm
          obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp hm
          exact hyU (φ.injective heq ▸ hw)
        have hadj' : G.Adj z (φ y) := hφ ▸ φ.map_rel_iff.mpr hxy
        exact (huniq' z hzU' (φ y) hφyU' hadj').1.symm
      subst x'
      have hy'eq : y' = φ y := by
        have hzU' : z ∈ U' := Finset.mem_map.mpr ⟨x, hxU, hφ⟩
        have hφyU' : φ y ∈ Finset.univ \ U' := by
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ _, ?_⟩
          intro hm
          obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp hm
          exact hyU (φ.injective heq ▸ hw)
        have hadj' : G.Adj z (φ y) := hφ ▸ φ.map_rel_iff.mpr hxy
        exact (huniq' z hzU' (φ y) hφyU' hadj').2.symm
      subst y'
      have hφy_in_U : φ y ∈ U := by
        by_contra hnot
        have h1 := huniq z hzU (φ y) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩) hx'y'
        exact hzx h1.1
      have hxy_same : (x ∈ U' ∧ y ∈ U') ∨ (x ∉ U' ∧ y ∉ U') := by
        by_cases hx' : x ∈ U'
        · by_cases hy' : y ∈ U'
          · exact Or.inl ⟨hx', hy'⟩
          · have hq := huniq' x hx' y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy'⟩) hxy
            exact absurd hq.1.symm hzx
        · by_cases hy' : y ∈ U'
          · have hq := huniq' y hy' x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx'⟩) hxy.symm
            exact absurd (hq.1.symm ▸ hzU) hyU
          · exact Or.inr ⟨hx', hy'⟩
      let W : Finset V := if x ∈ U' then Finset.univ \ U' else U'
      have hWcard : W.card = 5 := by
        dsimp only [W]
        split_ifs
        · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, Finset.card_map, h5]
        · rw [Finset.card_map, h5]
      have hxW : x ∉ W := by dsimp only [W]; split_ifs with h <;> simp [h]
      have hyW : y ∉ W := by
        dsimp only [W]
        rcases hxy_same with ⟨_, hy1⟩ | ⟨_, hy0⟩
        · split_ifs <;> simp [hy1]
        · split_ifs <;> simp [hy0]
      have hWcross : ∀ u ∈ W, ∀ v ∈ Finset.univ \ W, G.Adj u v → u ∈ U ∧ v ∈ U := by
        intro u hu v hv huv
        dsimp only [W] at hu hv
        split_ifs at hu hv
        · have hvU' : v ∈ U' := by
            have := Finset.mem_sdiff.mp hv
            simpa using this.2
          have hu' : u ∈ Finset.univ \ U' := hu
          have hq := huniq' v hvU' u hu' huv.symm
          exact ⟨hq.2.symm ▸ hφy_in_U, hq.1.symm ▸ hzU⟩
        · have hq := huniq' u hu v hv huv
          exact ⟨hq.1.symm ▸ hzU, hq.2.symm ▸ hφy_in_U⟩
      let K := W ∩ (Finset.univ \ U)
      have hK_cut : cutCount G K = 0 := by
        unfold cutCount
        refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
        have huW : u ∈ W := (Finset.mem_inter.mp hu).1
        have huUc : u ∈ Finset.univ \ U := (Finset.mem_inter.mp hu).2
        have hvnotK : v ∉ K := (Finset.mem_sdiff.mp hv).2
        by_contra hne
        have hadj : G.Adj u v := by by_contra h; simp [h] at hne
        by_cases hvW : v ∈ W
        · have hvU : v ∈ U := by
            by_contra hvUc
            exact hvnotK (Finset.mem_inter.mpr ⟨hvW, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvUc⟩⟩)
          have hq := huniq v hvU u huUc hadj.symm
          exact hyW (hq.2.symm ▸ huW)
        · have hvWc : v ∈ Finset.univ \ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvW⟩
          have hc := hWcross u huW v hvWc hadj
          exact (Finset.mem_sdiff.mp huUc).2 hc.1
      have hKc : (Finset.univ \ K).Nonempty :=
        ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxK => hxW (Finset.mem_inter.mp hxK).1⟩⟩
      have hKempty : K = ∅ := by
        by_contra hne
        have := cutCount_pos G hconn K (Finset.nonempty_iff_ne_empty.mpr hne) hKc
        omega
      have hWsub : W ⊆ U.erase x := by
        intro w hw
        have hwU : w ∈ U := by
          by_contra hwUc
          have hwK : w ∈ K := Finset.mem_inter.mpr ⟨hw, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwUc⟩⟩
          rw [hKempty] at hwK
          simp at hwK
        exact Finset.mem_erase.mpr ⟨fun hwx => hxW (hwx ▸ hw), hwU⟩
      have hle := Finset.card_le_card hWsub
      rw [hWcard, Finset.card_erase_of_mem hxU, h5] at hle
      omega

private lemma two_connected_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hvt : IsVertexTransitive G) (hdeg : ∀ v : V, G.degree v = 3)
    (hcard : Fintype.card V = 10)
    (x : V) (S : Finset V) (hxS : x ∉ S) (hS : S.Nonempty)
    (hT : (Finset.univ \ insert x S).Nonempty) :
    ∃ u ∈ S, ∃ v ∈ Finset.univ \ insert x S, G.Adj u v := by
  let T := Finset.univ \ insert x S
  by_contra! hnone
  have hcS : cutCount G S ≤ ∑ u ∈ S, if G.Adj x u then 1 else 0 := by
    unfold cutCount
    refine le_of_eq ?_
    calc
      (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, if G.Adj u v then 1 else 0)
        = ∑ u ∈ S, ((if G.Adj u x then 1 else 0) +
            ∑ v ∈ T, if G.Adj u v then 1 else 0) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hsp : Finset.univ \ S = insert x T := by
            ext v
            simp only [T, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and]
            rcases eq_or_ne v x with rfl | hvx
            · simp [hxS]
            · simp [hvx]
          have hxT : x ∉ T := by simp [T]
          rw [hsp, Finset.sum_insert hxT]
      _ = ∑ u ∈ S, if G.Adj x u then 1 else 0 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have h0 : (∑ v ∈ T, if G.Adj u v then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun v hv => if_neg (hnone u hu v hv)
          rw [h0, add_zero]; simp only [G.adj_comm]
  have hcT : cutCount G T ≤ ∑ v ∈ T, if G.Adj x v then 1 else 0 := by
    unfold cutCount
    refine le_of_eq ?_
    calc
      (∑ v ∈ T, ∑ u ∈ Finset.univ \ T, if G.Adj v u then 1 else 0)
        = ∑ v ∈ T, ((if G.Adj v x then 1 else 0) +
            ∑ u ∈ S, if G.Adj v u then 1 else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          have hsp : Finset.univ \ T = insert x S := by
            ext u
            simp only [T, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and]
            tauto
          rw [hsp, Finset.sum_insert hxS]
      _ = ∑ v ∈ T, if G.Adj x v then 1 else 0 := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have h0 : (∑ u ∈ S, if G.Adj v u then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun u hu => if_neg (fun hadj => hnone u hu v hv hadj.symm)
          rw [h0, add_zero]; simp only [G.adj_comm]
  have hSc : (Finset.univ \ S).Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxS⟩⟩
  have hTc : (Finset.univ \ T).Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [T]⟩⟩
  have h2S := cutCount_ge_two G hconn hvt hdeg hcard S hS hSc
  have h2T := cutCount_ge_two G hconn hvt hdeg hcard T hT hTc
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun u hu huT => by simp [T, hu] at huT
  have hsum : (∑ u ∈ S, if G.Adj x u then 1 else 0) + (∑ v ∈ T, if G.Adj x v then 1 else 0) ≤
      ∑ u : V, if G.Adj x u then 1 else 0 := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [sum_adj_eq_degree, hdeg x] at hsum
  omega

private lemma exists_avoiding_list {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hvt : IsVertexTransitive G) (hdeg : ∀ v : V, G.degree v = 3)
    (hcard : Fintype.card V = 10)
    (x a b : V) (hax : a ≠ x) (hbx : b ≠ x) :
    ∃ l : List V, l ≠ [] ∧ l.Nodup ∧ l.IsChain G.Adj ∧
      l.head? = some a ∧ l.getLast? = some b ∧ x ∉ l := by
  classical
  let S : Finset V := Finset.univ.filter fun u =>
    ∃ l : List V, l ≠ [] ∧ l.Nodup ∧ l.IsChain G.Adj ∧
      l.head? = some a ∧ l.getLast? = some u ∧ x ∉ l
  have haS : a ∈ S := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, [a], by simp, List.nodup_singleton a, List.IsChain.singleton a,
      rfl, rfl, by simp [hax.symm]⟩
  have hxS : x ∉ S := by
    intro hx
    obtain ⟨l, _, _, _, _, hlast, hnx⟩ := (Finset.mem_filter.mp hx).2
    exact hnx (List.mem_of_getLast? hlast)
  by_contra hno
  have hbT : b ∈ Finset.univ \ insert x S := by
    rw [Finset.mem_sdiff, Finset.mem_insert]
    refine ⟨Finset.mem_univ _, ?_⟩
    rintro (rfl | hbS)
    · exact hbx rfl
    · dsimp only [S] at hbS; exact hno (Finset.mem_filter.mp hbS).2
  obtain ⟨u, huS, v, hvT, huv⟩ := two_connected_cut G hconn hvt hdeg hcard x S hxS ⟨a, haS⟩ ⟨b, hbT⟩
  have hvx : v ≠ x := fun h => (Finset.mem_sdiff.mp hvT).2 (by simp [h])
  have hvS : v ∉ S := fun h => (Finset.mem_sdiff.mp hvT).2 (by simp [h])
  dsimp only [S] at huS
  obtain ⟨l, hne, hnodup, hchain, hhead, hlast, hnx⟩ := (Finset.mem_filter.mp huS).2
  have hvl : v ∉ l := by
    intro hmem
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hmem
    have hnodup1 : (l1 ++ [v]).Nodup :=
      hnodup.sublist ((List.Sublist.refl l1).append (List.cons_sublist_cons.mpr (List.nil_sublist l2)))
    have hchain1 : (l1 ++ [v]).IsChain G.Adj := by
      have h' := List.isChain_append.mp hchain
      rw [List.isChain_append]
      refine ⟨h'.1, List.IsChain.singleton v, fun z hz w hw => ?_⟩
      rw [List.head?_cons, Option.mem_def] at hw
      cases hw
      exact h'.2.2 z hz v (by simp)
    have hhead1 : (l1 ++ [v]).head? = some a := by
      cases l1 with
      | nil => simpa using hhead
      | cons z zs => simp at hhead ⊢; exact hhead
    have hnx1 : x ∉ l1 ++ [v] := fun hx1 => hnx (by
      rcases List.mem_append.mp hx1 with hx1 | hx1
      · exact List.mem_append_left _ hx1
      · simp at hx1; subst hx1; exact List.mem_append_right _ List.mem_cons_self)
    exact hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l1 ++ [v], by simp, hnodup1, hchain1,
      hhead1, by simp, hnx1⟩)
  have hchain' : (l ++ [v]).IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨hchain, List.IsChain.singleton v, fun z hz w hw => ?_⟩
    rw [hlast] at hz; cases hz; simp at hw; subst hw; exact huv
  have hhead' : (l ++ [v]).head? = some a := by
    cases l with
    | nil => exact absurd rfl hne
    | cons z zs => simpa using hhead
  refine hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l ++ [v], by simp,
    List.nodup_append.mpr ⟨hnodup, List.nodup_singleton v, fun z hz w hw hzw => by
      simp at hw; subst hw; exact hvl (hzw ▸ hz)⟩,
    hchain', hhead', by simp, fun hx' => by
      rcases List.mem_append.mp hx' with hx' | hx'
      · exact hnx hx'
      · simp at hx'; exact hvx hx'.symm⟩)

private lemma minimal_bridge_aux {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) (hdisj : Disjoint A B) (x : V) :
    ∀ n : ℕ, ∀ l : List V, l.length ≤ n → l ≠ [] → l.Nodup → l.IsChain G.Adj →
      (∃ a ∈ A, l.head? = some a) → (∃ b ∈ B, l.getLast? = some b) → x ∉ l →
      ∃ (a b : V) (mid : List V),
        a ∈ A ∧ b ∈ B ∧ (a :: mid ++ [b]).Nodup ∧ (a :: mid ++ [b]).IsChain G.Adj ∧
        ∀ z ∈ mid, z ∉ A ∧ z ∉ B ∧ z ≠ x := by
  intro n
  induction n with
  | zero =>
    intro l hl hne
    cases l with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hl
  | succ n ih =>
    intro l hl hne hnodup hchain ⟨a, haA, hhead⟩ ⟨b, hbB, hlast⟩ hnx
    cases l with
    | nil => exact absurd rfl hne
    | cons a0 rest =>
      have ha0 : a0 = a := by simpa using hhead
      have ha0A : a0 ∈ A := ha0 ▸ haA
      have hab : a0 ≠ b := fun h => (Finset.disjoint_left.mp hdisj) ha0A (h ▸ hbB)
      cases rest with
      | nil => simp at hlast; exact absurd hlast hab
      | cons r0 rs =>
        have hlast_eq : (r0 :: rs).getLast (by simp) = b := by
          rw [← Option.some.injEq, ← List.getLast?_eq_some_getLast]
          exact hlast
        let mid := (r0 :: rs).dropLast
        have hm_eq : r0 :: rs = mid ++ [b] := by
          have := List.dropLast_append_getLast (l := r0 :: rs) (by simp)
          rw [hlast_eq] at this; exact this.symm
        have hl_eq : a0 :: r0 :: rs = a0 :: mid ++ [b] := by rw [hm_eq]; rfl
        by_cases hmidA : ∃ z ∈ mid, z ∈ A
        · obtain ⟨z, hz_mem, hzA⟩ := hmidA
          obtain ⟨m1, m2, hm⟩ := List.append_of_mem hz_mem
          let l' := z :: m2 ++ [b]
          have hl'_sub : l'.Sublist (a0 :: mid ++ [b]) := by
            rw [hm, show a0 :: (m1 ++ z :: m2) ++ [b] = (a0 :: m1) ++ l' by simp [l', List.append_assoc]]
            exact List.sublist_append_right _ _
          have hlen' : l'.length ≤ n := by
            have : l'.length < (a0 :: r0 :: rs).length := by rw [hl_eq, hm]; simp [l']
            omega
          have hchain' : l'.IsChain G.Adj := by
            rw [hl_eq, hm] at hchain
            have : a0 :: (m1 ++ z :: m2) ++ [b] = (a0 :: m1) ++ l' := by simp [l', List.append_assoc]
            rw [this] at hchain; exact hchain.right_of_append
          have hnx' : x ∉ l' := fun hx => hnx (hl_eq ▸ hl'_sub.mem hx)
          exact ih l' hlen' (by simp [l']) (hnodup.sublist (hl_eq ▸ hl'_sub))
            hchain' ⟨z, hzA, rfl⟩ ⟨b, hbB, by
              rw [show l' = (z :: m2) ++ [b] from rfl, List.getLast?_append_of_ne_nil _ (by simp)]; rfl⟩ hnx'
        · by_cases hmidB : ∃ z ∈ mid, z ∈ B
          · obtain ⟨z, hz_mem, hzB⟩ := hmidB
            obtain ⟨m1, m2, hm⟩ := List.append_of_mem hz_mem
            let l' := a0 :: m1 ++ [z]
            have hs : a0 :: (m1 ++ z :: m2) ++ [b] = l' ++ (m2 ++ [b]) := by
              simp [l', List.append_assoc]
            have hl'_sub : l'.Sublist (a0 :: mid ++ [b]) := by
              rw [hm, hs]
              exact List.sublist_append_left _ _
            have hlen' : l'.length ≤ n := by
              have : l'.length < (a0 :: r0 :: rs).length := by
                rw [hl_eq, hm]
                simp only [l', List.length_cons, List.length_append, List.length_singleton]
                omega
              omega
            have hchain' : l'.IsChain G.Adj := by
              have h' := (hl_eq ▸ hchain)
              rw [hm, hs, List.isChain_append] at h'
              exact h'.1
            have hnx' : x ∉ l' := fun hx => hnx (hl_eq ▸ hl'_sub.mem hx)
            exact ih l' hlen' (by simp [l']) (hnodup.sublist (hl_eq ▸ hl'_sub))
              hchain' ⟨a0, ha0A, rfl⟩ ⟨z, hzB, by
                rw [show l' = (a0 :: m1) ++ [z] from rfl, List.getLast?_append_of_ne_nil _ (by simp)]; rfl⟩ hnx'
          · push Not at hmidA hmidB
            refine ⟨a0, b, mid, ha0A, hbB, hl_eq ▸ hnodup, hl_eq ▸ hchain, fun z hz => ?_⟩
            refine ⟨hmidA z hz, hmidB z hz, fun hzx => hnx (hl_eq ▸ ?_)⟩
            subst hzx; simp [hz]

private lemma exists_minimal_bridge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hvt : IsVertexTransitive G) (hdeg : ∀ v : V, G.degree v = 3)
    (hcard : Fintype.card V = 10)
    (A B : Finset V) (hdisj : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (x : V) (hxA : x ∉ A) (hxB : x ∉ B) :
    ∃ (a b : V) (mid : List V),
      a ∈ A ∧ b ∈ B ∧ (a :: mid ++ [b]).Nodup ∧ (a :: mid ++ [b]).IsChain G.Adj ∧
      ∀ z ∈ mid, z ∉ A ∧ z ∉ B ∧ z ≠ x := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  obtain ⟨l, hne, hnodup, hchain, hhead, hlast, hnx⟩ :=
    exists_avoiding_list G hconn hvt hdeg hcard x a₀ b₀
      (fun h => hxA (h ▸ ha₀)) (fun h => hxB (h ▸ hb₀))
  exact minimal_bridge_aux G A B hdisj x l.length l le_rfl hne hnodup hchain
    ⟨a₀, ha₀, hhead⟩ ⟨b₀, hb₀, hlast⟩ hnx

private lemma no_fourth_edge {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v = 3)
    (w : V) (s : Finset V) (hs : s.card = 3) (hwadj : ∀ u ∈ s, G.Adj w u)
    (z : V) (hwz : G.Adj w z) : z ∈ s := by
  have hsub : s ⊆ G.neighborFinset w := fun u hu => (mem_neighborFinset G _ _).mpr (hwadj u hu)
  have hcard_nf : (G.neighborFinset w).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg]
  have heq : s = G.neighborFinset w := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [heq]; exact (mem_neighborFinset G _ _).mpr hwz

end Helpers

section PathsAndCycles

private def SimplePath {V : Type} (G : SimpleGraph V) (l : List V) : Prop :=
  l ≠ [] ∧ l.Nodup ∧ l.IsChain G.Adj

private def SimpleCycle {V : Type} (G : SimpleGraph V) (c : List V) : Prop :=
  3 ≤ c.length ∧ c.Nodup ∧ c.IsChain G.Adj ∧ ∃ h : c ≠ [], G.Adj (c.getLast h) (c.head h)

private lemma isChain_append_iff {V : Type} {R : V → V → Prop} {l₁ l₂ : List V} :
    (l₁ ++ l₂).IsChain R ↔
      l₁.IsChain R ∧ l₂.IsChain R ∧ (∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, R a b) :=
  List.isChain_append

private lemma simplePath_reverse {V : Type} {G : SimpleGraph V} {l : List V}
    (hl : SimplePath G l) : SimplePath G l.reverse := by
  refine ⟨by simp [hl.1], List.nodup_reverse.mpr hl.2.1, ?_⟩
  exact List.isChain_reverse.mpr (hl.2.2.imp (fun _ _ h => h.symm))

private lemma simpleCycle_reverse {V : Type} {G : SimpleGraph V} {c : List V}
    (hc : SimpleCycle G c) : SimpleCycle G c.reverse := by
  rcases hc with ⟨hlen, hnodup, hchain, hne, hadj⟩
  refine ⟨by simpa using hlen, List.nodup_reverse.mpr hnodup,
    List.isChain_reverse.mpr (hchain.imp (fun _ _ h => h.symm)), by simp [hne], ?_⟩
  have h1 : c.reverse.getLast (by simp [hne]) = c.head hne := List.getLast_reverse (by simp [hne])
  have h2 : c.reverse.head (by simp [hne]) = c.getLast hne := List.head_reverse (by simp [hne])
  rw [h1, h2]; exact hadj.symm

private lemma simpleCycle_rotate_at {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {c : List V} (hc : SimpleCycle G c) (k : ℕ) (hk : k < c.length) :
    let c' := c.drop k ++ c.take k
    SimpleCycle G c' ∧ c'.length = c.length ∧ (∀ x, x ∈ c' ↔ x ∈ c) ∧
      (∃ h : c' ≠ [], c'.head h = (c)[k]'hk) := by
  rcases hc with ⟨hlen, hnodup, hchain, hne, hadj⟩
  let c' := c.drop k ++ c.take k
  have hsum : c.take k ++ c.drop k = c := List.take_append_drop k c
  have hdrop_ne : c.drop k ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hnd' : c'.Nodup := by
    have hperm : c'.Perm (c.take k ++ c.drop k) := List.perm_append_comm
    rw [hsum] at hperm
    exact (List.Perm.nodup_iff hperm).mpr hnodup
  have hch' : c'.IsChain G.Adj := by
    rw [isChain_append_iff]
    have hc_right : (c.drop k).IsChain G.Adj := by
      have := hchain; rw [← hsum] at this; exact this.right_of_append
    have hc_left : (c.take k).IsChain G.Adj := by
      have h' := hchain
      rw [← hsum, isChain_append_iff] at h'
      exact h'.1
    refine ⟨hc_right, hc_left, fun a ha b hb => ?_⟩
    cases htk : c.take k with
    | nil => rw [htk] at hb; simp at hb
    | cons x xs =>
      have hk0 : 0 < k := by
        by_contra h0
        have : k = 0 := by omega
        subst this; simp at htk
      have ha' : a = c.getLast hne := by
        have hl_eq : (c.drop k).getLast hdrop_ne = c.getLast hne := by
          have := List.getLast_append_of_right_ne_nil (c.take k) (c.drop k) hdrop_ne
          simpa [hsum] using this
        rw [List.getLast?_eq_some_getLast hdrop_ne, hl_eq] at ha
        cases ha; rfl
      have hb' : b = c.head hne := by
        have hhd_eq : x = c.head hne := by
          have hq := congrArg List.head? hsum
          rw [htk, List.cons_append, List.head?_cons, List.head?_eq_some_head hne] at hq
          exact Option.some_inj.mp hq
        rw [htk] at hb
        simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hb
        exact hb.symm.trans hhd_eq
      rw [ha', hb']; exact hadj
  have hne' : c' ≠ [] := by simp [c', hdrop_ne]
  have hadj' : G.Adj (c'.getLast hne') (c'.head hne') := by
    cases htk : c.take k with
    | nil =>
      have hk0 : k = 0 := by
        by_contra h0; have : 0 < (c.take k).length := by simp; omega
        rw [htk] at this; simp at this
      subst hk0
      simpa [c'] using hadj
    | cons x xs =>
      have htk_ne : c.take k ≠ [] := by rw [htk]; simp
      have h1 : c'.getLast hne' = (c.take k).getLast htk_ne :=
        List.getLast_append_of_right_ne_nil (c.drop k) (c.take k) htk_ne
      have h2 : c'.head hne' = (c.drop k).head hdrop_ne :=
        List.head_append_of_ne_nil hdrop_ne
      rw [h1, h2]
      have hch_sum := hchain
      rw [← hsum, isChain_append_iff] at hch_sum
      exact hch_sum.2.2 _ (List.getLast?_eq_some_getLast htk_ne) _ (List.head?_eq_some_head hdrop_ne)
  refine ⟨⟨by simp [c']; omega, hnd', hch', hne', hadj'⟩, by simp [c']; omega, fun x => ?_, hne', ?_⟩
  · have hperm : c'.Perm c := by simpa [hsum] using List.perm_append_comm (l₁ := c.drop k) (l₂ := c.take k)
    exact hperm.mem_iff
  · rw [List.head_append_of_ne_nil hdrop_ne, List.head_eq_getElem_zero hdrop_ne]
    simp

private lemma simpleCycle_rotate_head {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {c : List V} (hc : SimpleCycle G c) {u : V} (hu : u ∈ c) :
    ∃ rest : List V, SimpleCycle G (u :: rest) ∧ (u :: rest).length = c.length ∧
      ∀ x, x ∈ u :: rest ↔ x ∈ c := by
  have hk := List.idxOf_lt_length_of_mem hu
  obtain ⟨hc', hlen', hmem', hne', hhd'⟩ := simpleCycle_rotate_at hc (c.idxOf u) hk
  have hu_eq : (c.drop (c.idxOf u) ++ c.take (c.idxOf u)).head hne' = u := by
    rw [hhd', List.getElem_idxOf hk]
  cases hc_list : (c.drop (c.idxOf u) ++ c.take (c.idxOf u)) with
  | nil => exact absurd hc_list hne'
  | cons a rest =>
    have ha : a = u := by simpa [hc_list] using hu_eq
    subst ha
    exact ⟨rest, hc_list ▸ hc', hc_list ▸ hlen', fun x => hc_list ▸ hmem' x⟩

private lemma walk_of_simplePath_len10 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : Fintype.card V = 10)
    (l : List V) (hl : SimplePath G l) (hlen : l.length = 10) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  let p := Walk.ofSupport l hl.1 hl.2.2
  refine ⟨l.head hl.1, l.getLast hl.1, p, ?_⟩
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def, Walk.support_ofSupport]
    exact hl.2.1
  refine hp_path.isHamiltonian_of_mem fun w => ?_
  rw [Walk.support_ofSupport]
  have hsub : l.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hl.2.1, hlen, hcard]
  have hw : w ∈ l.toFinset := hsub ▸ Finset.mem_univ w
  exact List.mem_toFinset.mp hw

private lemma hamiltonian_of_cycle_ten_or_nine {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : Fintype.card V = 10) (c : List V) (hc : SimpleCycle G c)
    (h9 : c.length = 9 ∨ c.length = 10) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  rcases h9 with hlen9 | hlen10
  · have hUc : (Finset.univ \ c.toFinset).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, hcard, List.toFinset_card_of_nodup hc.2.1, hlen9]; omega
    have hU : c.toFinset.Nonempty := by
      rw [← Finset.card_pos, List.toFinset_card_of_nodup hc.2.1, hlen9]; omega
    obtain ⟨a₀, ha₀⟩ := hU
    obtain ⟨b₀, hb₀⟩ := hUc
    obtain ⟨w⟩ := hconn.preconnected a₀ b₀
    obtain ⟨u, huU, v, hvU, huv⟩ := walk_crosses_cut c.toFinset w ha₀ (Finset.mem_sdiff.mp hb₀).2
    have hu : u ∈ c := List.mem_toFinset.mp huU
    have hv : v ∉ c := fun h => hvU (List.mem_toFinset.mpr h)
    obtain ⟨rest, hc', hlen', hmem'⟩ := simpleCycle_rotate_head hc hu
    have hv' : v ∉ u :: rest := fun h => hv ((hmem' v).mp h)
    have hsp : SimplePath G (v :: u :: rest) :=
      ⟨by simp, List.nodup_cons.mpr ⟨hv', hc'.2.1⟩,
        List.IsChain.cons_of_ne_nil (by simp) hc'.2.2.1 huv.symm⟩
    exact walk_of_simplePath_len10 G hcard (v :: u :: rest) hsp (by simp only [List.length_cons] at hlen' ⊢; omega)
  · exact walk_of_simplePath_len10 G hcard c ⟨hc.2.2.2.1, hc.2.1, hc.2.2.1⟩ hlen10

private lemma exists_max_simplePath {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) :
    ∃ l : List V, SimplePath G l ∧ ∀ l' : List V, SimplePath G l' → l'.length ≤ l.length := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hex : ∃ l : List V, SimplePath G l ∧ l.length = 1 :=
    ⟨[v₀], ⟨by simp, List.nodup_singleton v₀, List.IsChain.singleton v₀⟩, rfl⟩
  have hbdd : ∀ k : ℕ, (∃ l : List V, SimplePath G l ∧ l.length = k) → k ≤ Fintype.card V := by
    rintro k ⟨l, hl, rfl⟩
    exact hl.2.1.length_le_card
  let P : ℕ → Prop := fun k => ∃ l : List V, SimplePath G l ∧ l.length = k
  classical
  let m := Nat.findGreatest P (Fintype.card V)
  have hm : P m := Nat.findGreatest_spec (P := P) (m := 1) (n := Fintype.card V)
    (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨v₀⟩)) hex
  obtain ⟨l, hl, hlen⟩ := hm
  refine ⟨l, hl, fun l' hl' => ?_⟩
  rw [hlen]
  exact Nat.le_findGreatest (hbdd l'.length ⟨l', hl', rfl⟩) ⟨l', hl', rfl⟩

private lemma max_simplePath_neighbors_mem {V : Type} {G : SimpleGraph V}
    {l : List V} (hmax : SimplePath G l ∧ ∀ l' : List V, SimplePath G l' → l'.length ≤ l.length) :
    (∀ w : V, G.Adj (l.head hmax.1.1) w → w ∈ l) ∧
    (∀ w : V, G.Adj (l.getLast hmax.1.1) w → w ∈ l) := by
  constructor
  · intro w hw
    by_contra hnw
    let l' := w :: l
    have hsp' : SimplePath G l' := ⟨by simp, List.nodup_cons.mpr ⟨hnw, hmax.1.2.1⟩,
      List.IsChain.cons_of_ne_nil hmax.1.1 hmax.1.2.2 hw.symm⟩
    have := hmax.2 l' hsp'
    simp [l'] at this
  · intro w hw
    by_contra hnw
    let l' := l ++ [w]
    have hchain' : l'.IsChain G.Adj := by
      rw [isChain_append_iff]
      refine ⟨hmax.1.2.2, List.IsChain.singleton w, fun a ha b hb => ?_⟩
      rw [List.getLast?_eq_some_getLast hmax.1.1] at ha
      cases ha; simp at hb; subst hb; exact hw
    have hnodup' : l'.Nodup :=
      List.nodup_append.mpr ⟨hmax.1.2.1, List.nodup_singleton w,
        fun _ ha b hb heq => by subst heq; rw [List.mem_singleton.mp hb] at ha; exact hnw ha⟩
    have hsp' : SimplePath G l' := ⟨by simp [l'], hnodup', hchain'⟩
    have := hmax.2 l' hsp'
    simp only [l', List.length_append, List.length_singleton] at this; omega

private lemma max_simplePath_no_cycle_of_lt10 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : Fintype.card V = 10)
    {l : List V} (hmax : SimplePath G l ∧ ∀ l' : List V, SimplePath G l' → l'.length ≤ l.length)
    (hlt : l.length < 10) :
    ¬ G.Adj (l.head hmax.1.1) (l.getLast hmax.1.1) := by
  intro hadj
  have hlt_card : l.toFinset.card < (Finset.univ : Finset V).card := by
    rw [List.toFinset_card_of_nodup hmax.1.2.1, Finset.card_univ, hcard]; omega
  obtain ⟨w0, hw0⟩ : ∃ w0 : V, w0 ∉ l := by
    have : (Finset.univ \ l.toFinset).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]; omega
    obtain ⟨w0, hw0⟩ := this
    exact ⟨w0, fun h => (Finset.mem_sdiff.mp hw0).2 (List.mem_toFinset.mpr h)⟩
  obtain ⟨p⟩ := hconn.preconnected (l.head hmax.1.1) w0
  obtain ⟨u, huU, v, hvU, huv⟩ := walk_crosses_cut l.toFinset p
    (List.mem_toFinset.mpr (List.head_mem hmax.1.1)) (fun h => hw0 (List.mem_toFinset.mp h))
  have hu : u ∈ l := List.mem_toFinset.mp huU
  have hv : v ∉ l := fun h => hvU (List.mem_toFinset.mpr h)
  cases l with
  | nil => exact absurd rfl hmax.1.1
  | cons a l1 =>
    cases l1 with
    | nil => simp at hadj
    | cons b l2 =>
      cases l2 with
      | nil =>
        have hmem : u = a ∨ u = b := by simpa using hu
        rcases hmem with rfl | rfl
        · have hv' : v ∉ [u, b] := hv
          have hsp' : SimplePath G [v, u, b] :=
            ⟨by simp, by simp [hv', hmax.1.2.1],
              List.IsChain.cons_of_ne_nil (by simp) hmax.1.2.2 huv.symm⟩
          have := hmax.2 [v, u, b] hsp'
          simp at this
        · have hv' : v ∉ [a, u] := hv
          have hsp' : SimplePath G [a, u, v] := by
            refine ⟨by simp, ?_, ?_⟩
            · have hab : a ≠ u := by simpa using hmax.1.2.1
              have hva : a ≠ v := fun h => hv' (by simp [h])
              have hvu : u ≠ v := fun h => hv' (by simp [h])
              simp [hab, hva, hvu]
            · exact List.IsChain.cons_of_ne_nil (by simp)
                (List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.singleton v) huv)
                (by simpa using hmax.1.2.2.rel)
          have := hmax.2 [a, u, v] hsp'
          simp at this
      | cons c l3 =>
        have hc : SimpleCycle G (a :: b :: c :: l3) :=
          ⟨by simp, hmax.1.2.1, hmax.1.2.2, by simp, hadj.symm⟩
        obtain ⟨rest, hc', hlen', hmem'⟩ := simpleCycle_rotate_head hc hu
        have hv' : v ∉ u :: rest := fun h => hv ((hmem' v).mp h)
        have hsp' : SimplePath G (v :: u :: rest) :=
          ⟨by simp, List.nodup_cons.mpr ⟨hv', hc'.2.1⟩,
            List.IsChain.cons_of_ne_nil (by simp) hc'.2.2.1 huv.symm⟩
        have := hmax.2 (v :: u :: rest) hsp'
        simp only [List.length_cons] at this hlen'
        omega

private lemma max_simplePath_no_cross {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : Fintype.card V = 10)
    {l : List V} (hmax : SimplePath G l ∧ ∀ l' : List V, SimplePath G l' → l'.length ≤ l.length)
    (hlt : l.length < 10) (i : ℕ) (hi : i + 1 < l.length) :
    ¬ (G.Adj (l.head hmax.1.1) (l[i + 1]'hi) ∧
       G.Adj (l.getLast hmax.1.1) (l[i]'(by omega))) := by
  rintro ⟨h1, h2⟩
  let l1 := l.take (i + 1)
  let l2 := l.drop (i + 1)
  have hl12 : l1 ++ l2 = l := List.take_append_drop (i + 1) l
  have hl1_ne : l1 ≠ [] := by
    intro heq
    have := congrArg List.length heq
    simp only [l1, List.length_take_of_le (show i + 1 ≤ l.length by omega), List.length_nil] at this
    omega
  have hl2_ne : l2 ≠ [] := by intro heq; have := congrArg List.length heq; simp [l2] at this; omega
  have hch1 : l1.IsChain G.Adj := by
    have h' := hmax.1.2.2
    rw [← hl12, isChain_append_iff] at h'
    exact h'.1
  have hch2 : l2.IsChain G.Adj := by have := hmax.1.2.2; rw [← hl12] at this; exact this.right_of_append
  have hnd1 : l1.Nodup := hmax.1.2.1.sublist (by rw [← hl12]; simp)
  have hnd2 : l2.Nodup := hmax.1.2.1.sublist (by rw [← hl12]; simp)
  have hl1_head : l1.head hl1_ne = l.head hmax.1.1 := by
    cases l with
    | nil => exact absurd rfl hmax.1.1
    | cons x xs => simp [l1]
  have hl1_last : l1.getLast hl1_ne = l[i]'(by omega) := by
    have hlen1 : l1.length = i + 1 := List.length_take_of_le (by omega)
    rw [List.getLast_eq_getElem hl1_ne]
    simp only [l1, List.getElem_take, hlen1, Nat.add_sub_cancel]
  have hl2_head : l2.head hl2_ne = l[i + 1]'hi := by
    rw [List.head_eq_getElem_zero hl2_ne]; simp [l2]
  have hl2_last : l2.getLast hl2_ne = l.getLast hmax.1.1 := by
    have h := List.getLast_append_of_right_ne_nil l1 l2 hl2_ne
    simpa [hl12] using h.symm
  let l' := l1.reverse ++ l2
  have hl'_ne : l' ≠ [] := by simp [l', hl1_ne]
  have hl'_nd : l'.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_reverse.mpr hnd1, hnd2, fun x hx1 y hy2 hxy => ?_⟩
    rw [List.mem_reverse] at hx1
    have hnd := hmax.1.2.1
    rw [← hl12, List.nodup_append] at hnd
    exact hnd.2.2 x hx1 y hy2 hxy
  have hl'_ch : l'.IsChain G.Adj := by
    rw [isChain_append_iff]
    refine ⟨List.isChain_reverse.mpr (hch1.imp (fun _ _ h => h.symm)), hch2, fun a ha b hb => ?_⟩
    rw [List.getLast?_eq_some_getLast (by simp [hl1_ne]), List.getLast_reverse (by simp [hl1_ne]), hl1_head] at ha
    rw [List.head?_eq_some_head hl2_ne, hl2_head] at hb
    cases ha; cases hb; exact h1
  have hl'_len : l'.length = l.length := by simp [l', l1, l2]; omega
  have hl'_max : SimplePath G l' ∧ ∀ l'' : List V, SimplePath G l'' → l''.length ≤ l'.length :=
    ⟨⟨hl'_ne, hl'_nd, hl'_ch⟩, fun l'' hl'' => hl'_len ▸ hmax.2 l'' hl''⟩
  have hl'_head : l'.head hl'_ne = l1.getLast hl1_ne := by
    rw [List.head_append_of_ne_nil (by simp [hl1_ne]), List.head_reverse (by simp [hl1_ne])]
  have hl'_last : l'.getLast hl'_ne = l2.getLast hl2_ne :=
    List.getLast_append_of_right_ne_nil l1.reverse l2 hl2_ne
  have hadj' : G.Adj (l'.head hl'_ne) (l'.getLast hl'_ne) := by
    rw [hl'_head, hl'_last, hl1_last, hl2_last]; exact h2.symm
  exact max_simplePath_no_cycle_of_lt10 G hconn hcard hl'_max (hl'_len ▸ hlt) hadj'

private lemma max_simplePath_len_ge_7 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : ∀ v : V, G.degree v = 3) (hcard : Fintype.card V = 10)
    {l : List V} (hmax : SimplePath G l ∧ ∀ l' : List V, SimplePath G l' → l'.length ≤ l.length)
    (hlt : l.length < 10) :
    7 ≤ l.length := by
  have hnmem := max_simplePath_neighbors_mem hmax
  have hnocyc := max_simplePath_no_cycle_of_lt10 G hconn hcard hmax hlt
  let n := l.length
  have hn2 : 2 ≤ n := by
    by_contra! hlt2
    cases l with
    | nil => exact absurd rfl hmax.1.1
    | cons a l' =>
      cases l' with
      | nil =>
        have hd := hdeg a
        rw [← G.card_neighborFinset_eq_degree] at hd
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a).card)
        have hwa : G.Adj a w := (mem_neighborFinset G a w).mp hw
        have hwm : w ∈ [a] := hnmem.1 w hwa
        simp at hwm; rw [hwm] at hwa; exact G.loopless.irrefl _ hwa
      | cons _ _ => simp [n] at hlt2
  let I := Finset.Ioo 0 (n - 1)
  let A := I.filter fun i => ∃ hi : i + 1 < n, G.Adj (l.head hmax.1.1) (l[i + 1]'hi)
  let B := I.filter fun i => ∃ hi : i < n, G.Adj (l.getLast hmax.1.1) (l[i]'hi)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro i hiA hiB
    obtain ⟨_, hi1, h1⟩ := Finset.mem_filter.mp hiA
    obtain ⟨_, hi0, h2⟩ := Finset.mem_filter.mp hiB
    exact max_simplePath_no_cross G hconn hcard hmax hlt i hi1 ⟨h1, h2⟩
  have hB_card : 3 ≤ B.card := by
    let f : V → ℕ := fun u => l.idxOf u
    have himg : (G.neighborFinset (l.getLast hmax.1.1)).image f ⊆ B := by
      intro i hi
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
      have hadj : G.Adj (l.getLast hmax.1.1) u := (mem_neighborFinset G _ _).mp hu
      have hum := hnmem.2 u hadj
      have hidx_lt : l.idxOf u < n := List.idxOf_lt_length_of_mem hum
      have hget : l[l.idxOf u]'hidx_lt = u := List.getElem_idxOf (List.idxOf_lt_length_of_mem hum)
      have hne_l : l ≠ [] := hmax.1.1
      have hidx_ne0 : l.idxOf u ≠ 0 := fun h0 => hnocyc (by
        have hget0 : l[0]'(by omega) = u := by convert hget; exact h0.symm
        exact ((List.head_eq_getElem_zero hne_l).trans hget0) ▸ hadj.symm)
      have hidx_ne_last : l.idxOf u ≠ n - 1 := fun hlast => G.loopless.irrefl u (by
        have hgetl : l[l.length - 1]'(by omega) = u := by
          convert hget; dsimp only [n] at hlast; exact hlast.symm
        exact ((List.getLast_eq_getElem hne_l).trans hgetl) ▸ hadj)
      dsimp only [f]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hidx_lt, ?_⟩
      simpa [hget] using hadj
    have hinj : Set.InjOn f (G.neighborFinset (l.getLast hmax.1.1)) := by
      intro u hu v hv heq
      have hum := hnmem.2 u ((mem_neighborFinset G _ _).mp hu)
      have hvm := hnmem.2 v ((mem_neighborFinset G _ _).mp hv)
      rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hum), ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hvm)]; congr 1
    have hcard_img : ((G.neighborFinset (l.getLast hmax.1.1)).image f).card = 3 := by
      rw [Finset.card_image_of_injOn hinj, G.card_neighborFinset_eq_degree, hdeg]
    exact hcard_img ▸ Finset.card_le_card himg
  have hA_card : 2 ≤ A.card := by
    let N0 := (G.neighborFinset (l.head hmax.1.1)).erase (l[1]'(by omega))
    have hN0_card : 2 ≤ N0.card := by
      have hle := Finset.pred_card_le_card_erase (s := G.neighborFinset (l.head hmax.1.1))
        (a := l[1]'(by omega))
      rw [G.card_neighborFinset_eq_degree, hdeg] at hle; exact hle
    let f : V → ℕ := fun w => l.idxOf w - 1
    have himg : N0.image f ⊆ A := by
      intro i hi
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hi
      have hne1 : w ≠ l[1]'(by omega) := (Finset.mem_erase.mp hw).1
      have hadj : G.Adj (l.head hmax.1.1) w := (mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hw).2
      have hwm := hnmem.1 w hadj
      have hidx_lt : l.idxOf w < n := List.idxOf_lt_length_of_mem hwm
      have hget : l[l.idxOf w]'hidx_lt = w := List.getElem_idxOf (List.idxOf_lt_length_of_mem hwm)
      have hne_l : l ≠ [] := hmax.1.1
      have hidx_ne0 : l.idxOf w ≠ 0 := fun h0 => G.loopless.irrefl w (by
        have hget0 : l[0]'(by omega) = w := by convert hget; exact h0.symm
        exact ((List.head_eq_getElem_zero hne_l).trans hget0) ▸ hadj)
      have hidx_ne1 : l.idxOf w ≠ 1 := fun h1 => hne1 (by rw [← hget]; congr 1)
      have hidx_ne_last : l.idxOf w ≠ n - 1 := fun hlast => hnocyc (by
        have hgetl : l[l.length - 1]'(by omega) = w := by
          convert hget; dsimp only [n] at hlast; exact hlast.symm
        exact ((List.getLast_eq_getElem hne_l).trans hgetl) ▸ hadj)
      dsimp only [f]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
      have hidx_eq : (l.idxOf w - 1) + 1 = l.idxOf w := by omega
      simpa [hidx_eq, hget] using hadj
    have hinj : Set.InjOn f N0 := by
      intro u hu v hv heq
      have hadju := (mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hu).2
      have hadjv := (mem_neighborFinset G _ _).mp (Finset.mem_erase.mp hv).2
      have hum := hnmem.1 u hadju
      have hvm := hnmem.1 v hadjv
      have hne_l : l ≠ [] := hmax.1.1
      have hu0 : l.idxOf u ≠ 0 := fun h0 => G.loopless.irrefl u (by
        have hgetu : l[l.idxOf u]'(List.idxOf_lt_length_of_mem hum) = u := List.getElem_idxOf (List.idxOf_lt_length_of_mem hum)
        have hget0 : l[0]'(by omega) = u := by convert hgetu; exact h0.symm
        exact ((List.head_eq_getElem_zero hne_l).trans hget0) ▸ hadju)
      have hv0 : l.idxOf v ≠ 0 := fun h0 => G.loopless.irrefl v (by
        have hgetv : l[l.idxOf v]'(List.idxOf_lt_length_of_mem hvm) = v := List.getElem_idxOf (List.idxOf_lt_length_of_mem hvm)
        have hget0 : l[0]'(by omega) = v := by convert hgetv; exact h0.symm
        exact ((List.head_eq_getElem_zero hne_l).trans hget0) ▸ hadjv)
      have hidx_eq : l.idxOf u = l.idxOf v := by simp only [f] at heq; omega
      rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hum), ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hvm)]; congr 1
    have hcard_img : (N0.image f).card = N0.card := Finset.card_image_of_injOn hinj
    exact (hN0_card.trans_eq hcard_img.symm).trans (Finset.card_le_card himg)
  have hsub : A ∪ B ⊆ I := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ioo] at hcard_le
  omega

private lemma cycle_of_take {V : Type} {G : SimpleGraph V}
    {l : List V} (hl : SimplePath G l) (r : ℕ) (hr2 : 2 ≤ r) (hr : r < l.length)
    (hadj : G.Adj (l.head hl.1) (l[r]'hr)) :
    SimpleCycle G (l.take (r + 1)) := by
  let c := l.take (r + 1)
  have hc_len : c.length = r + 1 := by simp [c]; omega
  have hc_ne : c ≠ [] := by intro h; rw [h] at hc_len; simp at hc_len
  refine ⟨by rw [show (l.take (r + 1)).length = r + 1 from hc_len]; omega, hl.2.1.sublist (List.take_sublist _ _), ?_, hc_ne, ?_⟩
  · have h' := hl.2.2
    rw [← List.take_append_drop (r + 1) l, isChain_append_iff] at h'
    exact h'.1
  rw [List.getLast_eq_getElem hc_ne, List.head_eq_getElem_zero hc_ne]
  simp only [c, List.getElem_take, hc_len, Nat.add_sub_cancel]
  rw [← List.head_eq_getElem_zero hl.1]
  exact hadj.symm

private lemma cycle_of_concat_bridge {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {p4 tail4 mid : List V}
    (hp4 : p4.length = 4 ∧ p4.Nodup ∧ p4.IsChain G.Adj)
    (htail : 2 ≤ tail4.length ∧ tail4.Nodup ∧ tail4.IsChain G.Adj)
    (hmid : mid.Nodup ∧ mid.IsChain G.Adj)
    (hdisj_pt : ∀ x ∈ p4, x ∉ tail4)
    (hdisj_pm : ∀ x ∈ p4, x ∉ mid)
    (hdisj_tm : ∀ x ∈ tail4, x ∉ mid)
    (h1 : G.Adj (p4.getLast (by intro h; have := hp4.1; simp [h] at this))
                 (tail4.head (by intro h; have := htail.1; simp [h] at this)))
    (h2 : ∀ a ∈ tail4.getLast?, ∀ b ∈ mid.reverse.head?, G.Adj a b)
    (h3 : G.Adj ((p4 ++ tail4 ++ mid.reverse).getLast (by simp; intro _ h _; simp [h] at htail))
                ((p4 ++ tail4 ++ mid.reverse).head (by simp; intro h; have := hp4.1; simp [h] at this))) :
    SimpleCycle G (p4 ++ tail4 ++ mid.reverse) := by
  let cyc := p4 ++ tail4 ++ mid.reverse
  have hne : cyc ≠ [] := by simp [cyc]; intro _ h _; simp [h] at htail
  have hlen : 3 ≤ cyc.length := by simp [cyc, hp4.1]; omega
  have hnd : cyc.Nodup := by
    dsimp [cyc]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hp4.2.1, htail.2.1, fun x hx y hy heq => by subst heq; exact hdisj_pt x hx hy⟩,
      List.nodup_reverse.mpr hmid.1, fun x hx y hy heq => ?_⟩
    subst heq; rw [List.mem_reverse] at hy
    rcases List.mem_append.mp hx with hx | hx
    · exact hdisj_pm x hx hy
    · exact hdisj_tm x hx hy
  have hch : cyc.IsChain G.Adj := by
    dsimp [cyc]
    rw [isChain_append_iff, isChain_append_iff]
    refine ⟨⟨hp4.2.2, htail.2.2, fun a ha b hb => ?_⟩,
      List.isChain_reverse.mpr (hmid.2.imp (fun _ _ h => h.symm)), fun a ha b hb => ?_⟩
    · have hp_ne : p4 ≠ [] := by intro h; have := hp4.1; simp [h] at this
      have ht_ne : tail4 ≠ [] := by intro h; have := htail.1; simp [h] at this
      rw [List.getLast?_eq_some_getLast hp_ne] at ha
      rw [List.head?_eq_some_head ht_ne] at hb
      cases ha; cases hb; exact h1
    · have ht_ne : tail4 ≠ [] := by intro h; have := htail.1; simp [h] at this
      rw [List.getLast?_append_of_ne_nil p4 ht_ne] at ha
      exact h2 a ha b hb
  exact ⟨hlen, hnd, hch, hne, h3⟩

private lemma exists_cycle_ge_6_or_ham {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hvt : IsVertexTransitive G) (hdeg : ∀ v : V, G.degree v = 3)
    (hcard : Fintype.card V = 10) :
    (∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian) ∨
    (∃ c : List V, SimpleCycle G c ∧ 6 ≤ c.length) := by
  obtain ⟨l, hmax_sp, hmax_le⟩ := exists_max_simplePath G hconn
  have hmax : SimplePath G l ∧ ∀ l' : List V, SimplePath G l' → l'.length ≤ l.length :=
    ⟨hmax_sp, hmax_le⟩
  have hle10 : l.length ≤ 10 := hcard ▸ hmax.1.2.1.length_le_card
  by_cases h10 : l.length = 10
  · exact Or.inl (walk_of_simplePath_len10 G hcard l hmax.1 h10)
  have hlt10 : l.length < 10 := by omega
  have h7 : 7 ≤ l.length := max_simplePath_len_ge_7 G hconn hdeg hcard hmax hlt10
  have hnmem := max_simplePath_neighbors_mem hmax
  by_cases h5 : ∃ i : ℕ, ∃ hi : i < l.length, 5 ≤ i ∧ G.Adj (l.head hmax.1.1) (l[i]'hi)
  · obtain ⟨r, hr, hr5, hadjr⟩ := h5
    exact Or.inr ⟨l.take (r + 1), cycle_of_take hmax.1 r (by omega) hr hadjr, by simp; omega⟩
  push Not at h5
  have hsub4 : ∀ w ∈ G.neighborFinset (l.head hmax.1.1),
      w = l[1]'(by omega) ∨ w = l[2]'(by omega) ∨ w = l[3]'(by omega) ∨ w = l[4]'(by omega) := by
    intro w hw
    have hadj := (mem_neighborFinset G _ _).mp hw
    have hwm := hnmem.1 w hadj
    have hidx_lt := List.idxOf_lt_length_of_mem hwm
    have hget : l[l.idxOf w]'hidx_lt = w := List.getElem_idxOf (List.idxOf_lt_length_of_mem hwm)
    have hne0 : l.idxOf w ≠ 0 := fun h0 => G.loopless.irrefl w (by
      have hne_l : l ≠ [] := hmax.1.1
      have hget0 : l[0]'(by omega) = w := by convert hget; exact h0.symm
      exact ((List.head_eq_getElem_zero hne_l).trans hget0) ▸ hadj)
    have hle4 : l.idxOf w ≤ 4 := by
      by_contra! hgt4
      exact h5 (l.idxOf w) hidx_lt hgt4 (hget.symm ▸ hadj)
    have hcases : l.idxOf w = 1 ∨ l.idxOf w = 2 ∨ l.idxOf w = 3 ∨ l.idxOf w = 4 := by omega
    rcases hcases with h | h | h | h
    · left; rw [← hget]; congr 1
    · right; left; rw [← hget]; congr 1
    · right; right; left; rw [← hget]; congr 1
    · right; right; right; rw [← hget]; congr 1
  let v0 := l[0]'(by omega)
  let v1 := l[1]'(by omega)
  let v2 := l[2]'(by omega)
  let v3 := l[3]'(by omega)
  let v4 := l[4]'(by omega)
  have hv0_eq : l.head hmax.1.1 = v0 := List.head_eq_getElem_zero hmax.1.1
  have hnd : l.Nodup := hmax.1.2.1
  have h01 : G.Adj v0 v1 := l.isChain_iff_getElem.mp hmax.1.2.2 0 (by omega)
  have h12 : G.Adj v1 v2 := l.isChain_iff_getElem.mp hmax.1.2.2 1 (by omega)
  have h23 : G.Adj v2 v3 := l.isChain_iff_getElem.mp hmax.1.2.2 2 (by omega)
  have h34 : G.Adj v3 v4 := l.isChain_iff_getElem.mp hmax.1.2.2 3 (by omega)
  have hdeg0 : (G.neighborFinset v0).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg]
  have hsub_nf : G.neighborFinset v0 ⊆ {v1, v2, v3, v4} := by
    intro w hw
    rcases hsub4 w (hv0_eq ▸ hw) with rfl | rfl | rfl | rfl <;> simp [v1, v2, v3, v4]
  have h234 : (G.Adj v0 v2 ∧ G.Adj v0 v3) ∨ (G.Adj v0 v2 ∧ G.Adj v0 v4) ∨ (G.Adj v0 v3 ∧ G.Adj v0 v4) := by
    by_cases h02 : G.Adj v0 v2 <;> by_cases h03 : G.Adj v0 v3 <;> by_cases h04 : G.Adj v0 v4
    · exact Or.inl ⟨h02, h03⟩
    · exact Or.inl ⟨h02, h03⟩
    · exact Or.inr (Or.inl ⟨h02, h04⟩)
    · have hs : G.neighborFinset v0 ⊆ {v1, v2} := by
        intro w hw
        rcases Finset.mem_insert.mp (hsub_nf hw) with rfl | hw'
        · simp
        rcases Finset.mem_insert.mp hw' with rfl | hw''
        · simp
        rcases Finset.mem_insert.mp hw'' with rfl | hw'''
        · exact absurd ((mem_neighborFinset G _ _).mp hw) h03
        · rw [Finset.mem_singleton] at hw'''; exact absurd ((mem_neighborFinset G _ _).mp (hw''' ▸ hw)) h04
      have := (Finset.card_le_card hs).trans Finset.card_le_two; omega
    · exact Or.inr (Or.inr ⟨h03, h04⟩)
    · have hs : G.neighborFinset v0 ⊆ {v1, v3} := by
        intro w hw
        rcases Finset.mem_insert.mp (hsub_nf hw) with rfl | hw'
        · simp
        rcases Finset.mem_insert.mp hw' with rfl | hw''
        · exact absurd ((mem_neighborFinset G _ _).mp hw) h02
        rcases Finset.mem_insert.mp hw'' with rfl | hw'''
        · simp
        · rw [Finset.mem_singleton] at hw'''; exact absurd ((mem_neighborFinset G _ _).mp (hw''' ▸ hw)) h04
      have := (Finset.card_le_card hs).trans Finset.card_le_two; omega
    · have hs : G.neighborFinset v0 ⊆ {v1, v4} := by
        intro w hw
        rcases Finset.mem_insert.mp (hsub_nf hw) with rfl | hw'
        · simp
        rcases Finset.mem_insert.mp hw' with rfl | hw''
        · exact absurd ((mem_neighborFinset G _ _).mp hw) h02
        rcases Finset.mem_insert.mp hw'' with rfl | hw'''
        · exact absurd ((mem_neighborFinset G _ _).mp hw) h03
        · rw [Finset.mem_singleton] at hw'''; simp [hw''']
      have := (Finset.card_le_card hs).trans Finset.card_le_two; omega
    · have hs : G.neighborFinset v0 ⊆ {v1} := by
        intro w hw
        rcases Finset.mem_insert.mp (hsub_nf hw) with rfl | hw'
        · simp
        rcases Finset.mem_insert.mp hw' with rfl | hw''
        · exact absurd ((mem_neighborFinset G _ _).mp hw) h02
        rcases Finset.mem_insert.mp hw'' with rfl | hw'''
        · exact absurd ((mem_neighborFinset G _ _).mp hw) h03
        · rw [Finset.mem_singleton] at hw'''; exact absurd ((mem_neighborFinset G _ _).mp (hw''' ▸ hw)) h04
      have := (Finset.card_le_card hs).trans (by simp : ({v1} : Finset V).card ≤ 1); omega
  let A : Finset V := {v0, v1, v2, v3}
  let B : Finset V := (l.drop 5).toFinset
  have hv_inj : ∀ i j : ℕ, (hi : i < l.length) → (hj : j < l.length) → i ≠ j → l[i] ≠ l[j] :=
    fun i j hi hj hij h => hij (congrArg (Fin.val : Fin l.length → ℕ) (List.nodup_iff_injective_getElem.mp hnd (show l[(⟨i, hi⟩ : Fin l.length).val] = l[(⟨j, hj⟩ : Fin l.length).val] from h)))
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [List.mem_toFinset, List.mem_iff_getElem] at hxB
    obtain ⟨k, hk, hkx⟩ := hxB
    rw [List.length_drop] at hk; rw [List.getElem_drop] at hkx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
    rcases hxA with rfl | rfl | rfl | rfl
    · exact hv_inj 0 (5 + k) (by omega) (by omega) (by omega) hkx.symm
    · exact hv_inj 1 (5 + k) (by omega) (by omega) (by omega) hkx.symm
    · exact hv_inj 2 (5 + k) (by omega) (by omega) (by omega) hkx.symm
    · exact hv_inj 3 (5 + k) (by omega) (by omega) (by omega) hkx.symm
  have hv4_notA : v4 ∉ A := by
    simp only [A, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(hv_inj 0 4 (by omega) (by omega) (by omega)).symm,
      (hv_inj 1 4 (by omega) (by omega) (by omega)).symm,
      (hv_inj 2 4 (by omega) (by omega) (by omega)).symm,
      (hv_inj 3 4 (by omega) (by omega) (by omega)).symm⟩
  have hv4_notB : v4 ∉ B := by
    intro hv4B
    rw [List.mem_toFinset, List.mem_iff_getElem] at hv4B
    obtain ⟨k, hk, hkx⟩ := hv4B
    rw [List.length_drop] at hk
    rw [List.getElem_drop] at hkx
    exact hv_inj 4 (5 + k) (by omega) (by omega) (by omega) hkx.symm
  have hB_ne : B.Nonempty := ⟨l[5]'(by omega), List.mem_toFinset.mpr (by
    rw [List.mem_iff_getElem]; exact ⟨0, by rw [List.length_drop]; omega, by simp⟩)⟩
  obtain ⟨a, b, mid, haA, hbB, hm_nd, hm_ch, hm_int⟩ :=
    exists_minimal_bridge G hconn hvt hdeg hcard A B hdisj_AB ⟨v0, by simp [A]⟩ hB_ne v4 hv4_notA hv4_notB
  have ha_ne0 : a ≠ v0 := by
    rintro rfl
    have hadj_nxt : G.Adj v0 ((mid ++ [b]).head (by simp)) := by
      cases mid with
      | nil => simpa using hm_ch.rel
      | cons z zs => simpa using hm_ch.rel
    have hnxt_out : (mid ++ [b]).head (by simp) ∉ A ∧ (mid ++ [b]).head (by simp) ≠ v4 := by
      cases mid with
      | nil =>
        simp only [List.nil_append, List.head_cons]
        exact ⟨fun h => (Finset.disjoint_left.mp hdisj_AB) h hbB, fun h => hv4_notB (h ▸ hbB)⟩
      | cons z zs =>
        simp only [List.cons_append, List.head_cons]
        exact ⟨(hm_int z (by simp)).1, (hm_int z (by simp)).2.2⟩
    rcases hsub4 _ (mem_neighborFinset G _ _ |>.mpr (hv0_eq.symm ▸ hadj_nxt)) with h | h | h | h
    · exact hnxt_out.1 (h ▸ by simp [A, v1])
    · exact hnxt_out.1 (h ▸ by simp [A, v2])
    · exact hnxt_out.1 (h ▸ by simp [A, v3])
    · exact hnxt_out.2 h
  have hm_next_adj : G.Adj a ((mid ++ [b]).head (by simp)) := by
    cases mid with
    | nil => simpa using hm_ch.rel
    | cons z zs => simpa using hm_ch.rel
  have hm_next_out : (mid ++ [b]).head (by simp) ∉ ({v0, v1, v2, v3, v4} : Finset V) := by
    have h_notA_not4 : (mid ++ [b]).head (by simp) ∉ A ∧ (mid ++ [b]).head (by simp) ≠ v4 := by
      cases mid with
      | nil =>
        simp only [List.nil_append, List.head_cons]
        exact ⟨fun h => (Finset.disjoint_left.mp hdisj_AB) h hbB, fun h => hv4_notB (h ▸ hbB)⟩
      | cons z zs =>
        simp only [List.cons_append, List.head_cons]
        exact ⟨(hm_int z (by simp)).1, (hm_int z (by simp)).2.2⟩
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h
    · exact h_notA_not4.1 (h ▸ by simp [A])
    · exact h_notA_not4.1 (h ▸ by simp [A])
    · exact h_notA_not4.1 (h ▸ by simp [A])
    · exact h_notA_not4.1 (h ▸ by simp [A])
    · exact h_notA_not4.2 h
  have hb_mem_l : b ∈ l := List.drop_subset _ _ (List.mem_toFinset.mp hbB)
  have hj_lt : l.idxOf b < l.length := List.idxOf_lt_length_of_mem hb_mem_l
  have hj_ge5 : 5 ≤ l.idxOf b := by
    have hb_drop := List.mem_toFinset.mp hbB
    rw [List.mem_iff_getElem] at hb_drop
    obtain ⟨k, hk, hkx⟩ := hb_drop
    rw [List.length_drop] at hk
    rw [List.getElem_drop] at hkx
    have heq : l.idxOf b = 5 + k :=
      congrArg (Fin.val : Fin l.length → ℕ) (List.nodup_iff_injective_getElem.mp hnd (show l[(⟨l.idxOf b, List.idxOf_lt_length_of_mem hb_mem_l⟩ : Fin l.length).val] = l[(⟨5 + k, by omega⟩ : Fin l.length).val] from (List.getElem_idxOf (List.idxOf_lt_length_of_mem hb_mem_l)).trans hkx.symm))
    omega
  let tail4 := (l.take (l.idxOf b + 1)).drop 4
  have htail_len : 2 ≤ tail4.length := by simp [tail4]; omega
  have htail_nd : tail4.Nodup := (hnd.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _)
  have htail_ch : tail4.IsChain G.Adj := by
    have h' := hmax.1.2.2
    rw [← List.take_append_drop (l.idxOf b + 1) l, isChain_append_iff] at h'
    exact h'.1.suffix (List.drop_suffix _ _)
  have htail_ne : tail4 ≠ [] := by intro h; simp [h] at htail_len
  have htail_head : tail4.head htail_ne = v4 := by rw [List.head_eq_getElem_zero htail_ne]; simp [tail4, v4]
  have htail_last : tail4.getLast htail_ne = b := by
    rw [List.getLast_eq_getElem htail_ne]
    have hlt_take : (l.take (l.idxOf b + 1)).length = l.idxOf b + 1 := by simp; omega
    have hlt_t : tail4.length = l.idxOf b + 1 - 4 := by simp [tail4, hlt_take]
    simp only [tail4, hlt_t, List.getElem_drop, List.getElem_take]
    have heq : 4 + (l.idxOf b + 1 - 4 - 1) = l.idxOf b := by omega
    simp_rw [heq]; exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hb_mem_l)
  have htail_mem_idx : ∀ x ∈ tail4, ∃ m : ℕ, ∃ hm : m < l.length, 4 ≤ m ∧ m ≤ l.idxOf b ∧ l[m]'hm = x := by
    intro x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨k, hk, hkx⟩ := hx
    simp only [tail4, List.length_drop, List.length_take] at hk
    refine ⟨4 + k, by omega, by omega, by omega, ?_⟩
    simpa [tail4] using hkx
  have hmid_nd : mid.Nodup := ((List.nodup_cons.mp hm_nd).2).sublist (by simp)
  have hmid_ch : mid.IsChain G.Adj := (isChain_append_iff.mp hm_ch.of_cons).1
  have hdisj_tm : ∀ x ∈ tail4, x ∉ mid := by
    intro x hx hxm
    obtain ⟨m, hm_lt, hm4, _, hlm⟩ := htail_mem_idx x hx
    by_cases h4 : m = 4
    · subst h4; exact (hm_int x hxm).2.2 hlm.symm
    · have hxB : x ∈ B := by
        rw [List.mem_toFinset, List.mem_iff_getElem]
        exact ⟨m - 5, by rw [List.length_drop]; omega,
          by simp [List.getElem_drop, show 5 + (m - 5) = m by omega, hlm]⟩
      exact (hm_int x hxm).2.1 hxB
  have h2_adj : ∀ u ∈ tail4.getLast?, ∀ w ∈ mid.reverse.head?, G.Adj u w := by
    intro u hu w hw
    rw [List.getLast?_eq_some_getLast htail_ne, htail_last] at hu
    cases hu
    cases mid with
    | nil => simp at hw
    | cons z zs =>
      have hmb_ch := hm_ch.of_cons
      rw [List.isChain_iff_getElem] at hmb_ch
      have hw_last : w = (z :: zs).getLast (by simp) := by
        have hw' : (z :: zs).reverse.head? = some w := Option.mem_def.mp hw
        rw [List.head?_eq_some_head (by simp), List.head_reverse (by simp)] at hw'
        exact (Option.some.inj hw').symm
      have hadj_last := hmb_ch ((z :: zs).length - 1) (by simp)
      change G.Adj (((z :: zs) ++ [b])[(z :: zs).length - 1]'(by simp))
        (((z :: zs) ++ [b])[(z :: zs).length - 1 + 1]'(by simp)) at hadj_last
      have hlen_pos : 0 < (z :: zs).length := by simp
      have heq1 : ((z :: zs) ++ [b])[(z :: zs).length - 1]'(by simp) = (z :: zs).getLast (by simp) := by
        rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
      have heq2 : ((z :: zs) ++ [b])[(z :: zs).length - 1 + 1]'(by simp) = b := by
        have hidx : (z :: zs).length - 1 + 1 = (z :: zs).length := by omega
        simp only [hidx]
        rw [List.getElem_append_right (le_refl _)]
        simp
      rw [heq1, heq2] at hadj_last
      rw [hw_last]
      exact hadj_last.symm
  have hdisj_At : ∀ x ∈ A, x ∉ tail4 := by
    intro x hxA hxt
    obtain ⟨m, hm_lt, hm4, _, hlm⟩ := htail_mem_idx x hxt
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
    rcases hxA with rfl | rfl | rfl | rfl
    · exact hv_inj 0 m (by omega) hm_lt (by omega) hlm.symm
    · exact hv_inj 1 m (by omega) hm_lt (by omega) hlm.symm
    · exact hv_inj 2 m (by omega) hm_lt (by omega) hlm.symm
    · exact hv_inj 3 m (by omega) hm_lt (by omega) hlm.symm
  have hdisj_Am : ∀ x ∈ A, x ∉ mid := fun x hxA hxm => (hm_int x hxm).1 hxA
  have helper_cyc (p4 : List V) (hp4_len : p4.length = 4) (hp4_nd : p4.Nodup)
      (hp4_ch : p4.IsChain G.Adj) (hp4_sub : ∀ x ∈ p4, x ∈ A)
      (hp4_head : p4.head (by intro h; simp [h] at hp4_len) = a)
      (hp4_last_adj : G.Adj (p4.getLast (by intro h; simp [h] at hp4_len)) v4) :
      SimpleCycle G (p4 ++ tail4 ++ mid.reverse) := by
    refine cycle_of_concat_bridge ⟨hp4_len, hp4_nd, hp4_ch⟩ ⟨htail_len, htail_nd, htail_ch⟩
      ⟨hmid_nd, hmid_ch⟩ (fun x hx => hdisj_At x (hp4_sub x hx))
      (fun x hx => hdisj_Am x (hp4_sub x hx)) hdisj_tm ?_ h2_adj ?_
    · rw [htail_head]; exact hp4_last_adj
    · have hp_ne : p4 ≠ [] := by intro h; simp [h] at hp4_len
      have hhead_cyc : (p4 ++ tail4 ++ mid.reverse).head (by simp; intro h; simp [h] at hp4_len) = a := by
        rw [List.head_append_of_ne_nil (by simp [hp_ne]), List.head_append_of_ne_nil hp_ne, hp4_head]
      rw [hhead_cyc]
      cases mid with
      | nil =>
        have hlast_cyc : (p4 ++ tail4 ++ ([] : List V).reverse).getLast (by simp; exact fun _ => htail_ne) = b := by
          simp [List.getLast_append_of_right_ne_nil p4 tail4 htail_ne, htail_last]
        rw [hlast_cyc]
        exact (by simpa using hm_next_adj : G.Adj a b).symm
      | cons z zs =>
        have hrev_ne : (z :: zs).reverse ≠ [] := by simp
        have hlast_cyc : (p4 ++ tail4 ++ (z :: zs).reverse).getLast (by simp) = z := by
          rw [List.getLast_append_of_right_ne_nil (p4 ++ tail4) (z :: zs).reverse hrev_ne, List.getLast_reverse (by simp)]; rfl
        rw [hlast_cyc]
        exact (by simpa using hm_next_adj : G.Adj a z).symm
  rcases h234 with ⟨h02, h03⟩ | ⟨h02, h04⟩ | ⟨h03, h04⟩
  · have ha1 : a = v1 := by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at haA
      rcases haA with rfl | rfl | rfl | rfl
      · exact absurd rfl ha_ne0
      · rfl
      · have hmem := no_fourth_edge G hdeg v2 {v0, v1, v3} (by
          simp [v0, v1, v3, hv_inj 0 1 (by omega) (by omega) (by omega),
            hv_inj 0 3 (by omega) (by omega) (by omega), hv_inj 1 3 (by omega) (by omega) (by omega)])
          (fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact h02.symm
            · exact h12.symm
            · exact h23)
          _ hm_next_adj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h <;> exact absurd (h ▸ by simp : _ ∈ ({v0, v1, v2, v3, v4} : Finset V)) hm_next_out
      · have hmem := no_fourth_edge G hdeg v3 {v0, v2, v4} (by
          simp [v0, v2, v4, hv_inj 0 2 (by omega) (by omega) (by omega),
            hv_inj 0 4 (by omega) (by omega) (by omega), hv_inj 2 4 (by omega) (by omega) (by omega)])
          (fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact h03.symm
            · exact h23.symm
            · exact h34)
          _ hm_next_adj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h <;> exact absurd (h ▸ by simp : _ ∈ ({v0, v1, v2, v3, v4} : Finset V)) hm_next_out
    have hcyc := helper_cyc [v1, v2, v0, v3] (by simp)
      (by simp [v0, v1, v2, v3, hv_inj 1 2 (by omega) (by omega) (by omega),
        hv_inj 1 0 (by omega) (by omega) (by omega), hv_inj 1 3 (by omega) (by omega) (by omega),
        hv_inj 2 0 (by omega) (by omega) (by omega), hv_inj 2 3 (by omega) (by omega) (by omega),
        hv_inj 0 3 (by omega) (by omega) (by omega)])
      (List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.cons_of_ne_nil (by simp)
        (List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.singleton v3) h03) h02.symm) h12)
      (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> simp [A])
      (by simp [ha1]) (by simpa using h34)
    exact Or.inr ⟨_, hcyc, by simp; omega⟩
  · have ha13 : a = v1 ∨ a = v3 := by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at haA
      rcases haA with rfl | rfl | rfl | rfl
      · exact absurd rfl ha_ne0
      · exact Or.inl rfl
      · have hmem := no_fourth_edge G hdeg v2 {v0, v1, v3} (by
          simp [v0, v1, v3, hv_inj 0 1 (by omega) (by omega) (by omega),
            hv_inj 0 3 (by omega) (by omega) (by omega), hv_inj 1 3 (by omega) (by omega) (by omega)])
          (fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact h02.symm
            · exact h12.symm
            · exact h23)
          _ hm_next_adj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h <;> exact absurd (h ▸ by simp : _ ∈ ({v0, v1, v2, v3, v4} : Finset V)) hm_next_out
      · exact Or.inr rfl
    rcases ha13 with ha1 | ha3
    · have hcyc := helper_cyc [v1, v0, v2, v3] (by simp)
        (by simp [v0, v1, v2, v3, hv_inj 1 0 (by omega) (by omega) (by omega),
          hv_inj 1 2 (by omega) (by omega) (by omega), hv_inj 1 3 (by omega) (by omega) (by omega),
          hv_inj 0 2 (by omega) (by omega) (by omega), hv_inj 0 3 (by omega) (by omega) (by omega),
          hv_inj 2 3 (by omega) (by omega) (by omega)])
        (List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.cons_of_ne_nil (by simp)
          (List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.singleton v3) h23) h02) h01.symm)
        (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> simp [A])
        (by simp [ha1]) (by simpa using h34)
      exact Or.inr ⟨_, hcyc, by simp; omega⟩
    · have hcyc := helper_cyc [v3, v2, v1, v0] (by simp)
        (by simp [v0, v1, v2, v3, hv_inj 3 2 (by omega) (by omega) (by omega),
          hv_inj 3 1 (by omega) (by omega) (by omega), hv_inj 3 0 (by omega) (by omega) (by omega),
          hv_inj 2 1 (by omega) (by omega) (by omega), hv_inj 2 0 (by omega) (by omega) (by omega),
          hv_inj 1 0 (by omega) (by omega) (by omega)])
        (List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.cons_of_ne_nil (by simp)
          (List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.singleton v0) h01.symm) h12.symm) h23.symm)
        (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> simp [A])
        (by simp [ha3]) (by simpa using h04)
      exact Or.inr ⟨_, hcyc, by simp; omega⟩
  · have ha12 : a = v1 ∨ a = v2 := by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at haA
      rcases haA with rfl | rfl | rfl | rfl
      · exact absurd rfl ha_ne0
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have hmem := no_fourth_edge G hdeg v3 {v0, v2, v4} (by
          simp [v0, v2, v4, hv_inj 0 2 (by omega) (by omega) (by omega),
            hv_inj 0 4 (by omega) (by omega) (by omega), hv_inj 2 4 (by omega) (by omega) (by omega)])
          (fun u hu => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact h03.symm
            · exact h23.symm
            · exact h34)
          _ hm_next_adj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h <;> exact absurd (h ▸ by simp : _ ∈ ({v0, v1, v2, v3, v4} : Finset V)) hm_next_out
    rcases ha12 with ha1 | ha2
    · have hcyc := helper_cyc [v1, v2, v3, v0] (by simp)
        (by simp [v0, v1, v2, v3, hv_inj 1 2 (by omega) (by omega) (by omega),
          hv_inj 1 3 (by omega) (by omega) (by omega), hv_inj 1 0 (by omega) (by omega) (by omega),
          hv_inj 2 3 (by omega) (by omega) (by omega), hv_inj 2 0 (by omega) (by omega) (by omega),
          hv_inj 3 0 (by omega) (by omega) (by omega)])
        (List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.cons_of_ne_nil (by simp)
          (List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.singleton v0) h03.symm) h23) h12)
        (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> simp [A])
        (by simp [ha1]) (by simpa using h04)
      exact Or.inr ⟨_, hcyc, by simp; omega⟩
    · have hcyc := helper_cyc [v2, v1, v0, v3] (by simp)
        (by simp [v0, v1, v2, v3, hv_inj 2 1 (by omega) (by omega) (by omega),
          hv_inj 2 0 (by omega) (by omega) (by omega), hv_inj 2 3 (by omega) (by omega) (by omega),
          hv_inj 1 0 (by omega) (by omega) (by omega), hv_inj 1 3 (by omega) (by omega) (by omega),
          hv_inj 0 3 (by omega) (by omega) (by omega)])
        (List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.cons_of_ne_nil (by simp)
          (List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.singleton v3) h03) h01.symm) h12.symm)
        (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> simp [A])
        (by simp [ha2]) (by simpa using h34)
      exact Or.inr ⟨_, hcyc, by simp; omega⟩

end PathsAndCycles

section CycleExtension

private lemma cycle_of_adj_insert {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {c p : List V} (hc : SimpleCycle G c) (i : ℕ) (hi : i < c.length)
    (hp_ne : p ≠ []) (hp_nd : p.Nodup) (hp_ch : p.IsChain G.Adj)
    (hp_disj : ∀ z ∈ p, z ∉ c)
    (h1 : G.Adj ((c)[i]'hi) (p.head hp_ne))
    (h2 : G.Adj (p.getLast hp_ne) ((c)[(i + 1) % c.length]'(Nat.mod_lt _ (by have := hc.1; omega)))) :
    ∃ c' : List V, SimpleCycle G c' ∧ c'.length = c.length + p.length := by
  let k := (i + 1) % c.length
  have hk : k < c.length := Nat.mod_lt _ (by have := hc.1; omega)
  obtain ⟨hc', hlen', hmem', hne', hhd'⟩ := simpleCycle_rotate_at hc k hk
  let cr := c.drop k ++ c.take k
  have hcr_last : cr.getLast hne' = (c)[i]'hi := by
    by_cases hi1 : i + 1 < c.length
    · have hk_eq : k = i + 1 := Nat.mod_eq_of_lt hi1
      have htl : (c.take k).length = i + 1 := by simp [hk_eq]; omega
      have htk_ne : c.take k ≠ [] := by intro h; rw [h] at htl; simp at htl
      rw [List.getLast_append_of_right_ne_nil (c.drop k) (c.take k) htk_ne, List.getLast_eq_getElem htk_ne]
      simp [htl]
    · have hi_last : i = c.length - 1 := by have := hc.1; omega
      have hk0 : k = 0 := by simp [k, hi_last, show c.length - 1 + 1 = c.length by omega]
      simp only [cr, hk0, List.drop_zero, List.take_zero, List.append_nil]
      rw [List.getLast_eq_getElem]; simp [hi_last]
  let c' := cr ++ p
  have hnd' : c'.Nodup := by
    rw [List.nodup_append]
    refine ⟨hc'.2.1, hp_nd, fun x hx1 y hy2 heq => ?_⟩
    subst heq; exact hp_disj x hy2 ((hmem' x).mp hx1)
  have hch' : c'.IsChain G.Adj := by
    rw [isChain_append_iff]
    refine ⟨hc'.2.2.1, hp_ch, fun a ha b hb => ?_⟩
    rw [List.getLast?_eq_some_getLast hne', hcr_last] at ha
    rw [List.head?_eq_some_head hp_ne] at hb
    cases ha; cases hb; exact h1
  have hc'_ne : c' ≠ [] := by simp [c', hp_ne]
  have hadj' : G.Adj (c'.getLast hc'_ne) (c'.head hc'_ne) := by
    rw [List.getLast_append_of_right_ne_nil cr p hp_ne, List.head_append_of_ne_nil hne', hhd']
    exact h2
  refine ⟨c', ⟨by simp only [c', List.length_append]; rw [show cr.length = c.length from hlen']; have := hc.1; omega, hnd', hch', hc'_ne, hadj'⟩, ?_⟩
  simp only [c', List.length_append]; rw [show cr.length = c.length from hlen']

private lemma cycle_of_dist2_insert {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {c p : List V} (hc : SimpleCycle G c) (i : ℕ) (hi : i < c.length)
    (hp_ne : p ≠ []) (hp_nd : p.Nodup) (hp_ch : p.IsChain G.Adj)
    (hp_disj : ∀ z ∈ p, z ∉ c)
    (h1 : G.Adj ((c)[i]'hi) (p.head hp_ne))
    (h2 : G.Adj (p.getLast hp_ne) ((c)[(i + 2) % c.length]'(Nat.mod_lt _ (by have := hc.1; omega)))) :
    ∃ c' : List V, SimpleCycle G c' ∧ c'.length = c.length - 1 + p.length := by
  let k := (i + 2) % c.length
  have hk : k < c.length := Nat.mod_lt _ (by have := hc.1; omega)
  obtain ⟨hc', hlen', hmem', hne', hhd'⟩ := simpleCycle_rotate_at hc k hk
  let cr := c.drop k ++ c.take k
  have hcr_len : 3 ≤ cr.length := hc'.1
  let cr1 := cr.dropLast
  have hcr1_len : cr1.length = c.length - 1 := by simp only [cr1, List.length_dropLast]; rw [hlen']
  have hcr1_ne : cr1 ≠ [] := by intro h; rw [h] at hcr1_len; simp at hcr1_len; have := hc.1; omega
  have hcr_ne : cr ≠ [] := by intro h; rw [h] at hcr_len; simp at hcr_len
  have hcr1_sub : cr1.Sublist cr := by
    conv_rhs => rw [← List.dropLast_append_getLast (l := cr) hcr_ne]
    exact List.sublist_append_left _ _
  have hcr1_nd : cr1.Nodup := hc'.2.1.sublist hcr1_sub
  have hcr1_ch : cr1.IsChain G.Adj := by
    have h' : cr.IsChain G.Adj := hc'.2.2.1
    rw [← List.dropLast_append_getLast (l := cr) hcr_ne,
      isChain_append_iff] at h'
    exact h'.1
  have hcr1_head : cr1.head hcr1_ne = (c)[k]'hk := by
    rw [List.head_eq_getElem_zero hcr1_ne]
    simp only [cr1, List.getElem_dropLast]
    rw [← List.head_eq_getElem_zero hne', hhd']
  have hcr1_last : cr1.getLast hcr1_ne = (c)[i]'hi := by
    rw [List.getLast_eq_getElem hcr1_ne]
    simp only [cr1, List.getElem_dropLast, hcr1_len]
    have hlen_c : 3 ≤ c.length := hc.1
    have hdrop_len : (c.drop k).length = c.length - k := List.length_drop
    have hcr_get : cr[c.length - 2]'(by rw [hlen']; omega) = (c)[i]'hi := by
      dsimp only [cr]
      by_cases hlt : c.length - 2 < (c.drop k).length
      · rw [List.getElem_append_left hlt, List.getElem_drop]
        congr 1
        by_cases hk2 : i + 2 < c.length
        · exfalso; have : k = i + 2 := Nat.mod_eq_of_lt hk2; omega
        · have : i + 2 = c.length ∨ i + 2 = c.length + 1 := by omega
          rcases this with h | h
          · have : k = 0 := by simp [k, h]
            omega
          · have : k = 1 := by simp [k, h, Nat.mod_eq_of_lt (by omega : 1 < c.length)]
            omega
      · rw [List.getElem_append_right (by omega), List.getElem_take]
        congr 1; rw [hdrop_len]
        by_cases hk2 : i + 2 < c.length
        · have : k = i + 2 := Nat.mod_eq_of_lt hk2
          omega
        · have : i + 2 = c.length ∨ i + 2 = c.length + 1 := by omega
          rcases this with h | h
          · have : k = 0 := by simp [k, h]
            omega
          · have : k = 1 := by simp [k, h, Nat.mod_eq_of_lt (by omega : 1 < c.length)]
            omega
    exact (by congr 1 : cr[c.length - 1 - 1]'(by simp [cr]; have := hc.1; omega) = cr[c.length - 2]'(by rw [hlen']; omega)).trans hcr_get
  let c' := cr1 ++ p
  have hnd' : c'.Nodup := by
    rw [List.nodup_append]
    refine ⟨hcr1_nd, hp_nd, fun x hx1 y hy2 heq => ?_⟩
    subst heq; exact hp_disj x hy2 ((hmem' x).mp (hcr1_sub.mem hx1))
  have hch' : c'.IsChain G.Adj := by
    rw [isChain_append_iff]
    refine ⟨hcr1_ch, hp_ch, fun a ha b hb => ?_⟩
    rw [List.getLast?_eq_some_getLast hcr1_ne, hcr1_last] at ha
    rw [List.head?_eq_some_head hp_ne] at hb
    cases ha; cases hb; exact h1
  have hc'_ne : c' ≠ [] := by simp [c', hcr1_ne]
  have hadj' : G.Adj (c'.getLast hc'_ne) (c'.head hc'_ne) := by
    rw [List.getLast_append_of_right_ne_nil cr1 p hp_ne, List.head_append_of_ne_nil hcr1_ne, hcr1_head]
    exact h2
  refine ⟨c', ⟨by simp [c', hcr1_len]; have := hc.1; have := List.length_pos_of_ne_nil hp_ne; omega, hnd', hch', hc'_ne, hadj'⟩, ?_⟩
  simp [c', hcr1_len]

private lemma cycle_vertex_max_one_outside {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v = 3)
    {c : List V} (hc : SimpleCycle G c) (i : ℕ) (hi : i < c.length) :
    ((G.neighborFinset ((c)[i]'hi)).filter (· ∉ c)).card ≤ 1 := by
  have hlen3 : 3 ≤ c.length := hc.1
  let ip := (i + 1) % c.length
  let im := (i + c.length - 1) % c.length
  have hip : ip < c.length := Nat.mod_lt _ (by omega)
  have him : im < c.length := Nat.mod_lt _ (by omega)
  have hne_pm : (c)[ip]'hip ≠ (c)[im]'him := by
    intro h
    have heq := congrArg (Fin.val : Fin c.length → ℕ) (List.nodup_iff_injective_getElem.mp hc.2.1 (show (c)[(⟨ip, hip⟩ : Fin c.length).val] = (c)[(⟨im, him⟩ : Fin c.length).val] from h))
    dsimp at heq
    by_cases h0 : i = 0
    · subst h0; simp [ip, im, Nat.mod_eq_of_lt (by omega : 1 < c.length),
        Nat.mod_eq_of_lt (by omega : c.length - 1 < c.length)] at heq; omega
    · by_cases hl : i + 1 = c.length
      · simp [ip, im, hl, show i + c.length - 1 = c.length + (i - 1) by omega,
          Nat.mod_eq_of_lt (by omega : i - 1 < c.length)] at heq; omega
      · simp [ip, im, Nat.mod_eq_of_lt (by omega : i + 1 < c.length),
          show i + c.length - 1 = c.length + (i - 1) by omega,
          Nat.mod_eq_of_lt (by omega : i - 1 < c.length)] at heq; omega
  have hadj_p : G.Adj ((c)[i]'hi) ((c)[ip]'hip) := by
    have hch := hc.2.2.1
    rw [List.isChain_iff_getElem] at hch
    by_cases hl : i + 1 < c.length
    · simpa [ip, Nat.mod_eq_of_lt hl] using hch i hl
    · have hi_last : i = c.length - 1 := by omega
      have hip0 : ip = 0 := by simp [ip, hi_last, show c.length - 1 + 1 = c.length by omega]
      simp_rw [hi_last, hip0]
      have := hc.2.2.2.2
      rwa [List.getLast_eq_getElem, List.head_eq_getElem_zero] at this
  have hadj_m : G.Adj ((c)[i]'hi) ((c)[im]'him) := by
    have hch := hc.2.2.1
    rw [List.isChain_iff_getElem] at hch
    by_cases h0 : i = 0
    · have him_last : im = c.length - 1 := by simp [im, h0]
      simp_rw [h0, him_last]
      have := hc.2.2.2.2
      rwa [List.getLast_eq_getElem, List.head_eq_getElem_zero, G.adj_comm] at this
    · have him_eq : im = i - 1 := by
        simp [im, show i + c.length - 1 = c.length + (i - 1) by omega,
          Nat.mod_eq_of_lt (by omega : i - 1 < c.length)]
      simp_rw [him_eq]
      have h := hch (i - 1) (by omega)
      simp only [show i - 1 + 1 = i by omega] at h
      exact h.symm
  let in_nf : Finset V := {(c)[ip]'hip, (c)[im]'him}
  have hsub_in : in_nf ⊆ (G.neighborFinset ((c)[i]'hi)).filter (· ∈ c) := by
    intro w hw
    simp only [in_nf, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨(mem_neighborFinset G _ _).mpr hadj_p, List.getElem_mem _⟩
    · exact Finset.mem_filter.mpr ⟨(mem_neighborFinset G _ _).mpr hadj_m, List.getElem_mem _⟩
  have hcard_in : 2 ≤ ((G.neighborFinset ((c)[i]'hi)).filter (· ∈ c)).card := by
    have h2 : in_nf.card = 2 := Finset.card_pair hne_pm
    exact h2 ▸ Finset.card_le_card hsub_in
  have hsum := Finset.card_filter_add_card_filter_not (s := G.neighborFinset ((c)[i]'hi)) (p := (· ∈ c))
  rw [G.card_neighborFinset_eq_degree, hdeg] at hsum
  omega

private lemma hamiltonian_of_cycle_eight {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v = 3)
    (hcard : Fintype.card V = 10)
    (c : List V) (hc : SimpleCycle G c) (hlen8 : c.length = 8)
    (hmaxc : ∀ c' : List V, SimpleCycle G c' → c'.length ≤ c.length) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  let R := Finset.univ \ c.toFinset
  have hRcard : R.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      List.toFinset_card_of_nodup hc.2.1, hlen8]
  obtain ⟨x, y, hxy, hR⟩ := Finset.card_eq_two.mp hRcard
  have hx_nc : x ∉ c := fun h => by
    have : x ∈ R := by rw [hR]; simp
    exact (Finset.mem_sdiff.mp this).2 (List.mem_toFinset.mpr h)
  have hy_nc : y ∉ c := fun h => by
    have : y ∈ R := by rw [hR]; simp
    exact (Finset.mem_sdiff.mp this).2 (List.mem_toFinset.mpr h)
  by_cases hadj_xy : G.Adj x y
  · have hnf : ∃ u ∈ c, G.Adj x u := by
      by_contra! hno
      have hsub : G.neighborFinset x ⊆ {y} := by
        intro w hw
        have hwa := (mem_neighborFinset G _ _).mp hw
        by_cases hwc : w ∈ c
        · exact absurd hwa (hno w hwc)
        · have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hwc (List.mem_toFinset.mp h)⟩
          rw [hR] at hwR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
          rcases hwR with rfl | rfl
          · exact absurd hwa (G.loopless.irrefl _)
          · simp
      have hc1 : (G.neighborFinset x).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      rw [G.card_neighborFinset_eq_degree, hdeg] at hc1; omega
    obtain ⟨u, hu, hxu⟩ := hnf
    obtain ⟨rest, hc', hlen', hmem'⟩ := simpleCycle_rotate_head hc hu
    have hx' : x ∉ u :: rest := fun h => hx_nc ((hmem' x).mp h)
    have hy' : y ∉ u :: rest := fun h => hy_nc ((hmem' y).mp h)
    have hsp : SimplePath G (y :: x :: u :: rest) :=
      ⟨by simp, List.nodup_cons.mpr ⟨by simp [hxy.symm, hy'], List.nodup_cons.mpr ⟨hx', hc'.2.1⟩⟩,
        List.IsChain.cons_of_ne_nil (by simp)
          (List.IsChain.cons_of_ne_nil (by simp) hc'.2.2.1 hxu) hadj_xy.symm⟩
    exact walk_of_simplePath_len10 G hcard (y :: x :: u :: rest) hsp (by simp only [List.length_cons] at hlen' ⊢; omega)
  · have hx_in : ∀ w ∈ G.neighborFinset x, w ∈ c := by
      intro w hw
      by_contra hwc
      have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hwc (List.mem_toFinset.mp h)⟩
      rw [hR] at hwR
      rcases Finset.mem_insert.mp hwR with rfl | hwy
      · exact G.loopless.irrefl _ ((mem_neighborFinset G _ _).mp hw)
      · rw [Finset.mem_singleton] at hwy; subst hwy; exact hadj_xy ((mem_neighborFinset G _ _).mp hw)
    have hy_in : ∀ w ∈ G.neighborFinset y, w ∈ c := by
      intro w hw
      by_contra hwc
      have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hwc (List.mem_toFinset.mp h)⟩
      rw [hR] at hwR
      rcases Finset.mem_insert.mp hwR with rfl | hwy
      · exact hadj_xy ((mem_neighborFinset G _ _).mp hw).symm
      · rw [Finset.mem_singleton] at hwy; subst hwy; exact G.loopless.irrefl _ ((mem_neighborFinset G _ _).mp hw)
    let A : Finset (Fin 8) := Finset.univ.filter fun i => G.Adj x ((c)[i.val]'(by omega))
    let B : Finset (Fin 8) := Finset.univ.filter fun i => G.Adj y ((c)[i.val]'(by omega))
    have hA_card : A.card = 3 := by
      have himg : A.image (fun i : Fin 8 => (c)[i.val]'(by omega)) = G.neighborFinset x := by
        ext w
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset, A]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hwx
          have hwc := hx_in w ((mem_neighborFinset G _ _).mpr hwx)
          refine ⟨⟨c.idxOf w, by rw [← hlen8]; exact List.idxOf_lt_length_of_mem hwc⟩, ?_, List.getElem_idxOf (List.idxOf_lt_length_of_mem hwc)⟩
          simpa [List.getElem_idxOf (List.idxOf_lt_length_of_mem hwc)] using hwx
      have hinj : Function.Injective (fun i : Fin 8 => (c)[i.val]'(by omega)) := by
        intro i j heq
        exact Fin.ext (congrArg (Fin.val : Fin c.length → ℕ) (List.nodup_iff_injective_getElem.mp hc.2.1 (show (c)[(⟨i.val, by omega⟩ : Fin c.length).val] = (c)[(⟨j.val, by omega⟩ : Fin c.length).val] from heq)))
      rw [← Finset.card_image_of_injective A hinj, himg, G.card_neighborFinset_eq_degree, hdeg]
    have hB_card : B.card = 3 := by
      have himg : B.image (fun i : Fin 8 => (c)[i.val]'(by omega)) = G.neighborFinset y := by
        ext w
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset, B]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hwy
          have hwc := hy_in w ((mem_neighborFinset G _ _).mpr hwy)
          refine ⟨⟨c.idxOf w, by rw [← hlen8]; exact List.idxOf_lt_length_of_mem hwc⟩, ?_, List.getElem_idxOf (List.idxOf_lt_length_of_mem hwc)⟩
          simpa [List.getElem_idxOf (List.idxOf_lt_length_of_mem hwc)] using hwy
      have hinj : Function.Injective (fun i : Fin 8 => (c)[i.val]'(by omega)) := by
        intro i j heq
        exact Fin.ext (congrArg (Fin.val : Fin c.length → ℕ) (List.nodup_iff_injective_getElem.mp hc.2.1 (show (c)[(⟨i.val, by omega⟩ : Fin c.length).val] = (c)[(⟨j.val, by omega⟩ : Fin c.length).val] from heq)))
      rw [← Finset.card_image_of_injective B hinj, himg, G.card_neighborFinset_eq_degree, hdeg]
    have hdisj_AB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      have hxi : G.Adj x ((c)[i.val]'(by omega)) := (Finset.mem_filter.mp hiA).2
      have hyi : G.Adj y ((c)[i.val]'(by omega)) := (Finset.mem_filter.mp hiB).2
      have hle1 := cycle_vertex_max_one_outside G hdeg hc i.val (by omega)
      have hsub2 : ({x, y} : Finset V) ⊆ (G.neighborFinset ((c)[i.val]'(by omega))).filter (· ∉ c) := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨(mem_neighborFinset G _ _).mpr hxi.symm, hx_nc⟩
        · exact Finset.mem_filter.mpr ⟨(mem_neighborFinset G _ _).mpr hyi.symm, hy_nc⟩
      have h2 := Finset.card_le_card hsub2
      rw [Finset.card_pair hxy] at h2
      omega
    have hno_adj_A : ∀ i ∈ A, (i + 1 : Fin 8) ∉ A := by
      intro i hiA hi1A
      have hxi : G.Adj x ((c)[i.val]'(by omega)) := (Finset.mem_filter.mp hiA).2
      have hxi1 : G.Adj x ((c)[(i + 1 : Fin 8).val]'(by rw [hlen8]; exact Fin.isLt _)) := (Finset.mem_filter.mp hi1A).2
      have hmod : (i + 1 : Fin 8).val = (i.val + 1) % c.length := by
        rw [hlen8, Fin.val_add]; simp
      have hxi1' : G.Adj x ((c)[(i.val + 1) % c.length]'(Nat.mod_lt _ (by omega))) := by
        simpa [hmod] using hxi1
      obtain ⟨c', hc', hlen'⟩ := cycle_of_adj_insert hc i.val (by omega) (by simp)
        (List.nodup_singleton x) (List.IsChain.singleton x) (fun z hz => by simp at hz; subst hz; exact hx_nc)
        hxi.symm hxi1'
      have := hmaxc c' hc'
      simp at hlen'; omega
    let A1 := A.image (· + (1 : Fin 8))
    have hA1_card : A1.card = 3 := Finset.card_image_of_injective A (add_left_injective 1) |>.trans hA_card
    have hdisj_AA1 : Disjoint A A1 := by
      rw [Finset.disjoint_left]
      intro j hjA hjA1
      obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hjA1
      exact hno_adj_A i hiA hjA
    have hnot_disj : ¬ Disjoint B A1 := by
      intro hd
      have hsub : B ∪ A1 ⊆ Finset.univ \ A := Finset.union_subset
        (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdisj_AB.symm⟩)
        (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdisj_AA1.symm⟩)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hB_card, hA1_card, hA_card] at hle
      omega
    obtain ⟨j, hjB, hjA1⟩ := Finset.not_disjoint_iff.mp hnot_disj
    obtain ⟨i, hiA, hij⟩ := Finset.mem_image.mp hjA1
    have hxi : G.Adj x ((c)[i.val]'(by omega)) := (Finset.mem_filter.mp hiA).2
    have hyj : G.Adj y ((c)[j.val]'(by omega)) := (Finset.mem_filter.mp hjB).2
    let k := (i.val + 1) % c.length
    have hk : k < c.length := Nat.mod_lt _ (by omega)
    have hjk : j.val = k := by rw [← hij]; simp [k, hlen8, Fin.val_add]
    obtain ⟨hc', hlen', hmem', hne', hhd'⟩ := simpleCycle_rotate_at hc k hk
    let cr := c.drop k ++ c.take k
    have hcr_last : cr.getLast hne' = (c)[i.val]'(by omega) := by
      by_cases hi1 : i.val + 1 < c.length
      · have hk_eq : k = i.val + 1 := Nat.mod_eq_of_lt hi1
        have htl : (c.take k).length = i.val + 1 := by simp [hk_eq]; omega
        have htk_ne : c.take k ≠ [] := by intro h; rw [h] at htl; simp at htl
        rw [List.getLast_append_of_right_ne_nil (c.drop k) (c.take k) htk_ne, List.getLast_eq_getElem htk_ne]
        simp [htl]
      · have hi_last : i.val = c.length - 1 := by omega
        have hk0 : k = 0 := by simp [k, hi_last, show c.length - 1 + 1 = c.length by omega]
        simp only [cr, hk0, List.drop_zero, List.take_zero, List.append_nil]
        rw [List.getLast_eq_getElem]; simp [hi_last]
    have hy_cr : G.Adj y (cr.head hne') := by rw [hhd']; simpa [hjk] using hyj
    have hx_cr : G.Adj (cr.getLast hne') x := by rw [hcr_last]; exact hxi.symm
    let p10 := (y :: cr) ++ [x]
    have hx_ncr : x ∉ cr := fun h => hx_nc ((hmem' x).mp h)
    have hy_ncr : y ∉ cr := fun h => hy_nc ((hmem' y).mp h)
    have hnd10 : p10.Nodup := by
      change ((y :: cr) ++ [x]).Nodup
      rw [List.nodup_append, List.nodup_cons]
      refine ⟨⟨hy_ncr, hc'.2.1⟩, List.nodup_singleton x, fun z hz w hw heq => ?_⟩
      simp at hw; subst hw; subst heq
      rcases List.mem_cons.mp hz with hxy' | hzx
      · exact hxy hxy'
      · exact hx_ncr hzx
    have hch10 : p10.IsChain G.Adj := by
      change ((y :: cr) ++ [x]).IsChain G.Adj
      rw [isChain_append_iff]
      refine ⟨List.IsChain.cons_of_ne_nil hne' hc'.2.2.1 hy_cr, List.IsChain.singleton x, fun a ha b hb => ?_⟩
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil y cr), List.getLast_cons hne'] at ha
      cases ha; simp at hb; subst hb; exact hx_cr
    exact walk_of_simplePath_len10 G hcard p10 ⟨by simp [p10], hnd10, hch10⟩
      (by simp only [p10, List.length_append, List.length_cons]; rw [show cr.length = c.length from hlen', hlen8]; simp)


private lemma fin7_disjoint_pairs (a₁ a₂ b₁ b₂ : Fin 7)
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) (h11 : a₁ ≠ b₁) (h12 : a₁ ≠ b₂)
    (h21 : a₂ ≠ b₁) (h22 : a₂ ≠ b₂) :
    (b₁ = a₁ + 1 ∨ b₁ = a₁ + 2 ∨ a₁ = b₁ + 1 ∨ a₁ = b₁ + 2) ∨
    (b₂ = a₁ + 1 ∨ b₂ = a₁ + 2 ∨ a₁ = b₂ + 1 ∨ a₁ = b₂ + 2) ∨
    (b₁ = a₂ + 1 ∨ b₁ = a₂ + 2 ∨ a₂ = b₁ + 1 ∨ a₂ = b₁ + 2) ∨
    (b₂ = a₂ + 1 ∨ b₂ = a₂ + 2 ∨ a₂ = b₂ + 1 ∨ a₂ = b₂ + 2) := by
  revert a₁ a₂ b₁ b₂; decide

private lemma fin7_triple (a b c : Fin 7) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    b = a + 1 ∨ b = a + 2 ∨ a = b + 1 ∨ a = b + 2 ∨
    c = a + 1 ∨ c = a + 2 ∨ a = c + 1 ∨ a = c + 2 ∨
    c = b + 1 ∨ c = b + 2 ∨ b = c + 1 ∨ b = c + 2 := by
  revert a b c; decide

private lemma fin6_pair_adj (S : Finset (Fin 6)) (hS : S.card = 4) :
    ∃ i ∈ S, i + 1 ∈ S := by
  by_contra! hno
  let S1 := S.image (· + (1 : Fin 6))
  have hS1 : S1.card = 4 := Finset.card_image_of_injective S (add_left_injective 1) |>.trans hS
  have hdisj : Disjoint S S1 := by
    rw [Finset.disjoint_left]
    intro x hx hx1
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx1
    exact hno i hi hx
  have hle := Finset.card_le_univ (S ∪ S1)
  rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hle
  omega

private lemma cycle_splice_both {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {c mid : List V} (hc : SimpleCycle G c) {u v : V}
    (hu : u ∈ c) (hv : v ∈ c) (huv : u ≠ v)
    (hnd : (u :: mid ++ [v]).Nodup) (hch : (u :: mid ++ [v]).IsChain G.Adj)
    (hdisj : ∀ z ∈ mid, z ∉ c) (hmid_pos : 1 ≤ mid.length) :
    ∃ s1 s2 : List V, s1.length + s2.length + 2 = c.length ∧
      SimpleCycle G (u :: mid ++ v :: s2) ∧
      (u :: mid ++ v :: s2).length = mid.length + 2 + s2.length ∧
      SimpleCycle G (v :: mid.reverse ++ u :: s1) ∧
      (v :: mid.reverse ++ u :: s1).length = mid.length + 2 + s1.length := by
  obtain ⟨rest, hc', hlen', hmem'⟩ := simpleCycle_rotate_head hc hu
  have hv_rest : v ∈ rest := by
    rcases List.mem_cons.mp ((hmem' v).mpr hv) with h | h
    · exact absurd h.symm huv
    · exact h
  obtain ⟨s1, s2, hs⟩ := List.append_of_mem hv_rest
  have hsum : s1.length + s2.length + 2 = c.length := by
    have := hlen'
    rw [hs] at this
    simp at this
    omega
  have hrest_nd : (u :: (s1 ++ v :: s2)).Nodup := hs ▸ hc'.2.1
  have hrest_ch : (u :: (s1 ++ v :: s2)).IsChain G.Adj := hs ▸ hc'.2.2.1
  have hrest_adj : G.Adj ((u :: (s1 ++ v :: s2)).getLast (by simp)) u := by
    have := hc'.2.2.2.2
    simp only [hs] at this
    exact this
  have hs1_nd : s1.Nodup := (List.nodup_cons.mp hrest_nd).2.sublist (by simp)
  have hs2_nd : s2.Nodup := (List.nodup_cons.mp hrest_nd).2.sublist (by simp)
  have hmid_nd : mid.Nodup := (List.nodup_cons.mp hnd).2.sublist (by simp)
  have hmid_ch : mid.IsChain G.Adj := (isChain_append_iff.mp hch.of_cons).1
  have h_u_mid : u ∉ mid := fun h => by
    have := List.nodup_cons.mp hnd
    exact this.1 (List.mem_append_left [v] h)
  have h_v_mid : v ∉ mid := fun h => hdisj v h hv
  have h_u_s2 : u ∉ s2 := fun h =>
    (List.nodup_cons.mp hrest_nd).1 (List.mem_append_right s1 (List.mem_cons_of_mem v h))
  have h_v_s2 : v ∉ s2 := by
    have h1 := (List.nodup_cons.mp hrest_nd).2
    rw [List.nodup_append] at h1
    exact (List.nodup_cons.mp h1.2.1).1
  have h_u_s1 : u ∉ s1 := fun h => (List.nodup_cons.mp hrest_nd).1 (List.mem_append_left _ h)
  have h_v_s1 : v ∉ s1 := by
    have h1 := (List.nodup_cons.mp hrest_nd).2
    rw [List.nodup_append] at h1
    intro hmem
    exact h1.2.2 v hmem v List.mem_cons_self rfl
  have h_mid_s1 : ∀ x ∈ mid, x ∉ s1 := fun x hx hxs =>
    hdisj x hx ((hmem' x).mp (List.mem_cons_of_mem u (hs ▸ List.mem_append_left _ hxs)))
  have h_mid_s2 : ∀ x ∈ mid, x ∉ s2 := fun x hx hxs =>
    hdisj x hx ((hmem' x).mp (List.mem_cons_of_mem u (hs ▸ List.mem_append_right s1 (List.mem_cons_of_mem v hxs))))
  have hc1 : SimpleCycle G (u :: mid ++ v :: s2) := by
    have hne1 : u :: mid ++ v :: s2 ≠ [] := by simp
    have hnd1 : (u :: mid ++ v :: s2).Nodup := by
      change ((u :: mid) ++ (v :: s2)).Nodup
      rw [List.nodup_append]
      refine ⟨List.nodup_cons.mpr ⟨h_u_mid, hmid_nd⟩, List.nodup_cons.mpr ⟨h_v_s2, hs2_nd⟩,
        fun x hx y hy heq => ?_⟩
      subst heq
      rcases List.mem_cons.mp hx with rfl | hxm
      · rcases List.mem_cons.mp hy with huy | hus2
        · exact huv huy
        · exact h_u_s2 hus2
      · rcases List.mem_cons.mp hy with hxy | hxs2
        · subst hxy; exact h_v_mid hxm
        · exact h_mid_s2 x hxm hxs2
    have hch_vs2 : (v :: s2).IsChain G.Adj := (hrest_ch.of_cons).right_of_append
    have hch1 : (u :: mid ++ v :: s2).IsChain G.Adj := by
      change ((u :: mid) ++ (v :: s2)).IsChain G.Adj
      rw [isChain_append_iff]
      refine ⟨?_, hch_vs2, fun a ha b hb => ?_⟩
      · exact (isChain_append_iff.mp hch).1
      · rw [List.head?_eq_some_head (by simp)] at hb
        cases hb
        cases mid with
        | nil =>
          simp only [List.getLast?_singleton] at ha; cases ha
          simpa using hch.rel
        | cons z zs =>
          have := isChain_append_iff.mp hch.of_cons
          exact this.2.2 a (by simpa using ha) v (by simp)
    have hadj1 : G.Adj ((u :: mid ++ v :: s2).getLast hne1) ((u :: mid ++ v :: s2).head hne1) := by
      have hh1 : (u :: mid ++ v :: s2).head hne1 = u := rfl
      rw [hh1]
      cases s2 with
      | nil =>
        have hl1 : (u :: mid ++ [v]).getLast hne1 = v := by
          change ((u :: mid) ++ [v]).getLast hne1 = v
          exact List.getLast_append_singleton (u :: mid)
        rw [hl1]
        have hlast_v : (u :: (s1 ++ [v])).getLast (by simp) = v :=
          List.getLast_append_singleton (u :: s1)
        simpa [hlast_v] using hrest_adj
      | cons w ws =>
        have hl1 : (u :: mid ++ v :: w :: ws).getLast hne1 = (v :: w :: ws).getLast (by simp) := by
          change ((u :: mid) ++ (v :: w :: ws)).getLast hne1 = (v :: w :: ws).getLast (by simp)
          exact List.getLast_append_of_right_ne_nil (u :: mid) (v :: w :: ws) (by simp)
        rw [hl1]
        have hlast_w : (u :: (s1 ++ v :: w :: ws)).getLast (by simp) = (v :: w :: ws).getLast (by simp) := by
          change ((u :: s1) ++ (v :: w :: ws)).getLast (by simp) = (v :: w :: ws).getLast (by simp)
          exact List.getLast_append_of_right_ne_nil (u :: s1) (v :: w :: ws) (by simp)
        simpa [hlast_w] using hrest_adj
    exact ⟨by simp; omega, hnd1, hch1, hne1, hadj1⟩
  have hc2 : SimpleCycle G (v :: mid.reverse ++ u :: s1) := by
    have hne2 : v :: mid.reverse ++ u :: s1 ≠ [] := by simp
    have hnd2 : (v :: mid.reverse ++ u :: s1).Nodup := by
      change ((v :: mid.reverse) ++ (u :: s1)).Nodup
      rw [List.nodup_append]
      refine ⟨List.nodup_cons.mpr ⟨fun h => h_v_mid (List.mem_reverse.mp h), List.nodup_reverse.mpr hmid_nd⟩,
        List.nodup_cons.mpr ⟨h_u_s1, hs1_nd⟩, fun x hx y hy heq => ?_⟩
      subst heq
      rcases List.mem_cons.mp hx with rfl | hxm
      · rcases List.mem_cons.mp hy with hvu | hvs1
        · exact huv hvu.symm
        · exact h_v_s1 hvs1
      · rw [List.mem_reverse] at hxm
        rcases List.mem_cons.mp hy with hxu | hxs1
        · subst hxu; exact h_u_mid hxm
        · exact h_mid_s1 x hxm hxs1
    have hch_us1 : (u :: s1).IsChain G.Adj := (isChain_append_iff.mp hrest_ch).1
    have hch_vmid : (v :: mid.reverse).IsChain G.Adj := by
      have hrev := List.isChain_reverse.mpr (hch.of_cons.imp (fun _ _ h => h.symm))
      simpa [List.reverse_append] using hrev
    have hch2 : (v :: mid.reverse ++ u :: s1).IsChain G.Adj := by
      change ((v :: mid.reverse) ++ (u :: s1)).IsChain G.Adj
      rw [isChain_append_iff]
      refine ⟨hch_vmid, hch_us1, fun a ha b hb => ?_⟩
      rw [List.head?_eq_some_head (by simp)] at hb
      cases hb
      cases mid with
      | nil =>
        simp only [List.reverse_nil, List.getLast?_singleton] at ha; cases ha
        simpa using hch.rel.symm
      | cons z zs =>
        have hrev_ne : (z :: zs).reverse ≠ [] := by simp
        have hget : (v :: (z :: zs).reverse).getLast? = some z := by
          rw [List.getLast?_eq_some_getLast (by simp), List.getLast_cons hrev_ne,
            List.getLast_reverse (by simp)]
          rfl
        rw [hget] at ha; cases ha
        exact hch.rel.symm
    have hadj2 : G.Adj ((v :: mid.reverse ++ u :: s1).getLast hne2) ((v :: mid.reverse ++ u :: s1).head hne2) := by
      have hh2 : (v :: mid.reverse ++ u :: s1).head hne2 = v := rfl
      rw [hh2]
      cases s1 with
      | nil =>
        have hl2 : (v :: mid.reverse ++ [u]).getLast hne2 = u := by
          change ((v :: mid.reverse) ++ [u]).getLast hne2 = u
          exact List.getLast_append_singleton (v :: mid.reverse)
        rw [hl2]
        exact (by simpa using hrest_ch.rel : G.Adj u v)
      | cons w ws =>
        have hl2 : (v :: mid.reverse ++ u :: w :: ws).getLast hne2 = (u :: w :: ws).getLast (by simp) := by
          change ((v :: mid.reverse) ++ (u :: w :: ws)).getLast hne2 = (u :: w :: ws).getLast (by simp)
          exact List.getLast_append_of_right_ne_nil (v :: mid.reverse) (u :: w :: ws) (by simp)
        rw [hl2]
        have hrest_app : ((u :: w :: ws) ++ (v :: s2)).IsChain G.Adj := hrest_ch
        have := isChain_append_iff.mp hrest_app
        have hgu : (u :: w :: ws).getLast (by simp) ∈ (u :: w :: ws).getLast? :=
          List.getLast?_eq_some_getLast (by simp)
        exact this.2.2 _ hgu v (by simp)
    exact ⟨by simp; omega, hnd2, hch2, hne2, hadj2⟩
  refine ⟨s1, s2, hsum, hc1, by simp; omega, hc2, by simp; omega⟩

private lemma fin7_splice {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {c p : List V} (hc : SimpleCycle G c) (hlen7 : c.length = 7)
    (hmaxc : ∀ c' : List V, SimpleCycle G c' → c'.length ≤ c.length)
    (i j : Fin 7) (hp_ne : p ≠ []) (hp_nd : p.Nodup) (hp_ch : p.IsChain G.Adj)
    (hp_disj : ∀ z ∈ p, z ∉ c)
    (hi : G.Adj (p.head hp_ne) ((c)[i.val]'(by omega)))
    (hj : G.Adj (p.getLast hp_ne) ((c)[j.val]'(by omega)))
    (hp_len : 2 ≤ p.length)
    (hclose : j = i + 1 ∨ j = i + 2 ∨ i = j + 1 ∨ i = j + 2) : False := by
  have hi_lt : i.val < c.length := by omega
  have hj_lt : j.val < c.length := by omega
  rcases hclose with h | h | h | h
  · have hmod : j.val = (i.val + 1) % c.length := by rw [hlen7, h, Fin.val_add]; simp
    have hj' : G.Adj (p.getLast hp_ne) ((c)[(i.val + 1) % c.length]'(Nat.mod_lt _ (by omega))) := by
      simpa [hmod] using hj
    obtain ⟨c', hc', hlen'⟩ := cycle_of_adj_insert hc i.val hi_lt hp_ne hp_nd hp_ch hp_disj hi.symm hj'
    have := hmaxc c' hc'; omega
  · have hmod : j.val = (i.val + 2) % c.length := by rw [hlen7, h, Fin.val_add]; simp
    have hj' : G.Adj (p.getLast hp_ne) ((c)[(i.val + 2) % c.length]'(Nat.mod_lt _ (by omega))) := by
      simpa [hmod] using hj
    obtain ⟨c', hc', hlen'⟩ := cycle_of_dist2_insert hc i.val hi_lt hp_ne hp_nd hp_ch hp_disj hi.symm hj'
    have := hmaxc c' hc'; omega
  · have hp_rev := simplePath_reverse ⟨hp_ne, hp_nd, hp_ch⟩
    have hmod : i.val = (j.val + 1) % c.length := by rw [hlen7, h, Fin.val_add]; simp
    have hi' : G.Adj (p.reverse.getLast hp_rev.1) ((c)[(j.val + 1) % c.length]'(Nat.mod_lt _ (by omega))) := by
      rw [List.getLast_reverse (by simp [hp_ne])]; simpa [hmod] using hi
    have hj' : G.Adj ((c)[j.val]'hj_lt) (p.reverse.head hp_rev.1) := by
      rw [List.head_reverse (by simp [hp_ne])]; exact hj.symm
    obtain ⟨c', hc', hlen'⟩ := cycle_of_adj_insert hc j.val hj_lt hp_rev.1 hp_rev.2.1 hp_rev.2.2
      (fun z hz => hp_disj z (List.mem_reverse.mp hz)) hj' hi'
    have := hmaxc c' hc'; simp only [List.length_reverse] at hlen'; omega
  · have hp_rev := simplePath_reverse ⟨hp_ne, hp_nd, hp_ch⟩
    have hmod : i.val = (j.val + 2) % c.length := by rw [hlen7, h, Fin.val_add]; simp
    have hi' : G.Adj (p.reverse.getLast hp_rev.1) ((c)[(j.val + 2) % c.length]'(Nat.mod_lt _ (by omega))) := by
      rw [List.getLast_reverse (by simp [hp_ne])]; simpa [hmod] using hi
    have hj' : G.Adj ((c)[j.val]'hj_lt) (p.reverse.head hp_rev.1) := by
      rw [List.head_reverse (by simp [hp_ne])]; exact hj.symm
    obtain ⟨c', hc', hlen'⟩ := cycle_of_dist2_insert hc j.val hj_lt hp_rev.1 hp_rev.2.1 hp_rev.2.2
      (fun z hz => hp_disj z (List.mem_reverse.mp hz)) hj' hi'
    have := hmaxc c' hc'; simp only [List.length_reverse] at hlen'; omega

private lemma absurd_cycle_seven {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v = 3)
    (hcard : Fintype.card V = 10)
    (c : List V) (hc : SimpleCycle G c) (hlen7 : c.length = 7)
    (hmaxc : ∀ c' : List V, SimpleCycle G c' → c'.length ≤ c.length) : False := by
  let R := Finset.univ \ c.toFinset
  have hRcard : R.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      List.toFinset_card_of_nodup hc.2.1, hlen7]
  obtain ⟨x, y, z, hxy, hxz, hyz, hR⟩ := Finset.card_eq_three.mp hRcard
  have h_nc : ∀ u ∈ R, u ∉ c := fun u hu huc => (Finset.mem_sdiff.mp hu).2 (List.mem_toFinset.mpr huc)
  have hx_nc : x ∉ c := h_nc x (by rw [hR]; simp)
  have hy_nc : y ∉ c := h_nc y (by rw [hR]; simp)
  have hz_nc : z ∉ c := h_nc z (by rw [hR]; simp)
  have c_idx_of_adj : ∀ u, u ∉ c → ∀ w, G.Adj u w → w ∈ c → ∃ i : Fin 7, (c)[i.val]'(by omega) = w := by
    intro u _ w _ hwc
    exact ⟨⟨c.idxOf w, by rw [← hlen7]; exact List.idxOf_lt_length_of_mem hwc⟩, List.getElem_idxOf (List.idxOf_lt_length_of_mem hwc)⟩
  have c_nbr_disj : ∀ u v : V, u ≠ v → u ∉ c → v ∉ c → ∀ i j : Fin 7,
      G.Adj u ((c)[i.val]'(by omega)) → G.Adj v ((c)[j.val]'(by omega)) → i ≠ j := by
    intro u v huv hunc hvnc i j hui hvj hij
    subst hij
    have hle1 := cycle_vertex_max_one_outside G hdeg hc i.val (by omega)
    have hsub2 : ({u, v} : Finset V) ⊆ (G.neighborFinset ((c)[i.val]'(by omega))).filter (· ∉ c) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨(mem_neighborFinset G _ _).mpr hui.symm, hunc⟩
      · exact Finset.mem_filter.mpr ⟨(mem_neighborFinset G _ _).mpr hvj.symm, hvnc⟩
    have h2 := Finset.card_le_card hsub2
    rw [Finset.card_pair huv] at h2
    omega
  have c_nbr_count_ge : ∀ u a b : V, u ∈ R → a ∈ R → b ∈ R → u ≠ a → u ≠ b → a ≠ b →
      let k := (Finset.univ.filter fun i : Fin 7 => G.Adj u ((c)[i.val]'(by omega))).card
      (¬ G.Adj u a → ¬ G.Adj u b → k = 3) ∧
      ((¬ G.Adj u a ∨ ¬ G.Adj u b) → 2 ≤ k) ∧
      1 ≤ k := by
    intro u a b huR haR hbR hua hub hab
    have hRsub : R = {u, a, b} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      · have : ({u, a, b} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hua, hub]), Finset.card_pair hab]
        omega
    let S := (G.neighborFinset u).filter (· ∈ c)
    have hS_eq : S.card = (Finset.univ.filter fun i : Fin 7 => G.Adj u ((c)[i.val]'(by omega))).card := by
      have himg : (Finset.univ.filter fun i : Fin 7 => G.Adj u ((c)[i.val]'(by omega))).image
          (fun i : Fin 7 => (c)[i.val]'(by omega)) = S := by
        ext w
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset, S]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨hi, List.getElem_mem _⟩
        · rintro ⟨huw, hwc⟩
          refine ⟨⟨c.idxOf w, by rw [← hlen7]; exact List.idxOf_lt_length_of_mem hwc⟩, ?_, List.getElem_idxOf (List.idxOf_lt_length_of_mem hwc)⟩
          simpa [List.getElem_idxOf (List.idxOf_lt_length_of_mem hwc)] using huw
      have hinj : Function.Injective (fun i : Fin 7 => (c)[i.val]'(by omega)) := by
        intro i j heq; exact Fin.ext (congrArg (Fin.val : Fin c.length → ℕ) (List.nodup_iff_injective_getElem.mp hc.2.1 (show (c)[(⟨i.val, by omega⟩ : Fin c.length).val] = (c)[(⟨j.val, by omega⟩ : Fin c.length).val] from heq)))
      rw [← Finset.card_image_of_injective _ hinj, himg]
    have hnf_sub : (G.neighborFinset u).filter (· ∉ c) ⊆ {a, b} := by
      intro w hw
      have hwa := (mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hw).1
      have hwc := (Finset.mem_filter.mp hw).2
      have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hwc (List.mem_toFinset.mp h)⟩
      rw [hRsub] at hwR
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwR ⊢
      rcases hwR with rfl | rfl | rfl
      · exact absurd hwa (G.loopless.irrefl _)
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hsum := Finset.card_filter_add_card_filter_not (s := G.neighborFinset u) (p := (· ∈ c))
    rw [G.card_neighborFinset_eq_degree, hdeg] at hsum
    have hout2 : ((G.neighborFinset u).filter (· ∉ c)).card ≤ 2 :=
      (Finset.card_le_card hnf_sub).trans Finset.card_le_two
    refine ⟨fun hna hnb => ?_, fun hor => ?_, by dsimp only [S] at hS_eq; rw [← hS_eq]; omega⟩
    · have h0 : (G.neighborFinset u).filter (· ∉ c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w hw hwc
        have hmem := hnf_sub (Finset.mem_filter.mpr ⟨hw, hwc⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact hna ((mem_neighborFinset G _ _).mp hw)
        · exact hnb ((mem_neighborFinset G _ _).mp hw)
      rw [h0, Finset.card_empty] at hsum; dsimp only [S] at hS_eq; rw [← hS_eq]; omega
    · have hle1 : ((G.neighborFinset u).filter (· ∉ c)).card ≤ 1 := by
        rcases hor with hna | hnb
        · have hs : (G.neighborFinset u).filter (· ∉ c) ⊆ {b} := by
            intro w hw
            have hmem := hnf_sub hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
            rcases hmem with rfl | rfl
            · exact absurd ((mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hw).1) hna
            · rfl
          exact (Finset.card_le_card hs).trans (by simp)
        · have hs : (G.neighborFinset u).filter (· ∉ c) ⊆ {a} := by
            intro w hw
            have hmem := hnf_sub hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
            rcases hmem with rfl | rfl
            · rfl
            · exact absurd ((mem_neighborFinset G _ _).mp (Finset.mem_filter.mp hw).1) hnb
          exact (Finset.card_le_card hs).trans (by simp)
      dsimp only [S] at hS_eq; rw [← hS_eq]; omega
  have pair_bridge : ∀ u v : V, u ∈ R → v ∈ R → u ≠ v →
      (∃ p : List V, 2 ≤ p.length ∧ p.Nodup ∧ p.IsChain G.Adj ∧
        (∀ w ∈ p, w ∉ c) ∧ ∃ hp : p ≠ [], p.head hp = u ∧ p.getLast hp = v) →
      2 ≤ (Finset.univ.filter fun i : Fin 7 => G.Adj u ((c)[i.val]'(by omega))).card →
      2 ≤ (Finset.univ.filter fun i : Fin 7 => G.Adj v ((c)[i.val]'(by omega))).card →
      False := by
    intro u v huR hvR huv ⟨p, hplen, hpnd, hpch, hpdisj, hpne, hphd, hplt⟩ hAu hAv
    obtain ⟨Au2, hAu_sub, hAu_card⟩ := Finset.exists_subset_card_eq hAu
    obtain ⟨Av2, hAv_sub, hAv_card⟩ := Finset.exists_subset_card_eq hAv
    obtain ⟨a₁, a₂, ha₁₂, hAu_eq⟩ := Finset.card_eq_two.mp hAu_card
    obtain ⟨b₁, b₂, hb₁₂, hAv_eq⟩ := Finset.card_eq_two.mp hAv_card
    have ha₁ : G.Adj u ((c)[a₁.val]'(by omega)) := (Finset.mem_filter.mp (hAu_sub (by rw [hAu_eq]; simp))).2
    have ha₂ : G.Adj u ((c)[a₂.val]'(by omega)) := (Finset.mem_filter.mp (hAu_sub (by rw [hAu_eq]; simp))).2
    have hb₁ : G.Adj v ((c)[b₁.val]'(by omega)) := (Finset.mem_filter.mp (hAv_sub (by rw [hAv_eq]; simp))).2
    have hb₂ : G.Adj v ((c)[b₂.val]'(by omega)) := (Finset.mem_filter.mp (hAv_sub (by rw [hAv_eq]; simp))).2
    have hunc := h_nc u huR
    have hvnc := h_nc v hvR
    have h11 := c_nbr_disj u v huv hunc hvnc a₁ b₁ ha₁ hb₁
    have h12 := c_nbr_disj u v huv hunc hvnc a₁ b₂ ha₁ hb₂
    have h21 := c_nbr_disj u v huv hunc hvnc a₂ b₁ ha₂ hb₁
    have h22 := c_nbr_disj u v huv hunc hvnc a₂ b₂ ha₂ hb₂
    rcases fin7_disjoint_pairs a₁ a₂ b₁ b₂ ha₁₂ hb₁₂ h11 h12 h21 h22 with h | h | h | h
    · exact fin7_splice hc hlen7 hmaxc a₁ b₁ hpne hpnd hpch hpdisj (hphd ▸ ha₁) (hplt ▸ hb₁) hplen h
    · exact fin7_splice hc hlen7 hmaxc a₁ b₂ hpne hpnd hpch hpdisj (hphd ▸ ha₁) (hplt ▸ hb₂) hplen h
    · exact fin7_splice hc hlen7 hmaxc a₂ b₁ hpne hpnd hpch hpdisj (hphd ▸ ha₂) (hplt ▸ hb₁) hplen h
    · exact fin7_splice hc hlen7 hmaxc a₂ b₂ hpne hpnd hpch hpdisj (hphd ▸ ha₂) (hplt ▸ hb₂) hplen h
  have hxR : x ∈ R := by rw [hR]; simp
  have hyR : y ∈ R := by rw [hR]; simp
  have hzR : z ∈ R := by rw [hR]; simp
  by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj y z <;> by_cases h3 : G.Adj x z
  · -- K_3 on x, y, z
    have hcx := (c_nbr_count_ge x y z hxR hyR hzR hxy hxz hyz).2.2
    have hcy := (c_nbr_count_ge y x z hyR hxR hzR hxy.symm hyz hxz).2.2
    have hcz := (c_nbr_count_ge z x y hzR hxR hyR hxz.symm hyz.symm hxy).2.2
    obtain ⟨ix, hix⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i : Fin 7 => G.Adj x ((c)[i.val]'(by omega))).card)
    obtain ⟨iy, hiy⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i : Fin 7 => G.Adj y ((c)[i.val]'(by omega))).card)
    obtain ⟨iz, hiz⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i : Fin 7 => G.Adj z ((c)[i.val]'(by omega))).card)
    have hx_adj : G.Adj x ((c)[ix.val]'(by omega)) := (Finset.mem_filter.mp hix).2
    have hy_adj : G.Adj y ((c)[iy.val]'(by omega)) := (Finset.mem_filter.mp hiy).2
    have hz_adj : G.Adj z ((c)[iz.val]'(by omega)) := (Finset.mem_filter.mp hiz).2
    have hxy_i := c_nbr_disj x y hxy hx_nc hy_nc ix iy hx_adj hy_adj
    have hxz_i := c_nbr_disj x z hxz hx_nc hz_nc ix iz hx_adj hz_adj
    have hyz_i := c_nbr_disj y z hyz hy_nc hz_nc iy iz hy_adj hz_adj
    have h_tri : ∀ a b w : V, a ∈ R → b ∈ R → w ∈ R → a ≠ b → a ≠ w → b ≠ w →
        G.Adj a w → G.Adj w b → ∀ ia ib : Fin 7,
        G.Adj a ((c)[ia.val]'(by omega)) → G.Adj b ((c)[ib.val]'(by omega)) →
        (ib = ia + 1 ∨ ib = ia + 2 ∨ ia = ib + 1 ∨ ia = ib + 2) → False := by
      intro a b w haR hbR hwR hab haw hbw h_aw h_wb ia ib ha_adj hb_adj hcl
      let p := [a, w, b]
      have hpnd : p.Nodup := by simp [p, hab, haw, hbw.symm]
      have hpch : p.IsChain G.Adj := List.IsChain.cons_of_ne_nil (by simp)
        (List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.singleton b) h_wb) h_aw
      have hpdisj : ∀ q ∈ p, q ∉ c := fun q hq => by
        simp [p] at hq; rcases hq with rfl | rfl | rfl <;> exact h_nc _ (by assumption)
      exact fin7_splice hc hlen7 hmaxc ia ib (by simp [p]) hpnd hpch hpdisj ha_adj hb_adj (by simp [p]) hcl
    rcases fin7_triple ix iy iz hxy_i hxz_i hyz_i with
      h | h | h | h | h | h | h | h | h | h | h | h
    · exact h_tri x y z hxR hyR hzR hxy hxz hyz h3 h2.symm ix iy hx_adj hy_adj (Or.inl h)
    · exact h_tri x y z hxR hyR hzR hxy hxz hyz h3 h2.symm ix iy hx_adj hy_adj (Or.inr (Or.inl h))
    · exact h_tri x y z hxR hyR hzR hxy hxz hyz h3 h2.symm ix iy hx_adj hy_adj (Or.inr (Or.inr (Or.inl h)))
    · exact h_tri x y z hxR hyR hzR hxy hxz hyz h3 h2.symm ix iy hx_adj hy_adj (Or.inr (Or.inr (Or.inr h)))
    · exact h_tri x z y hxR hzR hyR hxz hxy hyz.symm h1 h2 ix iz hx_adj hz_adj (Or.inl h)
    · exact h_tri x z y hxR hzR hyR hxz hxy hyz.symm h1 h2 ix iz hx_adj hz_adj (Or.inr (Or.inl h))
    · exact h_tri x z y hxR hzR hyR hxz hxy hyz.symm h1 h2 ix iz hx_adj hz_adj (Or.inr (Or.inr (Or.inl h)))
    · exact h_tri x z y hxR hzR hyR hxz hxy hyz.symm h1 h2 ix iz hx_adj hz_adj (Or.inr (Or.inr (Or.inr h)))
    · exact h_tri y z x hyR hzR hxR hyz hxy.symm hxz.symm h1.symm h3 iy iz hy_adj hz_adj (Or.inl h)
    · exact h_tri y z x hyR hzR hxR hyz hxy.symm hxz.symm h1.symm h3 iy iz hy_adj hz_adj (Or.inr (Or.inl h))
    · exact h_tri y z x hyR hzR hxR hyz hxy.symm hxz.symm h1.symm h3 iy iz hy_adj hz_adj (Or.inr (Or.inr (Or.inl h)))
    · exact h_tri y z x hyR hzR hxR hyz hxy.symm hxz.symm h1.symm h3 iy iz hy_adj hz_adj (Or.inr (Or.inr (Or.inr h)))
  · -- P_3: x - y - z, not x ~ z
    exact pair_bridge x z hxR hzR hxz
      ⟨[x, y, z], by simp, by simp [hxy, hxz, hyz],
        List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.singleton z) h2) h1,
        fun w hw => by simp at hw; rcases hw with rfl | rfl | rfl <;> assumption,
        by simp, rfl, rfl⟩
      ((c_nbr_count_ge x y z hxR hyR hzR hxy hxz hyz).2.1 (Or.inr h3))
      ((c_nbr_count_ge z x y hzR hxR hyR hxz.symm hyz.symm hxy).2.1 (Or.inl (fun h => h3 h.symm)))
  · -- P_3: y - x - z, not y ~ z
    exact pair_bridge y z hyR hzR hyz
      ⟨[y, x, z], by simp, by simp [hxy.symm, hyz, hxz],
        List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.singleton z) h3) h1.symm,
        fun w hw => by simp at hw; rcases hw with rfl | rfl | rfl <;> assumption,
        by simp, rfl, rfl⟩
      ((c_nbr_count_ge y x z hyR hxR hzR hxy.symm hyz hxz).2.1 (Or.inr h2))
      ((c_nbr_count_ge z x y hzR hxR hyR hxz.symm hyz.symm hxy).2.1 (Or.inr (fun h => h2 h.symm)))
  · -- K_2: x - y
    exact pair_bridge x y hxR hyR hxy
      ⟨[x, y], by simp, by simp [hxy],
        List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.singleton y) h1,
        fun w hw => by simp at hw; rcases hw with rfl | rfl <;> assumption,
        by simp, rfl, rfl⟩
      ((c_nbr_count_ge x y z hxR hyR hzR hxy hxz hyz).2.1 (Or.inr h3))
      ((c_nbr_count_ge y x z hyR hxR hzR hxy.symm hyz hxz).2.1 (Or.inr h2))
  · -- P_3: x - z - y, not x ~ y
    exact pair_bridge x y hxR hyR hxy
      ⟨[x, z, y], by simp, by simp [hxz, hxy, hyz.symm],
        List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.singleton y) h2.symm) h3,
        fun w hw => by simp at hw; rcases hw with rfl | rfl | rfl <;> assumption,
        by simp, rfl, rfl⟩
      ((c_nbr_count_ge x y z hxR hyR hzR hxy hxz hyz).2.1 (Or.inl h1))
      ((c_nbr_count_ge y x z hyR hxR hzR hxy.symm hyz hxz).2.1 (Or.inl (fun h => h1 h.symm)))
  · -- K_2: y - z
    exact pair_bridge y z hyR hzR hyz
      ⟨[y, z], by simp, by simp [hyz],
        List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.singleton z) h2,
        fun w hw => by simp at hw; rcases hw with rfl | rfl <;> assumption,
        by simp, rfl, rfl⟩
      ((c_nbr_count_ge y x z hyR hxR hzR hxy.symm hyz hxz).2.1 (Or.inl (fun h => h1 h.symm)))
      ((c_nbr_count_ge z x y hzR hxR hyR hxz.symm hyz.symm hxy).2.1 (Or.inl (fun h => h3 h.symm)))
  · -- K_2: x - z
    exact pair_bridge x z hxR hzR hxz
      ⟨[x, z], by simp, by simp [hxz],
        List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.singleton z) h3,
        fun w hw => by simp at hw; rcases hw with rfl | rfl <;> assumption,
        by simp, rfl, rfl⟩
      ((c_nbr_count_ge x y z hxR hyR hzR hxy hxz hyz).2.1 (Or.inl h1))
      ((c_nbr_count_ge z x y hzR hxR hyR hxz.symm hyz.symm hxy).2.1 (Or.inr (fun h => h2 h.symm)))
  · -- Empty R: sum of c-neighbor sets = 9 ≤ 7
    let Sx := Finset.univ.filter fun i : Fin 7 => G.Adj x ((c)[i.val]'(by omega))
    let Sy := Finset.univ.filter fun i : Fin 7 => G.Adj y ((c)[i.val]'(by omega))
    let Sz := Finset.univ.filter fun i : Fin 7 => G.Adj z ((c)[i.val]'(by omega))
    have hSx : Sx.card = 3 := (c_nbr_count_ge x y z hxR hyR hzR hxy hxz hyz).1 h1 h3
    have hSy : Sy.card = 3 := (c_nbr_count_ge y x z hyR hxR hzR hxy.symm hyz hxz).1 (fun h => h1 h.symm) h2
    have hSz : Sz.card = 3 := (c_nbr_count_ge z x y hzR hxR hyR hxz.symm hyz.symm hxy).1 (fun h => h3 h.symm) (fun h => h2 h.symm)
    have hdxy : Disjoint Sx Sy := Finset.disjoint_left.mpr fun i hi1 hi2 =>
      c_nbr_disj x y hxy hx_nc hy_nc i i (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2 rfl
    have hdxz : Disjoint Sx Sz := Finset.disjoint_left.mpr fun i hi1 hi2 =>
      c_nbr_disj x z hxz hx_nc hz_nc i i (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2 rfl
    have hdyz : Disjoint Sy Sz := Finset.disjoint_left.mpr fun i hi1 hi2 =>
      c_nbr_disj y z hyz hy_nc hz_nc i i (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2 rfl
    have hle := Finset.card_le_univ (Sx ∪ Sy ∪ Sz)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdxz, hdyz⟩),
      Finset.card_union_of_disjoint hdxy, Fintype.card_fin] at hle
    omega

private lemma induce_path_list {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (R : Finset V) {a b : V} (ha : a ∈ R) (hb : b ∈ R)
    (hreach : (G.induce (R : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    ∃ p : List V, p ≠ [] ∧ p.Nodup ∧ p.IsChain G.Adj ∧
      (∀ w ∈ p, w ∈ R) ∧ ∃ hp : p ≠ [], p.head hp = a ∧ p.getLast hp = b := by
  obtain ⟨w⟩ := hreach
  let q := w.toPath
  let p := q.1.support.map Subtype.val
  have hp_ne : p ≠ [] := by rw [ne_eq, List.map_eq_nil_iff]; exact Walk.support_ne_nil q.1
  have hp_nd : p.Nodup := List.Nodup.map Subtype.val_injective q.2.support_nodup
  have hp_ch : p.IsChain G.Adj := by
    have hc := Walk.isChain_adj_support q.1
    exact List.isChain_map_of_isChain Subtype.val (fun u v huv => huv) hc
  have hp_sub : ∀ z ∈ p, z ∈ R := by
    intro z hz
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz
    exact y.2
  have hp_hd : p.head hp_ne = a := by
    change (q.1.support.map Subtype.val).head hp_ne = a
    rw [List.head_map hp_ne, Walk.head_support]
  have hp_lt : p.getLast hp_ne = b := by
    have hsupp := Walk.getLast_support q.1
    change (q.1.support.map Subtype.val).getLast hp_ne = b
    rw [List.getLast_map hp_ne, hsupp]
  exact ⟨p, hp_ne, hp_nd, hp_ch, hp_sub, hp_ne, hp_hd, hp_lt⟩

private lemma induce_disconnected_cut {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (R : Finset V) {a b : V} (ha : a ∈ R) (hb : b ∈ R)
    (hnot : ¬ (G.induce (R : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    ∃ K : Finset V, K ⊆ R ∧ K.Nonempty ∧ (R \ K).Nonempty ∧
      (∀ u ∈ K, ∀ v ∈ R \ K, ¬ G.Adj u v) ∧
      (∑ u ∈ R, ∑ v ∈ R, if G.Adj u v then 1 else 0) =
        (∑ u ∈ K, ∑ v ∈ K, if G.Adj u v then 1 else 0) +
        (∑ u ∈ R \ K, ∑ v ∈ R \ K, if G.Adj u v then 1 else 0) := by
  classical
  let K : Finset V := R.filter fun u =>
    if hu : u ∈ R then (G.induce (R : Set V)).Reachable ⟨a, ha⟩ ⟨u, hu⟩ else False
  have haK : a ∈ K := Finset.mem_filter.mpr ⟨ha, by simp [ha]⟩
  have hbK : b ∉ K := by
    intro h
    have h2 := (Finset.mem_filter.mp h).2
    simp only [hb, ↓reduceDIte] at h2
    exact hnot h2
  have hKR : K ⊆ R := Finset.filter_subset _ _
  have hnone : ∀ u ∈ K, ∀ v ∈ R \ K, ¬ G.Adj u v := by
    intro u hu v hv huv
    have huR : u ∈ R := hKR hu
    have hvR : v ∈ R := (Finset.mem_sdiff.mp hv).1
    have hv_nK : v ∉ K := (Finset.mem_sdiff.mp hv).2
    have hru : (G.induce (R : Set V)).Reachable ⟨a, ha⟩ ⟨u, huR⟩ := by
      have h2 := (Finset.mem_filter.mp hu).2
      simpa [huR] using h2
    have hrv : (G.induce (R : Set V)).Reachable ⟨a, ha⟩ ⟨v, hvR⟩ :=
      hru.trans (SimpleGraph.Adj.reachable (by exact huv))
    exact hv_nK (Finset.mem_filter.mpr ⟨hvR, by simpa [hvR]⟩)
  have hsum : (∑ u ∈ R, ∑ v ∈ R, if G.Adj u v then 1 else 0) =
      (∑ u ∈ K, ∑ v ∈ K, if G.Adj u v then 1 else 0) +
      (∑ u ∈ R \ K, ∑ v ∈ R \ K, if G.Adj u v then 1 else 0) := by
    have hs : ∀ u : V, (∑ v ∈ R, if G.Adj u v then 1 else 0) =
        (∑ v ∈ K, if G.Adj u v then 1 else 0) + (∑ v ∈ R \ K, if G.Adj u v then 1 else 0) := by
      intro u
      have := Finset.sum_sdiff hKR (f := fun v => if G.Adj u v then 1 else 0)
      omega
    rw [← Finset.sum_sdiff hKR (f := fun u => ∑ v ∈ R, if G.Adj u v then 1 else 0)]
    have h1 : (∑ u ∈ R \ K, ∑ v ∈ R, if G.Adj u v then 1 else 0) =
        ∑ u ∈ R \ K, ∑ v ∈ R \ K, if G.Adj u v then 1 else 0 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hs u]
      have hz : ∑ v ∈ K, (if G.Adj u v then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun v hv => if_neg (fun hadj => hnone v hv u hu hadj.symm)
      omega
    have h2 : (∑ u ∈ K, ∑ v ∈ R, if G.Adj u v then 1 else 0) =
        ∑ u ∈ K, ∑ v ∈ K, if G.Adj u v then 1 else 0 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hs u]
      have hz : ∑ v ∈ R \ K, (if G.Adj u v then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun v hv => if_neg (hnone u hu v hv)
      omega
    rw [h1, h2, add_comm]
  exact ⟨K, hKR, ⟨a, haK⟩, ⟨b, Finset.mem_sdiff.mpr ⟨hb, hbK⟩⟩, hnone, hsum⟩

private lemma all_adj_of_three_sum_six {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (T : Finset V) (hT : T.card = 3)
    (hsum : (∑ u ∈ T, ∑ v ∈ T, if G.Adj u v then 1 else 0) = 6) :
    ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v := by
  intro u hu v hv huv
  by_contra hna
  have h0u : (if G.Adj u u then 1 else 0) = 0 := if_neg (G.loopless.irrefl u)
  have hrow_u : (∑ w ∈ T, if G.Adj u w then 1 else 0) ≤ 1 := by
    have h1 := Finset.add_sum_erase T (fun w => if G.Adj u w then 1 else 0) hu
    rw [h0u, zero_add] at h1
    have h2 := Finset.add_sum_erase (T.erase u) (fun w => if G.Adj u w then 1 else 0)
      (Finset.mem_erase.mpr ⟨huv.symm, hv⟩)
    rw [if_neg hna, zero_add] at h2
    have hle : ∑ w ∈ (T.erase u).erase v, (if G.Adj u w then 1 else 0) ≤ ((T.erase u).erase v).card := by
      calc ∑ w ∈ (T.erase u).erase v, (if G.Adj u w then 1 else 0)
          ≤ ∑ _w ∈ (T.erase u).erase v, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = ((T.erase u).erase v).card := by simp
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
      Finset.card_erase_of_mem hu, hT] at hle
    omega
  have hrest : (∑ x ∈ T.erase u, ∑ w ∈ T, if G.Adj x w then 1 else 0) ≤ 4 := by
    have hle_row : ∀ x ∈ T.erase u, (∑ w ∈ T, if G.Adj x w then 1 else 0) ≤ 2 := by
      intro x hx
      have h0x : (if G.Adj x x then 1 else 0) = 0 := if_neg (G.loopless.irrefl x)
      have hx1 := Finset.add_sum_erase T (fun w => if G.Adj x w then 1 else 0)
        (Finset.mem_erase.mp hx).2
      rw [h0x, zero_add] at hx1
      have hle := Finset.sum_le_sum (s := T.erase x) (fun w _ => (by split_ifs <;> omega :
        (if G.Adj x w then 1 else 0) ≤ 1))
      rw [Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_erase.mp hx).2, hT] at hle
      omega
    calc
      (∑ x ∈ T.erase u, ∑ w ∈ T, if G.Adj x w then 1 else 0) ≤ ∑ _x ∈ T.erase u, 2 :=
        Finset.sum_le_sum hle_row
      _ = (T.erase u).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 4 := by rw [Finset.card_erase_of_mem hu, hT]
  have htot := Finset.add_sum_erase T (fun x => ∑ w ∈ T, if G.Adj x w then 1 else 0) hu
  omega

private lemma absurd_cycle_six {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hvt : IsVertexTransitive G) (hdeg : ∀ v : V, G.degree v = 3)
    (hcard : Fintype.card V = 10)
    (c : List V) (hc : SimpleCycle G c) (hlen6 : c.length = 6)
    (hmaxc : ∀ c' : List V, SimpleCycle G c' → c'.length ≤ c.length) : False := by
  let R := Finset.univ \ c.toFinset
  have hRcard : R.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
      List.toFinset_card_of_nodup hc.2.1, hlen6]
  have hRc : (Finset.univ \ R).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hRcard]; omega
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  have hcut2 := cutCount_ge_two G hconn hvt hdeg hcard R hRne hRc
  have hhs := handshaking_subset G hdeg R
  rw [hRcard] at hhs
  have hev := internal_even G R
  have hcut_le6 : cutCount G R ≤ 6 := by
    rw [← cutCount_sdiff]
    have hRsdiff : Finset.univ \ R = c.toFinset := by ext w; simp [R]
    rw [hRsdiff]
    unfold cutCount
    have hsum_c : (∑ u ∈ c.toFinset, ∑ v ∈ Finset.univ \ c.toFinset, if G.Adj u v then 1 else 0) ≤
        ∑ _u ∈ c.toFinset, 1 := by
      refine Finset.sum_le_sum fun u hu => ?_
      have hu_c : u ∈ c := List.mem_toFinset.mp hu
      have hidx := List.idxOf_lt_length_of_mem hu_c
      have hget : (c)[c.idxOf u]'hidx = u := List.getElem_idxOf (List.idxOf_lt_length_of_mem hu_c)
      have hle1 := cycle_vertex_max_one_outside G hdeg hc (c.idxOf u) hidx
      rw [hget] at hle1
      have heq_f : (∑ v ∈ Finset.univ \ c.toFinset, if G.Adj u v then 1 else 0) =
          ((G.neighborFinset u).filter (· ∉ c)).card := by
        have hnf : (Finset.univ \ c.toFinset).filter (G.Adj u) =
            (G.neighborFinset u).filter (· ∉ c) := by
          ext v; simp [mem_neighborFinset]; tauto
        rw [← Finset.sum_filter, hnf, Finset.card_eq_sum_ones]
      rw [heq_f]; exact hle1
    refine hsum_c.trans ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one, List.toFinset_card_of_nodup hc.2.1, hlen6]
  have hdisj_Rc : ∀ z ∈ R, z ∉ c := fun z hz hzc => (Finset.mem_sdiff.mp hz).2 (List.mem_toFinset.mpr hzc)
  have hadj_splice : ∀ (i : Fin 6) (p : List V), p ≠ [] → p.Nodup → p.IsChain G.Adj →
      (∀ w ∈ p, w ∈ R) → ∀ hp : p ≠ [],
      G.Adj ((c)[i.val]'(by omega)) (p.head hp) →
      G.Adj (p.getLast hp) ((c)[((i + 1 : Fin 6)).val]'(by omega)) → False := by
    intro i p hp_ne hp_nd hp_ch hp_sub hp h1 h2
    have hmod : (i + 1 : Fin 6).val = (i.val + 1) % c.length := by rw [hlen6, Fin.val_add]; simp
    have h2' : G.Adj (p.getLast hp) ((c)[(i.val + 1) % c.length]'(Nat.mod_lt _ (by omega))) := by
      simpa [hmod] using h2
    obtain ⟨c', hc', hlen'⟩ := cycle_of_adj_insert hc i.val (by omega) hp_ne hp_nd hp_ch
      (fun z hz => hdisj_Rc z (hp_sub z hz)) h1 h2'
    have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp_ne
    have := hmaxc c' hc'; omega
  rcases hev with ⟨m, hm⟩
  have hcut_cases : cutCount G R = 2 ∨ cutCount G R = 4 ∨ cutCount G R = 6 := by omega
  rcases hcut_cases with hcut2' | hcut4 | hcut6
  · -- Case cutCount G R = 2, internal sum = 10
    have hsumR : (∑ u ∈ R, ∑ v ∈ R, if G.Adj u v then 1 else 0) = 10 := by omega
    let deg_c : V → ℕ := fun u => ∑ v ∈ c.toFinset, if G.Adj u v then 1 else 0
    let deg_R : V → ℕ := fun u => ∑ v ∈ R, if G.Adj u v then 1 else 0
    have hdeg_split : ∀ u ∈ R, deg_R u + deg_c u = 3 := by
      intro u _
      have hsp : R ∪ c.toFinset = Finset.univ := by ext v; simp [R]
      have hdj : Disjoint R c.toFinset := Finset.disjoint_left.mpr fun v hv hvc =>
        (Finset.mem_sdiff.mp hv).2 hvc
      dsimp only [deg_R, deg_c]
      rw [← Finset.sum_union hdj, hsp, sum_adj_eq_degree, hdeg u]
    have hsum_c_eq : ∑ u ∈ R, deg_c u = 2 := by
      have hc_eq : Finset.univ \ R = c.toFinset := by ext v; simp [R]
      simpa [cutCount, deg_c, hc_eq] using hcut2'
    have hdeg_c_le1 : ∀ u ∈ R, deg_c u ≤ 1 := by
      intro u hu
      by_contra! hge2
      have h3 : deg_R u ≤ 1 := by have := hdeg_split u hu; omega
      have hother : ∀ v ∈ R.erase u, deg_c v = 0 := by
        intro v hv
        have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
        have hvR : v ∈ R := (Finset.mem_erase.mp hv).2
        have hle2 : deg_c u + deg_c v ≤ ∑ w ∈ R, deg_c w := by
          have hs := Finset.add_sum_erase R deg_c hu
          have hle_v : deg_c v ≤ ∑ w ∈ R.erase u, deg_c w := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
          omega
        omega
      have hdegR_3 : ∀ v ∈ R.erase u, deg_R v = 3 := by
        intro v hv
        have := hdeg_split v (Finset.mem_erase.mp hv).2
        have := hother v hv
        omega
      have hadj_u : ∀ v ∈ R.erase u, G.Adj u v := by
        intro v hv
        have hv_all : R.erase v ⊆ G.neighborFinset v := by
          intro w hw
          by_contra hna
          have hwR : w ∈ R := (Finset.mem_erase.mp hw).2
          have hv3 := hdegR_3 v hv
          have hrow : deg_R v ≤ (R.erase v).card - 1 := by
            have h0 : (if G.Adj v v then 1 else 0) = 0 := if_neg (G.loopless.irrefl v)
            have hsp := Finset.add_sum_erase R (fun z => if G.Adj v z then 1 else 0) (Finset.mem_erase.mp hv).2
            rw [h0, zero_add] at hsp
            have hsp2 := Finset.add_sum_erase (R.erase v) (fun z => if G.Adj v z then 1 else 0) hw
            rw [if_neg (fun h => hna ((mem_neighborFinset G _ _).mpr h)), zero_add] at hsp2
            have hle_sub : ∑ z ∈ (R.erase v).erase w, (if G.Adj v z then 1 else 0) ≤ ((R.erase v).erase w).card := by
              calc ∑ z ∈ (R.erase v).erase w, (if G.Adj v z then 1 else 0)
                  ≤ ∑ _z ∈ (R.erase v).erase w, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
                _ = ((R.erase v).erase w).card := by simp
            rw [Finset.card_erase_of_mem hw] at hle_sub
            change ∑ z ∈ R, (if G.Adj v z then 1 else 0) ≤ _
            omega
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mp hv).2, hRcard] at hrow
          omega
        exact (mem_neighborFinset G _ _).mp (hv_all (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1.symm, hu⟩)) |>.symm
      have hge3 : 3 ≤ deg_R u := by
        have hsum_er : ∑ v ∈ R.erase u, (if G.Adj u v then 1 else 0) ≤ deg_R u := by
          have := Finset.add_sum_erase R (fun v => if G.Adj u v then 1 else 0) hu
          change _ ≤ ∑ v ∈ R, (if G.Adj u v then 1 else 0)
          omega
        have h3eq : ∑ v ∈ R.erase u, (if G.Adj u v then 1 else 0) = 3 := by
          rw [Finset.sum_congr rfl (fun v hv => if_pos (hadj_u v hv)), Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem hu, hRcard]
        omega
      omega
    let S := R.filter (fun u => deg_c u = 1)
    have hS_card : S.card = 2 := by
      have hsp := Finset.sum_filter_add_sum_filter_not R (fun u => deg_c u = 1) deg_c
      have h0 : ∑ u ∈ R.filter (fun u => ¬ deg_c u = 1), deg_c u = 0 :=
        Finset.sum_eq_zero fun u hu => by
          have h1 := hdeg_c_le1 u (Finset.mem_filter.mp hu).1
          have hne := (Finset.mem_filter.mp hu).2
          omega
      have h1 : ∑ u ∈ S, deg_c u = S.card := by
        rw [Finset.sum_congr rfl (fun u hu => (Finset.mem_filter.mp hu).2), Finset.sum_const, smul_eq_mul, mul_one]
      change ∑ u ∈ S, deg_c u + ∑ u ∈ R.filter (fun u => ¬ deg_c u = 1), deg_c u = ∑ u ∈ R, deg_c u at hsp
      omega
    obtain ⟨x, y, hxy, hS_eq⟩ := Finset.card_eq_two.mp hS_card
    have hxR : x ∈ R := (Finset.mem_filter.mp (by rw [hS_eq]; simp : x ∈ S)).1
    have hyR : y ∈ R := (Finset.mem_filter.mp (by rw [hS_eq]; simp : y ∈ S)).1
    have hx_dc : deg_c x = 1 := (Finset.mem_filter.mp (by rw [hS_eq]; simp : x ∈ S)).2
    have hy_dc : deg_c y = 1 := (Finset.mem_filter.mp (by rw [hS_eq]; simp : y ∈ S)).2
    have hRs_card : (R \ S).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hRcard, hS_card]
    obtain ⟨w₁, w₂, hw₁₂, hRs_eq⟩ := Finset.card_eq_two.mp hRs_card
    have hw1_mem : w₁ ∈ R \ S := by rw [hRs_eq]; simp
    have hw1_R : w₁ ∈ R := (Finset.mem_sdiff.mp hw1_mem).1
    have hw1_nS : w₁ ∉ S := (Finset.mem_sdiff.mp hw1_mem).2
    have hw1_dc0 : deg_c w₁ = 0 := by
      have hle := hdeg_c_le1 w₁ hw1_R
      by_contra h0
      exact hw1_nS (Finset.mem_filter.mpr ⟨hw1_R, by omega⟩)
    have hw1_dR3 : deg_R w₁ = 3 := by have := hdeg_split w₁ hw1_R; omega
    have hw1_x : w₁ ≠ x := fun h => hw1_nS (h ▸ (by rw [hS_eq]; simp))
    have hw1_y : w₁ ≠ y := fun h => hw1_nS (h ▸ (by rw [hS_eq]; simp))
    have hw1_all : ∀ v ∈ R.erase w₁, G.Adj w₁ v := by
      intro v hv
      by_contra hna
      have h0 : (if G.Adj w₁ w₁ then 1 else 0) = 0 := if_neg (G.loopless.irrefl w₁)
      have hsp := Finset.add_sum_erase R (fun z => if G.Adj w₁ z then 1 else 0) hw1_R
      rw [h0, zero_add] at hsp
      have hsp2 := Finset.add_sum_erase (R.erase w₁) (fun z => if G.Adj w₁ z then 1 else 0) hv
      rw [if_neg hna, zero_add] at hsp2
      have hle_sub : ∑ z ∈ (R.erase w₁).erase v, (if G.Adj w₁ z then 1 else 0) ≤ ((R.erase w₁).erase v).card := by
        calc ∑ z ∈ (R.erase w₁).erase v, (if G.Adj w₁ z then 1 else 0)
            ≤ ∑ _z ∈ (R.erase w₁).erase v, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
          _ = ((R.erase w₁).erase v).card := by simp
      rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hw1_R, hRcard] at hle_sub
      dsimp only [deg_R] at hw1_dR3
      omega
    have hadj_xw1 : G.Adj x w₁ := (hw1_all x (Finset.mem_erase.mpr ⟨hw1_x.symm, hxR⟩)).symm
    have hadj_w1y : G.Adj w₁ y := hw1_all y (Finset.mem_erase.mpr ⟨hw1_y.symm, hyR⟩)
    have hcx_ex : ∃ u ∈ c.toFinset, G.Adj x u := by
      by_contra! hno
      have : deg_c x = 0 := Finset.sum_eq_zero fun u hu => if_neg (hno u hu)
      omega
    have hcy_ex : ∃ v ∈ c.toFinset, G.Adj y v := by
      by_contra! hno
      have : deg_c y = 0 := Finset.sum_eq_zero fun v hv => if_neg (hno v hv)
      omega
    obtain ⟨ux, hux_mem, hux_adj⟩ := hcx_ex
    obtain ⟨vy, hvy_mem, hvy_adj⟩ := hcy_ex
    have hux_c : ux ∈ c := List.mem_toFinset.mp hux_mem
    have hvy_c : vy ∈ c := List.mem_toFinset.mp hvy_mem
    have huv_ne : ux ≠ vy := by
      rintro rfl
      have hidx := List.idxOf_lt_length_of_mem hux_c
      have hle1 := cycle_vertex_max_one_outside G hdeg hc (c.idxOf ux) hidx
      rw [List.getElem_idxOf (List.idxOf_lt_length_of_mem hux_c)] at hle1
      have hsub2 : ({x, y} : Finset V) ⊆ (G.neighborFinset ux).filter (· ∉ c) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨(mem_neighborFinset G _ _).mpr hux_adj.symm, hdisj_Rc _ hxR⟩
        · exact Finset.mem_filter.mpr ⟨(mem_neighborFinset G _ _).mpr hvy_adj.symm, hdisj_Rc _ hyR⟩
      have := (Finset.card_pair hxy) ▸ Finset.card_le_card hsub2
      omega
    let mid := [x, w₁, y]
    have hmid_nd : (ux :: mid ++ [vy]).Nodup := by
      simp only [mid, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, not_false_eq_true, not_or, List.nodup_nil, and_true]
      refine ⟨⟨fun h => hdisj_Rc x hxR (h ▸ hux_c), fun h => hdisj_Rc w₁ hw1_R (h ▸ hux_c),
        fun h => hdisj_Rc y hyR (h ▸ hux_c), huv_ne⟩,
        ⟨hw1_x.symm, hxy, fun h => hdisj_Rc x hxR (h ▸ hvy_c)⟩,
        ⟨hw1_y, fun h => hdisj_Rc w₁ hw1_R (h ▸ hvy_c)⟩,
        fun h => hdisj_Rc y hyR (h ▸ hvy_c)⟩
    have hmid_ch : (ux :: mid ++ [vy]).IsChain G.Adj := by
      simp only [mid, List.cons_append, List.nil_append]
      exact List.IsChain.cons_of_ne_nil (by simp)
        (List.IsChain.cons_of_ne_nil (by simp)
          (List.IsChain.cons_of_ne_nil (by simp)
            (List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.singleton vy) hvy_adj)
            hadj_w1y) hadj_xw1) hux_adj.symm
    have hmid_disj : ∀ z ∈ mid, z ∉ c := fun z hz => by
      simp [mid] at hz; rcases hz with rfl | rfl | rfl <;> exact hdisj_Rc _ (by assumption)
    obtain ⟨s1, s2, hsum_s, hc1, hl1, hc2, hl2⟩ :=
      cycle_splice_both hc hux_c hvy_c huv_ne hmid_nd hmid_ch hmid_disj (by simp [mid])
    have hmid_len : mid.length = 3 := rfl
    have hge7 : 7 ≤ (ux :: mid ++ vy :: s2).length ∨ 7 ≤ (vy :: mid.reverse ++ ux :: s1).length := by omega
    rcases hge7 with h | h
    · have := hmaxc _ hc1; omega
    · have := hmaxc _ hc2; omega
  · -- Case cutCount G R = 4, internal sum = 8
    have hsumR : (∑ u ∈ R, ∑ v ∈ R, if G.Adj u v then 1 else 0) = 8 := by omega
    have hRconn : ∀ (a : V) (ha : a ∈ R) (b : V) (hb : b ∈ R), (G.induce (R : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a ha b hb
      by_contra hnot
      obtain ⟨K, hKR, hKne, hRKne, _, hsum⟩ := induce_disconnected_cut R ha hb hnot
      have hK_le : K.card ≤ 3 := by
        have h1 : 1 ≤ (R \ K).card := Finset.card_pos.mpr hRKne
        rw [Finset.card_sdiff_of_subset hKR, hRcard] at h1; omega
      have hK_ge : 1 ≤ K.card := Finset.card_pos.mpr hKne
      have hl1 := internal_le G K
      have hl2 := internal_le G (R \ K)
      have hRKc : (R \ K).card = 4 - K.card := by rw [Finset.card_sdiff_of_subset hKR, hRcard]
      rw [hRKc] at hl2
      have hk_cases : K.card = 1 ∨ K.card = 2 ∨ K.card = 3 := by omega
      rcases hk_cases with h | h | h <;> rw [h] at hl1 hl2 <;> omega
    let S : Finset (Fin 6) := Finset.univ.filter fun i => ∃ r ∈ R, G.Adj ((c)[i.val]'(by omega)) r
    have hS_card : S.card = 4 := by
      have hsum_cut : (∑ i : Fin 6, ∑ r ∈ R, if G.Adj ((c)[i.val]'(by omega)) r then 1 else 0) = 4 := by
        have hRsdiff : Finset.univ \ c.toFinset = R := rfl
        have hct : cutCount G c.toFinset = 4 := by
          have := cutCount_sdiff G R
          have h1 : Finset.univ \ R = c.toFinset := by ext w; simp [R]
          rw [h1] at this; omega
        unfold cutCount at hct
        rw [hRsdiff] at hct
        have hinj : Function.Injective (fun i : Fin 6 => (c)[i.val]'(by omega)) := by
          intro i j heq; exact Fin.ext (congrArg (Fin.val : Fin c.length → ℕ) (List.nodup_iff_injective_getElem.mp hc.2.1 (show (c)[(⟨i.val, by omega⟩ : Fin c.length).val] = (c)[(⟨j.val, by omega⟩ : Fin c.length).val] from heq)))
        have himg : (Finset.univ : Finset (Fin 6)).image (fun i => (c)[i.val]'(by omega)) = c.toFinset := by
          ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
          constructor
          · rintro ⟨i, rfl⟩; exact List.getElem_mem _
          · intro hwc; exact ⟨⟨c.idxOf w, by rw [← hlen6]; exact List.idxOf_lt_length_of_mem hwc⟩, List.getElem_idxOf (List.idxOf_lt_length_of_mem hwc)⟩
        rw [← himg, Finset.sum_image (fun x _ y _ h => hinj h)] at hct
        exact hct
      have hrow : ∀ i : Fin 6, (∑ r ∈ R, if G.Adj ((c)[i.val]'(by omega)) r then 1 else 0) =
          if i ∈ S then 1 else 0 := by
        intro i
        have hle1 := cycle_vertex_max_one_outside G hdeg hc i.val (by omega)
        have heq_f : (∑ r ∈ R, if G.Adj ((c)[i.val]'(by omega)) r then 1 else 0) =
            ((G.neighborFinset ((c)[i.val]'(by omega))).filter (· ∉ c)).card := by
          have hnf : (G.neighborFinset ((c)[i.val]'(by omega))).filter (· ∉ c) =
              R.filter (G.Adj ((c)[i.val]'(by omega))) := by
            ext v; simp [R, mem_neighborFinset]; tauto
          rw [hnf, Finset.card_filter]
        split_ifs with hiS
        · obtain ⟨r, hr, hadj⟩ := (Finset.mem_filter.mp hiS).2
          have hge1 : 1 ≤ ∑ r' ∈ R, if G.Adj ((c)[i.val]'(by omega)) r' then 1 else 0 := by
            have := Finset.single_le_sum (f := fun r' => if G.Adj ((c)[i.val]'(by omega)) r' then 1 else 0)
              (fun _ _ => Nat.zero_le _) hr
            rw [if_pos hadj] at this; exact this
          omega
        · refine Finset.sum_eq_zero fun r hr => if_neg fun hadj => hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr, hadj⟩)
      rw [Finset.sum_congr rfl (fun i _ => hrow i), ← Finset.card_filter] at hsum_cut
      simpa using hsum_cut
    obtain ⟨i, hiS, hi1S⟩ := fin6_pair_adj S hS_card
    obtain ⟨r₁, hr₁, hcr₁⟩ := (Finset.mem_filter.mp hiS).2
    obtain ⟨r₂, hr₂, hcr₂⟩ := (Finset.mem_filter.mp hi1S).2
    obtain ⟨p, hp_ne, hp_nd, hp_ch, hp_sub, hp, hphd, hplt⟩ :=
      induce_path_list R hr₁ hr₂ (hRconn r₁ hr₁ r₂ hr₂)
    exact hadj_splice i p hp_ne hp_nd hp_ch hp_sub hp (hphd ▸ hcr₁) (hplt ▸ hcr₂.symm)
  · -- Case cutCount G R = 6, internal sum = 6
    have hsumR : (∑ u ∈ R, ∑ v ∈ R, if G.Adj u v then 1 else 0) = 6 := by omega
    have hex_nbr : ∀ i : Fin 6, ∃ r ∈ R, G.Adj ((c)[i.val]'(by omega)) r := by
      have hsum_cut : (∑ i : Fin 6, ∑ r ∈ R, if G.Adj ((c)[i.val]'(by omega)) r then 1 else 0) = 6 := by
        have hct : cutCount G c.toFinset = 6 := by
          have := cutCount_sdiff G R
          have h1 : Finset.univ \ R = c.toFinset := by ext w; simp [R]
          rw [h1] at this; omega
        unfold cutCount at hct
        have hRsdiff : Finset.univ \ c.toFinset = R := rfl
        rw [hRsdiff] at hct
        have hinj : Function.Injective (fun i : Fin 6 => (c)[i.val]'(by omega)) := by
          intro i j heq; exact Fin.ext (congrArg (Fin.val : Fin c.length → ℕ) (List.nodup_iff_injective_getElem.mp hc.2.1 (show (c)[(⟨i.val, by omega⟩ : Fin c.length).val] = (c)[(⟨j.val, by omega⟩ : Fin c.length).val] from heq)))
        have himg : (Finset.univ : Finset (Fin 6)).image (fun i => (c)[i.val]'(by omega)) = c.toFinset := by
          ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset]
          constructor
          · rintro ⟨i, rfl⟩; exact List.getElem_mem _
          · intro hwc; exact ⟨⟨c.idxOf w, by rw [← hlen6]; exact List.idxOf_lt_length_of_mem hwc⟩, List.getElem_idxOf (List.idxOf_lt_length_of_mem hwc)⟩
        rw [← himg, Finset.sum_image (fun x _ y _ h => hinj h)] at hct
        exact hct
      have hle1_i : ∀ i : Fin 6, (∑ r ∈ R, if G.Adj ((c)[i.val]'(by omega)) r then 1 else 0) ≤ 1 := by
        intro i
        have hle1 := cycle_vertex_max_one_outside G hdeg hc i.val (by omega)
        have hnf : (G.neighborFinset ((c)[i.val]'(by omega))).filter (· ∉ c) =
            R.filter (G.Adj ((c)[i.val]'(by omega))) := by ext v; simp [R, mem_neighborFinset]; tauto
        rwa [hnf, Finset.card_filter] at hle1
      intro i
      by_contra! hno
      have hi0 : (∑ r ∈ R, if G.Adj ((c)[i.val]'(by omega)) r then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun r hr => if_neg (hno r hr)
      have hle5 : (∑ j ∈ (Finset.univ : Finset (Fin 6)).erase i,
          ∑ r ∈ R, if G.Adj ((c)[j.val]'(by omega)) r then 1 else 0) ≤ 5 := by
        calc
          _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin 6)).erase i, 1 := Finset.sum_le_sum fun j _ => hle1_i j
          _ = ((Finset.univ : Finset (Fin 6)).erase i).card := by simp
          _ = 5 := by simp
      have hsp := Finset.add_sum_erase (Finset.univ : Finset (Fin 6))
        (fun j => ∑ r ∈ R, if G.Adj ((c)[j.val]'(by omega)) r then 1 else 0) (Finset.mem_univ i)
      omega
    choose r hrR hcr using hex_nbr
    by_cases hreach : ∃ i : Fin 6, (G.induce (R : Set V)).Reachable ⟨r i, hrR i⟩ ⟨r (i + 1), hrR (i + 1)⟩
    · obtain ⟨i, hri⟩ := hreach
      obtain ⟨p, hp_ne, hp_nd, hp_ch, hp_sub, hp, hphd, hplt⟩ :=
        induce_path_list R (hrR i) (hrR (i + 1)) hri
      exact hadj_splice i p hp_ne hp_nd hp_ch hp_sub hp (hphd ▸ hcr i) (hplt ▸ (hcr (i + 1)).symm)
    push Not at hreach
    obtain ⟨K, hKR, hKne, hRKne, hnone, hsum⟩ :=
      induce_disconnected_cut R (hrR 0) (hrR 1) (hreach 0)
    have hK_le : K.card ≤ 3 := by
      have h1 : 1 ≤ (R \ K).card := Finset.card_pos.mpr hRKne
      rw [Finset.card_sdiff_of_subset hKR, hRcard] at h1; omega
    have hK_ge : 1 ≤ K.card := Finset.card_pos.mpr hKne
    have hl1 := internal_le G K
    have hl2 := internal_le G (R \ K)
    have hRKc : (R \ K).card = 4 - K.card := by rw [Finset.card_sdiff_of_subset hKR, hRcard]
    rw [hRKc] at hl2
    have hK13 : K.card = 1 ∨ K.card = 3 := by
      by_contra h2
      have hk2 : K.card = 2 := by omega
      rw [hk2] at hl1 hl2; omega
    have hxT : ∃ x ∈ R, let T := R.erase x; T.card = 3 ∧
        (∀ t ∈ T, ¬ G.Adj x t) ∧
        (∑ u ∈ T, ∑ v ∈ T, if G.Adj u v then 1 else 0) = 6 := by
      rcases hK13 with hK1 | hK3
      · obtain ⟨x, hxK⟩ := Finset.card_eq_one.mp hK1
        have hxR : x ∈ R := hKR (by rw [hxK]; simp)
        have hRK_eq : R \ K = R.erase x := by rw [hxK]; ext w; simp [and_comm]
        have h0K : (∑ u ∈ K, ∑ v ∈ K, if G.Adj u v then 1 else 0) = 0 := by
          rw [hxK]; simp
        refine ⟨x, hxR, by rw [Finset.card_erase_of_mem hxR, hRcard], fun t ht => ?_, ?_⟩
        · have htRK : t ∈ R \ K := by rw [hRK_eq]; exact ht
          exact hnone x (by rw [hxK]; simp) t htRK
        · rw [hRK_eq, h0K, zero_add] at hsum; omega
      · have hRK1 : (R \ K).card = 1 := by omega
        obtain ⟨x, hxRK⟩ := Finset.card_eq_one.mp hRK1
        have hxR : x ∈ R := (Finset.mem_sdiff.mp (by rw [hxRK]; simp)).1
        have hK_eq : K = R.erase x := by
          apply Finset.eq_of_subset_of_card_le
          · intro w hw; refine Finset.mem_erase.mpr ⟨?_, hKR hw⟩
            rintro rfl
            have := (Finset.mem_sdiff.mp (by rw [hxRK]; simp : w ∈ R \ K)).2
            exact this hw
          · rw [Finset.card_erase_of_mem hxR, hRcard, hK3]
        have h0RK : (∑ u ∈ R \ K, ∑ v ∈ R \ K, if G.Adj u v then 1 else 0) = 0 := by
          rw [hxRK]; simp
        refine ⟨x, hxR, by rw [Finset.card_erase_of_mem hxR, hRcard], fun t ht hadj => ?_, ?_⟩
        · have htK : t ∈ K := by rw [hK_eq]; exact ht
          exact hnone t htK x (by rw [hxRK]; simp) hadj.symm
        · rw [h0RK, add_zero, hK_eq] at hsum; omega
    obtain ⟨x, hxR, hT_card, hx_no, hT_sum⟩ := hxT
    let T := R.erase x
    have hT_all : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v := all_adj_of_three_sum_six T hT_card hT_sum
    have hr_flip : ∀ i : Fin 6, (r i = x ∧ r (i + 1) ∈ T) ∨ (r i ∈ T ∧ r (i + 1) = x) := by
      intro i
      have hi_mem : r i = x ∨ r i ∈ T := by
        by_cases h : r i = x
        · exact Or.inl h
        · exact Or.inr (Finset.mem_erase.mpr ⟨h, hrR i⟩)
      have hi1_mem : r (i + 1) = x ∨ r (i + 1) ∈ T := by
        by_cases h : r (i + 1) = x
        · exact Or.inl h
        · exact Or.inr (Finset.mem_erase.mpr ⟨h, hrR (i + 1)⟩)
      rcases hi_mem with h1 | h1 <;> rcases hi1_mem with h2 | h2
      · exfalso; apply hreach i
        have heq : (⟨r i, hrR i⟩ : R) = ⟨r (i + 1), hrR (i + 1)⟩ := Subtype.ext (h1.trans h2.symm)
        rw [heq]
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exfalso; apply hreach i
        by_cases heq : r i = r (i + 1)
        · have heq' : (⟨r i, hrR i⟩ : R) = ⟨r (i + 1), hrR (i + 1)⟩ := Subtype.ext heq
          rw [heq']
        · exact SimpleGraph.Adj.reachable (hT_all (r i) h1 (r (i + 1)) h2 heq)
    have hT_deg1_c : ∀ u ∈ T, ∀ i j : Fin 6, G.Adj ((c)[i.val]'(by omega)) u →
        G.Adj ((c)[j.val]'(by omega)) u → i = j := by
      intro u huT i j hiu hju
      by_contra hij
      have hc_neq : (c)[i.val]'(by omega) ≠ (c)[j.val]'(by omega) :=
        fun h => hij (Fin.ext (congrArg (Fin.val : Fin c.length → ℕ) (List.nodup_iff_injective_getElem.mp hc.2.1 (show (c)[(⟨i.val, by omega⟩ : Fin c.length).val] = (c)[(⟨j.val, by omega⟩ : Fin c.length).val] from h))))
      obtain ⟨v₁, v₂, hv12, hTu⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem huT, hT_card] : (T.erase u).card = 2)
      have hv1T : v₁ ∈ T := (Finset.mem_erase.mp (by rw [hTu]; simp)).2
      have hv2T : v₂ ∈ T := (Finset.mem_erase.mp (by rw [hTu]; simp)).2
      have hv1u : v₁ ≠ u := (Finset.mem_erase.mp (by rw [hTu]; simp)).1
      have hv2u : v₂ ≠ u := (Finset.mem_erase.mp (by rw [hTu]; simp)).1
      have hc1u : (c)[i.val]'(by omega) ∉ R := fun h => hdisj_Rc _ h (List.getElem_mem _)
      have hc2u : (c)[j.val]'(by omega) ∉ R := fun h => hdisj_Rc _ h (List.getElem_mem _)
      have hsub4 : ({v₁, v₂, (c)[i.val]'(by omega), (c)[j.val]'(by omega)} : Finset V) ⊆ G.neighborFinset u := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact (mem_neighborFinset G _ _).mpr (hT_all u huT _ hv1T hv1u.symm)
        · exact (mem_neighborFinset G _ _).mpr (hT_all u huT _ hv2T hv2u.symm)
        · exact (mem_neighborFinset G _ _).mpr hiu.symm
        · exact (mem_neighborFinset G _ _).mpr hju.symm
      have hc1_v1 : (c)[i.val]'(by omega) ≠ v₁ := fun h => hc1u (h ▸ (Finset.mem_erase.mp hv1T).2)
      have hc1_v2 : (c)[i.val]'(by omega) ≠ v₂ := fun h => hc1u (h ▸ (Finset.mem_erase.mp hv2T).2)
      have hc2_v1 : (c)[j.val]'(by omega) ≠ v₁ := fun h => hc2u (h ▸ (Finset.mem_erase.mp hv1T).2)
      have hc2_v2 : (c)[j.val]'(by omega) ≠ v₂ := fun h => hc2u (h ▸ (Finset.mem_erase.mp hv2T).2)
      have h4 : ({v₁, v₂, (c)[i.val]'(by omega), (c)[j.val]'(by omega)} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hv12, hc1_v1.symm, hc2_v1.symm]),
            Finset.card_insert_of_notMem (by simp [hc1_v2.symm, hc2_v2.symm]),
            Finset.card_pair hc_neq]
      have hle := Finset.card_le_card hsub4
      rw [h4, G.card_neighborFinset_eq_degree, hdeg] at hle
      omega
    have hc_adj_next : ∀ i : Fin 6, G.Adj ((c)[i.val]'(by omega)) ((c)[((i + 1 : Fin 6)).val]'(by omega)) := by
      intro i
      have hch := hc.2.2.1
      rw [List.isChain_iff_getElem] at hch
      by_cases hi5 : i.val < 5
      · have hmod : (i + 1 : Fin 6).val = i.val + 1 := by rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : i.val + 1 < 6)]
        simp_rw [hmod]
        exact hch i.val (by omega)
      · have hi5' : i.val = 5 := by omega
        have hmod : (i + 1 : Fin 6).val = 0 := by rw [Fin.val_add, hi5']; simp
        simp_rw [hi5', hmod]
        have := hc.2.2.2.2
        rw [List.getLast_eq_getElem, List.head_eq_getElem_zero] at this
        simpa [hlen6] using this
    have c_elem_inj : ∀ i j : Fin 6, i ≠ j → (c)[i.val]'(by omega) ≠ (c)[j.val]'(by omega) :=
      fun i j hij => fun h => hij (Fin.ext (congrArg (Fin.val : Fin c.length → ℕ) (List.nodup_iff_injective_getElem.mp hc.2.1 (show (c)[(⟨i.val, by omega⟩ : Fin c.length).val] = (c)[(⟨j.val, by omega⟩ : Fin c.length).val] from h))))
    have ten_cyc_of_alt : ∀ a0 a1 a2 a3 a4 a5 : Fin 6,
        a0 ≠ a1 → a0 ≠ a2 → a0 ≠ a3 → a0 ≠ a4 → a0 ≠ a5 →
        a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 → a1 ≠ a5 →
        a2 ≠ a3 → a2 ≠ a4 → a2 ≠ a5 →
        a3 ≠ a4 → a3 ≠ a5 → a4 ≠ a5 →
        G.Adj ((c)[a0.val]'(by omega)) ((c)[a5.val]'(by omega)) →
        G.Adj ((c)[a5.val]'(by omega)) (r a5) →
        G.Adj (r a5) (r a1) →
        G.Adj (r a1) (r a3) →
        G.Adj (r a3) ((c)[a3.val]'(by omega)) →
        G.Adj ((c)[a3.val]'(by omega)) ((c)[a4.val]'(by omega)) →
        G.Adj ((c)[a4.val]'(by omega)) x →
        G.Adj x ((c)[a2.val]'(by omega)) →
        G.Adj ((c)[a2.val]'(by omega)) ((c)[a1.val]'(by omega)) →
        G.Adj ((c)[a1.val]'(by omega)) ((c)[a0.val]'(by omega)) →
        r a5 ≠ r a1 → r a5 ≠ r a3 → r a1 ≠ r a3 →
        r a5 ∈ T → r a1 ∈ T → r a3 ∈ T → False := by
      intro a0 a1 a2 a3 a4 a5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
        e05 e5r5 er51 er13 er33 e34 e4x ex2 e21 e10 dr51 dr53 dr13 h5T h1T h3T
      let c10 := [(c)[a0.val]'(by omega), (c)[a5.val]'(by omega), r a5, r a1, r a3,
                  (c)[a3.val]'(by omega), (c)[a4.val]'(by omega), x, (c)[a2.val]'(by omega), (c)[a1.val]'(by omega)]
      have hc10_nc : ∀ (j : Fin 6) (w : V), w ∈ R → (c)[j.val]'(by omega) ≠ w :=
        fun j w hw h => hdisj_Rc w hw (h ▸ List.getElem_mem _)
      have hx_neT : ∀ w ∈ T, x ≠ w := fun w hw h => (Finset.mem_erase.mp hw).1 h.symm
      have hnd10 : c10.Nodup := by
        simp only [c10, List.nodup_cons, List.mem_cons, List.not_mem_nil,
          not_false_eq_true, not_or, List.nodup_nil, and_true]
        refine ⟨⟨c_elem_inj a0 a5 h05, hc10_nc a0 _ (Finset.mem_erase.mp h5T).2,
            hc10_nc a0 _ (Finset.mem_erase.mp h1T).2, hc10_nc a0 _ (Finset.mem_erase.mp h3T).2,
            c_elem_inj a0 a3 h03, c_elem_inj a0 a4 h04, hc10_nc a0 x hxR,
            c_elem_inj a0 a2 h02, c_elem_inj a0 a1 h01⟩,
          ⟨hc10_nc a5 _ (Finset.mem_erase.mp h5T).2, hc10_nc a5 _ (Finset.mem_erase.mp h1T).2,
            hc10_nc a5 _ (Finset.mem_erase.mp h3T).2, c_elem_inj a5 a3 h35.symm,
            c_elem_inj a5 a4 h45.symm, hc10_nc a5 x hxR, c_elem_inj a5 a2 h25.symm,
            c_elem_inj a5 a1 h15.symm⟩,
          ⟨dr51, dr53, (hc10_nc a3 _ (Finset.mem_erase.mp h5T).2).symm,
            (hc10_nc a4 _ (Finset.mem_erase.mp h5T).2).symm, (hx_neT _ h5T).symm,
            (hc10_nc a2 _ (Finset.mem_erase.mp h5T).2).symm, (hc10_nc a1 _ (Finset.mem_erase.mp h5T).2).symm⟩,
          ⟨dr13, (hc10_nc a3 _ (Finset.mem_erase.mp h1T).2).symm,
            (hc10_nc a4 _ (Finset.mem_erase.mp h1T).2).symm, (hx_neT _ h1T).symm,
            (hc10_nc a2 _ (Finset.mem_erase.mp h1T).2).symm, (hc10_nc a1 _ (Finset.mem_erase.mp h1T).2).symm⟩,
          ⟨(hc10_nc a3 _ (Finset.mem_erase.mp h3T).2).symm,
            (hc10_nc a4 _ (Finset.mem_erase.mp h3T).2).symm, (hx_neT _ h3T).symm,
            (hc10_nc a2 _ (Finset.mem_erase.mp h3T).2).symm, (hc10_nc a1 _ (Finset.mem_erase.mp h3T).2).symm⟩,
          ⟨c_elem_inj a3 a4 h34, hc10_nc a3 x hxR, c_elem_inj a3 a2 h23.symm, c_elem_inj a3 a1 h13.symm⟩,
          ⟨hc10_nc a4 x hxR, c_elem_inj a4 a2 h24.symm, c_elem_inj a4 a1 h14.symm⟩,
          ⟨(hc10_nc a2 x hxR).symm, (hc10_nc a1 x hxR).symm⟩,
          c_elem_inj a2 a1 h12.symm⟩
      have hch10 : c10.IsChain G.Adj :=
        List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.cons_of_ne_nil (by simp)
        (List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.cons_of_ne_nil (by simp)
        (List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.cons_of_ne_nil (by simp)
        (List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.cons_of_ne_nil (by simp)
        (List.IsChain.cons_of_ne_nil (by simp) (List.IsChain.singleton _) e21)
        ex2) e4x) e34) er33) er13) er51) e5r5) e05
      have hcyc10 : SimpleCycle G c10 := ⟨by simp [c10], hnd10, hch10, by simp [c10], by simpa [c10] using e10⟩
      have := hmaxc c10 hcyc10; simp [c10, hlen6] at this
    rcases hr_flip 0 with ⟨hr0, hr1⟩ | ⟨hr0, hr1⟩
    · have hr2 : r 2 = x := (hr_flip 1).elim (fun h => absurd hr1 (fun h2 => (Finset.mem_erase.mp h2).1 h.1)) (fun h => h.2)
      have hr3 : r 3 ∈ T := (hr_flip 2).elim (fun h => h.2) (fun h => absurd (hr2 ▸ h.1) (fun h2 => (Finset.mem_erase.mp h2).1 rfl))
      have hr4 : r 4 = x := (hr_flip 3).elim (fun h => absurd hr3 (fun h2 => (Finset.mem_erase.mp h2).1 h.1)) (fun h => h.2)
      have hr5 : r 5 ∈ T := (hr_flip 4).elim (fun h => h.2) (fun h => absurd (hr4 ▸ h.1) (fun h2 => (Finset.mem_erase.mp h2).1 rfl))
      have d51 : r 5 ≠ r 1 := fun h => by have := hT_deg1_c _ hr5 5 1 (hcr 5) (h ▸ hcr 1); revert this; decide
      have d53 : r 5 ≠ r 3 := fun h => by have := hT_deg1_c _ hr5 5 3 (hcr 5) (h ▸ hcr 3); revert this; decide
      have d13 : r 1 ≠ r 3 := fun h => by have := hT_deg1_c _ hr1 1 3 (hcr 1) (h ▸ hcr 3); revert this; decide
      exact ten_cyc_of_alt 0 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (hc_adj_next 5).symm (hcr 5) (hT_all _ hr5 _ hr1 d51) (hT_all _ hr1 _ hr3 d13)
        (hcr 3).symm (hc_adj_next 3) (hr4 ▸ hcr 4) (hr2 ▸ (hcr 2).symm)
        (hc_adj_next 1).symm (hc_adj_next 0).symm d51 d53 d13 hr5 hr1 hr3
    · have hr2 : r 2 ∈ T := (hr_flip 1).elim (fun h => h.2) (fun h => absurd (hr1 ▸ h.1) (fun h2 => (Finset.mem_erase.mp h2).1 rfl))
      have hr3 : r 3 = x := (hr_flip 2).elim (fun h => absurd hr2 (fun h2 => (Finset.mem_erase.mp h2).1 h.1)) (fun h => h.2)
      have hr4 : r 4 ∈ T := (hr_flip 3).elim (fun h => h.2) (fun h => absurd (hr3 ▸ h.1) (fun h2 => (Finset.mem_erase.mp h2).1 rfl))
      have hr5 : r 5 = x := (hr_flip 4).elim (fun h => absurd hr4 (fun h2 => (Finset.mem_erase.mp h2).1 h.1)) (fun h => h.2)
      have d02 : r 0 ≠ r 2 := fun h => by have := hT_deg1_c _ hr0 0 2 (hcr 0) (h ▸ hcr 2); revert this; decide
      have d04 : r 0 ≠ r 4 := fun h => by have := hT_deg1_c _ hr0 0 4 (hcr 0) (h ▸ hcr 4); revert this; decide
      have d24 : r 2 ≠ r 4 := fun h => by have := hT_deg1_c _ hr2 2 4 (hcr 2) (h ▸ hcr 4); revert this; decide
      exact ten_cyc_of_alt 1 2 3 4 5 0 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (hc_adj_next 0).symm (hcr 0) (hT_all _ hr0 _ hr2 d02) (hT_all _ hr2 _ hr4 d24)
        (hcr 4).symm (hc_adj_next 4) (hr5 ▸ hcr 5) (hr3 ▸ (hcr 3).symm)
        (hc_adj_next 2).symm (hc_adj_next 1).symm d02 d04 d24 hr0 hr2 hr4

private lemma exists_max_simpleCycle {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hc0 : ∃ c : List V, SimpleCycle G c ∧ 6 ≤ c.length) :
    ∃ c : List V, SimpleCycle G c ∧ 6 ≤ c.length ∧
      ∀ c' : List V, SimpleCycle G c' → c'.length ≤ c.length := by
  have hbdd : ∀ k : ℕ, (∃ c : List V, SimpleCycle G c ∧ c.length = k) → k ≤ Fintype.card V := by
    rintro k ⟨c, hc, rfl⟩
    exact hc.2.1.length_le_card
  obtain ⟨c₀, hc₀, h6⟩ := hc0
  let P : ℕ → Prop := fun k => ∃ c : List V, SimpleCycle G c ∧ c.length = k
  classical
  let m := Nat.findGreatest P (Fintype.card V)
  have hm : P m := Nat.findGreatest_spec (P := P) (m := c₀.length) (n := Fintype.card V)
    (hc₀.2.1.length_le_card) ⟨c₀, hc₀, rfl⟩
  have h6m : 6 ≤ m := h6.trans (Nat.le_findGreatest hc₀.2.1.length_le_card ⟨c₀, hc₀, rfl⟩)
  obtain ⟨c, hc, hlen⟩ := hm
  exact ⟨c, hc, hlen ▸ h6m, fun c' hc' => hlen ▸ Nat.le_findGreatest (hbdd c'.length ⟨c', hc', rfl⟩) ⟨c', hc', rfl⟩⟩

end CycleExtension

theorem OMA.solution :
    OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R5_H1_R1.H1 := by
  intro V _ _ G hle10 hge10 _ _ hconn hvt hdeg_b
  classical
  have hcard : Fintype.card V = 10 := by omega
  have hdeg : ∀ v : V, G.degree v = 3 := by
    intro v
    have ⟨h1, h2⟩ := hdeg_b v
    have heq : G.degree v = (G.neighborSet v).ncard := by
      rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
      congr 1; ext w; simp
    rw [heq]; omega
  rcases exists_cycle_ge_6_or_ham G hconn hvt hdeg hcard with hham | hc0
  · exact hham
  · obtain ⟨c, hc, h6, hmaxc⟩ := exists_max_simpleCycle G hc0
    have hle10 : c.length ≤ 10 := hcard ▸ hc.2.1.length_le_card
    have hcases : c.length = 6 ∨ c.length = 7 ∨ c.length = 8 ∨ c.length = 9 ∨ c.length = 10 := by omega
    rcases hcases with h | h | h | h | h
    · exact absurd (absurd_cycle_six G hconn hvt hdeg hcard c hc h hmaxc) id
    · exact absurd (absurd_cycle_seven G hdeg hcard c hc h hmaxc) id
    · exact hamiltonian_of_cycle_eight G hdeg hcard c hc h hmaxc
    · exact hamiltonian_of_cycle_ten_or_nine G hconn hcard c hc (Or.inl h)
    · exact hamiltonian_of_cycle_ten_or_nine G hconn hcard c hc (Or.inr h)

