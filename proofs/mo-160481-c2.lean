import OMAStatements.S_mo_160481_c2
import Mathlib

namespace W5_160481

open OMA.S_mo_160481_c2 SimpleGraph

/-- Degree of `v` in `G`. -/
noncomputable def deg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical exact (Finset.univ.filter (G.Adj v)).card

lemma count_eq {n : ℕ} (G : SimpleGraph (Fin n)) {u : Fin n} (C : G.Walk u u) (hC : C.IsTrail)
    (v : Fin n) [DecidablePred (fun w => G.Adj v w ∧ s(v, w) ∈ C.edges)] :
    (Finset.univ.filter (fun w => G.Adj v w ∧ s(v, w) ∈ C.edges)).card =
      C.edges.countP (fun e => v ∈ e) := by
  classical
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hC.edges_nodup.filter _)]
  apply Finset.card_bij (fun w _ => s(v, w))
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨hw.2, Sym2.mem_mk_left v w⟩
  · intro a _ b _ h
    exact Sym2.congr_right.mp h
  · intro e he
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp he.2
    refine ⟨w, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(mem_edgeSet G).mp (C.edges_subset_edgeSet he.1), he.1⟩

lemma step_deg {n : ℕ} (G : SimpleGraph (Fin n)) {u : Fin n} (C : G.Walk u u) (hC : C.IsCycle)
    (v : Fin n) :
    deg G v = deg (G.deleteEdges {e | e ∈ C.edges}) v + C.edges.countP (fun e => v ∈ e) := by
  classical
  unfold deg
  rw [← count_eq G C hC.isTrail v]
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (G.Adj v)) (fun w => s(v, w) ∈ C.edges), add_comm]
  congr 1
  · congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, deleteEdges_adj, Set.mem_ofPred_eq]
  · congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma step_parity {n : ℕ} (G H : SimpleGraph (Fin n)) (h : Step G H) (v : Fin n) :
    deg G v % 2 = deg H v % 2 := by
  obtain ⟨u, C, hC, rfl⟩ := h
  rw [step_deg G C hC v]
  have he : Even (C.edges.countP fun e => v ∈ e) :=
    (hC.isTrail.even_countP_edges_iff v).mpr (fun h => absurd rfl h)
  obtain ⟨k, hk⟩ := he
  omega

lemma deg_top {n : ℕ} (v : Fin n) : deg (⊤ : SimpleGraph (Fin n)) v = n - 1 := by
  classical
  unfold deg
  trans (Finset.univ.erase v).card
  · congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, top_adj, Finset.mem_erase, and_true]
    exact ne_comm
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]


lemma step_edges {n : ℕ} (G H : SimpleGraph (Fin n)) (h : Step G H) :
    ∃ k, 3 ≤ k ∧ k ≤ n ∧ H.edgeSet.ncard + k = G.edgeSet.ncard := by
  classical
  obtain ⟨u, C, hC, rfl⟩ := h
  refine ⟨C.length, hC.three_le_length, ?_, ?_⟩
  · have h1 := hC.support_nodup.length_le_card
    have h2 := C.length_support
    rw [List.length_tail, Fintype.card_fin] at h1
    omega
  · have hsub : {e | e ∈ C.edges} ⊆ G.edgeSet := fun e he => C.edges_subset_edgeSet he
    have hcard : ({e | e ∈ C.edges} : Set (Sym2 (Fin n))).ncard = C.length := by
      have : ({e | e ∈ C.edges} : Set (Sym2 (Fin n))) = ↑C.edges.toFinset := by
        ext e; simp
      rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup hC.edges_nodup,
        Walk.length_edges]
    rw [edgeSet_deleteEdges, Set.ncard_sdiff hsub (Set.toFinite _), hcard]
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega

lemma ncard_top (n : ℕ) : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  classical
  rw [Set.ncard_eq_toFinset_card', ← edgeFinset, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

lemma run_inv {n t : ℕ} {G : SimpleGraph (Fin n)} (h : Run t G) :
    3 * t + G.edgeSet.ncard ≤ n.choose 2 ∧ n.choose 2 ≤ n * t + G.edgeSet.ncard ∧
      ∀ v, deg G v % 2 = (n - 1) % 2 := by
  induction h with
  | start =>
    refine ⟨by rw [ncard_top]; omega, by rw [ncard_top]; omega, fun v => by rw [deg_top]⟩
  | step _ hst ih =>
    obtain ⟨k, hk3, hkn, hk⟩ := step_edges _ _ hst
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨by nlinarith, by nlinarith, fun v => ?_⟩
    rw [← step_parity _ _ hst v]
    exact i3 v

lemma forest_le {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.IsAcyclic) :
    G.edgeSet.ncard ≤ n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : G.edgeSet = ∅ := by
      ext e
      refine e.ind fun a _ => ?_
      exact a.elim0
    simp [this]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨F, hGF, -, hF⟩ :=
      (connected_top : (⊤ : SimpleGraph (Fin n)).Connected).exists_isTree_le_of_le_of_isAcyclic
        le_top hG
    have h1 := (isTree_iff_connected_and_card.mp hF).2
    simp only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at h1
    have h2 := Set.ncard_le_ncard (edgeSet_mono hGF) (Set.toFinite _)
    omega

lemma odd_deg {n : ℕ} (G : SimpleGraph (Fin n)) (h : ∀ v, deg G v % 2 = 1) :
    n ≤ 2 * G.edgeSet.ncard := by
  classical
  have hs := G.sum_degrees_eq_twice_card_edges
  have hd : ∀ v, deg G v = G.degree v := by
    intro v
    unfold deg
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have hE : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    rfl
  have hle : ∑ _v : Fin n, 1 ≤ ∑ v, G.degree v := by
    apply Finset.sum_le_sum
    intro v _
    have := h v
    rw [hd] at this
    omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
  omega

end W5_160481

open W5_160481 OMA.S_mo_160481_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_160481_c2.main := by
  intro n t G hrun hac
  obtain ⟨i1, i2, i3⟩ := run_inv hrun
  have hf := forest_le G hac
  refine ⟨by omega, fun hev => ?_⟩
  have hodd : ∀ v, deg G v % 2 = 1 := by
    intro v
    rw [i3 v]
    obtain ⟨k, hk⟩ := hev
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; exact v.elim0
    · omega
  have := odd_deg G hodd
  omega
