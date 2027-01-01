import OMAStatements.S_erdos_1011_c2
import Mathlib

namespace G2E1011

open SimpleGraph OMA.S_erdos_1011_c2

lemma sqdiv (n : ℕ) : (n ^ 2 - (n % 2) ^ 2) * (2 - 1) / (2 * 2) + (n % 2).choose 2 = n ^ 2 / 4 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h0 : 2 * k % 2 = 0 := Nat.mul_mod_right 2 k
    rw [h0]
    simp
  · have h0 : (2 * k + 1) % 2 = 1 := by omega
    have h1 : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    rw [h0, h1]
    generalize k ^ 2 + k = X
    simp only [one_pow, Nat.add_sub_cancel]
    norm_num
    omega

lemma mantel {n : ℕ} (G : SimpleGraph (Fin n)) (h : G.CliqueFree 3) :
    G.edgeSet.ncard ≤ n ^ 2 / 4 := by
  classical
  have := h.card_edgeFinset_le (r := 2)
  simp only [Fintype.card_fin] at this
  rw [sqdiv] at this
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact this

lemma turan_ncard (n : ℕ) : (turanGraph n 2).edgeSet.ncard = n ^ 2 / 4 := by
  rw [← (turanGraph n 2).coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_turanGraph, sqdiv]

/-- The adjacency relation of the construction on values: the bipartite part on `0, ..., k - 1`
(by parity, without the edge `0 1`) and the vertex `k` joined to `0` and `1`. -/
def P (k a b : ℕ) : Prop := (a < k ∧ b < k ∧ a % 2 ≠ b % 2 ∧ a + b ≠ 1) ∨ (a = k ∧ b ≤ 1)

def H (k : ℕ) : SimpleGraph (Fin (k + 1)) := SimpleGraph.fromRel fun x y => P k x.val y.val

lemma H_adj {k : ℕ} (x y : Fin (k + 1)) :
    (H k).Adj x y ↔ x ≠ y ∧ (P k x.val y.val ∨ P k y.val x.val) := by
  unfold H
  rw [SimpleGraph.fromRel_adj]

lemma H_cliqueFree {k : ℕ} (hk : 4 ≤ k) : (H k).CliqueFree 3 := by
  intro s hs
  rw [is3Clique_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := hs
  rw [H_adj] at hab hac hbc
  unfold P at hab hac hbc
  have := a.isLt
  have := b.isLt
  have := c.isLt
  omega

lemma adj_of {k : ℕ} (x y : Fin (k + 1)) (hne : x.val ≠ y.val) (h : P k x.val y.val ∨ P k y.val x.val) :
    (H k).Adj x y := by
  rw [H_adj]
  exact ⟨fun e => hne (congrArg Fin.val e), h⟩

lemma H_chrom {k : ℕ} (hk : 4 ≤ k) : ((3 : ℕ) : ℕ∞) ≤ (H k).chromaticNumber := by
  rw [← not_lt]
  intro hlt
  have h2 : (H k).chromaticNumber ≤ (2 : ℕ) := Order.le_of_lt_add_one hlt
  rw [chromaticNumber_le_iff_colorable] at h2
  obtain ⟨C⟩ := h2
  let v0 : Fin (k + 1) := ⟨0, by omega⟩
  let v1 : Fin (k + 1) := ⟨1, by omega⟩
  let v2 : Fin (k + 1) := ⟨2, by omega⟩
  let v3 : Fin (k + 1) := ⟨3, by omega⟩
  let vc : Fin (k + 1) := ⟨k, by omega⟩
  have e1 := C.valid (adj_of vc v0 (by show k ≠ 0; omega) (by show P k k 0 ∨ P k 0 k; unfold P; omega))
  have e2 := C.valid (adj_of vc v1 (by show k ≠ 1; omega) (by show P k k 1 ∨ P k 1 k; unfold P; omega))
  have e3 := C.valid (adj_of v1 v2 (by show 1 ≠ 2; omega) (by show P k 1 2 ∨ P k 2 1; unfold P; omega))
  have e4 := C.valid (adj_of v2 v3 (by show 2 ≠ 3; omega) (by show P k 2 3 ∨ P k 3 2; unfold P; omega))
  have e5 := C.valid (adj_of v3 v0 (by show 3 ≠ 0; omega) (by show P k 3 0 ∨ P k 0 3; unfold P; omega))
  have f1 := Fin.val_ne_of_ne e1
  have f2 := Fin.val_ne_of_ne e2
  have f3 := Fin.val_ne_of_ne e3
  have f4 := Fin.val_ne_of_ne e4
  have f5 := Fin.val_ne_of_ne e5
  have g1 := (C vc).isLt
  have g2 := (C v0).isLt
  have g3 := (C v1).isLt
  have g4 := (C v2).isLt
  have g5 := (C v3).isLt
  omega

lemma H_edges {k : ℕ} (hk : 4 ≤ k) : k ^ 2 / 4 + 1 ≤ (H k).edgeSet.ncard := by
  let u0 : Fin k := ⟨0, by omega⟩
  let u1 : Fin k := ⟨1, by omega⟩
  let v0 : Fin (k + 1) := ⟨0, by omega⟩
  let v1 : Fin (k + 1) := ⟨1, by omega⟩
  let vc : Fin (k + 1) := ⟨k, by omega⟩
  let S1 : Set (Sym2 (Fin (k + 1))) :=
    Sym2.map Fin.castSucc '' ((turanGraph k 2).edgeSet \ {s(u0, u1)})
  let S2 : Set (Sym2 (Fin (k + 1))) := {s(vc, v0), s(vc, v1)}
  have hT01 : s(u0, u1) ∈ (turanGraph k 2).edgeSet := by
    rw [mem_edgeSet, turanGraph_adj]
    simp [u0, u1]
  have hS1 : S1.ncard = k ^ 2 / 4 - 1 := by
    rw [Set.ncard_image_of_injective _ (Sym2.map.injective (Fin.castSucc_injective k)),
      Set.ncard_sdiff_singleton_of_mem hT01, turan_ncard]
  have hS2 : S2.ncard = 2 := by
    apply Set.ncard_pair
    rw [Ne, Sym2.eq_iff]
    simp [vc, v0, v1, Fin.ext_iff]
    omega
  have hdisj : Disjoint S1 S2 := by
    rw [Set.disjoint_left]
    intro e he1 he2
    obtain ⟨e', -, rfl⟩ := he1
    induction e' using Sym2.ind with
    | h a b =>
      have := a.isLt
      have := b.isLt
      rw [Sym2.map_mk] at he2
      rcases he2 with h | h
      · rw [Sym2.eq_iff] at h
        simp [vc, v0, Fin.ext_iff] at h
        omega
      · rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
        simp [vc, v1, Fin.ext_iff] at h
        omega
  have hsub : S1 ∪ S2 ⊆ (H k).edgeSet := by
    intro e he
    rcases he with ⟨e', he', rfl⟩ | h
    · induction e' using Sym2.ind with
      | h a b =>
        rw [Set.mem_sdiff, mem_edgeSet, turanGraph_adj, Set.mem_singleton_iff] at he'
        obtain ⟨hab, hn01⟩ := he'
        have ha := a.isLt
        have hb := b.isLt
        have hsum : a.val + b.val ≠ 1 := by
          intro hs
          apply hn01
          rw [Sym2.eq_iff]
          simp only [u0, u1, Fin.ext_iff]
          omega
        rw [Sym2.map_mk, mem_edgeSet]
        apply adj_of
        · simp only [Fin.val_castSucc]
          omega
        · left
          simp only [P, Fin.val_castSucc]
          omega
    · rcases h with h | h
      · rw [h, mem_edgeSet]
        exact adj_of vc v0 (by show k ≠ 0; omega) (by show P k k 0 ∨ P k 0 k; unfold P; omega)
      · rw [Set.mem_singleton_iff] at h
        rw [h, mem_edgeSet]
        exact adj_of vc v1 (by show k ≠ 1; omega) (by show P k k 1 ∨ P k 1 k; unfold P; omega)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hS1, hS2] at hle
  have hk2 : 16 ≤ k ^ 2 := by nlinarith
  omega

end G2E1011

open G2E1011 in
theorem OMA.solution : type_of% @OMA.S_erdos_1011_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    refine ⟨?_, ?_⟩
    · intro G hm _ hcf
      have := mantel G hcf
      omega
    · intro m hm
      by_contra hlt
      have hlt' : m ≤ n ^ 2 / 4 := by omega
      have hadj : (SimpleGraph.turanGraph n 2).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        rw [SimpleGraph.turanGraph_adj]
        simp
      apply hm (SimpleGraph.turanGraph n 2) (by rw [turan_ncard]; exact hlt')
      · have := SimpleGraph.two_le_chromaticNumber_of_adj hadj
        exact_mod_cast this
      · exact SimpleGraph.turanGraph_cliqueFree (by norm_num)
  · intro n hn m hm
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk : 4 ≤ k := by omega
    simp only [Nat.add_sub_cancel] at hm ⊢
    by_contra hlt
    have hedges := H_edges hk
    exact hm (H k) (by omega) (H_chrom hk) (H_cliqueFree hk)
