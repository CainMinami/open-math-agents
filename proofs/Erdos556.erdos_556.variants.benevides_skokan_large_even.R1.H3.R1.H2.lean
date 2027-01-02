import OMAReductions.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1_H3_R1
import Mathlib

/-!
# Matching-spliced dense bipartite cycle (R1.H3.R1.H2 of Erdos 556, large even cycles)

First proof: the merged file (PR 66315), which credits @fqlx for the lemmas
and @tgg6956g2z-bot (PR14987) for the reduction. The idea is the same: the matching edges
are kept as two-vertex segments, and Hall's theorem assigns the opposite part to the cyclic
gaps between all segments (developed by @fqlx for the EC3 matching-absorption step).
The cycle is here written as the concatenation of the segments and read off as a closed walk.
-/

open SimpleGraph Finset in
theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1_H3_R1.H2 := by
  intro m d G _ A B hm hd hmd hAB hb hb' hsize hBA hAb hM
  classical
  obtain ⟨k, hk⟩ : ∃ k, 2 * (m - B.card) = k := ⟨_, rfl⟩
  rw [hk] at hM
  obtain ⟨u, v, hu, hv, huv, hdisj⟩ := hM
  obtain ⟨r, hr⟩ : ∃ r, B.card = k + r + 1 := ⟨B.card - k - 1, by omega⟩
  obtain ⟨w⟩ : Nonempty (Fin (r+1) ↪ ↥(A \ (univ.image u ∪ univ.image v))) :=
    Function.Embedding.nonempty_of_card_le (by
      have := le_card_sdiff (univ.image u ∪ univ.image v) A
      have := card_union_le (univ.image u) (univ.image v)
      have := (card_image_le (s := univ) (f := u)).trans_eq (card_fin k)
      have := (card_image_le (s := univ) (f := v)).trans_eq (card_fin k)
      rw [Fintype.card_fin, Fintype.card_coe]; omega)
  let c j : Fin (4 * m) := w j
  have hc j := mem_sdiff.mp (w j).2
  simp only [mem_union, mem_image, mem_univ, true_and, not_or, not_exists] at hc
  have cinj : Function.Injective c := Subtype.val_injective.comp w.injective
  let x : Fin (k+(r+1)) → Fin (4 * m) := Fin.append u c
  let y : Fin (k+(r+1)) → Fin (4 * m) := Fin.append v c
  have xinj : Function.Injective x := Fin.append_injective_iff.mpr ⟨hu, cinj, fun i j => (hc j).2.1 i⟩
  have yinj : Function.Injective y := Fin.append_injective_iff.mpr ⟨hv, cinj, fun i j => (hc j).2.2 i⟩
  have hA : ∀ i : Fin (k+(r+1)), x i ∈ A ∧ y i ∈ A ∧
      if i.val < k then G.Adj (x i) (y i) ∧ ∀ j, y i ≠ x j else x i = y i := by
    refine Fin.addCases (fun i => ?_) (fun j => by simp [x, y, c, (hc j).1])
    simp [x, y, huv i]
    intro j
    induction j using Fin.addCases (m := k) (n := r+1) with
    | left j => simpa [x] using (hdisj j i).symm
    | right j => simpa [x] using (hc j).2.2 i
  have column z (hz : z ∈ B) (f : Fin (k+r+1) → Fin (4 * m)) (hf : Function.Injective f)
      (hfA : ∀ i, f i ∈ A) : (univ.filter fun i => ¬G.Adj (f i) z).card ≤ d :=
    (card_le_card_of_injOn f (fun i hi => by simpa [hfA i, G.adj_comm] using hi) hf.injOn).trans (hBA z hz)
  let t (i : Fin (k+r+1)) := B.filter fun z => G.Adj (y i) z ∧ G.Adj (x (i+1)) z
  obtain ⟨z, hz, hzt⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp fun S => by
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    have hS := card_finset_fin_le S
    by_cases h : S.card ≤ 2 * d
    · have := card_le_card (subset_biUnion_of_mem t hi)
      have h1 : (t i).card + (B.filter fun z => ¬(G.Adj (y i) z ∧ G.Adj (x (i+1)) z)).card = B.card :=
        card_filter_add_card_filter_not _
      simp only [not_and_or, filter_or] at h1
      have := card_union_le (B.filter fun z => ¬G.Adj (y i) z) (B.filter fun z => ¬G.Adj (x (i+1)) z)
      have := hAb _ (hA i).2.1
      have := hAb _ (hA (i+1)).1
      omega
    refine (show S.card ≤ B.card by omega).trans (card_le_card fun z hz => by_contra fun h' => h ?_)
    have : S ⊆ (univ.filter fun i => ¬G.Adj (y i) z) ∪ univ.filter fun i => ¬G.Adj (x (i+1)) z :=
      fun j hj => by
        have : z ∉ t j := fun ht => h' (mem_biUnion.mpr ⟨j, hj, ht⟩)
        simpa [t, hz, imp_iff_not_or] using this
    have := (card_le_card this).trans (card_union_le _ _)
    have := column z hz y yinj fun i => (hA i).2.1
    have := column z hz _ (xinj.comp (add_left_injective 1)) fun i => (hA (i+1)).1
    simp only [Function.comp] at *
    omega
  replace hzt i : z i ∈ B ∧ G.Adj (y i) (z i) ∧ G.Adj (x (i+1)) (z i) := mem_filter.mp (hzt i)
  let s (i : Fin (k+r+1)) := x i :: ((if i.val < k then [y i] else []) ++ [z i])
  let L := (List.finRange (k+r+1)).flatMap s
  have hlen : L.length = 2 * m := by
    simp [L, s, List.length_flatMap, ← Fin.sum_univ_def, apply_ite List.length, sum_boole, Fin.card_filter_val_lt]
    omega
  have hc' : L.IsChain G.Adj := by
    simp only [L, List.flatMap_def]
    rw [List.isChain_flatten (by simp [s]), List.isChain_map, List.isChain_iff_getElem]
    refine ⟨fun l hl => ?_, fun i hi => ?_⟩
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
      have h1 := (hA i).2.2
      have h2 := (hzt i).2.1
      split_ifs at h1 with h <;> simp [s, h, h1, h2]
    · simp at hi
      have : (⟨i, by omega⟩ : Fin (k+r+1)) + 1 = ⟨i+1, by omega⟩ :=
        Fin.ext (Fin.val_add_one_of_lt (Fin.lt_def.mpr (by simp; omega)))
      simpa [s, List.getLast?_cons, this] using (hzt ⟨i, by omega⟩).2.2.symm
  have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hw : G.Adj (L.getLast hne) (L.head hne) := by
    have h1 : L.head hne = x 0 := by simp [L, s, List.finRange_succ]
    have h2 : L.getLast hne = z (Fin.last _) := by simp [L, s, List.finRange_succ_last]
    simpa [h1, h2] using (hzt (Fin.last _)).2.2.symm
  have hzx i j : z i ≠ x j ∧ z i ≠ y j :=
    ⟨fun h => disjoint_left.mp hAB (hA j).1 (h ▸ (hzt i).1),
      fun h => disjoint_left.mp hAB (hA j).2.1 (h ▸ (hzt i).1)⟩
  have hnd : L.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, (List.nodup_finRange _).imp fun {i j} h a hi hj => h ?_⟩
    · have h1 := (hA i).2.2
      have := hzx i i
      split_ifs at h1 with h
      · simp [s, h, h1.1.ne, this, Ne.symm]
      · simp [s, h, this, Ne.symm]
    · have := hA i
      have := hA j
      have := hzx i j
      have := hzx j i
      simp [s] at hi hj
      grind [Function.Injective]
  exact (cycleGraph_isContained_iff (by omega)).mpr ⟨_, .cons hw (.ofSupport L hne hc'),
    Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa [Walk.isPath_def] using hnd,
      by simp; omega⟩, by simp; omega⟩
