import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1

-- Step opg-oriented-trees-in-n-chromatic-digraphs.R1.H2.R2.H1.R1.H1.R1.H1.R1.H2.R1.H1
-- Reduction by @Qwert-ly. H1: if the underlying graph of D on S has chromatic number
-- at least 2n, some vertex of S has n out-neighbours in S. Otherwise every out-degree
-- in S is at most n - 1, so every finite subset has a vertex of total degree at most
-- 2n - 2, and greedy colouring gives a (2n - 1)-colouring.
-- Written by Claude Code (Claude Opus) agents.

open SimpleGraph
open scoped Classical

namespace OMA.SolA4OT

theorem greedy {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P : Finset V → Prop)
    (hP : ∀ T T', T' ⊆ T → P T → P T')
    (hlow : ∀ T, P T → T.Nonempty → ∃ v ∈ T, (T.filter (G.Adj v)).card ≤ k) :
    ∀ T, P T → ∃ c : V → Fin (k+1), ∀ v ∈ T, ∀ w ∈ T, G.Adj v w → c v ≠ c w := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hT
    rcases T.eq_empty_or_nonempty with hT0 | hne
    · exact ⟨fun _ => 0, by simp [hT0]⟩
    obtain ⟨v, hv, hdeg⟩ := hlow T hT hne
    obtain ⟨c, hc⟩ := ih (T.erase v) (Finset.erase_ssubset hv)
      (hP _ _ (Finset.erase_subset v T) hT)
    have hlt : ((T.filter (G.Adj v)).image c).card < (Finset.univ : Finset (Fin (k+1))).card := by
      calc _ ≤ (T.filter (G.Adj v)).card := Finset.card_image_le
        _ ≤ k := hdeg
        _ < k + 1 := Nat.lt_succ_self k
        _ = _ := by simp
    obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨Function.update c v col, ?_⟩
    intro x hx y hy hxy
    by_cases hxv : x = v
    · rw [hxv] at hxy ⊢
      have hyv : y ≠ v := (G.ne_of_adj hxy).symm
      rw [Function.update_self, Function.update_of_ne hyv]
      intro h
      apply hcol
      exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩, h.symm⟩
    · by_cases hyv : y = v
      · rw [hyv] at hxy ⊢
        rw [Function.update_self, Function.update_of_ne hxv]
        intro h
        apply hcol
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxy.symm⟩, h⟩
      · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hc x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hxy

theorem inout {V : Type} (D : Digraph V) (T : Finset V) :
    ∑ v ∈ T, (T.filter (fun w => w ≠ v ∧ D.Adj w v)).card =
      ∑ v ∈ T, (T.filter (fun w => w ≠ v ∧ D.Adj v w)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
  simp only [ne_comm]

end OMA.SolA4OT

open OMA.SolA4OT in
theorem OMA.solution : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hn V _ D S hchi
  by_contra hno
  push Not at hno
  set G := fromRel D.Adj with hG
  let out : V → Finset V := fun x => Finset.univ.filter (fun y => y ∈ S ∧ y ≠ x ∧ D.Adj x y)
  have hout : ∀ x ∈ S, (out x).card ≤ n - 1 := by
    intro x hx
    by_contra hc
    have hle : Fintype.card (Fin n) ≤ Fintype.card (out x) := by
      rw [Fintype.card_fin, Fintype.card_coe]; omega
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
    obtain ⟨i, hi⟩ := hno x hx (f.trans (Function.Embedding.subtype _))
    have hm := (f i).2
    simp only [out, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hi hm.1 hm.2.1 hm.2.2
  let P : Finset V → Prop := fun T => ∀ y ∈ T, y ∈ S
  have hlow : ∀ T, P T → T.Nonempty → ∃ v ∈ T, (T.filter (G.Adj v)).card ≤ 2 * n - 2 := by
    intro T hT hne
    apply Finset.exists_le_of_sum_le hne
    have h1 : ∀ v ∈ T, (T.filter (G.Adj v)).card ≤
        (T.filter (fun w => w ≠ v ∧ D.Adj v w)).card +
          (T.filter (fun w => w ≠ v ∧ D.Adj w v)).card := by
      intro v _
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro w hw
      simp only [Finset.mem_filter, hG, fromRel_adj] at hw
      simp only [Finset.mem_union, Finset.mem_filter]
      rcases hw.2.2 with h | h
      · exact Or.inl ⟨hw.1, hw.2.1.symm, h⟩
      · exact Or.inr ⟨hw.1, hw.2.1.symm, h⟩
    have h2 : ∀ v ∈ T, (T.filter (fun w => w ≠ v ∧ D.Adj v w)).card ≤ n - 1 := by
      intro v hv
      refine le_trans (Finset.card_le_card ?_) (hout v (hT v hv))
      intro w hw
      simp only [Finset.mem_filter] at hw
      simp only [out, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hT w hw.1, hw.2.1, hw.2.2⟩
    calc ∑ v ∈ T, (T.filter (G.Adj v)).card
        ≤ ∑ v ∈ T, ((T.filter (fun w => w ≠ v ∧ D.Adj v w)).card +
          (T.filter (fun w => w ≠ v ∧ D.Adj w v)).card) := Finset.sum_le_sum h1
      _ = ∑ v ∈ T, (T.filter (fun w => w ≠ v ∧ D.Adj v w)).card +
          ∑ v ∈ T, (T.filter (fun w => w ≠ v ∧ D.Adj v w)).card := by
        rw [Finset.sum_add_distrib, inout]
      _ ≤ ∑ v ∈ T, (n - 1) + ∑ v ∈ T, (n - 1) :=
        add_le_add (Finset.sum_le_sum h2) (Finset.sum_le_sum h2)
      _ = ∑ v ∈ T, (2 * n - 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun _ _ => ?_)
        omega
  obtain ⟨c, hc⟩ := greedy G (2 * n - 2) P (fun T T' h hT y hy => hT y (h hy)) hlow
    (Finset.univ.filter (fun y => y ∈ S)) (fun y hy => (Finset.mem_filter.mp hy).2)
  have hcol : (G.induce S).Colorable (2 * n - 2 + 1) :=
    ⟨Coloring.mk (fun v : S => c v) (fun {a b} hab =>
      hc a (by simp [a.2]) b (by simp [b.2]) hab)⟩
  have := le_trans hchi hcol.chromaticNumber_le
  rw [Nat.cast_le] at this
  omega
