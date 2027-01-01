import OMAStatements.S_mo_418517_c2
open OMA.S_mo_418517_c2

private theorem scan_spec {α β : Type} [LinearOrder β] (ok : α → Prop)
    [DecidablePred ok] (f : α → β) (a : α) (ha : ok a) (l : List α) :
    let c := scan ok f a l
    (c = a ∨ c ∈ l) ∧ ok c ∧ ∀ b ∈ l, ok b → f b ≤ f c := by
  induction l with
  | nil => simp [scan, ha]
  | cons x xs ih =>
    obtain ⟨hm, ho, hb⟩ := ih
    simp only [scan, List.mem_cons]
    split
    · next h =>
        refine ⟨.inr (.inl rfl), h.1, ?_⟩
        rintro b (rfl | hmem) hok
        · exact le_rfl
        · exact (hb b hmem hok).trans h.2.le
    · next h =>
        refine ⟨hm.imp_right Or.inr, ho, ?_⟩
        rintro b (rfl | hmem) hok
        · exact le_of_not_gt fun ht => h ⟨hok, ht⟩
        · exact hb b hmem hok

private theorem budget_spec {n : ℕ} (E : Plan n) (C : ℕ) (f : Plan n → ℝ) :
    design E C f ⊆ E ∧ (design E C f).card ≤ C ∧
    ∀ B ⊆ E, B.card ≤ C → f B ≤ f (design E C f) := by
  obtain ⟨hm, ho, hb⟩ := scan_spec (fun A : Plan n => A.card ≤ C) f ∅
    (by simp) E.powerset.toList
  refine ⟨?_, ho, fun B h => hb B (by simpa using h)⟩
  unfold design
  rcases hm with h | h
  · rw [h]; exact Finset.empty_subset _
  · simpa using h

theorem OMA.solution : type_of% @OMA.S_mo_418517_c2.main := by
  classical
  intro n E s t C P
  constructor
  · intro p hp
    constructor
    · intro F hF
      exact mul_nonneg (Finset.prod_nonneg fun e he =>
        (hp e (Finset.mem_powerset.mp hF he)).1)
        (Finset.prod_nonneg fun e he =>
          sub_nonneg.mpr (hp e (Finset.mem_sdiff.mp he).1).2)
    · unfold productLaw
      rw [← Finset.prod_add p (fun e => 1 - p e)]
      simp
  intro μ hμ htotal
  let r := score s t μ E.powerset
  have top (B : Plan n) (hB : B ⊆ E) : r B ≤ r E := by
    apply Finset.sum_le_sum
    intro F hF
    split
    · next h =>
        rw [if_pos (SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono
          (show (↑(B ∩ F) : Set (Edge n)) ⊆ ↑(E ∩ F) from by
            simp only [Finset.coe_inter]
            exact Set.inter_subset_inter (Finset.coe_subset.mpr hB) (Set.Subset.rfl))) h)]
    · split
      · exact hμ F hF
      · exact le_rfl
  refine ⟨budget_spec E C r, ?_, ?_, ?_⟩
  · by_cases h : P ≤ score s t μ E.powerset E
    · obtain ⟨hm, ho, hb⟩ := scan_spec (fun A => P ≤ r A)
        (fun A => OrderDual.toDual A.card) E h E.powerset.toList
      simp only [cheapest, if_pos h]
      refine ⟨?_, ho, fun B hB hP => hb B (by simpa using hB) hP⟩
      rcases hm with he | he
      · exact he.le
      · simpa using he
    · simp only [cheapest, if_neg h]
      exact fun B hB => lt_of_le_of_lt (top B hB) (lt_of_not_ge h)
  · have eq : r E = ∑ F ∈ E.powerset,
        if (SimpleGraph.fromEdgeSet (↑F : Set (Edge n))).Reachable s t then μ F else 0 := by
      apply Finset.sum_congr rfl
      intro F hF
      rw [Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hF)]
    rw [← eq]
    exact ⟨fun ⟨B,hB,_,h⟩ => h.trans (top B hB), fun h => ⟨E, le_rfl, le_rfl, h⟩⟩
  · intro W hW
    let q := score s t μ W
    let D := design E C q
    obtain ⟨hd, hc, hb⟩ := budget_spec E C q
    refine ⟨hd, hc, ?_⟩
    intro B hB hC
    have lower : q D ≤ r D := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hW
      intro F hF _
      split
      · exact hμ F hF
      · exact le_rfl
    have upper : r B ≤ (∑ F ∈ E.powerset \ W, μ F) + q B := by
      unfold r q score
      rw [← Finset.sum_sdiff hW]
      apply add_le_add_left
      apply Finset.sum_le_sum
      intro F hF
      split
      · exact le_rfl
      · exact hμ F (Finset.mem_sdiff.mp hF).1
    have mass := Finset.sum_sdiff (f := μ) hW
    change r B ≤ r D + (1 - ∑ F ∈ W, μ F)
    linarith only [mass, htotal, upper, (hb B hB hC).trans lower]
