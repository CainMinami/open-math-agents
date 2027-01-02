import OMAStatements.S_mo_76825_c2

open SimpleGraph Finset OMA.S_mo_76825_c2

namespace ShortcutProof

variable {V : Type} [Fintype V] (G : SimpleGraph V)

private theorem selectLongest (k : ℕ) (hk : k ≤ (missing G).card) :
    ∃ S, longest G k S := by
  classical
  induction k with
  | zero => exact ⟨∅, by simp [longest]⟩
  | succ k ih =>
    obtain ⟨S, hS, hc, hr⟩ := ih (by omega)
    have hn : (missing G \ S).Nonempty := by
      rw [← Finset.card_pos, card_sdiff_of_subset hS]
      omega
    obtain ⟨a, ha, hm⟩ := exists_max_image _ (lengthOf G) hn
    obtain ⟨haG, haS⟩ := mem_sdiff.mp ha
    refine ⟨insert a S, insert_subset haG hS, by rw [card_insert_of_notMem haS, hc], ?_⟩
    intro e he f hf
    obtain ⟨heG, heS⟩ := mem_sdiff.mp he
    have he' : e ∈ missing G \ S :=
      mem_sdiff.mpr ⟨heG, fun h => heS (mem_insert_of_mem h)⟩
    rcases mem_insert.mp hf with rfl | hf
    · exact hm e he'
    · exact hr e he' f hf

open Classical in
private theorem residualBound {k d : ℕ} {S : Finset (Sym2 V)} (hs : longest G k S)
    (hd : ((missing G).filter (fun e => d < lengthOf G e)).card ≤ k)
    (e : Sym2 V) (he : e ∈ missing G \ S) : lengthOf G e ≤ d := by
  by_contra! h
  have hsub : S ⊂ (missing G).filter (fun f => d < lengthOf G f) := by
    refine ⟨fun f hf => mem_filter.mpr ⟨hs.1 hf, h.trans_le (hs.2.2 e he f hf)⟩, ?_⟩
    exact fun h' => (mem_sdiff.mp he).2 (h' (mem_filter.mpr ⟨(mem_sdiff.mp he).1, h⟩))
  exact (not_lt_of_ge hd) (hs.2.1 ▸ card_lt_card hsub)

open Classical in
private theorem cost (S : Finset (Sym2 V)) (hs : S ⊆ missing G) :
    (∑ e ∈ pairs V, lengthOf (augment G S) e) =
      ((pairs V).card - ((missing G).card - S.card)) +
      ∑ e ∈ missing G \ S, lengthOf (augment G S) e := by
  have sub : missing G \ S ⊆ pairs V :=
    fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).1
  rw [← sum_sdiff sub]
  congr 1
  calc
    _ = ∑ _e ∈ pairs V \ (missing G \ S), (1 : ℕ) := by
      apply sum_congr rfl
      intro e
      induction e using Sym2.inductionOn with
      | _ x y =>
        intro he
        simp only [missing, pairs, mem_sdiff, mem_edgeFinset, mem_edgeSet, top_adj] at he
        change (augment G S).dist x y = 1
        rw [dist_eq_one_iff_adj, augment, sup_adj, fromEdgeSet_adj, mem_coe]
        tauto
    _ = _ := by simp [card_sdiff_of_subset sub, card_sdiff_of_subset hs]

open Classical in
private theorem bounds (hg : G.Connected) (S : Finset (Sym2 V))
    (e : Sym2 V) (he : e ∈ missing G \ S) :
    2 ≤ lengthOf (augment G S) e ∧ lengthOf (augment G S) e ≤ lengthOf G e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [missing, pairs, mem_sdiff, mem_edgeFinset, mem_edgeSet, top_adj] at he
    have hl : G ≤ augment G S := le_sup_left
    have hc := hg.mono hl
    refine ⟨(hc x y).one_lt_dist_of_ne_of_not_adj he.1.1 ?_, (hg x y).dist_anti hl⟩
    rw [augment, sup_adj, fromEdgeSet_adj, mem_coe]
    tauto

end ShortcutProof

open ShortcutProof

theorem OMA.solution : type_of% @OMA.S_mo_76825_c2.main := by
  classical
  intro V inst G hg k _ hk
  refine ⟨selectLongest G k hk, ?_⟩
  intro S hs T ht htcard
  suffices h : ∀ d : ℕ, 2 ≤ d →
      ((missing G).filter (fun e => d < lengthOf G e)).card ≤ k →
      2 * average (augment G S) ≤ (d : ℚ) * average (augment G T) by
    refine ⟨h, fun htwo => ?_⟩
    have hh := h 2 le_rfl htwo
    norm_num at hh
    linarith
  intro d hd hcount
  have upper : (∑ e ∈ missing G \ S, lengthOf (augment G S) e) ≤
      ((missing G).card - k) * d := by
    calc
      _ ≤ ∑ _e ∈ missing G \ S, d := sum_le_sum fun e he =>
        (bounds G hg S e he).2.trans (residualBound G hs hcount e he)
      _ = _ := by simp [card_sdiff_of_subset hs.1, hs.2.1]
  have lower : ((missing G).card - k) * 2 ≤
      ∑ e ∈ missing G \ T, lengthOf (augment G T) e := by
    calc
      _ = ∑ _e ∈ missing G \ T, 2 := by simp [card_sdiff_of_subset ht, htcard]
      _ ≤ _ := sum_le_sum fun e he => (bounds G hg T e he).1
  unfold average
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show 2 * (∑ e ∈ pairs V, lengthOf (augment G S) e) ≤
      d * (∑ e ∈ pairs V, lengthOf (augment G T) e) from by
    rw [cost G S hs.1, cost G T ht, hs.2.1, htcard, mul_add, mul_add]
    apply Nat.add_le_add (Nat.mul_le_mul_right _ hd)
    calc
      _ ≤ 2 * (((missing G).card - k) * d) := Nat.mul_le_mul_left 2 upper
      _ = d * (((missing G).card - k) * 2) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left d lower)
