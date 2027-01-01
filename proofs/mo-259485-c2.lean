import OMAStatements.S_mo_259485_c2
open Finset OMA.S_mo_259485_c2

private lemma inside {T : Finset (Finset ℕ)} {s : Finset ℕ} (h : s ∈ T) :
    s ⊆ cover T := fun _ hx => mem_biUnion.mpr ⟨s,h,hx⟩

private lemma covered {T : Finset (Finset ℕ)} {W : Finset ℕ}
    (h : ∀ s ∈ T, s ⊆ W) : cover T ⊆ W := by
  intro x hx
  obtain ⟨s, hs, hx⟩ := mem_biUnion.mp hx
  exact h s hs hx

private lemma prefixSize {L : List (Finset ℕ)} {k : ℕ}
    (h : L.Nodup) (hk : k ≤ L.length) : (L.take k).toFinset.card = k := by
  rw [List.toFinset_card_of_nodup (h.sublist (List.take_sublist k L)),
    List.length_take, min_eq_left hk]

private lemma selectSets {F : Finset (Finset ℕ)} {k : ℕ} (h : k ≤ F.card) :
    ∃ T ⊆ F, T.card = k := by
  refine ⟨(F.toList.take k).toFinset, ?_, prefixSize F.nodup_toList (by simpa using h)⟩
  exact fun _ hs => mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp hs))

private lemma cert (F : Finset (Finset ℕ)) (k b : ℕ) :
    feasible F k b ↔ ∃ W ⊆ cover F, checkCover F k b W = true := by
  simp only [checkCover, decide_eq_true_eq]
  constructor
  · rintro ⟨T, hT, hk, hb⟩
    refine ⟨cover T, covered fun s hs => inside (hT hs), hb, ?_⟩
    rw [← hk]
    exact card_le_card fun s hs => mem_filter.mpr ⟨hT hs, inside hs⟩
  · rintro ⟨W, _, hb, hk⟩
    obtain ⟨T, hT, ht⟩ := selectSets hk
    exact ⟨T, hT.trans (filter_subset _ _), ht,
      (card_le_card (covered fun s hs => (mem_filter.mp (hT hs)).2)).trans hb⟩

theorem OMA.solution : type_of% @OMA.S_mo_259485_c2.main := by
  refine ⟨?_, cert, ?_⟩
  · intro L k hn hk
    let R := fun s t : Finset ℕ => s.card ≤ t.card
    let : Std.Total R := ⟨fun _ _ => le_total _ _⟩
    let : IsTrans _ R := ⟨fun _ _ _ => le_trans⟩
    let M := L.insertionSort R
    have hp : M.Perm L := List.perm_insertionSort R L
    have ha : (smallFirst L k).card = k :=
      prefixSize (hp.nodup_iff.mpr hn) (hp.length_eq.symm ▸ hk : k ≤ M.length)
    refine ⟨fun s hs => List.mem_toFinset.mpr (hp.mem_iff.mp
      (List.mem_of_mem_take (List.mem_toFinset.mp hs))), ha, ?_⟩
    intro T ht he
    have bound : ∀ s ∈ smallFirst L k, s.card ≤ (cover T).card := by
      intro s hs
      by_cases h : T ⊆ smallFirst L k
      · have eq := eq_of_subset_of_card_le h (by omega)
        exact card_le_card (inside (eq.symm ▸ hs : s ∈ T))
      · obtain ⟨t, ht', hout⟩ := not_subset.mp h
        have hm : t ∈ M := hp.mem_iff.mpr (List.mem_toFinset.mp (ht ht'))
        rw [← List.take_append_drop k M] at hm
        have hd := (List.mem_append.mp hm).resolve_left
          (fun hmem => hout (List.mem_toFinset.mpr hmem))
        have hsrt : M.Pairwise R := List.pairwise_insertionSort R L
        rw [← List.take_append_drop k M] at hsrt
        exact le_trans ((List.pairwise_append.mp hsrt).2.2 s
          (List.mem_toFinset.mp hs) t hd) (card_le_card (inside ht'))
    calc
      (cover (smallFirst L k)).card ≤ ∑ s ∈ smallFirst L k, s.card := card_biUnion_le (t := id)
      _ ≤ ∑ _s ∈ smallFirst L k, (cover T).card := sum_le_sum bound
      _ = _ := by simp [ha]
  · intro E r hr hed
    constructor
    · rintro ⟨V, hv, h⟩
      exact ⟨powersetCard 2 V, h, by rw [card_powersetCard, hv],
        (card_le_card (covered fun s hs => (mem_powersetCard.mp hs).1)).trans hv.le⟩
    · rintro ⟨T, ht, hk, hb⟩
      have h : T ⊆ powersetCard 2 (cover T) :=
        fun e he => mem_powersetCard.mpr ⟨inside he, hed e (ht he)⟩
      have hc := card_le_card h
      rw [hk, card_powersetCard, Nat.choose_two_right, Nat.choose_two_right] at hc
      have eq : (cover T).card = r := by
        by_contra hne
        have h1 : (cover T).card ≤ r - 1 := by omega
        have h2 : (cover T).card - 1 ≤ r - 2 := by omega
        have hm := Nat.mul_le_mul h1 h2
        have hh : (r - 1) * (r - 2) + 2 ≤ r * (r - 1) := by
          have : r = r - 2 + 2 := by omega
          generalize r - 2 = n at *
          subst r
          simp
          nlinarith
        omega
      refine ⟨cover T, eq, ?_⟩
      have heq := eq_of_subset_of_card_le h (by rw [card_powersetCard, eq, hk])
      exact heq.symm.subset.trans ht

