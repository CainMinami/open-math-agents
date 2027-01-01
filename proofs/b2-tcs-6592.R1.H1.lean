import OMAReductions.R_b2_tcs_6592_R1
import Mathlib

open OMA.S_b2_tcs_6592

private theorem edgeBits_length {n : ℕ} (e : Pairs n → Bool) :
    ((List.finRange n).flatMap fun i =>
      (List.finRange n).filterMap fun j => if h : i < j then some (e ⟨(i, j), h⟩) else none).length =
      n.choose 2 := by
  have hrow : ∀ i : Fin n,
      ((List.finRange n).filterMap fun j => if h : i < j then some (e ⟨(i, j), h⟩) else none).length =
      n - 1 - i.val := by
    intro i
    have hgen : ∀ l : List (Fin n),
        (l.filterMap fun j => if h : i < j then some (e ⟨(i, j), h⟩) else none).length =
        (l.filter fun j => decide (i < j)).length := by
      intro l
      induction l with
      | nil => simp
      | cons j js ih =>
        by_cases hj : i < j <;> simp [hj, ih]
    rw [hgen]
    have hlen : ((List.finRange n).filter fun j => decide (i < j)).length =
        (Finset.univ.filter fun j : Fin n => i < j).card := by
      have hnodup : ((List.finRange n).filter fun j => decide (i < j)).Nodup :=
        (List.nodup_finRange n).filter _
      rw [← List.toFinset_card_of_nodup hnodup]
      congr 1
      ext j
      simp
    rw [hlen]
    have hcard : (Finset.univ.filter fun j : Fin n => i < j).card =
        (Finset.Ioo i.val n).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        have hlt : i < j := (Finset.mem_filter.mp hj).2
        exact Finset.mem_Ioo.mpr ⟨hlt, j.isLt⟩
      · intro j₁ _ j₂ _ heq
        exact Fin.ext heq
      · intro m hm
        obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hm
        exact ⟨⟨m, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    rw [hcard, Nat.card_Ioo]
    omega
  rw [List.length_flatMap]
  simp_rw [hrow]
  have hsum : ∀ m : ℕ, ((List.finRange m).map fun i : Fin m => m - 1 - i.val).sum = m.choose 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
      have htail : ((List.finRange m).map ((fun i : Fin (m + 1) => m + 1 - 1 - i.val) ∘ Fin.succ)).sum =
          ((List.finRange m).map fun i : Fin m => m - 1 - i.val).sum := by
        congr 1
        apply List.map_congr_left
        intro i _
        simp only [Function.comp_apply, Fin.val_succ]
        omega
      change (m + 1 - 1 - 0) + ((List.finRange m).map ((fun i : Fin (m + 1) => m + 1 - 1 - i.val) ∘ Fin.succ)).sum = (m + 1).choose 2
      have hch : (m + 1).choose 2 = m + m.choose 2 := by
        simpa [Nat.choose_one_right] using Nat.choose_succ_succ m 1
      rw [htail, ih, hch, show m + 1 - 1 - 0 = m by omega]
  exact hsum n

private theorem encode_length (n : ℕ) (e : Pairs n → Bool) (k : ℕ) :
    (encode e k).length = n + n.choose 2 + k + 2 := by
  simp only [encode, List.length_append, List.length_replicate, List.length_singleton, edgeBits_length]
  omega

private theorem replicate_true_false_append_inj :
    ∀ (a b : ℕ) (r₁ r₂ : List Bool),
      List.replicate a true ++ false :: r₁ = List.replicate b true ++ false :: r₂ →
      a = b ∧ r₁ = r₂
  | 0, 0, _, _, h => by simpa using h
  | 0, b + 1, _, _, h => by simp [List.replicate_succ] at h
  | a + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | a + 1, b + 1, r₁, r₂, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨hab, hr⟩ := replicate_true_false_append_inj a b r₁ r₂ h
    exact ⟨congrArg Nat.succ hab, hr⟩

private theorem encode_nk_inj (n₁ n₂ : ℕ) (e₁ : Pairs n₁ → Bool) (e₂ : Pairs n₂ → Bool) (k₁ k₂ : ℕ)
    (h : encode e₁ k₁ = encode e₂ k₂) : n₁ = n₂ ∧ k₁ = k₂ := by
  have hlen := congrArg List.length h
  rw [encode_length, encode_length] at hlen
  simp only [encode, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hn, _⟩ := replicate_true_false_append_inj n₁ n₂ _ _ h
  subst hn
  exact ⟨rfl, by omega⟩

private theorem hasClique_zero (n : ℕ) (e : Pairs n → Bool) : HasClique e 0 :=
  ⟨∅, by simp, fun _ hi => absurd hi (Finset.notMem_empty _)⟩

private theorem hasClique_one (n : ℕ) (e : Pairs n → Bool) : HasClique e 1 ↔ 1 ≤ n := by
  constructor
  · rintro ⟨S, hcard, _⟩
    have := S.card_le_univ
    simp only [Fintype.card_fin] at this
    omega
  · intro hn
    refine ⟨{⟨0, hn⟩}, by simp, fun i hi j hj hne => ?_⟩
    simp only [Finset.mem_singleton] at hi hj
    exact absurd (hi.trans hj.symm) hne

private theorem not_hasClique_of_lt (n : ℕ) (e : Pairs n → Bool) (k : ℕ) (h : n < k) :
    ¬ HasClique e k := by
  rintro ⟨S, hcard, _⟩
  have := S.card_le_univ
  simp only [Fintype.card_fin] at this
  omega

private theorem hasClique_mono (n : ℕ) (e : Pairs n → Bool) (k₁ k₂ : ℕ)
    (hle : k₁ ≤ k₂) (h : HasClique e k₂) : HasClique e k₁ := by
  obtain ⟨S, hcard, hadj⟩ := h
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (by omega : k₁ ≤ S.card)
  exact ⟨T, hTcard, fun i hi j hj hne => hadj i (hTS hi) j (hTS hj) hne⟩

private theorem hasClique_edge_card (n : ℕ) (e : Pairs n → Bool) (k : ℕ) (h : HasClique e k) :
    k.choose 2 ≤ (Finset.univ.filter fun p : Pairs n => e p = true).card := by
  obtain ⟨S, hcard, hadj⟩ := h
  let edges : Finset (Pairs n) :=
    Finset.univ.filter fun p : Pairs n => p.1.1 ∈ S ∧ p.1.2 ∈ S ∧ e p = true
  have hsub : edges ⊆ Finset.univ.filter fun p : Pairs n => e p = true := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2.2⟩
  have hsurj : (S.powersetCard 2).card ≤ edges.card := by
    refine Finset.card_le_card_of_surjOn (fun p : Pairs n => {p.1.1, p.1.2}) ?_
    intro t ht
    obtain ⟨htS, htcard⟩ := Finset.mem_powersetCard.mp ht
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp htcard
    have ha : a ∈ S := htS (by simp)
    have hb : b ∈ S := htS (by simp)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have he : e ⟨(a, b), hlt⟩ = true := by
        have := hadj a ha b hb hab
        simpa [Adj, hlt] using this
      refine ⟨⟨(a, b), hlt⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb, he⟩
    · have he : e ⟨(b, a), hgt⟩ = true := by
        have := hadj b hb a ha hab.symm
        simpa [Adj, hgt] using this
      refine ⟨⟨(b, a), hgt⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, ha, he⟩
      · exact Finset.pair_comm b a
  calc
    k.choose 2 = (S.powersetCard 2).card := by rw [Finset.card_powersetCard, hcard]
    _ ≤ edges.card := hsurj
    _ ≤ (Finset.univ.filter fun p : Pairs n => e p = true).card := Finset.card_le_card hsub

theorem OMA.solution : OMA.R_b2_tcs_6592_R1.H1 :=
  ⟨encode_length, encode_nk_inj, hasClique_zero, hasClique_one, not_hasClique_of_lt,
    hasClique_mono, hasClique_edge_card⟩
