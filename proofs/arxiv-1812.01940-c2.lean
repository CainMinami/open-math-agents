import OMAStatements.S_arxiv_1812_01940_c2
import Mathlib

namespace TightForest
open OMA.S_arxiv_1812_01940_c2 Finset

variable {n : ℕ}

lemma bdd (r k : ℕ) : BddAbove {m : ℕ | ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = r) ∧
    ¬ ContainsForest r k H ∧ H.card = m} := by
  refine ⟨Fintype.card (Finset (Fin n)), ?_⟩
  rintro m ⟨H, -, -, rfl⟩
  exact card_le_univ H

lemma window_mem {r : ℕ} {p : List (Fin n)} {i : ℕ} (hi : i < p.length + 1 - r) :
    ((p.drop i).take r).toFinset ∈ windows r p := by
  unfold windows
  exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

/-- every vertex of a tight path lies on one of its edges -/
lemma mem_window {r : ℕ} (hr : 0 < r) {p : List (Fin n)} (hp : r ≤ p.length) {v : Fin n} (hv : v ∈ p) :
    ∃ e ∈ windows r p, v ∈ e := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
  refine ⟨_, window_mem (i := min j (p.length - r)) (by omega), ?_⟩
  rw [List.mem_toFinset, List.mem_iff_getElem]
  refine ⟨j - min j (p.length - r), ?_, ?_⟩
  · simp; omega
  · rw [List.getElem_take, List.getElem_drop]; congr 1; omega

/-- a tight path all of whose edges meet `S` has at most `r` edges per vertex of `S` -/
lemma hit {r : ℕ} (hr : 0 < r) (S : Finset (Fin n)) : ∀ (m : ℕ) (p : List (Fin n)), p.length = m →
    (∀ i, i < p.length + 1 - r → ∃ v ∈ (p.drop i).take r, v ∈ S) →
      p.length + 1 - r ≤ r * p.countP (· ∈ S) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro p hp h
  by_cases hl : p.length < r
  · rw [show p.length + 1 - r = 0 by omega]; exact Nat.zero_le _
  push Not at hl
  have h1 : 1 ≤ (p.take r).countP (· ∈ S) := by
    obtain ⟨v, hv, hvS⟩ := h 0 (by omega)
    exact List.countP_pos_iff.2 ⟨v, by simpa using hv, by simpa using hvS⟩
  have h2 := ih (p.drop r).length (by simp; omega) (p.drop r) rfl (by
    intro i hi
    rw [List.drop_drop]
    exact h (r + i) (by simp at hi; omega))
  have h3 : p.countP (· ∈ S) = (p.take r).countP (· ∈ S) + (p.drop r).countP (· ∈ S) := by
    rw [← List.countP_append, List.take_append_drop]
  rw [h3, mul_add]
  have h4 : r * 1 ≤ r * (p.take r).countP (· ∈ S) := Nat.mul_le_mul_left _ h1
  simp only [List.length_drop] at h2
  omega

lemma sum_le (r : ℕ) (f : List (Fin n) → ℕ) (P : List (List (Fin n)))
    (h : ∀ p ∈ P, p.length + 1 - r ≤ r * f p) :
    (P.map (fun p => p.length + 1 - r)).sum ≤ r * (P.map f).sum := by
  induction P with
  | nil => simp
  | cons a P ih =>
    have h1 := h a (by simp)
    have h2 := ih fun p hp => h p (by simp [hp])
    simp only [List.map_cons, List.sum_cons, mul_add]; omega

lemma sum_len (r : ℕ) (P : List (List (Fin n))) (h : ∀ p ∈ P, r ≤ p.length) :
    (P.map (fun p => p.length + 1 - r)).sum + P.length * r = (P.map List.length).sum + P.length := by
  induction P with
  | nil => simp
  | cons a P ih =>
    have h1 := h a (by simp)
    have h2 := ih fun p hp => h p (by simp [hp])
    simp only [List.map_cons, List.sum_cons, List.length_cons, add_mul]; omega

lemma lower1 (r k : ℕ) (hr : 2 ≤ r) (hk : 0 < k) (hn : k + r - 1 ≤ n) :
    (k + r - 2).choose r ≤ ex r n k := by
  let A : Finset (Fin n) := univ.filter (fun v => v.1 < k + r - 2)
  have hA : #A = k + r - 2 := by
    have : A = Finset.univ.map (Fin.castLEEmb (show k + r - 2 ≤ n by omega)) := by
      ext v
      simp only [A, mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
      exact ⟨fun h => ⟨⟨v.1, h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.2⟩
    rw [this, card_map, card_univ, Fintype.card_fin]
  refine le_csSup (bdd r k) ⟨powersetCard r A, fun e he => (mem_powersetCard.1 he).2, ?_, by
    rw [card_powersetCard, hA]⟩
  rintro ⟨P, hnd, hlen, hsum, hH⟩
  have h1 : P.flatten.toFinset ⊆ A := by
    intro v hv
    rw [List.mem_toFinset, List.mem_flatten] at hv
    obtain ⟨p, hp, hv⟩ := hv
    obtain ⟨e, he, hve⟩ := mem_window (by omega) (hlen p hp) hv
    exact (mem_powersetCard.1 (hH p hp e he)).1 hve
  have h2 := card_le_card h1
  rw [List.toFinset_card_of_nodup hnd, hA, List.length_flatten] at h2
  have h3 := sum_len r P hlen
  have h4 : 1 ≤ P.length := by
    rcases P with _ | ⟨a, P⟩
    · simp at hsum; omega
    · simp
  rw [hsum] at h3
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  nlinarith [Nat.mul_le_mul_right r' h4, show k + (r' + 1) - 2 = k + r' - 1 by omega, show k + r' - 1 + 1 = k + r' by omega]

lemma card_meet (r : ℕ) (T : Finset (Fin n)) :
    #((powersetCard r (univ : Finset (Fin n))).filter (fun e => ¬ Disjoint e T)) =
      n.choose r - (n - #T).choose r := by
  have h1 : (powersetCard r (univ : Finset (Fin n))).filter (fun e => Disjoint e T) = powersetCard r Tᶜ := by
    ext e
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, subset_compl_iff_disjoint_right]
    tauto
  have h2 := card_filter_add_card_filter_not (s := powersetCard r (univ : Finset (Fin n)))
    (fun e => Disjoint e T)
  rw [h1, card_powersetCard, card_powersetCard, card_compl, Fintype.card_fin, card_univ,
    Fintype.card_fin] at h2
  omega

lemma lower2 (r k : ℕ) (hr : 2 ≤ r) (hk : k % r = 1) (hn : k + r - 1 ≤ n) :
    n.choose r - (n - (k - 1) / r).choose r ≤ ex r n k := by
  have hdiv : r * ((k - 1) / r) = k - 1 := Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' (by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hk
    · exact h)).1 (by rw [Nat.ModEq, hk, Nat.mod_eq_of_lt (by omega)]))
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  set s := (k - 1) / r with hs
  have hsn : s ≤ n := (Nat.div_le_self _ _).trans (by omega)
  let S : Finset (Fin n) := univ.map (Fin.castLEEmb hsn)
  have hS : #S = s := by simp [S]
  refine le_csSup (bdd r k) ⟨(powersetCard r (univ : Finset (Fin n))).filter (fun e => ¬ Disjoint e S),
    fun e he => (mem_powersetCard.1 (mem_filter.1 he).1).2, ?_, by rw [card_meet, hS]⟩
  rintro ⟨P, hnd, hlen, hsum, hH⟩
  have h1 := sum_le r (fun p => p.countP (· ∈ S)) P (fun p hp => hit (by omega) S _ p rfl (by
    intro i hi
    have h := (mem_filter.1 (hH p hp _ (window_mem hi))).2
    rw [not_disjoint_iff] at h
    obtain ⟨v, hv, hvS⟩ := h
    exact ⟨v, List.mem_toFinset.1 hv, hvS⟩))
  have h2 : (P.map (fun p => p.countP (· ∈ S))).sum ≤ s := by
    rw [← hS]
    have h3 : (P.map (fun p => p.countP (· ∈ S))).sum = P.flatten.countP (· ∈ S) := by
      rw [List.countP_flatten]
    rw [h3, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
    apply card_le_card
    intro v hv
    simpa using (List.mem_filter.1 (List.mem_toFinset.1 hv)).2
  rw [hsum] at h1
  have h3 := Nat.mul_le_mul_left r h2
  rw [hdiv] at h3
  omega

/-- greedy matchings: `j` disjoint edges, or a small set meeting all edges -/
lemma greedy (r : ℕ) (H : Finset (Finset (Fin n))) (hH : ∀ e ∈ H, #e = r) (j : ℕ) :
    (∃ P : List (List (Fin n)), P.flatten.Nodup ∧ (∀ p ∈ P, p.length = r ∧ p.toFinset ∈ H) ∧
      P.length = j) ∨ ∃ T : Finset (Fin n), #T ≤ r * (j - 1) ∧ ∀ e ∈ H, ¬ Disjoint e T := by
  induction j with
  | zero => exact Or.inl ⟨[], by simp, by simp, rfl⟩
  | succ j ih =>
    rcases ih with ⟨P, h1, h2, h3⟩ | ⟨T, h1, h2⟩
    · by_cases h : ∀ e ∈ H, ¬ Disjoint e P.flatten.toFinset
      · refine Or.inr ⟨_, ?_, h⟩
        refine (List.toFinset_card_le _).trans ?_
        rw [List.length_flatten, Nat.add_sub_cancel, ← h3]
        have : P.map List.length = P.map fun _ => r := List.map_congr_left fun p hp => (h2 p hp).1
        rw [this]; simp [mul_comm]
      · push Not at h
        obtain ⟨e, he, hd⟩ := h
        refine Or.inl ⟨e.toList :: P, ?_, ?_, by simp [h3]⟩
        · rw [List.flatten_cons, List.nodup_append]
          refine ⟨e.nodup_toList, h1, ?_⟩
          rintro a ha b hb rfl
          exact disjoint_left.1 hd (mem_toList.1 ha) (List.mem_toFinset.2 hb)
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · simp [hH e he, he]
          · exact h2 p hp
    · exact Or.inr ⟨T, h1.trans (Nat.mul_le_mul_left _ (by omega)), h2⟩

lemma upper (r k : ℕ) (hk : 0 < k) : ex r n k ≤ n.choose r - (n - r * (k - 1)).choose r := by
  apply csSup_le
  · refine ⟨0, ∅, by simp, ?_, rfl⟩
    rintro ⟨P, -, hlen, hsum, hH⟩
    have : ∀ p ∈ P, p.length + 1 - r = 0 := by
      intro p hp
      by_contra h
      have := hH p hp _ (window_mem (i := 0) (by omega))
      simp at this
    rw [List.sum_eq_zero (by simpa using this)] at hsum
    omega
  · rintro m ⟨H, hH, hF, rfl⟩
    rcases greedy r H hH k with ⟨P, h1, h2, h3⟩ | ⟨T, h1, h2⟩
    · exfalso
      refine hF ⟨P, h1, fun p hp => (h2 p hp).1.ge, ?_, ?_⟩
      · have : P.map (fun p => p.length + 1 - r) = P.map fun _ => 1 :=
          List.map_congr_left fun p hp => by rw [(h2 p hp).1]; omega
        rw [this]; simp [h3]
      · intro p hp e he
        unfold windows at he
        rw [(h2 p hp).1] at he
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
        have hi0 : i = 0 := by have := List.mem_range.1 hi; omega
        subst hi0
        rw [List.drop_zero, List.take_of_length_le (h2 p hp).1.le]
        exact (h2 p hp).2
    · have h3 : H ⊆ (powersetCard r (univ : Finset (Fin n))).filter (fun e => ¬ Disjoint e T) :=
        fun e he => mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hH e he⟩, h2 e he⟩
      refine (card_le_card h3).trans ?_
      rw [card_meet]
      exact Nat.sub_le_sub_left (Nat.choose_le_choose r (Nat.sub_le_sub_left h1 n)) _

end TightForest

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_01940_c2.main := by
  intro r k n hr hk hm hn
  exact ⟨max_le (TightForest.lower1 r k hr (by omega) hn) (TightForest.lower2 r k hr hm hn),
    TightForest.upper r k (by omega)⟩
