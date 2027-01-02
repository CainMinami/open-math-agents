import OMAStatements.S_arxiv_2206_00075_c2
import Mathlib

namespace PfSch
open OMA.S_arxiv_2206_00075_c2 Finset

/-- Index set: pairs `r < s < N` (stored as `⟨s, r⟩`) and a number below `m`. -/
def Idx (m N : ℕ) : Finset ((Σ _ : ℕ, ℕ) × ℕ) := ((range N).sigma (fun s => range s)) ×ˢ range m

lemma card_Idx (m N : ℕ) : (Idx m N).card = m * (N * (N - 1) / 2) := by
  rw [Idx, card_product, card_sigma, card_range, mul_comm]
  simp only [card_range]
  rw [sum_range_id]

lemma add_mul_notMem {M N : ℕ} {G : Finset ℕ} (h : IsPathTuple M N G) {c : ℕ} (hc : c ∉ G) (j : ℕ) : c + N * j ∉ G := by
  induction j with
  | zero => simpa using hc
  | succ j ih =>
    have := (h _ ih).2
    rwa [show c + N * (j + 1) = c + N * j + N by ring]

/-- A cell above a north step in the same class is not below the path. -/
lemma north_top {M N : ℕ} (hN : 0 < N) {G : Finset ℕ} (h : IsPathTuple M N G) {c d : ℕ} (hc : c + N ∉ G) (hd : d ∈ G)
    (hm : c % N = d % N) : d ≤ c := by
  by_contra hlt
  push Not at hlt
  have h1 := Nat.div_add_mod c N
  have h2 := Nat.div_add_mod d N
  have h3 : c / N < d / N := by
    by_contra h4
    push Not at h4
    have := Nat.mul_le_mul_left N h4
    omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt h3
  apply add_mul_notMem h hc j
  have : c + N + N * j = d := by
    rw [← h1, ← h2, hj, hm]; ring
  rwa [this]

lemma upper {m N : ℕ} (hN : 0 < N) {G : Finset ℕ} (h : IsPathTuple (N * m) N G) :
    pdinv (N * m) N G ≤ m * (N * (N - 1) / 2) := by
  rw [← card_Idx, pdinv]
  apply card_le_card_of_injOn
    (fun p => (⟨max (p.1 % N) (p.2 % N), min (p.1 % N) (p.2 % N)⟩, (p.2 - p.1) / N))
  · rintro ⟨c, d⟩ hp
    have hp := mem_filter.1 hp
    obtain ⟨hG, h1, h2, h3, h4⟩ := hp
    have hG := mem_product.1 hG
    simp only at h1 h2 h3 h4 hG
    have hne : c % N ≠ d % N := by
      intro he
      have := north_top hN h h1 hG.2 he
      omega
    have l1 := Nat.mod_lt c hN
    have l2 := Nat.mod_lt d hN
    refine mem_coe.2 (mem_product.2 ⟨mem_sigma.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩, mem_range.2 ?_⟩)
    · simp only; omega
    · simp only; omega
    · simp only
      rw [Nat.div_lt_iff_lt_mul hN]
      have : m * N = N * m := mul_comm _ _
      omega
  · rintro ⟨c, d⟩ hp ⟨c', d'⟩ hp' he
    obtain ⟨hG, h1, h2, h3, h4⟩ := mem_filter.1 hp
    obtain ⟨hG', h1', h2', h3', h4'⟩ := mem_filter.1 hp'
    have hG := mem_product.1 hG
    have hG' := mem_product.1 hG'
    simp only at h1 h2 h3 h4 hG h1' h2' h3' h4' hG'
    simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq] at he
    obtain ⟨⟨e1, e2⟩, e3⟩ := he
    have hcase : (c % N = c' % N ∧ d % N = d' % N) ∨ (c % N = d' % N ∧ d % N = c' % N) := by omega
    rcases hcase with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · have b1 := north_top hN h h1 hG'.1 a1
      have b2 := north_top hN h h1' hG.1 a1.symm
      have hc : c = c' := le_antisymm b2 b1
      subst hc
      have k1 := Nat.div_add_mod (d - c) N
      have k2 := Nat.div_add_mod (d' - c) N
      have k3 : (d - c) % N = (d' - c) % N := by
        have : (d - c) ≡ (d' - c) [MOD N] := by
          apply Nat.ModEq.add_right_cancel' c
          rw [Nat.sub_add_cancel h2.le, Nat.sub_add_cancel h2'.le]
          exact a2
        exact this
      rw [e3, k3] at k1
      have : d = d' := by omega
      rw [this]
    · have b1 := north_top hN h h1 hG'.2 a1
      have b2 := north_top hN h h1' hG.2 a2.symm
      omega

/-- The extremal path tuple: the class of `r` modulo `N` stops at height `2 m + 2 + r m`. -/
def ex (m N : ℕ) : Finset ℕ := (range (N * (N * m + 2 * m + 3))).filter (fun x => x / N ≤ 2 * m + 2 + x % N * m)

lemma mem_ex {m N : ℕ} (hN : 0 < N) (x : ℕ) : x ∈ ex m N ↔ x / N ≤ 2 * m + 2 + x % N * m := by
  rw [ex, mem_filter, and_iff_right_iff_imp]
  intro h
  rw [mem_range, mul_comm, ← Nat.div_lt_iff_lt_mul hN]
  have := Nat.mul_le_mul_right m (Nat.mod_lt x hN).le
  omega

lemma ex_path {m N : ℕ} (hN : 0 < N) : IsPathTuple (N * m) N (ex m N) := by
  intro i hi
  rw [mem_ex hN] at hi ⊢
  rw [mem_ex hN]
  rw [Nat.add_mul_div_left _ _ hN, Nat.add_mul_mod_self_left, Nat.add_div_right _ hN, Nat.add_mod_right]
  omega

lemma ex_nobasement {m N : ℕ} (hN : 0 < N) (hm : 0 < m) : NoBasement (N * m) N (ex m N) := by
  have key : ∀ i < N * m, i ∈ ex m N ∧ i + N ∈ ex m N ∧ i + N * m ∈ ex m N := by
    intro i hi
    have h1 : i / N < m := by rw [Nat.div_lt_iff_lt_mul hN, mul_comm]; exact hi
    rw [mem_ex hN, mem_ex hN, mem_ex hN, Nat.add_mul_div_left _ _ hN, Nat.add_mul_mod_self_left,
      Nat.add_div_right _ hN, Nat.add_mod_right]
    omega
  exact ⟨key, fun i hi => key i (lt_of_lt_of_le hi (Nat.le_mul_of_pos_right N hm))⟩

lemma divmod {N : ℕ} (hN : 0 < N) (a r : ℕ) (hr : r < N) : (N * a + r) / N = a ∧ (N * a + r) % N = r := by
  rw [Nat.mul_add_div hN, Nat.div_eq_of_lt hr, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]; simp

lemma lower {m N : ℕ} (hN : 0 < N) : m * (N * (N - 1) / 2) ≤ pdinv (N * m) N (ex m N) := by
  rw [← card_Idx, pdinv]
  apply card_le_card_of_injOn
    (fun t => (N * (2 * m + 2 + t.1.2 * m) + t.1.2, N * (2 * m + 2 + t.1.2 * m + t.2) + t.1.1))
  · rintro ⟨⟨s, r⟩, j⟩ ht
    have ht := mem_product.1 ht
    have h0 := mem_sigma.1 ht.1
    have h1 : s < N := mem_range.1 h0.1
    have h2 : r < s := mem_range.1 h0.2
    have h3 : j < m := mem_range.1 ht.2
    have hr : r < N := h2.trans h1
    obtain ⟨a1, a2⟩ := divmod hN (2 * m + 2 + r * m) r hr
    obtain ⟨b1, b2⟩ := divmod hN (2 * m + 2 + r * m + j) s h1
    have hrs : r * m + m ≤ s * m := by
      have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt h2)
      rwa [Nat.succ_mul] at this
    have e1 : N * (2 * m + 2 + r * m + j) = N * (2 * m + 2 + r * m) + N * j := by ring
    have e2 : N * j + N ≤ N * m := by
      have := Nat.mul_le_mul_left N (Nat.succ_le_of_lt h3)
      rwa [Nat.mul_succ] at this
    have e3 : N * (2 * m + 2 + r * m) = N * m + N * (m + 2 + r * m) := by ring
    refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩)
    · simp only; rw [mem_ex hN, a1, a2]
    · simp only; rw [mem_ex hN, b1, b2]; omega
    · simp only; rw [mem_ex hN, Nat.add_div_right _ hN, Nat.add_mod_right, a1, a2]; omega
    · simp only; omega
    · simp only; omega
    · simp only; omega
  · rintro ⟨⟨s, r⟩, j⟩ ht ⟨⟨s', r'⟩, j'⟩ ht' he
    have ht := mem_product.1 ht
    have h0 := mem_sigma.1 ht.1
    have h1 : s < N := mem_range.1 h0.1
    have h2 : r < s := mem_range.1 h0.2
    have ht' := mem_product.1 ht'
    have h0' := mem_sigma.1 ht'.1
    have h1' : s' < N := mem_range.1 h0'.1
    have h2' : r' < s' := mem_range.1 h0'.2
    simp only [Prod.mk.injEq] at he
    obtain ⟨_, a2⟩ := divmod hN (2 * m + 2 + r * m) r (h2.trans h1)
    obtain ⟨b1, b2⟩ := divmod hN (2 * m + 2 + r * m + j) s h1
    obtain ⟨_, a2'⟩ := divmod hN (2 * m + 2 + r' * m) r' (h2'.trans h1')
    obtain ⟨b1', b2'⟩ := divmod hN (2 * m + 2 + r' * m + j') s' h1'
    rw [he.1, a2'] at a2
    subst a2
    rw [he.2, b2'] at b2
    rw [he.2, b1'] at b1
    subst b2
    have : j = j' := by omega
    rw [this]

end PfSch

open OMA.S_arxiv_2206_00075_c2 PfSch in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00075_c2.main := by
  rintro M N hM hN ⟨m, rfl⟩
  have hm : 0 < m := Nat.pos_of_mul_pos_left hM
  rw [Nat.mul_div_cancel_left m hN]
  have he := le_antisymm (upper hN (ex_path (m := m) hN)) (lower hN)
  refine ⟨⟨⟨_, ex_path hN, he⟩, ?_⟩, ⟨⟨_, ex_path hN, ex_nobasement hN hm, he⟩, ?_⟩⟩
  · rintro c ⟨G, hG, rfl⟩
    exact upper hN hG
  · rintro c ⟨G, hG, _, rfl⟩
    exact upper hN hG
