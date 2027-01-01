import OMAStatements.S_mo_198407_c2

open Matrix OMA.S_mo_198407_c2
open scoped ENat

namespace SplitRank
variable {n k b r : ℕ} {M Q : Mat n}

lemma layer_iff : M ∈ layer n k ↔ binary M ∧ M.rank = k := by
  classical
  unfold layer
  rw [Finset.mem_filter, ← (isHermitian_conjTranspose_mul_self M).rank_eq_card_non_zero_eigs,
    rank_conjTranspose_mul_self]
  refine and_congr_left' ?_
  constructor
  · intro h
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h
    intro i j
    simp only [mask, of_apply]
    split <;> simp
  · intro h
    refine Finset.mem_image.mpr ⟨Finset.univ.filter (fun p => M p.1 p.2 = 1),
      Finset.mem_univ _, ?_⟩
    ext i j
    rcases h i j with e | e <;> simp [mask, e]

lemma decomp : (∃ A ∈ layer n k, ∃ B ∈ layer n k, A + B = M ∧ A = Q) ↔
    balanced M Q ∧ Q.rank = k := by
  simp only [layer_iff]
  constructor
  · rintro ⟨A, ⟨ha, ra⟩, B, ⟨hb, rb⟩, rfl, rfl⟩
    rw [balanced, add_sub_cancel_left]
    exact ⟨⟨ha, hb, ra.trans rb.symm⟩, ra⟩
  · rintro ⟨⟨ha, hb, e⟩, ra⟩
    exact ⟨Q, ⟨ha, ra⟩, M-Q, ⟨hb, e.symm.trans ra⟩, add_sub_cancel _ _, rfl⟩

lemma cover_iff : M ∈ covered n b ↔ ∃ Q, balanced M Q ∧ Q.rank ≤ b := by
  classical
  simp only [covered, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_image₂]
  constructor
  · rintro ⟨k, hk, A, ha, B, hb, e⟩
    obtain ⟨h, rfl⟩ := (decomp (Q := A)).mp ⟨A, ha, B, hb, e, rfl⟩
    exact ⟨A, h, hk⟩
  · rintro ⟨Q, h, hq⟩
    obtain ⟨A, ha, B, hb, e, _⟩ := decomp.mpr ⟨h, rfl⟩
    exact ⟨_, hq, A, ha, B, hb, e⟩

lemma threshold : worst n r ≤ ↑b ↔
    ∀ M : Mat n, binary M ∧ M.rank = r → ∃ Q, balanced M Q ∧ Q.rank ≤ b := by
  simp only [worst, iSup_le_iff]
  refine forall_congr' fun M => forall_congr' fun _ => ?_
  rw [← ENat.lt_natCast_add_one_iff]
  simp only [iInf_lt_iff, ENat.lt_natCast_add_one_iff, Nat.cast_le, exists_prop]

lemma exactBound : worst n r = bound n r := by
  classical
  apply le_antisymm
  · apply Finset.le_inf
    intro b hb
    exact threshold.mpr fun M h => cover_iff.mp ((Finset.mem_filter.mp hb).2 (layer_iff.mpr h))
  · generalize he : worst n r = w
    induction w using ENat.recTopCoe with
    | top => exact le_top
    | coe b =>
      have h := threshold.mp he.le
      apply le_trans _ (show (↑(min b n) : ℕ∞) ≤ ↑b by exact_mod_cast min_le_left b n)
      apply Finset.inf_le (f := fun x : ℕ => (x : ℕ∞))
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)), ?_⟩
      intro M hm
      obtain ⟨Q, hq, hle⟩ := h M (layer_iff.mp hm)
      exact cover_iff.mpr ⟨Q, hq, le_min hle Q.rank_le_width⟩

lemma rankSum (A B : Mat n) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  apply le_trans _ (Submodule.finrank_add_le_finrank_add_finrank
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin))
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl⟩
  exact Submodule.mem_sup.mpr ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, by simp⟩

noncomputable def D (s : Finset (Fin n)) : Mat n :=
  diagonal fun i => if i ∈ s then 1 else 0

lemma rankD (s : Finset (Fin n)) : (D s).rank = s.card := by
  classical
  rw [D, rank_diagonal, Fintype.card_subtype]
  congr 1
  ext i
  by_cases hi : i ∈ s <;> simp [hi]

lemma witness (hr : r ≤ n) : ∃ s : Finset (Fin n), binary (D s) ∧ (D s).rank = r := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := r) (by simpa)
  refine ⟨s, ?_, (rankD s).trans hs⟩
  intro i j
  by_cases e : i = j
  · subst j
    by_cases hi : i ∈ s <;> simp [D, hi]
  · simp [D, e]

lemma lower (hr : r ≤ n) : (↑((r+1) / 2) : ℕ∞) ≤ worst n r := by
  obtain ⟨s, hs⟩ := witness hr
  unfold worst
  refine le_iSup_of_le (D s) (le_iSup_of_le hs ?_)
  refine le_iInf fun Q => le_iInf fun h => ?_
  have e := rankSum Q (D s - Q)
  rw [add_sub_cancel, hs.2, ← h.2.2] at e
  exact_mod_cast (show (r+1)/2 ≤ Q.rank by omega)

lemma diagEven (s : Finset (Fin n)) (h : balanced (D s) Q) : Even (D s).rank := by
  classical
  let t := s.filter fun i => Q i i = 1
  have sub : t ⊆ s := Finset.filter_subset _ _
  have zero : ∀ i j, D s i j = 0 → Q i j = 0 := by
    intro i j hij
    rcases h.1 i j with e | e
    · exact e
    have g := h.2.1 i j
    norm_num [Matrix.sub_apply, hij, e] at g
  have eq : Q = D t := by
    ext i j
    by_cases e : i = j
    · subst j
      by_cases hi : i ∈ s
      · rcases h.1 i i with a | a <;> simp [D, t, hi, a]
      · rw [zero i i (by simp [D, hi])]
        simp [D, t, hi]
    · rw [zero i j (by simp [D, e])]
      simp [D, e]
  have diff : D s - Q = D (s \ t) := by
    rw [eq]
    ext i j
    by_cases e : i = j
    · subst j
      by_cases hi : i ∈ t
      · simp [D, hi, sub hi]
      · by_cases g : i ∈ s <;> simp [D, hi, g]
    · simp [D, e]
  have he := h.2.2
  rw [diff, eq, rankD, rankD, Finset.card_sdiff_of_subset sub] at he
  have := Finset.card_le_card sub
  rw [rankD]
  exact ⟨t.card, by omega⟩

lemma infinite (hr : r ≤ n) (ho : Odd r) : worst n r = ⊤ := by
  obtain ⟨s, hs⟩ := witness hr
  apply top_unique
  unfold worst
  refine le_iSup_of_le (D s) (le_iSup_of_le hs ?_)
  refine le_iInf fun Q => le_iInf fun h => ?_
  have he := diagEven s h
  rw [hs.2] at he
  obtain ⟨a, ha⟩ := ho
  obtain ⟨b, hb⟩ := he
  omega

lemma full (hn : Even n) : worst n n = ↑(n / 2) := by
  apply le_antisymm
  · apply threshold.mpr
    rintro M ⟨hm, hr⟩
    obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin n))) (n := n/2) (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
    let A := D s * M
    have a : A.rank ≤ n/2 := by
      simpa only [rankD, hs] using rank_mul_le_left (D s) M
    have diff : M - A = D sᶜ * M := by
      ext i j
      by_cases hi : i ∈ s <;> simp [A, D, diagonal_mul, hi]
    have c : (M-A).rank ≤ n - n/2 := by
      rw [diff]
      simpa [rankD, Finset.card_compl, hs] using rank_mul_le_left (D sᶜ) M
    have l := rankSum A (M-A)
    rw [add_sub_cancel, hr] at l
    have bin : ∀ t : Finset (Fin n), binary (D t * M) := by
      intro t i j
      by_cases hi : i ∈ t
      · simpa [D, diagonal_mul, hi] using hm i j
      · simp [D, diagonal_mul, hi]
    refine ⟨A, ⟨bin s, diff.symm ▸ bin sᶜ, ?_⟩, a⟩
    obtain ⟨k, hk⟩ := hn
    omega
  · exact le_trans (Nat.cast_le.mpr (by omega : n/2 ≤ (n+1)/2)) (lower le_rfl)

end SplitRank

open SplitRank in
theorem OMA.solution : type_of% @OMA.S_mo_198407_c2.main := by
  refine ⟨?_, fun _ _ => exactBound, fun _ _ => lower, fun _ _ => infinite, fun _ => full⟩
  intro n M Q _
  simp only [decomp]
  exact ⟨fun h => ⟨_, Q.rank_le_width, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
