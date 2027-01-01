import OMAStatements.S_mo_138353_c2

namespace OMA.S_mo_138353_c2

open Module

variable {D n : ℕ} (M : Fin n → Mat D)

private lemma column_spec (k : ℕ) (X : Mat D) :
    X ∈ columns M k ↔
      ∃ w : List (Fin n), w ≠ [] ∧ w.length ≤ k + 1 ∧ X = (w.map M).prod := by
  induction k generalizing X with
  | zero =>
    simp only [columns, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨[i], by simp⟩
    · rintro ⟨_ | ⟨i, w⟩, hw, hl, rfl⟩
      · exact (hw rfl).elim
      have : w = [] := by simpa using hl
      exact ⟨i, by simp [this]⟩
  | succ k ih =>
    simp only [columns, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_image]
    constructor
    · rintro (h | ⟨i, Y, hy, rfl⟩)
      · obtain ⟨w, hw, hl, he⟩ := (ih X).mp h
        exact ⟨w, hw, by omega, he⟩
      · obtain ⟨w, _, hl, rfl⟩ := (ih Y).mp hy
        exact ⟨i :: w, by simp, by simpa using hl, by simp⟩
    · rintro ⟨_ | ⟨i, w⟩, hw, hl, rfl⟩
      · exact (hw rfl).elim
      by_cases h : w = []
      · left
        exact (ih _).mpr ⟨i :: w, hw, by simp [h], rfl⟩
      · right
        exact ⟨i, (w.map M).prod, (ih _).mpr ⟨w, h, by simpa using hl, rfl⟩, by simp⟩

private lemma stage (k : ℕ) : space (columns M k) = words M k := by
  unfold space words
  congr 1
  exact Set.ext (column_spec M k)

private lemma grows : Monotone (words M) := by
  intro a b hab
  apply Submodule.span_mono
  rintro X ⟨w, hw, hl, he⟩
  exact ⟨w, hw, by omega, he⟩

private lemma within (k : ℕ) : words M k ≤ generated M := by
  apply Submodule.span_mono
  rintro X ⟨w, hw, _, he⟩
  exact ⟨w, hw, he⟩

private lemma stable (k : ℕ) (h : words M k = words M (k+1)) :
    words M k = generated M := by
  have step (i : Fin n) (X : Mat D) (hx : X ∈ words M k) : M i * X ∈ words M k := by
    rw [h]
    unfold words at hx
    induction hx using Submodule.span_induction with
    | mem Y hy =>
      obtain ⟨w, _, hl, rfl⟩ := hy
      exact Submodule.subset_span ⟨i :: w, by simp, by simpa using hl, by simp⟩
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx
  refine le_antisymm (within M k) (Submodule.span_le.mpr ?_)
  rintro X ⟨w, hw, rfl⟩
  induction w with
  | nil => exact (hw rfl).elim
  | cons i w ih =>
    by_cases e : w = []
    · exact Submodule.subset_span ⟨i :: w, hw, by simp [e], rfl⟩
    · rw [List.map_cons, List.prod_cons]
      exact step i _ (ih e)

private lemma full_stage (hi : LinearIndependent ℂ M) (k : ℕ)
    (hk : finrank ℂ (generated M) - n ≤ k) : words M k = generated M := by
  have growth (j : ℕ) (hj : words M j ≠ generated M) :
      n + j ≤ finrank ℂ (words M j) := by
    induction j with
    | zero =>
      rw [← stage, columns, space]
      have hc : (↑(Finset.univ.image M) : Set (Mat D)) = Set.range M := by
        ext X
        simp
      rw [hc, finrank_span_eq_card hi, Fintype.card_fin, Nat.add_zero]
    | succ j ih =>
      have hne : words M j ≠ generated M := by
        intro he
        exact hj (le_antisymm (within M _) (he ▸ grows M (Nat.le_succ j) : generated M ≤ words M (j+1)))
      have hlt := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (grows M (Nat.le_succ j)) (fun e => hne (stable M j e)))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hne) hlt)
  by_contra h
  have := growth k h
  have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (within M k) h)
  omega

private lemma test (s : Finset (Mat D)) (X : Mat D) :
    passes s X ↔ X ∈ space s := by
  classical
  unfold passes colRank space
  rw [Finset.coe_insert]
  constructor
  · intro h
    have e := Submodule.eq_of_le_of_finrank_le
      (Submodule.span_mono (Set.subset_insert X (s : Set (Mat D)))) h.le
    rw [e]
    exact Submodule.subset_span (Set.mem_insert X _)
  · intro h
    rw [Submodule.span_insert_eq_span h]

end OMA.S_mo_138353_c2

open OMA.S_mo_138353_c2 Module

theorem OMA.solution : type_of% @OMA.S_mo_138353_c2.main := by
  classical
  intro D n M hi hp
  let b := D ^ 2 - 1 - n
  have hdim := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hp)
  have ht : finrank ℂ (⊤ : Submodule ℂ (Mat D)) = D ^ 2 := by
    simp [Mat, Module.finrank_matrix, pow_two]
  rw [ht] at hdim
  have hb : finrank ℂ (generated M) - n ≤ b := by unfold b; omega
  have hs := full_stage M hi b hb
  have he : space (columns M b) = generated M := (stage M b).trans hs
  have criterion (k : ℕ) : answer M b ≤ k ↔
      ∀ p : Fin D × Fin D, unitAt p ∈ generated M → unitAt p ∈ words M k := by
    unfold answer
    rw [Finset.sup_le_iff]
    constructor
    · intro h p hp'
      by_cases hbk : b ≤ k
      · exact grows M hbk (hs.symm ▸ hp' : unitAt p ∈ words M b)
      by_contra hn
      have hy : passes (columns M b) (unitAt p) := by rwa [test, he]
      have hx : ¬ passes (columns M k) (unitAt p) := by rwa [test, stage]
      exact (Nat.not_succ_le_self k) (h k (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_of_not_ge hbk), p, hy, hx⟩))
    · intro h j hj
      obtain ⟨_, p, hy, hx⟩ := Finset.mem_filter.mp hj
      rw [test, he] at hy
      rw [test, stage] at hx
      exact Nat.succ_le_of_lt (lt_of_not_ge fun hkj => hx (grows M hkj (h p hy)))
  refine ⟨he, ?_, (criterion _).mpr ?_, criterion⟩
  · unfold colRank
    rw [he]
  · intro p h
    rwa [full_stage M hi _ le_rfl]
