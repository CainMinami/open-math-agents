import OMAStatements.S_mo_425806_c2
import Mathlib

open OMA.S_mo_425806_c2

namespace P425806

open Classical Finset

lemma cons_iff {k n : ℕ} (r : Fin n → Fin n) (R : Fin k → Fin n → Fin n) :
    IsLatinRect (Matrix.vecCons r R) ↔
      IsLatinRect R ∧ Function.Injective r ∧ ∀ c i, R i c ≠ r c := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i => by simpa using h1 i.succ, fun c i j hij => ?_⟩, by simpa using h1 0, ?_⟩
    · have := @h2 c i.succ j.succ (by simpa using hij)
      exact Fin.succ_injective _ this
    · intro c i h
      have := @h2 c i.succ 0 (by simpa using h)
      exact Fin.succ_ne_zero i this
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨fun i => ?_, fun c i j => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using h3
      · simpa using h1 i
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · intro h; exact absurd (by simpa using h.symm) (h4 c j)
      · intro h; exact absurd (by simpa using h) (h4 c i)
      · intro h
        have := @h2 c i j (by simpa using h)
        rw [this]

lemma card_ext {k n : ℕ} (R : Fin k → Fin n → Fin n) (hR : IsLatinRect R) :
    (univ.filter fun r : Fin n → Fin n => IsLatinRect (Matrix.vecCons r R)).card =
      (avail R).permanent := by
  have h1 : (avail R).permanent =
      (univ.filter fun σ : Equiv.Perm (Fin n) => ∀ c i, R i c ≠ σ c).card := by
    rw [Matrix.permanent, card_filter]
    refine sum_congr rfl fun σ _ => ?_
    unfold avail
    rw [Finset.prod_ite_zero]
    simp
  rw [h1]
  symm
  refine card_bij (fun σ _ => ⇑σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    exact (cons_iff _ _).2 ⟨hR, σ.injective, hσ⟩
  · intro σ _ τ _ h
    exact DFunLike.coe_injective h
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    obtain ⟨-, h3, h4⟩ := (cons_iff _ _).1 hr
    exact ⟨Equiv.ofBijective r (Finite.injective_iff_bijective.1 h3), by simpa using h4, rfl⟩

lemma colsum {k n : ℕ} (R : Fin k → Fin n → Fin n) (hR : IsLatinRect R) (c : Fin n) :
    ∑ s, avail R s c + k = n := by
  have h1 : ∑ s, avail R s c = (univ.filter fun s => ∀ i, R i c ≠ s).card := by
    rw [card_filter]; rfl
  have h2 : (univ.filter fun s => ¬ ∀ i, R i c ≠ s) = univ.image fun i => R i c := by
    ext s; simp
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun s => ∀ i, R i c ≠ s)
  rw [h2, card_image_of_injective _ (hR.2 c)] at h3
  rw [h1]; simpa using h3

lemma rowsum {k n : ℕ} (R : Fin k → Fin n → Fin n) (hR : IsLatinRect R) (s : Fin n) :
    ∑ c, avail R s c + k = n := by
  have h1 : ∑ c, avail R s c = (univ.filter fun c => ∀ i, R i c ≠ s).card := by
    rw [card_filter]; rfl
  choose f hf using fun i => (Finite.injective_iff_bijective.1 (hR.1 i)).2 s
  have h2 : (univ.filter fun c => ¬ ∀ i, R i c ≠ s) = univ.image f := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_image, not_forall, not_not]
    exact exists_congr fun i => ⟨fun h => hR.1 i ((hf i).trans h.symm), fun h => h ▸ hf i⟩
  have hinj : Function.Injective f := by
    intro i j hij
    refine hR.2 (f i) ?_
    show R i (f i) = R j (f i)
    rw [hf i, hij, hf j]
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun c => ∀ i, R i c ≠ s)
  rw [h2, card_image_of_injective _ hinj] at h3
  rw [h1]; simpa using h3

/-- a regular relation of positive degree contains a perfect matching -/
lemma hall {n m : ℕ} (B : Fin n → Fin n → Prop)
    (h1 : ∀ c, (univ.filter fun s => B s c).card = m + 1)
    (h2 : ∀ s, (univ.filter fun c => B s c).card = m + 1) :
    ∃ r : Fin n → Fin n, Function.Injective r ∧ ∀ c, B (r c) c := by
  have := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun c => univ.filter fun s => B s c)).1 ?_
  · obtain ⟨r, hr, h⟩ := this
    exact ⟨r, hr, fun c => by simpa using h c⟩
  · intro A
    have := Finset.card_mul_le_card_mul (s := A)
      (t := A.biUnion fun c => univ.filter fun s => B s c) (fun c s => B s c)
      (m := m + 1) (n := m + 1) ?_ ?_
    · exact Nat.le_of_mul_le_mul_right this (Nat.succ_pos m)
    · intro c hc
      rw [← h1 c]
      refine card_le_card fun s hs => ?_
      simp only [mem_filter, mem_univ, true_and] at hs
      simp only [Finset.mem_bipartiteAbove, mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨⟨c, hc, hs⟩, hs⟩
    · intro s _
      rw [← h2 s]
      refine card_le_card fun c hc => ?_
      simp only [Finset.mem_bipartiteBelow] at hc
      simpa using hc.2

lemma decomp {n : ℕ} : ∀ (k : ℕ) (B : Fin n → Fin n → Prop),
    (∀ c, (univ.filter fun s => B s c).card = k) → (∀ s, (univ.filter fun c => B s c).card = k) →
    ∃ R : Fin k → Fin n → Fin n, IsLatinRect R ∧ ∀ s c, B s c ↔ ∃ i, R i c = s := by
  intro k
  induction k with
  | zero =>
    intro B h1 _
    refine ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun c i => i.elim0⟩, fun s c => ?_⟩
    have := h1 c
    rw [card_eq_zero, filter_eq_empty_iff] at this
    simpa using this (mem_univ s)
  | succ k ih =>
    intro B h1 h2
    obtain ⟨r, hr, hB⟩ := hall B h1 h2
    have g1 : ∀ c, (univ.filter fun s => B s c ∧ r c ≠ s).card = k := by
      intro c
      have : (univ.filter fun s => B s c ∧ r c ≠ s) = (univ.filter fun s => B s c).erase (r c) := by
        ext s; simp only [mem_filter, mem_univ, true_and, mem_erase]
        exact ⟨fun h => ⟨h.2.symm, h.1⟩, fun h => ⟨h.2, h.1.symm⟩⟩
      rw [this, card_erase_of_mem (by simpa using hB c), h1]; rfl
    have g2 : ∀ s, (univ.filter fun c => B s c ∧ r c ≠ s).card = k := by
      intro s
      obtain ⟨c0, rfl⟩ := (Finite.injective_iff_bijective.1 hr).2 s
      have : (univ.filter fun c => B (r c0) c ∧ r c ≠ r c0) =
          (univ.filter fun c => B (r c0) c).erase c0 := by
        ext c; simp only [mem_filter, mem_univ, true_and, mem_erase]
        exact ⟨fun h => ⟨fun e => h.2 (by rw [e]), h.1⟩, fun h => ⟨h.2, fun e => h.1 (hr e)⟩⟩
      rw [this, card_erase_of_mem (by simpa using hB c0), h2]; rfl
    obtain ⟨R, hR, h⟩ := ih (fun s c => B s c ∧ r c ≠ s)
      (fun c => by convert g1 c) (fun s => by convert g2 s)
    · refine ⟨Matrix.vecCons r R, (cons_iff _ _).2 ⟨hR, hr, fun c i hi => ?_⟩, fun s c => ?_⟩
      · exact ((h (r c) c).2 ⟨i, hi⟩).2 rfl
      · rw [Fin.exists_fin_succ]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
        rw [← h]
        by_cases e : r c = s
        · simp [e]; rw [← e]; exact hB c
        · simp [e]

lemma compl_card {n k : ℕ} (f : Fin n → ℕ) (h : ∀ i, f i = 0 ∨ f i = 1) (hs : ∑ i, f i + k = n) :
    (univ.filter fun i => f i = 0).card = k := by
  have h1 : ∑ i, f i = (univ.filter fun i => ¬ f i = 0).card := by
    rw [card_filter]
    refine sum_congr rfl fun i _ => ?_
    rcases h i with h | h <;> simp [h]
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => f i = 0)
  rw [card_univ, Fintype.card_fin] at h3
  omega

end P425806

open P425806 Finset Classical in
theorem OMA.solution : type_of% @OMA.S_mo_425806_c2.main := by
  intro k n
  refine ⟨fun R hR => ⟨?_, rowsum R hR, colsum R hR⟩, ?_, ?_, ?_⟩
  · convert card_ext R hR
  · intro M h01 h1 h2
    obtain ⟨R, hR, h⟩ := decomp k (fun s c => M s c = 0)
      (fun c => by convert compl_card (fun s => M s c) (fun s => h01 s c) (h2 c))
      (fun s => by convert compl_card (fun c => M s c) (fun c => h01 s c) (h1 s))
    refine ⟨R, hR, ?_⟩
    ext s c
    unfold avail
    split_ifs with hc
    · rcases h01 s c with h0 | h0
      · obtain ⟨i, hi⟩ := (h s c).1 h0
        exact absurd hi (hc i)
      · exact h0.symm
    · push Not at hc
      exact ((h s c).2 hc).symm
  · rw [card_eq_sum_card_fiberwise (f := fun R' : Fin (k + 1) → Fin n → Fin n => Matrix.vecTail R')
      (t := univ.filter (fun R : Fin k → Fin n → Fin n => IsLatinRect R))]
    · refine sum_congr rfl fun R hR => ?_
      rw [← card_ext R (by simpa using hR)]
      refine card_bij' (fun R' _ => Matrix.vecHead R') (fun r _ => Matrix.vecCons r R) ?_ ?_ ?_ ?_
      · intro R' hR'
        simp only [mem_filter, mem_univ, true_and] at hR' ⊢
        rw [← hR'.2, Matrix.cons_head_tail]; exact hR'.1
      · intro r hr
        simp only [mem_filter, mem_univ, true_and] at hr ⊢
        exact ⟨hr, by simp⟩
      · intro R' hR'
        simp only [mem_filter, mem_univ, true_and] at hR'
        rw [← hR'.2, Matrix.cons_head_tail]
      · intro r _
        simp
    · intro R' hR'
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hR' ⊢
      rw [← Matrix.cons_head_tail R', cons_iff] at hR'
      exact hR'.1
  · intro hk R hR
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 + k := ⟨n - k - 1, by omega⟩
    have c1 := colsum R hR
    have c2 := rowsum R hR
    obtain ⟨r, hr, h⟩ := hall (m := m) (fun s c => ∀ i, R i c ≠ s)
      (fun c => by
        have := c1 c
        simp only [avail] at this
        rw [← card_filter] at this
        have e : ∀ x : ℕ, x + k = n → x = m + 1 := fun x hx => by omega
        convert e _ this)
      (fun s => by
        have := c2 s
        simp only [avail] at this
        rw [← card_filter] at this
        have e : ∀ x : ℕ, x + k = n → x = m + 1 := fun x hx => by omega
        convert e _ this)
    exact ⟨r, (cons_iff _ _).2 ⟨hR, hr, h⟩⟩
