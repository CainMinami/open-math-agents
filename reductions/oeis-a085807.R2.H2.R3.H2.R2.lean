import OMAReductions.R_oeis_a085807_R2_H2_R3

/-!
# A085807. Opposite crossings of the same integer cut
For qtyan0721 with OpenAI Codex (GPT-6).

Match the positive and negative displacements one level at a time.
Only pairs straddling a common level in opposite directions need comparing.
In particular the band prices need not be monotone. The conclusion below
rules out a zero of the marked sum. Both cofactor tests are hypotheses.
-/
namespace OMA.R_oeis_a085807_R2_H2_R3_H2_R2
open Finset

lemma balance {n : ℕ} {f : ℕ → ℕ}
    (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)) (k : ℕ) :
    (((Ico 1 n).filter fun i => i ≤ k ∧ k < f i)).card = (((Ico 1 n).filter fun i => f i ≤ k ∧ k < i)).card := by
  let W := fun i : ℕ => if i ≤ k then (1 : ℕ) else 0
  have total : (∑ d ∈ Ico 1 n, W (f d)) = ∑ d ∈ Ico 1 n, W d := by
    apply sum_bij (fun d _ => f d)
    · exact fun _ hd => mem_Ico.mpr (hf.mapsTo (mem_Ico.mp hd))
    · exact fun _ hd _ he => hf.injOn (mem_Ico.mp hd) (mem_Ico.mp he)
    · intro e he
      obtain ⟨d, hd, rfl⟩ := hf.surjOn (mem_Ico.mp he)
      exact ⟨d, mem_Ico.mpr hd, rfl⟩
    · exact fun _ _ => rfl
  have aux : (((Ico 1 n).filter fun i => i ≤ k ∧ k < f i)).card + ∑ d ∈ Ico 1 n, W (f d) =
      (((Ico 1 n).filter fun i => f i ≤ k ∧ k < i)).card + ∑ d ∈ Ico 1 n, W d := by
    have cc (p : ℕ → Prop) [DecidablePred p] : ((Ico 1 n).filter p).card = ∑ i ∈ Ico 1 n, if p i then 1 else 0 := by simp
    rw [cc, cc, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    unfold W
    split_ifs <;> omega
  rw [total] at aux
  exact Nat.add_right_cancel aux

lemma layers {n : ℕ} {f : ℕ → ℕ}
    (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)) (G : ℕ → ℝ) :
    (∑ d ∈ Ico 1 n, G d * ((f d : ℝ) - d)) =
      ∑ k ∈ range n, ((∑ i ∈ ((Ico 1 n).filter fun i => i ≤ k ∧ k < f i), G i) - ∑ j ∈ ((Ico 1 n).filter fun i => f i ≤ k ∧ k < i), G j) := by
  simp only [sum_filter, ← sum_sub_distrib]
  rw [sum_comm (s := range n)]
  refine sum_congr rfl fun d hd => ?_
  have count (i : ℕ) (hi : i < n) :
      (∑ k ∈ range n, if k < i then G d else 0) = (i : ℝ) * G d := by
    rw [← sum_filter]
    have he : (range n).filter (fun k => k < i) = range i := by
      ext k
      simp only [mem_filter, mem_range]
      omega
    rw [he, sum_const, card_range, nsmul_eq_mul]
  rw [mul_comm, sub_mul, ← count (f d) (hf.mapsTo (mem_Ico.mp hd)).2,
    ← count d (mem_Ico.mp hd).2, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> first | omega | ring

lemma compare_sums (G : ℕ → ℝ) (s u : Finset ℕ) (hc : s.card = u.card)
    (hs : s.Nonempty) (h : ∀ i ∈ s, ∀ j ∈ u, G j < G i) :
    (∑ j ∈ u, G j) < ∑ i ∈ s, G i := by
  have hu := card_pos.mp (hc ▸ card_pos.mpr hs : 0 < u.card)
  have hh : (∑ _i ∈ s, ∑ j ∈ u, G j) < ∑ i ∈ s, ∑ _j ∈ u, G i :=
    sum_lt_sum_of_nonempty hs fun i hi => sum_lt_sum_of_nonempty hu (h i hi)
  simp only [sum_const, nsmul_eq_mul, hc, ← mul_sum] at hh
  exact lt_of_mul_lt_mul_left hh (Nat.cast_nonneg _)

lemma crossing {n : ℕ} {f : ℕ → ℕ}
    (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n))
    (hm : ∃ d ∈ Ico 1 n, f d ≠ d) (G : ℕ → ℝ)
    (hg : ∀ k, ∀ i ∈ ((Ico 1 n).filter fun i => i ≤ k ∧ k < f i), ∀ j ∈ ((Ico 1 n).filter fun i => f i ≤ k ∧ k < i), G j < G i) :
    0 < ∑ d ∈ Ico 1 n, G d * ((f d : ℝ) - d) := by
  have grow (k : ℕ) (h : (((Ico 1 n).filter fun i => i ≤ k ∧ k < f i)).Nonempty) :=
    sub_pos.mpr (compare_sums G _ _ (balance hf k) h (hg k))
  rw [layers hf]
  apply sum_pos'
  · intro k _
    by_cases h : (((Ico 1 n).filter fun i => i ≤ k ∧ k < f i)).Nonempty
    · exact (grow k h).le
    have h₁ := not_nonempty_iff_eq_empty.mp h
    have h₂ := balance hf k
    rw [h₁, card_empty, eq_comm, card_eq_zero] at h₂
    simp [h₁, h₂]
  obtain ⟨d, hd, he⟩ := hm
  rcases lt_or_gt_of_ne he with h | h
  · have h₀ : (((Ico 1 n).filter fun i => f i ≤ (f d) ∧ (f d) < i)).Nonempty := ⟨d, mem_filter.mpr ⟨hd, le_rfl, h⟩⟩
    refine ⟨f d, mem_range.mpr (h.trans (mem_Ico.mp hd).2), grow _ ?_⟩
    rw [← card_pos, balance hf]
    exact card_pos.mpr h₀
  · exact ⟨d, mem_range.mpr (mem_Ico.mp hd).2, grow d ⟨d, mem_filter.mpr ⟨hd, le_rfl, h⟩⟩⟩

lemma band_sum {n : ℕ} (f : ℕ → ℕ) (hf : f 0 = 0)
    (D : Fin n → Fin n → ℕ) (hd : ∀ i j, D i j < n)
    (W : Equiv.Perm (Fin n) → Fin n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), ∑ i, W σ i * ((f (D i (σ i)) : ℝ) - D i (σ i))) =
      ∑ d ∈ Ico 1 n, (∑ σ : Equiv.Perm (Fin n), ∑ i,
        if D i (σ i) = d then W σ i else 0) * ((f d : ℝ) - d) := by
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm (s := Ico 1 n)]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm (s := Ico 1 n)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq]
  by_cases he : D i (σ i) = 0
  · simp [he, hf]
  · rw [if_pos (mem_Ico.mpr ⟨Nat.pos_of_ne_zero he, hd _ _⟩)]

/-- Neighbours. The cut is necessarily at the lower distance. -/
def H1 : Prop := ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → f 0 = 0 →
  Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
  ∀ t ∈ Set.Ico (0 : ℝ) 1,
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  let A (i j : Fin n) := (D i j : ℝ) + t * ((f (D i j) : ℝ) - D i j)
  let G (d : ℕ) := ∑ σ : Equiv.Perm (Fin n), ∑ i,
    if D i (σ i) = d then (∏ k ∈ univ.erase i, A k (σ k)) else 0
  ∀ i, 1 ≤ i → i+1 < n → i < f i → f (i+1) ≤ i →
    G (i+1) < G i

/-- Separated bands. Only the two opposite crossings of one cut matter. -/
def H2 : Prop := ∀ (n : ℕ) (f : ℕ → ℕ), 6 < n → f 0 = 0 →
  Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
  ∀ t ∈ Set.Ico (0 : ℝ) 1,
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  let A (i j : Fin n) := (D i j : ℝ) + t * ((f (D i j) : ℝ) - D i j)
  let G (d : ℕ) := ∑ σ : Equiv.Perm (Fin n), ∑ i,
    if D i (σ i) = d then (∏ k ∈ univ.erase i, A k (σ k)) else 0
  ∀ i j, 1 ≤ i → i+1 < j → j < n →
    i < f i → f j < j → f j < f i → G j < G i

theorem main : H1 → H2 → OMA.R_oeis_a085807_R2_H2_R3.H2 := by
  intro h₁ h₂ n f hn h0 hf hm t ht D E A hz
  have hd (i j : Fin n) : D i j < n := by unfold D; omega
  let G (d : ℕ) := ∑ σ : Equiv.Perm (Fin n), ∑ i,
    if D i (σ i) = d then (∏ k ∈ univ.erase i, A k (σ k)) else 0
  have hp := crossing hf hm G (by
    intro k i hi j hj
    obtain ⟨hi, hik, hki⟩ := mem_filter.mp hi
    obtain ⟨hj, hjk, hkj⟩ := mem_filter.mp hj
    have il := (mem_Ico.mp hi).1
    have ju := (mem_Ico.mp hj).2
    by_cases h : j = i+1
    · subst j
      exact h₁ n f hn h0 hf t ht i il ju (by omega) (by omega)
    · exact h₂ n f hn h0 hf t ht i j il (by omega) ju (by omega) (by omega) (by omega))
  unfold E at hz
  rw [band_sum f h0 D hd (fun σ i => ∏ k ∈ univ.erase i, A k (σ k))] at hz
  exact (hp.ne' hz).elim

end OMA.R_oeis_a085807_R2_H2_R3_H2_R2
