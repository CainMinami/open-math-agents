import OMAStatements.S_oeis_a211563

namespace OMA.P_oeis_a211563

open OMA.S_oeis_a211563 Finset

/-- The values of an array, as natural numbers. -/
def vals {L B : ℕ} (x : Fin L → Fin B) : Finset ℕ := univ.image (fun i => (x i : ℕ))

/-- The new-values-in-order property of an array with entries in `Fin B`. -/
abbrev P {L B : ℕ} (x : Fin L → Fin B) : Prop := NewValuesInOrder (fun i => (x i : ℕ))

lemma vals_eq {L B : ℕ} (x : Fin L → Fin B) (h : P x) : vals x = range (vals x).card := by
  have hdc : ∀ v ∈ vals x, ∀ w < v, w ∈ vals x := by
    intro v hv w hw
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    obtain ⟨j, -, hj⟩ := h i w hw
    exact mem_image.2 ⟨j, mem_univ _, hj⟩
  have hsub : vals x ⊆ range (vals x).card := by
    intro v hv
    have h1 : range (v + 1) ⊆ vals x := by
      intro w hw
      rcases Nat.lt_succ_iff_lt_or_eq.1 (mem_range.1 hw) with h2 | h2
      · exact hdc v hv w h2
      · exact h2 ▸ hv
    have := card_le_card h1
    rw [card_range] at this
    rw [mem_range]
    omega
  exact eq_of_subset_of_card_le hsub (by rw [card_range])

lemma vals_card_le {L B : ℕ} (x : Fin L → Fin B) : (vals x).card ≤ L :=
  card_image_le.trans (by simp)

lemma vals_snoc {L B : ℕ} (x : Fin L → Fin B) (a : Fin B) :
    vals (Fin.snoc (α := fun _ => Fin B) x a) = insert (a : ℕ) (vals x) := by
  ext v
  simp [vals, Fin.exists_fin_succ', or_comm, eq_comm]

lemma P_snoc {L B : ℕ} (x : Fin L → Fin B) (a : Fin B) :
    P (Fin.snoc (α := fun _ => Fin B) x a) ↔ P x ∧ ∀ v < (a : ℕ), v ∈ vals x := by
  have hl : ∀ i : Fin L, ¬ Fin.last L < i.castSucc := fun i => not_lt.2 (Fin.le_last _)
  simp only [P, NewValuesInOrder, Fin.forall_fin_succ', Fin.exists_fin_succ', Fin.snoc_castSucc,
    Fin.snoc_last, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, vals, mem_image, mem_univ,
    true_and, hl, lt_self_iff_false, false_and, or_false]

/-- The number of arrays of length `L` with entries in `Fin B` that introduce new values in
order and take exactly `k` distinct values. -/
def cnt (L B k : ℕ) : ℕ := (univ.filter (fun x : Fin L → Fin B => P x ∧ (vals x).card = k)).card

lemma inner {L B : ℕ} (hLB : L < B) (x : Fin L → Fin B) (k : ℕ) :
    (∑ a : Fin B, if P (Fin.snoc (α := fun _ => Fin B) x a) ∧
        (vals (Fin.snoc (α := fun _ => Fin B) x a)).card = k + 1 then 1 else 0) =
      (if P x ∧ (vals x).card = k + 1 then k + 1 else 0) +
        (if P x ∧ (vals x).card = k then 1 else 0) := by
  by_cases hP : P x
  · have hv := vals_eq x hP
    set d := (vals x).card with hd
    have hdB : d < B := lt_of_le_of_lt (vals_card_le x) hLB
    have key : ∀ a : Fin B, (P (Fin.snoc (α := fun _ => Fin B) x a) ∧
        (vals (Fin.snoc (α := fun _ => Fin B) x a)).card = k + 1) ↔
        ((a : ℕ) < d ∧ d = k + 1) ∨ ((a : ℕ) = d ∧ d = k) := by
      intro a
      rw [P_snoc, vals_snoc, hv]
      simp only [hP, true_and, mem_range]
      rcases lt_trichotomy (a : ℕ) d with ha | ha | ha
      · grind
      · grind
      · grind
    simp only [key]
    rw [← card_filter]
    by_cases h1 : d = k + 1
    · have e : univ.filter (fun a : Fin B => ((a : ℕ) < d ∧ d = k + 1) ∨ ((a : ℕ) = d ∧ d = k)) =
          univ.filter (fun a : Fin B => (a : ℕ) < d) := by
        ext a; simp only [mem_filter, mem_univ, true_and]; omega
      rw [e, Fin.card_filter_val_lt, min_eq_right hdB.le]
      simp [hP, h1]
    · by_cases h2 : d = k
      · have e : univ.filter (fun a : Fin B => ((a : ℕ) < d ∧ d = k + 1) ∨ ((a : ℕ) = d ∧ d = k)) =
            {⟨d, hdB⟩} := by
          ext a; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
        rw [e, card_singleton]
        simp [hP, h2]
      · have e : univ.filter (fun a : Fin B => ((a : ℕ) < d ∧ d = k + 1) ∨ ((a : ℕ) = d ∧ d = k)) =
            ∅ := by
          ext a; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
        rw [e, card_empty]
        simp [hP, h1, h2]
  · simp [P_snoc, hP]

lemma cnt_succ {L B : ℕ} (hLB : L < B) (k : ℕ) :
    cnt (L + 1) B (k + 1) = (k + 1) * cnt L B (k + 1) + cnt L B k := by
  unfold cnt
  rw [card_filter, card_filter, card_filter, ← (Fin.snocEquiv (fun _ => Fin B)).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  refine (inner hLB x k).trans ?_
  split_ifs <;> simp

lemma cnt_zero (B k : ℕ) : cnt 0 B k = if k = 0 then 1 else 0 := by
  unfold cnt
  by_cases hk : k = 0
  · aesop
  · simp [vals, P, NewValuesInOrder, hk, Ne.symm hk]

lemma cnt_succ_zero (L B : ℕ) : cnt (L + 1) B 0 = 0 := by
  unfold cnt
  simp [vals, card_eq_zero, image_eq_empty, univ_eq_empty_iff]

lemma cnt_eq (B : ℕ) : ∀ L ≤ B, ∀ k, cnt L B k = Nat.stirlingSecond L k := by
  intro L
  induction L with
  | zero => intro _ k; rw [cnt_zero]; cases k <;> simp
  | succ L ih =>
    intro hL k
    cases k with
    | zero => rw [cnt_succ_zero, Nat.stirlingSecond_succ_zero]
    | succ k =>
      rw [cnt_succ (by omega), ih (by omega), ih (by omega), Nat.stirlingSecond_succ_succ]

lemma a_eq (n : ℕ) (hn : 1 ≤ n) :
    a n =
      cnt (n + 3) (n + 3) n + cnt (n + 3) (n + 3) (n + 1) + cnt (n + 3) (n + 3) (n + 2) + cnt (n + 3) (n + 3) (n + 3) := by
  unfold a cnt
  rw [card_filter, card_filter, card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hle := vals_card_le x
  by_cases hP : P x
  · have hc : (∃ i, (x i : ℕ) = n - 1) ↔ n ≤ (vals x).card := by
      have h1 : (∃ i, (x i : ℕ) = n - 1) ↔ n - 1 ∈ vals x := by simp [vals]
      rw [h1, vals_eq x hP, mem_range, card_range]
      omega
    have hP' : NewValuesInOrder (fun i => (x i : ℕ)) := hP
    simp only [hP', true_and, hc]
    split_ifs <;> omega
  · simp [hP]

lemma s1 (m : ℕ) : (Nat.stirlingSecond (m + 1) m : ℚ) = m * (m + 1) / 2 := by
  rw [Nat.stirlingSecond_succ_self_left, Nat.cast_choose_two]
  push_cast
  ring

lemma s2 (m : ℕ) : (Nat.stirlingSecond (m + 2) m : ℚ) = m * (m + 1) * (m + 2) * (3 * m + 1) / 24 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by ring, Nat.stirlingSecond_succ_succ]
    push_cast
    rw [ih, show m + 2 = (m + 1) + 1 by ring, s1]
    push_cast
    ring

lemma s3 (m : ℕ) :
    (Nat.stirlingSecond (m + 3) m : ℚ) = m ^ 2 * (m + 1) ^ 2 * (m + 2) * (m + 3) / 48 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 3 = (m + 3) + 1 by ring, Nat.stirlingSecond_succ_succ]
    push_cast
    rw [ih, show m + 3 = (m + 1) + 2 by ring, s2]
    push_cast
    ring

lemma poly (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = (n ^ 6 + 7 * n ^ 5 + 23 * n ^ 4 + 61 * n ^ 3 + 144 * n ^ 2 + 244 * n + 240) / 48 := by
  rw [a_eq n hn, cnt_eq _ _ le_rfl, cnt_eq _ _ le_rfl, cnt_eq _ _ le_rfl, cnt_eq _ _ le_rfl]
  have h1 := s2 (n + 1)
  rw [show n + 1 + 2 = n + 3 by ring] at h1
  have h2 := s1 (n + 2)
  rw [show n + 2 + 1 = n + 3 by ring] at h2
  push_cast
  rw [s3, h1, h2, Nat.stirlingSecond_self]
  push_cast
  ring


-- The seventh finite difference of the degree-six polynomial vanishes.
private theorem diff (n : ℕ) (hn : 7 < n) :
    (a n : ℚ) = 7*a (n-1) - 21*a (n-2) + 35*a (n-3) - 35*a (n-4) +
      21*a (n-5) - 7*a (n-6) + a (n-7) := by
  simp (disch := omega) [poly, Nat.cast_sub]
  ring

open PowerSeries in
theorem answer : type_of% @OMA.S_oeis_a211563.main := by
  constructor
  · rw [show (1-X : ℚ⟦X⟧)^7 = 1-X^1*7+X^2*21-X^3*35+X^4*35-X^5*21+X^6*7-X^7 by ring,
      show (54*X : ℚ⟦X⟧) = X^1*54 by ring]
    ext n
    simp only [mul_add,mul_sub,← mul_assoc,← map_ofNat C,mul_one,map_add,map_sub,
      coeff_mul_C,coeff_mul_X_pow',coeff_X,coeff_mk]
    by_cases hn : n ≤ 7
    · have off (j : ℕ) : (if j=0 then (0 : ℚ) else a j) = if j=0 then 0 else
          (j^6+7*j^5+23*j^4+61*j^3+144*j^2+244*j+240 : ℚ)/48 := by
        split_ifs with h
        · rfl
        · exact poly j (by omega)
      simp only [off]
      interval_cases n <;> norm_num [coeff_X]
    · simp (disch := omega) [if_neg, if_pos]
      linear_combination diff n (by omega)
  · intro n hn
    exact_mod_cast diff n hn

end OMA.P_oeis_a211563

theorem OMA.solution : type_of% @OMA.S_oeis_a211563.main := OMA.P_oeis_a211563.answer
