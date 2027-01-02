import OMAStatements.S_oeis_a270236
import Mathlib

section

open OMA.S_oeis_a270236

private abbrev mx (l : List ℕ) : ℕ := l.foldr max 0

private abbrev F (L M : ℕ) : Finset (List ℕ) := (rgfs L).filter fun l => mx l = M

private lemma mx_append (l : List ℕ) (v : ℕ) : mx (l ++ [v]) = max (mx l) v := by
  induction l <;> simp [mx, *, max_assoc]

private lemma rgf_append (l : List ℕ) (v : ℕ) :
    IsRGF (l ++ [v]) ↔ IsRGF l ∧ 1 ≤ v ∧ v ≤ mx l + 1 := by
  simp only [IsRGF, Fin.forall_iff, Fin.getElem_fin, List.length_append, List.length_singleton,
    Nat.forall_lt_succ_right', List.getElem_concat_length, List.take_left]
  exact and_congr_left' (forall₂_congr fun i h => by
    rw [List.getElem_append_left h, List.take_append_of_le_length h.le])

private lemma rgf_le (l : List ℕ) (h : IsRGF l) : mx l ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l v ih =>
    rw [rgf_append] at h
    have := ih h.1
    rw [mx_append]; simp; omega

private lemma mem_rgfs (n : ℕ) (l : List ℕ) : l ∈ rgfs n ↔ l.length = n ∧ IsRGF l := by
  refine Finset.mem_filter.trans (and_congr_left fun h => Finset.mem_image.trans ⟨?_, ?_⟩)
  · rintro ⟨f, -, rfl⟩; exact List.length_ofFn
  · rintro rfl
    exact ⟨fun i => l[i], Fintype.mem_piFinset.2 fun i => Finset.mem_range_succ_iff.2
      ((List.le_max_of_le (List.getElem_mem _) le_rfl).trans (rgf_le l h)), List.ofFn_getElem⟩

private lemma F_rec (L M : ℕ) (g : List ℕ → ℕ) : ∑ l ∈ F (L + 1) (M + 1), g l =
    ∑ l ∈ F L (M + 1), ∑ v ∈ Finset.Icc 1 (M + 1), g (l ++ [v]) + ∑ l ∈ F L M, g (l ++ [M + 1]) := by
  have e : rgfs (L + 1) = ((rgfs L).sigma fun l => Finset.Icc 1 (mx l + 1)).image fun x => x.1 ++ [x.2] := by
    ext l
    rcases l.eq_nil_or_concat with rfl | ⟨l, v, rfl⟩ <;> simp [mem_rgfs, rgf_append, Sigma.exists, and_assoc]
  simp only [F, Finset.sum_filter]
  rw [e, Finset.sum_image, Finset.sum_sigma, ← Finset.sum_add_distrib]
  swap
  · rintro ⟨a, v⟩ - ⟨b, w⟩ - h
    simpa using h
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_congr rfl fun v hv => by
    rw [mx_append, max_eq_left (Finset.mem_Icc.1 hv).2], mx_append, max_eq_right (Nat.le_succ _)]
  by_cases h : mx l = M + 1 <;> by_cases h' : mx l = M <;> simp [h, h']

private lemma diag (L : ℕ) (g : List ℕ → ℕ) : ∑ l ∈ F L L, g l = g (List.range' 1 L) := by
  induction L generalizing g with
  | zero => rfl
  | succ L ih =>
    have : F L (L + 1) = ∅ := Finset.filter_eq_empty_iff.2 fun l hl => by
      obtain ⟨rfl, h⟩ := (mem_rgfs _ l).1 hl
      have := rgf_le l h
      omega
    rw [F_rec, this, Finset.sum_empty, zero_add, ih, List.range'_1_concat, add_comm]

private lemma card_diag (L : ℕ) : (F L L).card = 1 := by
  rw [Finset.card_eq_sum_ones, diag]

private lemma card_rec (L M : ℕ) : (F (L + 1) (M + 1)).card = (M + 1) * (F L (M + 1)).card + (F L M).card := by
  rw [Finset.card_eq_sum_ones, F_rec]; simp [mul_comm]

private lemma small (L M p : ℕ) (h : M < p) : ∑ l ∈ F L M, l.count p = 0 :=
  Finset.sum_eq_zero fun l hl => List.count_eq_zero.2 fun hp => by
    have : p ≤ mx l := List.le_max_of_le hp le_rfl
    have := (Finset.mem_filter.1 hl).2
    omega

private lemma A1 (m : ℕ) : ((F (m + 1) m).card : ℚ) * 2 = (m + 1) * m := by
  induction m with
  | zero => rw [show F (0 + 1) 0 = ∅ from rfl]; simp
  | succ m ih => rw [card_rec, card_diag]; push_cast; linear_combination ih

private lemma A2 (m : ℕ) : ((F (m + 2) m).card : ℚ) * 24 = (m + 2) * (m + 1) * m * (3 * m + 1) := by
  induction m with
  | zero => rw [show F (0 + 2) 0 = ∅ from rfl]; simp
  | succ m ih =>
    have := A1 (m + 1)
    rw [card_rec]; push_cast at this ⊢; linear_combination ih + 12 * (m + 1) * this

theorem OMA.solution : type_of% @OMA.S_oeis_a270236.main := by
  have T_eq (L p : ℕ) : T L p = ∑ M ∈ Finset.range (L + 1), ∑ l ∈ F L M, l.count p :=
    (Finset.sum_fiberwise_of_maps_to (fun l hl => Finset.mem_range_succ_iff.2 (by
      obtain ⟨rfl, h⟩ := (mem_rgfs L l).1 hl
      exact rgf_le l h)) _).symm
  have X (m : ℕ) : ∑ l ∈ F (m + 2) (m + 1), l.count (m + 1) = m + 2 + (F (m + 1) m).card := by
    rw [F_rec]
    simp [List.count_singleton, Finset.sum_add_distrib, diag, small, add_comm 1, card_diag]
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩ <;> obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  · rw [show m + 2 - 1 = m + 1 from rfl, T_eq, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_eq_zero fun M hM => small _ _ _ (Finset.mem_range.1 hM), X, diag]
    simp [add_comm 1]
    have : (F (m + 1) m).card * 2 = (m + 1) * m := by exact_mod_cast A1 m
    have : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    omega
  · rw [show m + 2 - 1 = m + 1 from rfl, T_eq, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_eq_zero fun M hM => small _ _ _ (Finset.mem_range.1 hM),
      F_rec (m + 2) m, F_rec (m + 2) (m + 1), diag]
    simp [List.count_singleton, Finset.sum_add_distrib, diag, small, add_comm 1,
      X, ← Finset.mul_sum]
    have h := A1 (m + 1)
    push_cast at h ⊢
    linear_combination A2 m / 24 + h / 2 + (m + 2) / 2 * A1 m

end
