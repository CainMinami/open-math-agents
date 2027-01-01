import OMAStatements.S_mo_440972_c2

namespace OMA.S_mo_440972_c2

private lemma center_pal {l : List ℕ} (h : l ∈ centers) : List.Palindrome l := by
  simp only [centers, List.mem_cons, List.mem_map] at h
  rcases h with rfl | ⟨d, _, rfl⟩
  · exact .nil
  · exact .singleton d

private lemma sound (k : ℕ) (l : List ℕ) (h : l ∈ mirrors k) : List.Palindrome l := by
  match k with
  | 0 =>
    simp [mirrors] at h
    subst l
    exact .nil
  | 1 => exact center_pal h
  | k + 2 =>
    rw [mirrors] at h
    simp only [List.mem_append, List.mem_flatMap, List.mem_map] at h
    rcases h with hc | ⟨d, _, t, ht, rfl⟩
    · exact center_pal hc
    · exact .cons_concat d (sound k t ht)

private lemma complete {l : List ℕ} (p : List.Palindrome l)
    (hd : ∀ d ∈ l, d < 10) (k : ℕ) (hk : l.length ≤ k) : l ∈ mirrors k := by
  induction p generalizing k with
  | nil =>
    match k with
    | 0 => simp [mirrors]
    | 1 => simp [mirrors, centers]
    | k + 2 => simp [mirrors, centers]
  | singleton d =>
    have hc : [d] ∈ centers :=
      List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨d, List.mem_range.mpr (hd d (by simp)), rfl⟩))
    match k with
    | 0 => simp at hk
    | 1 => exact hc
    | k + 2 => rw [mirrors]; exact List.mem_append.mpr (.inl hc)
  | @cons_concat d t _ ih =>
    simp only [List.length_cons, List.length_append, List.length_nil] at hk
    match k with
    | 0 => omega
    | 1 => omega
    | k + 2 =>
      rw [mirrors]
      refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨d, List.mem_range.mpr (hd d (by simp)), List.mem_map.mpr ⟨t, ?_, rfl⟩⟩))
      exact ih (fun x hx => hd x (by simp [hx])) k (by omega)

end OMA.S_mo_440972_c2

open OMA.S_mo_440972_c2

theorem OMA.solution : type_of% @OMA.S_mo_440972_c2.main := by
  intro n
  simp only [twoPal, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨l, hl, hle, he, hr⟩
    refine ⟨Nat.ofDigits 10 l, n - Nat.ofDigits 10 l, ?_, hr, Nat.add_sub_of_le hle⟩
    unfold IsPal
    rw [he]
    exact (sound _ _ hl).reverse_eq
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨Nat.digits 10 a, complete (List.Palindrome.of_reverse_eq ha)
      (fun _ h => Nat.digits_lt_base (by decide) h) _
      (Nat.le_length_digits_le 10 a (a + b) (by omega)), ?_⟩
    rw [Nat.ofDigits_digits, Nat.add_sub_cancel_left]
    exact ⟨by omega, rfl, hb⟩
