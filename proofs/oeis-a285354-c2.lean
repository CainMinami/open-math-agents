import OMAStatements.S_oeis_a285354_c2

namespace OMA.S_oeis_a285354_c2

private def mass (w : List Bool) := (w.map width).sum

private theorem balanced (w : List Bool) :
    2 * mass (w.flatMap sigma) = 3 * (w.flatMap sigma).length := by
  unfold mass
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;> simp [sigma, width] at * <;> omega

private theorem bounds (w : List Bool) (n : ℕ) (h : n ≤ (w.flatMap sigma).length) :
    3*n ≤ 2 * mass ((w.flatMap sigma).take n) ∧
    2 * mass ((w.flatMap sigma).take n) ≤ 3*n+2 := by
  unfold mass
  induction w generalizing n with
  | nil => simp at h; simp [h]
  | cons b w ih =>
    cases b with
    | false =>
      match n with
      | 0 | 1 => simp [sigma, width]
      | n+2 =>
        simp only [List.flatMap_cons, List.length_append, sigma, List.length_cons, List.length_nil] at h
        specialize ih n (by omega)
        simp [sigma, width] at *; omega
    | true =>
      match n with
      | 0 | 1 | 2 | 3 => simp [sigma, width]
      | n+4 =>
        simp only [List.flatMap_cons, List.length_append, sigma, List.length_cons, List.length_nil] at h
        specialize ih n (by omega)
        simp [sigma, width] at *; omega

private theorem copies (k : ℕ) : ∃ t, word (k+1) = word k ++ word k ++ t := by
  induction k with
  | zero => exact ⟨[false,false], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t.flatMap sigma, ?_⟩
    rw [word, ht, List.flatMap_append, List.flatMap_append]
    rw [← ht]; rfl

private theorem longEnough (k : ℕ) : k < (word k).length := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨t, ht⟩ := copies k
    rw [ht, List.length_append, List.length_append]
    omega

private theorem extendsWord (k m : ℕ) (h : k ≤ m) : ∃ t, word m = word k ++ t := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ m _ ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := copies m
    exact ⟨s ++ word m ++ t, by rw [ht]; simp [hs]⟩

private theorem often (N : ℕ) : ∃ n > N, errorTerm n = -1/2 := by
  let k := N+1
  let n := (word k).length + 2
  have hl := longEnough k
  have hn : k+1 ≤ n := by unfold n; omega
  obtain ⟨s, hs⟩ := extendsWord (k+1) n hn
  obtain ⟨t, ht⟩ := copies k
  obtain ⟨u, hu⟩ := extendsWord 1 k (by unfold k; omega)
  have head : (word k).take 2 = [true,true] := by rw [hu]; rfl
  have pref : (word n).take n = word k ++ [true,true] := by
    rw [hs, ht, List.append_assoc, List.append_assoc]
    unfold n
    rw [List.take_length_add_append, List.take_append_of_le_length (by omega : 2 ≤ (word k).length), head]
  have hb : 2 * mass (word k) = 3 * (word k).length := balanced (word N)
  have ha : 2 * a n = 3*n+2 := by
    unfold a
    rw [pref, List.map_append, List.sum_append]
    unfold mass at hb
    simp [width, n] at *
    omega
  refine ⟨n, by unfold k at hn; omega, ?_⟩
  unfold errorTerm
  have e : 2 * (a n : ℚ) = 3*n+2 := by exact_mod_cast ha
  linarith

private theorem corrected (n : ℕ) (h : 1 ≤ n) :
    errorTerm n ∈ ({-1/2, 0, 1/2} : Set ℚ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have b : 3*(k+1) ≤ 2*a (k+1) ∧ 2*a (k+1) ≤ 3*(k+1)+2 :=
    bounds (word k) (k+1) (Nat.le_of_lt (longEnough (k+1)))
  have d : 2*a (k+1) = 3*(k+1)+2 ∨ 2*a (k+1) = 3*(k+1)+1 ∨
      2*a (k+1) = 3*(k+1) := by omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, errorTerm]
  rcases d with e|e|e
  · left; qify at e; push_cast; linarith
  · right; left; qify at e; push_cast; linarith
  · right; right; qify at e; push_cast; linarith

end OMA.S_oeis_a285354_c2

open OMA.S_oeis_a285354_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a285354_c2.main := by
  refine ⟨?_, corrected, often⟩
  intro h
  obtain ⟨n, hn, he⟩ := often 0
  specialize h n hn
  norm_num [he] at h
