import OMAStatements.S_mo_127761
import Mathlib.Tactic

open OMA.S_mo_127761

lemma oma127761_sum (i : ℕ) : ∀ m : ℕ,
    ∑ k ∈ Finset.range m, (if k = i then (1:ℝ) else if k < i then -1 else 0) * 2 ^ k
      = if m ≤ i then -((2:ℝ) ^ m - 1) else 1 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> first | omega | ring

theorem OMA.solution : type_of% @OMA.S_mo_127761.main := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    unfold wilkinsonMatrix
    split_ifs <;> norm_num
  · intro i
    simp [wilkinsonL]
  · intro i j h
    unfold wilkinsonL
    rw [if_neg (fun e => by subst e; omega), if_neg (show ¬ (j.val < i.val) by omega)]
  · intro i j h
    unfold wilkinsonU
    have := i.isLt
    rw [if_neg (show ¬ (j.val = n - 1) by omega), if_neg (fun e => by subst e; omega)]
  · ext i j
    rw [Matrix.mul_apply]
    show ∑ k, wilkinsonL n i k * wilkinsonU n k j
      = (if i = j ∨ j.val = n - 1 then (1:ℝ) else if j.val < i.val then -1 else 0)
    by_cases hj : j.val = n - 1
    · have h1 : ∀ k : Fin n, wilkinsonL n i k * wilkinsonU n k j
          = (fun k : ℕ => (if k = i.val then (1:ℝ) else if k < i.val then -1 else 0) * 2 ^ k)
              k.val := by
        intro k
        simp only [wilkinsonL, wilkinsonU, if_pos hj]
        by_cases h : i = k
        · subst h; simp
        · have h' : k.val ≠ i.val := fun e => h (Fin.ext e.symm)
          simp [h, h']
      rw [Finset.sum_congr rfl (fun k _ => h1 k)]
      have hi := i.isLt
      rw [Fin.sum_univ_eq_sum_range
        (fun k : ℕ => (if k = i.val then (1:ℝ) else if k < i.val then -1 else 0) * 2 ^ k) n,
        oma127761_sum, if_neg (show ¬ (n ≤ i.val) by omega), if_pos (Or.inr hj)]
    · have h1 : ∀ k : Fin n, wilkinsonL n i k * wilkinsonU n k j
          = if k = j then wilkinsonL n i j else 0 := by
        intro k
        simp only [wilkinsonU, if_neg hj]
        by_cases h : k = j
        · subst h; simp
        · simp [h]
      rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_ite_eq']
      simp [wilkinsonL, hj]
  · simp [wilkinsonU]
