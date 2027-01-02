import OMAStatements.S_oeis_a348352_c2

open OMA.S_oeis_a348352_c2

private theorem no_first_false (xs : List Bool) (i : Nat) (hi : i < (true :: xs).length)
    (h : lyndon (true :: xs) = true) : (true :: xs)[i] = true := by
  cases i with
  | zero => rfl
  | succ j =>
    have hh := (Bool.and_eq_true_iff.mp h).2
    have hr := List.all_eq_true.mp hh (j+1) (List.mem_range.mpr hi)
    simp at hr
    cases hd : xs.drop j with
    | nil =>
      have := List.length_drop (l := xs) (i := j)
      simp [hd] at this
      simp at hi
      omega
    | cons b bs =>
      have hj : j < xs.length := by simpa using hi
      have hget : xs[j] = b := by
        have hg := List.getElem?_drop (xs := xs) (i := j) (j := 0)
        simpa [hd, List.getElem?_eq_getElem hj] using hg.symm
      change xs[j] = true
      rw [hget]
      cases b
      · simp [hd, lex] at hr
      · rfl

private theorem lex_self (xs : List Bool) : lex xs xs = false := by
  induction xs with
  | nil => rfl
  | cons b bs ih => cases b <;> exact ih

theorem OMA.solution : type_of% @OMA.S_oeis_a348352_c2.main := by
  constructor
  · first | decide +kernel | cbv
  intro n hn h
  have hn0 : n ≠ 0 := by omega
  have hd0 : n / 2 ≠ 0 := by omega
  have hbin : binary n = decide (n % 2 = 1) :: binary (n / 2) := by
    rw [binary]
    simp [hn0]
  by_cases hm : n % 2 = 0
  · exact hm
  have hm1 : n % 2 = 1 := by omega
  have hl : lyndon (true :: binary (n / 2)) = true := by
    simpa [necklace, hbin, hm1] using h
  let xs := binary (n / 2)
  have hx : xs = List.replicate xs.length true := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      change xs[i] = _
      rw [show (List.replicate xs.length true)[i] = true by simp]
      exact no_first_false xs (i+1) (by simpa using hi) hl
  have hnxs : xs ≠ [] := by
    dsimp [xs]
    rw [binary]
    simp [hd0]
  have hlen : 1 < (true :: xs).length := by
    have := List.length_pos_iff.mpr hnxs
    simp
    omega
  have hrot := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hl).2 1
    (List.mem_range.mpr hlen)
  change lex (true :: xs) (xs ++ [true]) = true at hrot
  have he : xs ++ [true] = true :: xs := calc
    xs ++ [true] = List.replicate xs.length true ++ [true] :=
      congrArg (fun ys => ys ++ [true]) hx
    _ = true :: List.replicate xs.length true :=
      List.replicate_succ'.symm.trans List.replicate_succ
    _ = true :: xs := congrArg (List.cons true) hx.symm
  rw [he, lex_self] at hrot
  contradiction
