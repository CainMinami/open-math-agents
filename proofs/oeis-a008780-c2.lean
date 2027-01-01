import OMAStatements.S_oeis_a008780_c2

open OMA.S_oeis_a008780_c2

private theorem rising (d : ℕ) :
    d.multichoose 1 = d ∧
    2 * d.multichoose 2 = d*(d+1) ∧
    6 * d.multichoose 3 = d*(d+1)*(d+2) ∧
    24 * d.multichoose 4 = d*(d+1)*(d+2)*(d+3) ∧
    120 * d.multichoose 5 = d*(d+1)*(d+2)*(d+3)*(d+4) := by
  induction d with
  | zero => simp [Nat.multichoose_zero_succ]
  | succ n ih =>
    obtain ⟨a,b,c,e,f⟩ := ih
    simp only [Nat.multichoose_succ_succ, Nat.multichoose_zero_right]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [a,b,c,e,f]

private theorem falling (d : ℕ) :
    2*d.choose 2 + d = d^2 ∧
    6*d.choose 3 + 3*d^2 = d^3 + 2*d ∧
    24*d.choose 4 + 6*d^3 + 6*d = d^4 + 11*d^2 := by
  induction d with
  | zero => decide
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih
    simp only [Nat.choose_succ_succ, Nat.choose_one_right]
    refine ⟨?_,?_,?_⟩ <;> linarith only [a,b,c]

theorem OMA.solution : type_of% @OMA.S_oeis_a008780_c2.main := by
  intro d
  have h : macMahonSix d = partitionsSix d + d.choose 4 + d.choose 3 := by
    unfold macMahonSix partitionsSix
    dsimp only
    obtain ⟨a,b,c,e,f⟩ := rising d
    rw [a]
    have g := (rising (d.multichoose 2)).2.1
    obtain ⟨_,i,j⟩ := falling d
    have t : 120 * (1 + (d + d.multichoose 2 + d.multichoose 3)
        + (d.multichoose 2 + d.multichoose 2 * d + (d.multichoose 2).multichoose 2)
        + (d.multichoose 3 + d.multichoose 3 * d) + d.multichoose 4 + d.multichoose 5) =
        (d+1)*(d+4)*(d^3 + 40*d^2 + 61*d + 30) + 120*d.choose 4 + 120*d.choose 3 := by
      linarith only [b,c,e,f,g,i,j,congrArg (· * d) b, congrArg (· * d) c,
        congrArg (· * d.multichoose 2) b, congrArg (· * (d*(d+1))) b]
    omega
  refine ⟨h, ?_⟩
  rw [h]
  constructor
  · intro he
    by_contra! hn
    have := Nat.choose_pos hn
    omega
  · intro hl
    rw [Nat.choose_eq_zero_of_lt (show d < 4 by omega), Nat.choose_eq_zero_of_lt hl]
    simp
