import OMAStatements.S_oeis_a285141_c2

open OMA.S_oeis_a285141_c2

private theorem extendsEven (k : ℕ) :
    ∃ t : List Bool, evenWord (k + 1) = evenWord k ++ t := by
  induction k with
  | zero => exact ⟨[false, true, false, true, false], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨substWord (substWord t), ?_⟩
    conv => lhs; rw [evenWord, ht]
    conv => rhs; rw [evenWord]
    simp only [substWord, List.flatMap_append]

set_option maxRecDepth 4096 in
private theorem position66 : A285141 66 179 := by
  refine ⟨(evenWord 3).take 178, by decide, by decide, 3, ?_⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨(evenWord 3).drop 179, by decide⟩
  | succ k _ ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := extendsEven k
    exact ⟨u ++ v, by rw [hv, hu, List.append_assoc, List.cons_append]⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285141_c2.main) := by
  intro h
  have upper := (h 66 (by decide) 179 position66).2
  norm_num at upper
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
