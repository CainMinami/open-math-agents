import OMAStatements.S_mo_320639_c2

open OMA.S_mo_320639_c2 MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320639_c2.main) := by
  classical
  rintro ⟨solve, h⟩
  let p : MvPolynomial (Fin 2) ℝ := X 0
  have hi : Irreducible p := (MvPolynomial.X_prime (R := ℝ) (i := (0 : Fin 2))).irreducible
  have hs : SmoothCurve p := by
    intro z _
    exact ⟨0, by simp [p]⟩
  let n := (solve p).1.card * (solve p).2.card
  obtain ⟨t, ht⟩ := Infinite.exists_subset_card_eq ℝ (n + 1)
  have bound := (h p hi hs).2 {0} t (by
    intro x hx y _
    simp only [Finset.mem_singleton] at hx
    simp [p, hx])
  rw [Finset.card_singleton, one_mul, ht] at bound
  exact Nat.not_succ_le_self n bound
