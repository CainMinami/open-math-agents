import OMAStatements.S_mo_86662_c2

open Polynomial Matrix

private theorem quadraticCriterion (t d : ℤ) :
    (∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
      A.IsSymm ∧ A.charpoly = X ^ 2 - C t * X + C d) ↔
    ∃ a b : ℤ, d = a * (t - a) - b ^ 2 := by
  constructor
  · rintro ⟨n, A, hs, hp⟩
    have hn : n = 2 := by
      have h : A.charpoly.natDegree = 2 := by
        rw [hp]
        simpa [sub_eq_add_neg] using
          (natDegree_quadratic (a := (1 : ℤ)) (b := -t) (c := d) one_ne_zero)
      simpa [Matrix.charpoly_natDegree_eq_dim] using h
    subst n
    rw [charpoly_fin_two] at hp
    have hd := congrArg (Polynomial.eval (0 : ℤ)) hp
    have ht := congrArg (Polynomial.eval (1 : ℤ)) hp
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hd ht
    have hdet : A.det = d := by linarith
    have htr : A.trace = t := by linarith
    have hs' : A 1 0 = A 0 1 := congrFun (congrFun hs 0) 1
    refine ⟨A 0 0, A 0 1, ?_⟩
    rw [← hdet, ← htr, det_fin_two, hs']
    simp [Matrix.trace, Fin.sum_univ_two, pow_two]
  · rintro ⟨a, b, rfl⟩
    refine ⟨2, !![a, b; b, t - a], Matrix.IsSymm.ext ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · rw [charpoly_fin_two]
      simp [Matrix.trace, Fin.sum_univ_two, det_fin_two, pow_two]

theorem OMA.solution : type_of% @OMA.S_mo_86662_c2.main := by
  refine ⟨quadraticCriterion, monic_X_pow_sub_C 3 (by decide), ?_, ?_, ?_⟩
  · have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have he : ((X ^ 2 - C 3 : ℤ[X]).map (Int.castRingHom ℝ)) =
        (X - C (Real.sqrt 3)) * (X - C (-Real.sqrt 3)) := by
      rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_neg, sub_neg_eq_add,
        show ∀ x y : ℝ[X], (x - y) * (x + y) = x ^ 2 - y ^ 2 by intros; ring, ← map_pow, hs]
      norm_num
    rw [he]
    exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
  · refine ⟨!![0, 3; 1, 0], ?_⟩
    rw [charpoly_fin_two]
    simp [Matrix.trace, Fin.sum_univ_two, det_fin_two, sub_eq_add_neg]
  · intro h
    have h' := (quadraticCriterion 0 (-3)).mp (by
      simpa [sub_eq_add_neg] using h)
    obtain ⟨a, b, hab⟩ := h'
    have he : a ^ 2 + b ^ 2 = 3 := by linarith
    have bound (x : ℤ) (hx : x ^ 2 ≤ 3) : x ^ 2 ≤ 1 := by
      have hl : -1 ≤ x := by
        by_contra! hlt
        nlinarith [show x ≤ -2 by omega]
      have hu : x ≤ 1 := by
        by_contra! hgt
        nlinarith [show 2 ≤ x by omega]
      nlinarith
    linarith [bound a (by nlinarith), bound b (by nlinarith)]
