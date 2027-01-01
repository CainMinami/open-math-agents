import OMAStatements.S_mo_503992_c2

open MvPolynomial OMA.S_mo_503992_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503992_c2.main) := by
  intro h
  let y : Bivariate := X 1
  let r : Fin 2 → Series := ![0, 1]
  have hr (i : Fin 2) (j : ℤ) (hj : j < 0) : (r i).coeff j = 0 := by
    fin_cases i <;> simp [r, HahnSeries.coeff_one, ne_of_lt hj]
  have hf : atInfinity 1 (y ^ 2 - y) =
      Polynomial.C (algebraMap ℂ Series 1) *
        ∏ i, (Polynomial.X - Polynomial.C (r i)) := by
    simp [atInfinity, y, Fin.prod_univ_two, r]
    ring
  have he (i : Fin 2) : Even (Set.ncard {k : Fin 2 | ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
      (r i).coeff (-(j : ℤ)) = (r k).coeff (-(j : ℤ))}) := by
    have eq (k : Fin 2) (j : ℕ) (hj : 1 ≤ j) :
        (r i).coeff (-(j : ℤ)) = (r k).coeff (-(j : ℤ)) := by
      rw [hr i _ (by omega), hr k _ (by omega)]
    have full : {k : Fin 2 | ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
        (r i).coeff (-(j : ℤ)) = (r k).coeff (-(j : ℤ))} = Set.univ :=
      Set.eq_univ_of_forall fun k j hj _ => eq k j hj
    rw [full, Set.ncard_univ, Nat.card_fin]
    exact ⟨1, rfl⟩
  obtain ⟨p, q, hp, hd⟩ := h 1 2 (y ^ 2 - y) 1 r (by decide) (by decide)
    one_ne_zero hf (fun i j hj => hr i j (by omega)) he
  have bound : weightedTotalDegree' (![2, 1] : Fin 2 → ℕ) (y ^ 2 - y) ≤
      ((2 : ℕ) : WithBot ℕ) := by
    apply Finset.sup_le
    intro d hd'
    have hm := support_sub (Fin 2) _ _ hd'
    simp only [y, support_X_pow, support_X, Finset.mem_union, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> simp [Finsupp.weight_single]
  have hq : q = 0 := by
    by_contra hn
    have bad := hd.trans bound
    rw [weightedTotalDegree_coe _ q hn] at bad
    have low : weightedTotalDegree (![2, 1] : Fin 2 → ℕ) q + 4 ≤ 2 :=
      WithBot.coe_le_coe.mp bad
    omega
  rw [hq, add_zero] at hp
  have hc := congrArg constantCoeff hp
  simp [y] at hc
  have hd' := congrArg (fun g : Bivariate => constantCoeff (pderiv 1 g)) hp
  have hz : constantCoeff p = 0 := Classical.byContradiction fun hn => pow_ne_zero 2 hn hc.symm
  simp [y, pow_two, hz] at hd'
