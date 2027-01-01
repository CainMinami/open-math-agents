import OMAStatements.S_oeis_a268267_c2

open OMA.S_oeis_a268267_c2 Complex Filter Topology

private theorem step (n m : ℕ) (h : -1 - term 2 (orbit n m) ≠ 0) :
    term 3 (orbit n (m+1)) = -1 - term 2 (orbit n m) := by
  have hl : log (3 : ℂ) ≠ 0 := by
    intro e
    have t := Complex.exp_log (show (3 : ℂ) ≠ 0 by norm_num)
    rw [e, Complex.exp_zero] at t
    norm_num at t
  have he : exp (2 * I * Real.pi * n) = 1 := by
    rw [show 2 * I * Real.pi * n = (n : ℂ) * (2 * Real.pi * I) by ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [orbit, term, neg_mul, div_mul_cancel₀ _ hl, Complex.exp_neg, Complex.exp_add,
    he, one_mul, Complex.exp_log (one_div_ne_zero h), one_div, inv_inv]

theorem OMA.solution : type_of% @OMA.S_oeis_a268267_c2.main := by
  intro n p z hd hp
  obtain ⟨⟨_, per, lim⟩, _⟩ := hp
  have ct (b : ℂ) : Continuous (term b) := by
    unfold term
    fun_prop
  have eq (j : ℕ) : term 3 (z (j+1)) = -1 - term 2 (z j) := by
    apply tendsto_nhds_unique ((ct 3).continuousAt.tendsto.comp (lim (j+1)))
    apply Tendsto.congr' _ (tendsto_const_nhds.sub ((ct 2).continuousAt.tendsto.comp (lim j)))
    exact Eventually.of_forall fun m => (step n (m*p+j) (hd _)).symm
  calc
    _ = ∑ j ∈ Finset.range p, (term 3 (z j) - term 3 (z (j+1))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [eq]
      ring
    _ = 0 := by
      rw [Finset.sum_range_sub' (fun j => term 3 (z j))]
      simp [show z p = z 0 by simpa using per 0]
