import OMAStatements.S_mo_392738_c2

open Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392738_c2.main) := by
  rintro ⟨η, G, -, hrange, -, -, -, h⟩
  have hc : IsConnected ({1}ᶜ : Set ℂ) :=
    (isPathConnected_compl_singleton_of_one_lt_rank
      (by simp [Complex.rank_real_complex]) (1 : ℂ)).isConnected
  have ht := h (fun _ => 1) {1}ᶜ (fun z => (1 - z)⁻¹) 2
    isClosed_singleton.isOpen_compl hc
    (by
      intro z hz
      change z ≠ 1
      rintro rfl
      simp at hz)
    (by
      intro z hz
      exact (analyticAt_const.sub analyticAt_id).inv
        (sub_ne_zero.mpr (Ne.symm (show z ≠ 1 from hz))))
    (by
      intro z hz
      simpa using hasSum_geometric_of_norm_lt_one hz)
    (by change (2 : ℂ) ≠ 1; norm_num) (by norm_num)
  have hp : 0 ≤ ((1 - (2 : ℂ))⁻¹).re := by
    apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp ht)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Function.comp_apply, Complex.re_sum, mul_one]
    apply Finset.sum_nonneg
    intro n _
    have hn := (hrange ε hε n (by positivity)).1
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    positivity
  norm_num [Complex.inv_re, Complex.normSq_apply] at hp
