import OMAStatements.S_mo_215296_c2

open OMA.S_mo_215296_c2 Matrix Unitary Filter
open scoped Topology
open scoped MatrixOrder

variable {n : ℕ}

private lemma bisect (μ : Fin n → ℝ) (r b : ℝ) (hb : 0 ≤ b)
    (hc : ∀ t ∈ Set.Icc 0 b, ContinuousAt (energy μ) t) (he : r^2 ≤ energy μ b) :
    ∃ t ∈ Set.Icc 0 b, energy μ t = r^2 ∧
      ∀ k, lower μ r b k ≤ t ∧ t ≤ lower μ r b k + b / 2^k := by
  let a := lower μ r b
  let u := fun k : ℕ => a k + b / 2^k
  have splitStep (k : ℕ) :
      (a (k+1) = a k ∧ u (k+1) = a k + b / 2^(k+1) ∧
        r^2 ≤ energy μ (u (k+1))) ∨
      (a (k+1) = a k + b / 2^(k+1) ∧ u (k+1) = u k ∧
        energy μ (a (k+1)) ≤ r^2) := by
    have eq : a (k+1) = if energy μ (a k + b / 2^(k+1)) ≤ r^2 then
        a k + b / 2^(k+1) else a k := by simp only [a, lower]
    split at eq
    · right
      refine ⟨eq, ?_, by rw [eq]; assumption⟩
      unfold u
      rw [eq, pow_succ]
      ring
    · left
      exact ⟨eq, by simp only [u, eq], by simp only [u, eq]; exact le_of_not_ge ‹_›⟩
  have au (k) : a k ≤ u k := le_add_of_nonneg_right (by positivity)
  have ma : Monotone a := monotone_nat_of_le_succ fun k => by
    rcases splitStep k with h|h <;> rw [h.1]
    · exact le_add_of_nonneg_right (by positivity)
  have mu : Antitone u := antitone_nat_of_succ_le fun k => by
    rcases splitStep k with h|h
    · rw [h.2.1]
      exact add_le_add_right (div_le_div_of_nonneg_left hb (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))) _
    · exact h.2.1.le
  have u0 : u 0 = b := by simp [u, a, lower]
  have ab (k) : a k ≤ b := (au k).trans ((mu (Nat.zero_le k)).trans u0.le)
  have bounds (k) : energy μ (a k) ≤ r^2 ∧ r^2 ≤ energy μ (u k) := by
    induction k with
    | zero => exact ⟨by simpa [a, lower, energy] using sq_nonneg r, u0.symm ▸ he⟩
    | succ k ih =>
      rcases splitStep k with h|h
      · exact ⟨h.1.symm ▸ ih.1, h.2.2⟩
      · exact ⟨h.2.2, by rw [h.2.1]; exact ih.2⟩
  let t := ⨆ k, a k
  have bd : BddAbove (Set.range a) := ⟨b, by rintro _ ⟨k,rfl⟩; exact ab k⟩
  have at' (k) : a k ≤ t := le_ciSup bd k
  have ht : t ∈ Set.Icc 0 b := ⟨at' 0, ciSup_le ab⟩
  have la : Tendsto a atTop (𝓝 t) := tendsto_atTop_ciSup ma bd
  have ld : Tendsto (fun k : ℕ => b / 2^k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := b)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  have lu : Tendsto u atTop (𝓝 t) := by simpa [u] using la.add ld
  refine ⟨t, ht, le_antisymm (le_of_tendsto ((hc t ht).tendsto.comp la)
    (Eventually.of_forall fun k => (bounds k).1))
    (ge_of_tendsto ((hc t ht).tendsto.comp lu)
    (Eventually.of_forall fun k => (bounds k).2)), fun k => ⟨at' k, ?_⟩⟩
  exact le_of_tendsto lu ((eventually_ge_atTop k).mono fun _ h => mu h)


private lemma factor {C H : Mat n} (hc : C.PosDef) (hh : H.IsHermitian)
    (hd : ∀ i, H i i = 0) (hn : H ≠ 0) :
    ∃ (P : Mat n) (μ : Fin n → ℝ) (j : Fin n),
      IsUnit P ∧ C = P * Pᴴ ∧ H = P * diagonal μ * Pᴴ ∧
      μ j < 0 ∧ (∀ i, μ j ≤ μ i) := by
  obtain ⟨Y, hy, cy⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hc.isStrictlyPositive
  let B := star Y
  have hb : IsUnit B := hy.star
  have cb : C = B * Bᴴ := by rw [← star_eq_conjTranspose]; simpa only [B, star_star] using cy
  let A := B⁻¹ * H * (B⁻¹)ᴴ
  have ha : A.IsHermitian := by
    unfold A IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hh.eq, Matrix.mul_assoc]
  have recH : H = B * A * Bᴴ := by
    let _ := hb.invertible
    unfold A
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_inv_of_invertible, one_mul, Matrix.mul_assoc, ← conjTranspose_mul,
      Matrix.mul_inv_of_invertible, conjTranspose_one, mul_one]
  have neg : ∃ i, ha.eigenvalues i < 0 := by
    by_contra! h
    have ps : A.PosSemidef := ha.posSemidef_iff_eigenvalues_nonneg.mpr h
    have hs : H.PosSemidef := recH.symm ▸ ps.mul_mul_conjTranspose_same B
    exact hn (hs.trace_eq_zero_iff.mp (by simp [Matrix.trace, hd]))
  obtain ⟨i, hi⟩ := neg
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ ha.eigenvalues
    ⟨i, Finset.mem_univ i⟩
  let U : Mat n := ha.eigenvectorUnitary
  have hu : IsUnit U := Unitary.isUnit_coe
  have uu : U * Uᴴ = 1 := ha.eigenvectorUnitary.property.2
  refine ⟨B * U, ha.eigenvalues, j, hb.mul hu, ?_, ?_,
    lt_of_le_of_lt (hj i (Finset.mem_univ _)) hi, fun k => hj k (Finset.mem_univ _)⟩
  · rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc B U, uu, mul_one, cb]
  · have sp : A = U * diagonal ha.eigenvalues * Uᴴ := by
      simpa [conjStarAlgAut_apply, U, Function.comp_def, star_eq_conjTranspose] using
        ha.spectral_theorem
    exact recH.trans (by simp only [sp, conjTranspose_mul, Matrix.mul_assoc])

private lemma spectrumStep {P : Mat n} (hp : IsUnit P)
    (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) (r : ℝ) (hr : 0 ≤ r)
    (he : ∑ i, Real.log (d i)^2 = r^2) :
    AtDistance (P * Pᴴ) (P * diagonal d * Pᴴ) r := by
  have hv : (diagonal d)⁻¹ = diagonal (fun i => (d i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    simp [fun i => (hd i).ne']
  have hp' : IsUnit Pᴴ := hp.star
  let _ := hp.invertible
  let _ := hp'.invertible
  refine ⟨fun i => (d i)⁻¹, fun i => inv_pos.mpr (hd i), ?_, ?_⟩
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
      Matrix.mul_inv_cancel_right_of_invertible, Matrix.charpoly_mul_comm,
      Matrix.mul_assoc, Matrix.inv_mul_of_invertible, mul_one, hv, charpoly_diagonal]
  · simp only [Real.log_inv, neg_sq, he, Real.sqrt_sq hr]

private lemma bracket (μ : Fin n → ℝ) (j : Fin n) (hj : μ j < 0)
    (hm : ∀ i, μ j ≤ μ i) (r : ℝ) (hr : 0 ≤ r) :
    let b := (1 - Real.exp (-r)) / (-μ j)
    ∃ t : ℝ, 0 ≤ t ∧ (0 < r → 0 < t) ∧
      (∀ i, 0 < 1 + t * μ i) ∧ energy μ t = r^2 ∧
      ∀ k, lower μ r b k ≤ t ∧ t ≤ lower μ r b k + b / 2^k := by
  intro b
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr))) (neg_nonneg.mpr hj.le)
  have endpt : 1 + b * μ j = Real.exp (-r) := by
    have h : b * (-μ j) = 1 - Real.exp (-r) := div_mul_cancel₀ _ (by linarith)
    linarith
  have pos (t : ℝ) (ht : t ∈ Set.Icc 0 b) (i : Fin n) : 0 < 1 + t * μ i := by
    have h₁ := mul_le_mul_of_nonpos_right ht.2 hj.le
    have h₂ := mul_le_mul_of_nonneg_left (hm i) ht.1
    linarith [Real.exp_pos (-r)]
  have cont (t : ℝ) (ht : t ∈ Set.Icc 0 b) : ContinuousAt (energy μ) t := by
    unfold energy
    fun_prop (disch := exact (pos t ht _).ne')
  have he : r^2 ≤ energy μ b := by
    have h := Finset.single_le_sum (f := fun i => Real.log (1 + b * μ i)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    rw [endpt, Real.log_exp, neg_sq] at h
    exact h
  obtain ⟨t, ht, eq, err⟩ := bisect μ r b hb cont he
  refine ⟨t, ht.1, fun hr' => ht.1.lt_of_ne ?_, pos t ht, eq, err⟩
  rintro rfl
  simp [energy] at eq; nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_215296_c2.main := by
  intro n C H r hc hr hh hd hn
  obtain ⟨P, μ, j, hp, cp, hpH, hj, hm⟩ := factor hc.1 hh hd hn
  obtain ⟨t, ht, ht', pos, he, err⟩ := bracket μ j hj hm r hr
  have m : C + t • H = P * diagonal (fun i => 1 + t * μ i) * Pᴴ := by
    have d : diagonal (fun i => 1 + t * μ i) = 1 + t • diagonal μ := by
      rw [← diagonal_smul, ← diagonal_one, diagonal_add]
      rfl
    rw [cp, hpH, d, Matrix.mul_add, Matrix.add_mul, mul_one, Matrix.mul_smul,
      Matrix.smul_mul]
  refine ⟨P, μ, j, hp, cp, hpH, hj, hm, t, ht, ht', ?_, ?_, err⟩
  · refine ⟨?_, fun i => by simp [hc.2 i, hd i]⟩
    rw [m]
    exact hp.posDef_star_right_conjugate_iff.mpr (PosDef.diagonal pos)
  · rw [m, cp]
    exact spectrumStep hp _ pos r hr he
