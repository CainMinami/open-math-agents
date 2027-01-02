import OMAStatements.S_mo_61999_c2

open Filter Topology Function OMA.S_mo_61999_c2

private theorem smallPower {n : ℕ} (A : CSpace n →L[ℂ] CSpace n)
    (h : ∀ z ∈ spectrum ℂ A, ‖z‖ < 1) : ∃ N : ℕ, 0 < N ∧ ‖A ^ N‖ < 1 := by
  cases n with
  | zero =>
    refine ⟨1, by decide, ?_⟩
    rw [Subsingleton.elim (A ^ 1) 0, norm_zero]
    exact zero_lt_one
  | succ m =>
    have hr : spectralRadius ℂ A < 1 := by
      simpa using spectrum.spectralRadius_lt_of_forall_lt A (r := 1)
        (fun z hz => show ‖z‖₊ < 1 from h z hz)
    obtain ⟨N, hn, hb⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      ((spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A).eventually
        (gt_mem_nhds hr))).exists
    refine ⟨N, hn, ?_⟩
    apply (Real.rpow_lt_one_iff' (norm_nonneg _) (show 0 < 1 / (N : ℝ) by positivity)).mp
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (by simpa using hb)

private theorem normEmbed {n : ℕ} (x : E n) : ‖embed x‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      simpa [embed] using norm_le_pi_norm x i
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      simpa [embed] using norm_le_pi_norm (embed x) i

theorem OMA.solution : type_of% @OMA.S_mo_61999_c2.main := by
  intro n S T A h0 hd ha hs
  obtain ⟨N, hn, hN⟩ := smallPower A hs
  have he (k : ℕ) (x : E n) : (A ^ k) (embed x) = embed ((T ^ k) x) := by
    induction k with
    | zero => simp
    | succ k ih => simp only [pow_succ', mul_apply_eq_comp, ih, ha]
  let e := (1 - ‖A ^ N‖) / 2
  have ep : 0 < e := by unfold e; linarith
  have eq : 0 ≤ 1 - e := by unfold e; linarith [norm_nonneg (A ^ N)]
  have hl := ((hd.iterate h0 N).isLittleO.def ep)
  simp only [iterate_fixed h0, sub_zero] at hl
  obtain ⟨δ, hp, hb⟩ := Metric.mem_nhds_iff.mp hl
  have step (x : E n) (hx : ‖x‖ < δ) : ‖S^[N] x‖ ≤ (1 - e) * ‖x‖ := by
    have h1 : ‖S^[N] x - (T ^ N) x‖ ≤ e * ‖x‖ :=
      hb (show x ∈ Metric.ball (0 : E n) δ by simpa using hx)
    have h2 := (A ^ N).le_opNorm (embed x)
    rw [he, normEmbed, normEmbed] at h2
    calc
      _ ≤ ‖S^[N] x - (T ^ N) x‖ + ‖(T ^ N) x‖ := by
        simpa using norm_add_le (S^[N] x - (T ^ N) x) ((T ^ N) x)
      _ ≤ e * ‖x‖ + ‖A ^ N‖ * ‖x‖ := add_le_add h1 h2
      _ = _ := by unfold e; ring
  refine ⟨N, δ, e, hn, hp, ep, fun x hx => ⟨step x hx, ?_⟩⟩
  have bound (j : ℕ) : ‖S^[N * j] x‖ ≤ (1 - e) ^ j * ‖x‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj := ih.trans_lt (lt_of_le_of_lt
        (mul_le_of_le_one_left (norm_nonneg x)
          (pow_le_one₀ eq (by linarith : 1 - e ≤ 1))) hx)
      rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, pow_succ', mul_assoc]
      exact (step _ hj).trans (mul_le_mul_of_nonneg_left ih eq)
  have ht : Tendsto (fun j : ℕ => S^[N * j] x) atTop (𝓝 0) := by
    apply squeeze_zero_norm bound
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one eq (by linarith)).mul_const ‖x‖
  have hdv : Tendsto (fun k : ℕ => k / N) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact (eventually_ge_atTop (b * N)).mono fun k hk => (Nat.le_div_iff_mul_le hn).2 hk
  intro U hU
  have hall : ∀ᶠ j : ℕ in atTop, ∀ r : Fin N, S^[r.val] (S^[N * j] x) ∈ U := by
    apply eventually_all.mpr
    intro r
    have h := (hd.iterate h0 r.val).continuousAt.tendsto.comp ht
    rw [iterate_fixed h0] at h
    exact h hU
  change ∀ᶠ k : ℕ in atTop, S^[k] x ∈ U
  filter_upwards [hdv.eventually hall] with k hk
  have h := hk ⟨k % N, Nat.mod_lt k hn⟩
  change S^[k % N] (S^[N * (k / N)] x) ∈ U at h
  rw [← iterate_add_apply, Nat.mod_add_div] at h
  exact h
