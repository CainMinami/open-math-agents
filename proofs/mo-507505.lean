import OMAStatements.S_mo_507505

/-! A classification and interpolation theorem for the shifted powers in Malkoun’s MO question 507505. -/

section
open Set Filter Complex Polynomial OMA.S_mo_507505
open scoped Topology

lemma log_derivative {U : Set ℂ} (hU : IsOpen U) {v z : ℂ} {L : ℂ → ℂ}
    (h : logBranch U v L) (hz : z ∈ U) : deriv L z = (z - v)⁻¹ := by
  rw [← h.2 z hz]
  exact eq_inv_of_mul_eq_one_right <| ((h.1 z hz).hasDerivAt.cexp.congr_of_eventuallyEq
    (eventuallyEq_of_mem (hU.mem_nhds hz) fun w hw => (h.2 w hw).symm)).unique
    ((hasDerivAt_id z).sub_const v)

lemma branch_norm {U : Set ℂ} {v z : ℂ} {L : ℂ → ℂ}
    (h : logBranch U v L) (hz : z ∈ U) (a : ℝ) : ‖power L a z‖ = ‖z - v‖ ^ a := by
  simp [power, ← h.2 z hz, norm_exp, ← Real.exp_mul, mul_comm]

/-- The non-polynomial powers are linearly independent modulo polynomials. -/
lemma modulo_polynomials {n : ℕ} {U : Set ℂ} (hU : IsOpen U)
    {v : Fin n → ℂ} {L : Fin n → ℂ → ℂ} {a : Fin n → ℝ}
    (hclose : ∀ j, v j ∈ closure U) (hbranch : ∀ j, logBranch U (v j) (L j))
    (hnat : ∀ j, a j ∉ range ((↑) : ℕ → ℝ))
    (hpair : Function.Injective (fun j => (v j, a j)))
    (c : Fin n → ℂ) (P : ℂ[X])
    (h : ∀ z ∈ U, ∑ j, c j * power (L j) (a j) z = P.eval z) :
    ∀ j, c j = 0 := by
  have diff (m : ℕ) : ∃ (b : Fin n → ℂ) (Q : ℂ[X]), (∀ j, b j = 0 ↔ c j = 0) ∧
      ∀ z ∈ U, ∑ j, b j * power (L j) (a j - m) z = Q.eval z := by
    induction m with
    | zero => exact ⟨c, P, fun _ => .rfl, by simpa using h⟩
    | succ m ih =>
      obtain ⟨b, Q, hb, hQ⟩ := ih
      have ha (j) : (a j : ℂ) - m ≠ 0 := sub_ne_zero.mpr fun e => hnat j ⟨m, mod_cast e.symm⟩
      refine ⟨fun j => b j * (a j - m), Q.derivative,
        fun j => by rw [mul_eq_zero, or_iff_left (ha j), hb], fun z hz => ?_⟩
      have hd (j) : HasDerivAt (power (L j) (a j - m))
          ((a j - m : ℝ) * power (L j) (a j - m - 1) z) z := by
        convert! (((hbranch j).1 z hz).hasDerivAt.const_mul ((a j - m : ℝ) : ℂ)).cexp using 1
        rw [log_derivative hU (hbranch j) hz, ← (hbranch j).2 z hz]
        simp [power, sub_mul, exp_sub]
        ring
      rw [← ((HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
        (hd j).const_mul (b j)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (hU.mem_nhds hz) fun x hx => (hQ x hx).symm)).unique (Q.hasDerivAt z)]
      simp [sub_sub, mul_assoc]
  by_contra! hbad
  obtain ⟨i, hi, hmin⟩ := (Finset.univ.filter (c · ≠ 0)).exists_min_image a
    (by simpa [Finset.Nonempty] using hbad)
  obtain ⟨m, hm⟩ := exists_nat_gt (a i)
  obtain ⟨b, Q, hb, hQ⟩ := diff m
  let l := 𝓝[U] (v i)
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hclose i)
  have hu : ∀ᶠ z in l, z ∈ U := self_mem_nhdsWithin
  have hn : Tendsto id l (𝓝 (v i)) := nhdsWithin_le_nhds
  have hpow (u : ℝ) (hu : 0 < u) : Tendsto (fun z => ‖z - v i‖ ^ u) l (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hn).rpow_const_nhds_zero hu
  have hinv : Tendsto (power (L i) (m - a i)) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| (hpow _ (sub_pos.mpr hm)).congr' <|
      hu.mono fun z hz => (branch_norm (hbranch i) hz _).symm
  have hsum : Tendsto (fun z => ∑ j, b j * power (L j) (a j - m) z * power (L i) (m - a i) z) l
      (𝓝 (∑ j, if j = i then b i else 0)) := tendsto_finsetSum _ fun j _ => by
    split_ifs with hj
    · simp [hj, power, mul_assoc, ← exp_add, ← add_mul]
    by_cases hc : c j = 0
    · simp [(hb j).mpr hc]
    suffices hT : Tendsto (fun z => power (L j) (a j - m) z * power (L i) (m - a i) z) l (𝓝 0) by
      simpa [mul_assoc] using hT.const_mul (b j)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    by_cases hv : v j = v i
    · have hlt : a i < a j := (hmin j (by simpa using hc)).lt_of_ne fun he =>
        hj (hpair (Prod.ext hv he.symm))
      refine (hpow _ (sub_pos.mpr hlt)).congr' (hu.mono fun z hz => ?_)
      have hpos : 0 < ‖z - v i‖ := norm_pos_iff.mpr <| (hbranch i).2 z hz ▸ exp_ne_zero _
      simp [branch_norm (hbranch j) hz, branch_norm (hbranch i) hz, hv, ← Real.rpow_add hpos]
    · have := ((hn.sub_const (v j)).norm.rpow_const (p := a j - m)
        (.inl (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hv))))).mul (hpow _ (sub_pos.mpr hm))
      rw [mul_zero] at this
      exact this.congr' <| hu.mono fun z hz => by
        simp [branch_norm (hbranch j) hz, branch_norm (hbranch i) hz]
  have hQi := ((Q.continuous.tendsto (v i)).comp hn).mul hinv
  rw [mul_zero] at hQi
  have := tendsto_nhds_unique hsum <| hQi.congr' <| hu.mono fun z hz => by
    simp [← Finset.sum_mul, hQ z hz]
  simp at this
  exact (Finset.mem_filter.mp hi).2 ((hb i).mp this)

theorem OMA.solution : type_of% @OMA.S_mo_507505.main := by
  refine ⟨fun n m D U hU ⟨z₀, hz₀⟩ v L a hclose hbranch hnat hpair w d hd => ?_,
    fun U hU hc v L M hL hM a => ?_,
    fun U v L h z hz m => by simp [power, exp_nat_mul, h.2 z hz],
    fun n U hU hc f ha hl => ?_⟩
  · have hsep := modulo_polynomials hU hclose hbranch hnat hpair
    have hinf := infinite_of_mem_nhds z₀ (hU.mem_nhds hz₀)
    refine (fun key => And.intro key ?_) fun c b => ?_
    · simp only [Fintype.linearIndependent_iff]
      constructor
      · intro h b hb j
        refine h (Sum.elim 0 b) (funext fun z => ?_) (.inr j)
        simpa [Fintype.sum_sum_type] using
          (key 0 b).2 ⟨fun _ => rfl, by simpa [funext_iff] using hb⟩ z z.2
      · intro h g hg
        obtain ⟨hc, hb⟩ := (key (g ∘ .inl) (g ∘ .inr)).1 fun z hz => by
          simpa [Fintype.sum_sum_type] using congrFun hg ⟨z, hz⟩
        exact Sum.forall.mpr ⟨hc, h (g ∘ .inr) (by simpa [funext_iff] using hb)⟩
    · let Q : ℂ[X] := ∑ j, C (b j) * (X + C (-w j)) ^ d j
      have hv (z : ℂ) : Q.eval z = ∑ j, b j * (z - w j) ^ d j := by
        simp [Q, eval_finsetSum, sub_eq_add_neg]
      have hcoeff (k : ℕ) : Q.coeff k = ∑ j, b j * ((-w j) ^ (d j - k) * ((d j).choose k : ℂ)) := by
        simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow]
      have hq : Q = 0 ↔ ∀ k : Fin (D + 1), Q.coeff k = 0 := by
        rw [ext_iff_natDegree_le (p := Q) (n := D) (natDegree_sum_le_of_forall_le _ _ fun j _ =>
          (natDegree_C_mul_le _ _).trans (by simpa [← sub_eq_add_neg] using hd j)) (by simp)]
        simp [Fin.forall_iff]
      simp only [← hv, ← hcoeff, ← hq]
      refine ⟨fun h => ?_, fun ⟨hc, h⟩ => by simp [hc, h]⟩
      have hc := hsep c (-Q) fun z hz => by
        rw [eval_neg]
        exact eq_neg_of_add_eq_zero_left (h z hz)
      exact ⟨hc, Q.eq_zero_of_infinite_isRoot <| hinf.mono fun z hz => by simpa [hc] using h z hz⟩
  · obtain ⟨p, hp⟩ := hU.exists_eq_add_of_deriv_eq hc
      (fun z hz => (hL.1 z hz).differentiableWithinAt)
      (fun z hz => (hM.1 z hz).differentiableWithinAt)
      fun z hz => (log_derivative hU hL hz).trans (log_derivative hU hM hz).symm
    exact ⟨_, exp_ne_zero (a * p), fun z hz => by simp [power, hp hz, mul_add, exp_add, mul_comm]⟩
  · refine (fun key => And.intro key ?_) ?_
    · intro Ω G
      obtain ⟨q, hq, -⟩ := key
      have ho : IsOpen Ω := isOpen_set_pi finite_univ fun _ _ => hU
      have hD : AnalyticOnNhd ℂ (fun p : Fin n → ℂ => (Matrix.of fun i j => f j (p i)).det) Ω :=
        fun p hp => by
          simp only [Matrix.det_apply', Matrix.of_apply]
          exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul <|
            Finset.analyticAt_fun_prod _ fun j _ => (ha j _ (hp (σ j) trivial)).comp_of_eq
              ((ContinuousLinearMap.proj (R := ℂ) (σ j)).analyticAt p) rfl
      refine ⟨hD.continuousOn.isOpen_inter_preimage ho isOpen_ne, fun z hz =>
        mem_closure_iff_frequently.mpr fun h => hq <|
          hD.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_univ_pi fun _ => hc) hz ?_
            fun i _ => (q i).2⟩
      filter_upwards [h, ho.mem_nhds hz] with x h hx
      exact of_not_not fun h' => h ⟨hx, h'⟩
    · have sel := Submodule.exists_fun_fin_finrank_span_eq ℂ (range (flip fun i (z : U) => f i z))
      rw [span_flip_eq_top_iff_linearIndependent.mpr hl, finrank_top, Module.finrank_fin_fun] at sel
      obtain ⟨g, hg, -, hgi⟩ := sel
      choose p hp using hg
      obtain rfl : (Matrix.of fun i j => f j (p i)).row = g := funext hp
      have hA := Matrix.linearIndependent_rows_iff_isUnit.mp hgi
      refine ⟨⟨p, fun i j h => hgi.injective (congrArg (fun (z : U) k => f k z) h)⟩,
        ((Matrix.isUnit_iff_isUnit_det _).mp hA).ne_zero, fun y => ?_⟩
      have := Function.Bijective.existsUnique ⟨Matrix.mulVec_injective_iff_isUnit.mpr hA,
        Matrix.mulVec_surjective_iff_isUnit.mpr hA⟩ y
      simp only [funext_iff] at this
      exact this
end
