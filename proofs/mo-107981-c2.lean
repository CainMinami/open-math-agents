import OMAStatements.S_mo_107981_c2

open OMA.S_mo_107981_c2 Filter Topology
noncomputable section

theorem OMA.solution : type_of% @OMA.S_mo_107981_c2.main := by
  intro p q s hp hq hsum hs hle
  let D := Real.sqrt (1 - 4*p*q*s^2)
  have hd : 0 ≤ D := Real.sqrt_nonneg _
  have hd2 : D^2 = 1 - 4*p*q*s^2 := by
    apply Real.sq_sqrt
    nlinarith [sq_nonneg ((p-q)*s), show (p+q)*s = s by rw [hsum, one_mul],
      show ((p+q)*s)^2 = s^2 by rw [hsum, one_mul]]
  let r := 2*q*s / (1+D)
  have hr : 0 < r := by unfold r; positivity
  have eq : s * (q + p*r^2) = r := by
    unfold r
    field_simp
    nlinarith [congrArg (fun x : ℝ => q*s*x) hd2, congrArg (fun x : ℝ => q*x) hd2]
  have zero (t : ℕ) : hit p q s t 0 = 1 := by cases t <;> simp [hit]
  have monoStep {a b c d : ℝ} (h : a ≤ b) (k : c ≤ d) :
      s*(q*a+p*c) ≤ s*(q*b+p*d) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h hq.le)
      (mul_le_mul_of_nonneg_left k hp)) hs.le
  have nn (t d : ℕ) : 0 ≤ hit p q s t d := by
    induction t generalizing d with
    | zero => simp [hit]; split <;> norm_num
    | succ t ih =>
      cases d with
      | zero => simp [zero]
      | succ d =>
        rw [hit]
        exact (by simpa using monoStep (ih d) (ih (d+2)))
  have bound (t d : ℕ) : hit p q s t d ≤ r^d := by
    induction t generalizing d with
    | zero => cases d <;> simp [hit, hr.le]
    | succ t ih =>
      cases d with
      | zero => simp [zero]
      | succ d =>
        rw [hit]
        refine (monoStep (ih d) (ih (d+2))).trans_eq ?_
        rw [pow_add, pow_succ]
        linear_combination r^d * eq
  have conv (d : ℕ) : Tendsto (fun t => hit p q s t d) atTop (𝓝 (G p q s d)) := by
    apply tendsto_atTop_ciSup
    · apply monotone_nat_of_le_succ
      intro t
      induction t generalizing d with
      | zero => cases d with
        | zero => simp [zero]
        | succ d => simpa only [hit, Nat.succ_ne_zero, ↓reduceIte] using nn 1 (d+1)
      | succ t ih =>
        cases d with
        | zero => simp [zero]
        | succ d => simp only [hit]; exact monoStep (ih d) (ih (d+2))
    · exact ⟨r^d, by rintro _ ⟨t,rfl⟩; exact bound t d⟩
  let x := G p q s 1
  have hx : 0 ≤ x := ge_of_tendsto (conv 1) (Eventually.of_forall fun t => nn t 1)
  have upper : x ≤ r := by
    simpa [x] using le_of_tendsto (conv 1) (Eventually.of_forall fun t => bound t 1)
  have recG (d : ℕ) : G p q s (d+1) = s*(q*G p q s d+p*G p q s (d+2)) := by
    apply tendsto_nhds_unique ((conv (d+1)).comp (tendsto_add_atTop_nat 1))
    simp only [Function.comp_def, hit]
    exact (( (conv d).const_mul q).add ((conv (d+2)).const_mul p)).const_mul s
  have g0 : G p q s 0 = 1 := tendsto_nhds_unique (conv 0) (by simp [zero])
  have lower (t d : ℕ) : hit p q s t d * x ≤ G p q s (d+1) := by
    induction t generalizing d with
    | zero =>
      cases d with
      | zero => simp [zero, x]
      | succ d =>
        simp only [hit, Nat.succ_ne_zero, ↓reduceIte, zero_mul]
        exact ge_of_tendsto (conv _) (Eventually.of_forall fun t => nn t _)
    | succ t ih =>
      cases d with
      | zero => simp [zero, x]
      | succ d =>
        rw [hit, recG (d+1)]
        convert monoStep (ih d) (ih (d+2)) using 1
        ring
  have h2 : x*x ≤ G p q s 2 :=
    le_of_tendsto ((conv 1).mul_const x) (Eventually.of_forall fun t => lower t 1)
  have hquad : s*(q+p*x^2) ≤ x := by
    have h := recG 0
    rw [g0] at h
    simpa only [mul_one] using (monoStep (le_refl 1) (show x^2 ≤ G p q s 2 by rwa [sq])).trans_eq h.symm
  have slope : 2*s*p*r ≤ 1 := by
    unfold r
    field_simp
    nlinarith
  have xr : x = r := by
    by_contra! h
    have lt := lt_of_le_of_ne upper h
    have prod : 0 < (r-x)*(1-s*p*(r+x)) := by
      apply mul_pos (sub_pos.mpr lt)
      rcases hp.eq_or_lt with e|e
      · simp [← e]
      · nlinarith [mul_pos (mul_pos hs e) (sub_pos.mpr lt)]
    nlinarith
  change _ = x⁻¹
  rw [xr]
  exact (inv_div _ _).symm
