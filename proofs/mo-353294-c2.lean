import OMAStatements.S_mo_353294_c2

open Filter Topology OMA.S_mo_353294_c2

private lemma enclosure (p : List ℂ) {z c : ℂ} {r : ℝ} (hz : ‖z - c‖ ≤ r) :
    ‖horner p z - horner p c‖ ≤ err p c r := by
  induction p with
  | nil => simp [horner, err]
  | cons a p ih =>
    simp only [horner, err]
    have h : ‖z‖ ≤ ‖c‖ + r := by
      linarith [norm_sub_norm_le z c]
    rw [show a + z * horner p z - (a + c * horner p c) =
      (z - c) * horner p c + z * (horner p z - horner p c) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
      (mul_le_mul h ih (norm_nonneg _) ((norm_nonneg _).trans h))

private lemma certify {n : ℕ} {d : List ℂ} {g : Fin n → List ℂ}
    {ε r : ℝ} {c z : ℂ} (hp : passes d g ε c r) (hz : ‖z - c‖ ≤ r)
    (he : 0 < ε) (i : Fin n) : ‖point d g z i - point d g c i‖ < ε := by
  have hd := enclosure d hz
  have lower : ‖horner d c‖ - err d c r ≤ ‖horner d z‖ := by
    rw [norm_sub_rev] at hd
    linarith [norm_sub_norm_le (horner d c) (horner d z)]
  have hc : horner d c ≠ 0 := norm_pos_iff.mp
    (lt_of_le_of_lt ((norm_nonneg _).trans hd) hp.1)
  have pos := lt_of_lt_of_le (sub_pos.mpr hp.1) lower
  have hzero := norm_pos_iff.mp pos
  apply lt_of_mul_lt_mul_right _ pos.le
  rw [← norm_mul]
  have iden : (point d g z i - point d g c i) * horner d z =
      (horner (g i) z - horner (g i) c) -
        point d g c i * (horner d z - horner d c) := by
    unfold point
    rw [sub_mul, div_mul_cancel₀ _ hzero, mul_sub, div_mul_cancel₀ _ hc]
    ring
  rw [iden]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_mul]
  exact lt_of_le_of_lt (add_le_add (enclosure (g i) hz)
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))
    ((hp.2 i).trans_le (mul_le_mul_of_nonneg_left lower he.le))

private lemma exactRadius (p : List ℂ) (z : ℂ) : err p z 0 = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [err, ih]

private lemma smallDisks {n : ℕ} {d : List ℂ} (g : Fin n → List ℂ)
    {ε : ℝ} (he : 0 < ε) {z : ℂ} (hd : horner d z ≠ 0) :
    ∀ᶠ u : ℂ × ℝ in 𝓝 0, passes d g ε (z + u.1) u.2 := by
  have H (p : List ℂ) : ContinuousAt (fun u : ℂ × ℝ => horner p (z + u.1)) 0 := by
    induction p with
    | nil => exact continuousAt_const
    | cons a p ih =>
      exact continuousAt_const.add ((continuousAt_const.add continuousAt_fst).mul ih)
  have E (p : List ℂ) : ContinuousAt (fun u : ℂ × ℝ => err p (z + u.1) u.2) 0 := by
    induction p with
    | nil => exact continuousAt_const
    | cons a p ih =>
      exact (continuousAt_snd.mul (H p).norm).add
        (((continuousAt_const.add continuousAt_fst).norm.add continuousAt_snd).mul ih)
  have pos := norm_pos_iff.mpr hd
  unfold passes
  apply Eventually.and
  · exact (E d).eventually_lt (H d).norm (by simpa [exactRadius] using pos)
  · apply eventually_all.mpr
    intro i
    have Q := (H (g i)).div (H d) (by simpa using hd)
    exact ((E (g i)).add (Q.norm.mul (E d))).eventually_lt
      (continuousAt_const.mul ((H d).norm.sub (E d)))
      (by simpa [exactRadius] using mul_pos he pos)

theorem OMA.solution : type_of% @OMA.S_mo_353294_c2.main := by
  intro n S hfin _ h d g w _ forward backward ε he _
  constructor
  · intro c r hp z hz hzc
    exact ⟨(forward z hz).2.1, certify hp hzc he⟩
  · have good : ∀ᶠ u : ℂ × ℝ in 𝓝 0, ∀ x ∈ zeros S,
        passes d g ε ((∑ i, w i * x i) + u.1) u.2 := by
      apply (eventually_all_finite hfin).mpr
      intro x hx
      exact smallDisks g he (forward _ (backward x hx).1).1
    obtain ⟨δ, hδ, hall⟩ := Metric.eventually_nhds_iff.mp good
    refine ⟨δ, hδ, ?_⟩
    intro x hx c r hzc hr
    let z := ∑ i, w i * x i
    have hr0 := (norm_nonneg _).trans hzc
    have near : dist (c - z, r) (0 : ℂ × ℝ) < δ := by
      rw [Prod.dist_eq]
      simp only [Prod.fst_zero, Prod.snd_zero, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg hr0, norm_sub_rev c z]
      exact max_lt (lt_of_le_of_lt hzc hr) hr
    have hp : passes d g ε c r := by
      simpa [z] using hall near x hx
    refine ⟨hp, fun i => ?_⟩
    have bound := certify hp hzc he i
    rw [(backward x hx).2] at bound
    exact bound
