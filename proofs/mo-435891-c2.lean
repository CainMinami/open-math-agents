import OMAStatements.S_mo_435891_c2

open Filter PowerSeries
open scoped ContDiff Topology ENat
open OMA.S_mo_435891_c2

namespace SquareFactorial

private theorem weight_ne (b : Bool) (k : ℕ) : weight b k ≠ 0 := by
  unfold weight
  split <;> exact div_ne_zero (mul_ne_zero (by simp) (by positivity)) (by positivity)

private theorem ratios (b : Bool) (k n : ℕ) :
    weight b (k + (n + 1)) / weight b k =
      ratio b k * (weight b (k + 1 + n) / weight b (k + 1)) := by
  rw [show k + (n + 1) = k + 1 + n by omega, ratio]
  field_simp [weight_ne]

private theorem formal (b : Bool) (k : ℕ) : formalTail b k =
    C (ratio b k) * (X * (1 + formalTail b (k + 1))) := by
  ext n
  rw [coeff_C_mul]
  cases n with
  | zero => rw [coeff_zero_X_mul, mul_zero, formalTail, coeff_mk, if_pos rfl]
  | succ n =>
    rw [coeff_succ_X_mul, map_add, coeff_one, formalTail, formalTail, coeff_mk, coeff_mk,
      if_neg (Nat.succ_ne_zero n), ratios]
    by_cases h : n = 0
    · simp [h, weight_ne]
    · simp [h]

private noncomputable def piece (a : ℝ) (m : ℕ) (s x : ℝ) :=
  a * x ^ m * cutoff (s * x)

private theorem smooth_piece (a : ℝ) (m : ℕ) (s : ℝ) :
    ContDiff ℝ ∞ (piece a m s) :=
  (contDiff_const.mul (contDiff_id.pow m)).mul
    (cutoff.contDiff.comp (contDiff_const.mul contDiff_id))

/- Rescale a single compactly supported monomial. Derivatives of order i < m
can be made uniformly small, independently of the size of a. -/
private theorem estimate (a : ℝ) (m i : ℕ) :
    ∃ B : ℝ, ∀ s : ℝ, 1 ≤ s → ∀ x,
      ‖iteratedFDeriv ℝ i (piece a m s) x‖ ≤ B * s ^ i / s ^ m := by
  let g := fun x : ℝ => a * x ^ m * cutoff x
  have hg : ContDiff ℝ ∞ g := (contDiff_const.mul (contDiff_id.pow m)).mul cutoff.contDiff
  have hgc : HasCompactSupport g := cutoff.hasCompactSupport.mul_left (f := fun x => a * x ^ m)
  obtain ⟨B, hB⟩ := (hgc.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
    (hg.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl i))
  refine ⟨B, fun s hs x => ?_⟩
  have hs' : 0 < s := by linarith
  have he : piece a m s = fun x => (s ^ m)⁻¹ * g (s * x) := by
    funext y
    simp only [g, piece, mul_pow]
    field_simp
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, he, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul (hg.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl i)), norm_mul, norm_inv, norm_pow,
    norm_mul, norm_pow, Real.norm_of_nonneg hs'.le]
  have hb := hB (s * x)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hb
  calc
    _ ≤ (s ^ m)⁻¹ * (s ^ i * B) := by gcongr
    _ = _ := by ring

private theorem shrink (a : ℝ) (n i : ℕ) (hi : i ≤ n) :
    ∀ᶠ s : ℝ in atTop, ∀ x,
      ‖iteratedFDeriv ℝ i (piece a (n + 1) s) x‖ ≤ (1 / 2 : ℝ) ^ n := by
  obtain ⟨B, hB⟩ := estimate a (n + 1) i
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (B / (1 / 2 : ℝ) ^ n)] with s hs hB' x
  have hs' : 0 < s := by linarith
  apply (hB s hs x).trans
  rw [div_le_iff₀ (by positivity)]
  have hb := (div_le_iff₀ (by positivity)).mp hB'
  calc
    _ ≤ s * (1 / 2 : ℝ) ^ n * s ^ i := by gcongr
    _ = (1 / 2 : ℝ) ^ n * s ^ (i + 1) := by ring
    _ ≤ _ := by gcongr

private noncomputable def amp (b : Bool) (k n : ℕ) :=
  weight b (k + (n + 1)) / weight b k

private def Small (r : ℕ → ℝ) : Prop :=
  ∀ b k n i, i ≤ n → ∀ x,
    ‖iteratedFDeriv ℝ i (piece (amp b k n) (n + 1) (r (k + n))) x‖ ≤ (1 / 2 : ℝ) ^ n

/- At scale j only finitely many conditions are imposed, for k + n = j,
both choices of normalization, and 0 ≤ i ≤ n. -/
private theorem scales : ∃ r : ℕ → ℝ, (∀ j : ℕ, (j : ℝ) + 1 ≤ r j) ∧
    (∀ j, 2 * r j ≤ r (j + 1)) ∧ Small r := by
  have h (j : ℕ) : ∀ᶠ s : ℝ in atTop, (j : ℝ) + 1 ≤ s ∧
      ∀ b : Bool, ∀ k ∈ Finset.range (j + 1), ∀ i ∈ Finset.range (j - k + 1), ∀ x,
        ‖iteratedFDeriv ℝ i (piece (amp b k (j - k)) (j - k + 1) s) x‖ ≤
          (1 / 2 : ℝ) ^ (j - k) := by
    refine (eventually_ge_atTop _).and ?_
    rw [eventually_all]
    intro b
    rw [eventually_all_finset]
    intro k _
    rw [eventually_all_finset]
    intro i hi
    exact shrink _ _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  choose d hd using fun j => eventually_atTop.mp (h j)
  let r : ℕ → ℝ := Nat.rec (d 0) fun j v => max (d (j + 1)) (2 * v)
  have hr (j : ℕ) : d j ≤ r j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_left _ _
  refine ⟨r, fun j => (hd j _ (hr j)).1, fun j => le_max_right _ _, ?_⟩
  intro b k n i hi
  have ht := (hd (k + n) _ (hr _)).2 b k (Finset.mem_range.mpr (by omega))
  rw [Nat.add_sub_cancel_left] at ht
  exact ht i (Finset.mem_range.mpr (by omega))

private noncomputable def term (r : ℕ → ℝ) (b : Bool) (k n : ℕ) :=
  piece (amp b k n) (n + 1) (r (k + n))

private noncomputable def value (r : ℕ → ℝ) (b : Bool) (k : ℕ) (x : ℝ) :=
  ∑' n, term r b k n x

private theorem cutoff_near (s : ℝ) : ∀ᶠ x in 𝓝 (0 : ℝ), cutoff (s * x) = 1 := by
  have ht : Tendsto (fun x : ℝ => s * x) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (show Continuous (fun x : ℝ => s * x) from by fun_prop).tendsto 0
  exact ht.eventually cutoff.eventuallyEq_one

private theorem jet_term (r : ℕ → ℝ) (b : Bool) (k i n : ℕ) :
    iteratedDeriv i (term r b k n) 0 =
      amp b k n * (↑(if i = n + 1 then (n + 1).factorial else 0) : ℝ) := by
  have he : term r b k n =ᶠ[𝓝 (0 : ℝ)] fun x => amp b k n * x ^ (n + 1) := by
    filter_upwards [cutoff_near (r (k + n))] with x hx
    simp only [term, piece, hx, mul_one]
  rw [he.iteratedDeriv_eq i, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]

variable {r : ℕ → ℝ}

private theorem one_le_scale (hr : ∀ j : ℕ, (j : ℝ) + 1 ≤ r j) (j : ℕ) : 1 ≤ r j :=
  le_trans (by simp : (1 : ℝ) ≤ (j : ℝ) + 1) (hr j)

private theorem analytic_bounds (hr : ∀ j : ℕ, (j : ℝ) + 1 ≤ r j) (hs : Small r)
    (b : Bool) (k : ℕ) :
    ∃ v : ℕ → ℕ → ℝ, (∀ i, Summable (v i)) ∧
      ∀ i n x, ‖iteratedFDeriv ℝ i (term r b k n) x‖ ≤ v i n := by
  choose B hB using fun (i n : ℕ) => estimate (amp b k n) (n + 1) i
  let v := fun i n => if i ≤ n then (1 / 2 : ℝ) ^ n
    else B i n * r (k + n) ^ i / r (k + n) ^ (n + 1)
  refine ⟨v, ?_, ?_⟩
  · intro i
    rw [← summable_nat_add_iff i]
    have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa only [v, Nat.le_add_left, if_true] using (summable_nat_add_iff i).mpr hgeom
  · intro i n x
    dsimp only [v]
    split
    · exact hs b k n i (by assumption) x
    · exact hB i n _ (one_le_scale hr _) x

private theorem smooth_jet (hr : ∀ j : ℕ, (j : ℝ) + 1 ≤ r j) (hs : Small r)
    (b : Bool) (k : ℕ) :
    ContDiff ℝ ∞ (value r b k) ∧
    ∀ i, iteratedDeriv i (value r b k) 0 = (i.factorial : ℝ) * coeff i (formalTail b k) := by
  obtain ⟨v, hv, hb⟩ := analytic_bounds hr hs b k
  have hsm (n : ℕ) : ContDiff ℝ ∞ (term r b k n) := smooth_piece _ _ _
  refine ⟨contDiff_tsum (N := ⊤) (v := v) hsm (fun i _ => hv i) (fun i n x _ => hb i n x), ?_⟩
  intro i
  have he : iteratedDeriv i (value r b k) 0 = ∑' n, iteratedDeriv i (term r b k n) 0 := by
    unfold value
    simp only [iteratedDeriv_eq_equiv_comp, Function.comp_apply]
    rw [iteratedFDeriv_tsum_apply (N := ⊤) (v := v) hsm
      (fun j _ => hv j) (fun j n x _ => hb j n x) le_top]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin i) ℝ).symm.toContinuousLinearEquiv.map_tsum
  rw [he, formalTail, coeff_mk]
  simp_rw [jet_term]
  cases i with
  | zero => simp
  | succ i =>
    rw [tsum_eq_single i]
    · simp [amp, mul_comm]
    · intro n hn
      simp [Ne.symm hn]

/- Later cutoffs are supported inside the plateau of every earlier cutoff. -/
private theorem nested (hr : ∀ j : ℕ, (j : ℝ) + 1 ≤ r j) (hd : ∀ j, 2 * r j ≤ r (j + 1))
    (k n : ℕ) (x : ℝ) :
    cutoff (r k * x) * cutoff (r (k + 1 + n) * x) = cutoff (r (k + 1 + n) * x) := by
  have hm : Monotone r := monotone_nat_of_le_succ fun j => by
    linarith [one_le_scale hr j, hd j]
  have hj : 2 * r k ≤ r (k + 1 + n) := (hd k).trans (hm (by omega))
  by_cases h : |r k * x| ≤ 1
  · have hc : cutoff (r k * x) = 1 := by
      apply cutoff.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact h
    rw [hc, one_mul]
  · have hc : cutoff (r (k + 1 + n) * x) = 0 := by
      apply cutoff.zero_of_le_dist
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (by linarith [one_le_scale hr (k + 1 + n)] :
        0 ≤ r (k + 1 + n))]
      change (2 : ℝ) ≤ _
      rw [abs_mul, abs_of_nonneg (by linarith [one_le_scale hr k] : 0 ≤ r k)] at h
      linarith [mul_le_mul_of_nonneg_right hj (abs_nonneg x)]
    rw [hc, mul_zero]

private theorem solves (hr : ∀ j : ℕ, (j : ℝ) + 1 ≤ r j) (hd : ∀ j, 2 * r j ≤ r (j + 1))
    (hs : Small r) (b : Bool) : IsAssignment r b (value r b) := by
  intro k x
  have hsum : Summable fun n => term r b k n x := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) ?_
    intro n
    simpa only [term, norm_iteratedFDeriv_zero] using hs b k n 0 (Nat.zero_le _) x
  unfold value
  rw [hsum.tsum_eq_zero_add, mul_add, mul_one, ← tsum_mul_left]
  congr 1
  · simp [term, piece, amp, ratio]
  · apply tsum_congr
    intro n
    simp only [term, piece, amp, ratios b k (n + 1), show k + (n + 1) = k + 1 + n by omega]
    conv_lhs => rw [← nested hr hd k n x]
    ring

private theorem unique (hr : ∀ j : ℕ, (j : ℝ) + 1 ≤ r j) {b : Bool}
    {G H : ℕ → ℝ → ℝ} (hg : IsAssignment r b G) (hh : IsAssignment r b H) : G = H := by
  funext k x
  by_cases hx : x = 0
  · rw [hx, hg k 0, hh k 0]
    simp
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / |x|)
  have hzero : cutoff (r (k + n) * x) = 0 := by
    apply cutoff.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_mul,
      abs_of_nonneg (by linarith [one_le_scale hr (k + n)] : 0 ≤ r (k + n))]
    change (2 : ℝ) ≤ _
    rw [← div_le_iff₀ (abs_pos.mpr hx)]
    apply hn.le.trans
    apply le_trans _ (hr (k + n))
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) k)]
  have back (m : ℕ) : cutoff (r (k + m) * x) = 0 → G k x = H k x := by
    clear hn hzero
    induction m generalizing k with
    | zero =>
      intro h
      rw [Nat.add_zero] at h
      rw [hg k x, hh k x, h]
      simp
    | succ m ih =>
      intro h
      rw [hg k x, hh k x, ih (k + 1) (by rwa [show k + 1 + m = k + (m + 1) by omega])]
  exact back n hzero

end SquareFactorial

open SquareFactorial

theorem OMA.solution : type_of% @OMA.S_mo_435891_c2.main := by
  obtain ⟨r, hr, hd, hs⟩ := scales
  refine ⟨formal, r, value r, one_le_scale hr 0, hd, ?_, ?_⟩
  · intro b
    have h := solves hr hd hs b
    refine ⟨h, fun G hg => unique hr hg h, ?_⟩
    intro k
    obtain ⟨hsm, hj⟩ := smooth_jet hr hs b k
    refine ⟨hsm, ?_, ?_, hj⟩
    · rw [h k 0]
      simp
    · filter_upwards [cutoff_near (r k)] with x hx
      rw [h k x, hx, mul_one]
  · intro n hn
    rw [(smooth_jet hr hs false 0).2, (smooth_jet hr hs true 0).2]
    simp [formalTail, hn.ne', weight]
    field_simp
