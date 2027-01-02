import OMAStatements.S_mo_455686

/-!
# Continued-fraction denominators and a full-measure approximation law

Source: https://mathoverflow.net/questions/455686
Credit: @yintangyang123

The recurrence for convergents and the Fibonacci lower bound give the
partial-quotient criterion. For the measure statement, Borel–Cantelli
controls approximations by p/q at scale 1/(q² (log q)²), which bounds
successive convergent denominators almost everywhere.
-/

namespace OMA.S_mo_455686

open Filter MeasureTheory GenContFract
open scoped Topology

private theorem nonterminal {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ¬ (GenContFract.of x).TerminatedAt n := by
  intro h
  obtain ⟨r, hr⟩ := (terminates_iff_rat x).mp ⟨n, h⟩
  exact hx ⟨r, hr.symm⟩

private theorem qpos (x : ℝ) : ∀ n, 0 < q x n
  | 0 => by simp [q]
  | n+1 => (qpos x n).trans_le of_den_mono

private theorem fib_growth (j : ℕ) : 2 ^ j ≤ Nat.fib (2*j+1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega, Nat.fib_add_two, pow_succ]
    have h := Nat.fib_le_fib_succ (n := 2*j+1)
    omega

theorem denominator_bound {x : ℝ} (hx : Irrational x) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * Real.log 2 / 3 ≤ Real.log (q x n) := by
  have hq : (Nat.fib (n+1) : ℝ) ≤ q x n :=
    succ_nth_fib_le_of_nth_den (Or.inr (nonterminal hx _))
  have hf := (fib_growth (n/2)).trans (Nat.fib_mono (show 2*(n/2)+1 ≤ n+1 by omega))
  have hr : (2 : ℝ) ^ (n/2) ≤ q x n := le_trans (by exact_mod_cast hf) hq
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hl
  have hn' : (n : ℝ) ≤ 3 * (↑(n/2) : ℝ) := by exact_mod_cast (show n ≤ 3*(n/2) by omega)
  nlinarith [mul_le_mul_of_nonneg_right hn' (Real.log_nonneg one_le_two)]

theorem logDen_tendsto_atTop {x : ℝ} (hx : Irrational x) :
    Tendsto (fun n : ℕ => Real.log (q x n)) atTop atTop :=
  tendsto_atTop_mono' atTop ((eventually_ge_atTop 2).mono fun _ => denominator_bound hx)
    ((tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos one_lt_two)).atTop_div_const three_pos)

private theorem weight_zero {x : ℝ} (hx : Irrational x) :
    Tendsto (fun n : ℕ => Real.log n / Real.log (q x n)) atTop (𝓝 0) := by
  refine ((Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).trans_isBigO
    (.of_bound (3 / Real.log 2) ?_)).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [Function.comp_apply, id, Real.norm_natCast]
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
  linarith [denominator_bound hx hn, Real.le_norm_self (Real.log (q x n))]

private theorem digit_bounds {x : ℝ} (hx : Irrational x) (k : ℕ) :
    |Real.log (q x (k+2) / q x (k+1)) - Real.log (nextDigit x (k+1))| ≤ Real.log 2 := by
  obtain ⟨gp, hp⟩ := Option.ne_none_iff_exists'.mp (nonterminal hx (k+1))
  have hb := partDen_eq_s_b hp
  have hone := of_one_le_get?_partDen hb
  have hrec : q x (k+2) = gp.b * q x (k+1) + gp.a * q x k := dens_recurrence hp rfl rfl
  rw [of_partNum_eq_one (partNum_eq_s_a hp), one_mul] at hrec
  have hmono : q x k ≤ q x (k+1) := of_den_mono
  have hq := qpos x (k+1)
  have ha : 0 < gp.b := by linarith
  rw [show nextDigit x (k+1) = gp.b by rw [nextDigit, hb]; rfl]
  have h1 := Real.log_le_log ha ((le_div_iff₀ hq).2 (show gp.b * q x (k+1) ≤ q x (k+2) by linarith [qpos x k]))
  have h2 := Real.log_le_log (div_pos (qpos x (k+2)) hq)
    ((div_le_iff₀ hq).2 (show q x (k+2) ≤ 2 * gp.b * q x (k+1) by nlinarith [mul_le_mul_of_nonneg_right hone hq.le]))
  rw [Real.log_mul two_ne_zero ha.ne'] at h2
  exact abs_le.2 ⟨by linarith [Real.log_nonneg one_le_two], by linarith⟩

private theorem asymptotic_iff {x : ℝ} (hx : Irrational x) : asymptotic x ↔
    Tendsto (fun n : ℕ => Real.log n / Real.log (q x n) * Real.log (q x (n+1) / q x n)) atTop (𝓝 0) := by
  have h : ∀ᶠ n : ℕ in atTop, (q x (n+1)) ^ (Real.log n / Real.log (q x n)) / n =
      Real.exp (Real.log n / Real.log (q x n) * Real.log (q x (n+1) / q x n)) := by
    filter_upwards [(logDen_tendsto_atTop hx).eventually_gt_atTop 0, eventually_gt_atTop 0] with n hl hn
    rw [Real.rpow_def_of_pos (qpos x _), Real.log_div (qpos x _).ne' (qpos x _).ne', mul_sub,
      div_mul_cancel₀ _ hl.ne', Real.exp_sub, Real.exp_log (Nat.cast_pos.2 hn), mul_comm]
  rw [asymptotic, tendsto_congr' h]
  exact ⟨fun h => by simpa using h.log one_ne_zero, fun h => by simpa using h.rexp⟩

theorem subpolynomial_growth {x : ℝ} (hx : Irrational x)
    (hslow : ∀ᶠ n : ℕ in atTop, q x (n+1) ≤ q x n * (Real.log (q x n))^2) :
    exponentTwo x ∧ asymptotic x := by
  let B := fun n => Real.log (q x n)
  let A := fun n => Real.log (q x (n+1) / q x n)
  have hB : Tendsto B atTop atTop := logDen_tendsto_atTop hx
  have bounds : ∀ᶠ n : ℕ in atTop, 0 ≤ A n / B n ∧ A n / B n ≤ Real.log n / B n * A n ∧
      Real.log n / B n * A n ≤ 4 * (Real.log (B n)^2 / B n) := by
    filter_upwards [hslow, eventually_ge_atTop 3, hB.eventually_ge_atTop (3/Real.log 2)] with n hs hn hb
    have h₂ := Real.log_pos one_lt_two
    have hb₀ : 0 < B n := (div_pos three_pos h₂).trans_le hb
    have hq := qpos x n
    have hA : 0 ≤ A n := Real.log_nonneg ((one_le_div hq).2 of_den_mono)
    have hAle : A n ≤ 2 * Real.log (B n) :=
      (Real.log_le_log (div_pos (qpos x _) hq) ((div_le_iff₀' hq).2 hs)).trans_eq (Real.log_pow _ 2)
    have hlow : (n:ℝ)*Real.log 2/3 ≤ B n := denominator_bound hx (by omega)
    have hnpos : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
    have hnsq : (n:ℝ) ≤ (B n)^2 := by
      apply le_of_mul_le_mul_right _ h₂
      nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ h₂).1 hb) hb₀.le]
    have hlog : Real.log n ≤ 2 * Real.log (B n) :=
      (Real.log_le_log hnpos hnsq).trans_eq (Real.log_pow _ 2)
    have h1 : 1 ≤ Real.log n := (Real.le_log_iff_exp_le hnpos).2
      (Real.exp_one_lt_three.le.trans (by exact_mod_cast hn))
    refine ⟨div_nonneg hA hb₀.le, ?_, ?_⟩
    · rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hA h1) hb₀.le
    · rw [div_mul_eq_mul_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul hlog hAle hA (by linarith)]) hb₀.le
  have ht : Tendsto (fun n : ℕ => Real.log n / B n * A n) atTop (𝓝 0) := by
    refine squeeze_zero' (bounds.mono fun _ h => h.1.trans h.2.1) (bounds.mono fun _ h => h.2.2) ?_
    simpa [Function.comp_def] using
      ((Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp hB).const_mul 4
  have hr := (squeeze_zero' (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2.1) ht).add_const 1
  rw [zero_add] at hr
  refine ⟨hr.congr' ?_, (asymptotic_iff hx).2 ht⟩
  filter_upwards [hB.eventually_gt_atTop 0] with n h
  dsimp only [A, B] at h ⊢
  rw [Real.log_div (qpos x _).ne' (qpos x _).ne', sub_div, div_self h.ne', sub_add_cancel]

private theorem integerContinuants {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ∃ a b : ℤ, (GenContFract.of x).contsAux n = ⟨a, b⟩ := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1, 0, by simp [contsAux]⟩
  | one => exact ⟨⌊x⌋, 1, by simp [contsAux]⟩
  | more n ih ih' =>
    obtain ⟨gp, hp⟩ := Option.ne_none_iff_exists'.mp (nonterminal hx n)
    obtain ⟨ha, z, hz⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hp
    obtain ⟨a, b, h⟩ := ih
    obtain ⟨c, d, h'⟩ := ih'
    exact ⟨z * c + a, z * d + b, by simp [contsAux_recurrence hp h h', ha, hz]⟩

private theorem sum_log_weight :
    Summable (fun n : ℕ => ((n : ℝ) * (Real.log n)^2)⁻¹) := by
  apply (summable_condensed_iff_of_eventually_nonneg (.of_forall fun n => by positivity) ?_).1
  · apply (((Real.summable_nat_pow_inv (p := 2)).2 one_lt_two).mul_right ((Real.log 2)^2)⁻¹).congr
    intro n
    simp [Real.log_pow, mul_pow, mul_comm, mul_left_comm]
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hpos : 1 < (n : ℝ) := by exact_mod_cast hn
    have := Real.log_pos hpos
    push_cast
    apply inv_anti₀ (by positivity)
    gcongr <;> linarith

theorem ae_rationalApproximation_lower :
    ∀ᵐ x : ℝ, ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      ((q : ℝ)^2 * (Real.log q)^2)⁻¹ ≤ |x - (p : ℝ) / q| := by
  have hall : ∀ᵐ x : ℝ, ∀ B : ℕ, ∀ᶠ q : ℕ in atTop, x ∉ ⋃ p ∈ Finset.Icc (-(B*q : ℤ)) (B*q),
      Metric.ball ((p : ℝ) / q) ((q : ℝ)^2 * (Real.log q)^2)⁻¹ := by
    refine ae_all_iff.2 fun B => ae_eventually_notMem (ne_top_of_le_ne_top
      (sum_log_weight.mul_left (4*B+2 : ℝ)).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun q => ?_))
    refine (measure_biUnion_finset_le _ _).trans ?_
    simp only [Real.volume_ball, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    rw [show ((B*q : ℤ) + 1 - -(B*q : ℤ)).toNat = 2*(B*q)+1 by omega, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rcases q.eq_zero_or_pos with rfl | hq
    · simp
    have : (q:ℝ) ≠ 0 := by positivity
    rw [show ((q:ℝ) * (Real.log q)^2)⁻¹ = q * ((q:ℝ)^2 * (Real.log q)^2)⁻¹ by field_simp]
    have hr : 0 ≤ ((q:ℝ)^2 * (Real.log q)^2)⁻¹ := by positivity
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 (Nat.one_le_cast.2 hq : (1:ℝ) ≤ q)) hr]
  filter_upwards [hall] with x hx
  obtain ⟨B, hB⟩ := exists_nat_gt (|x| + 1)
  filter_upwards [hx B, eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with q hbad hq (hl : 1 ≤ Real.log q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hr : ((q : ℝ)^2 * (Real.log q)^2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq1) (one_le_pow₀ hl))
  intro p
  by_contra! hp
  have hpB : |(p : ℝ)/q| ≤ B := by
    linarith [abs_sub_abs_le_abs_sub ((p:ℝ)/q) x, abs_sub_comm x ((p:ℝ)/q)]
  rw [abs_div, abs_of_pos hq0, div_le_iff₀ hq0, abs_le] at hpB
  exact hbad (Set.mem_iUnion₂.2 ⟨p, Finset.mem_Icc.2 (by exact_mod_cast hpB), by rwa [Metric.mem_ball, Real.dist_eq]⟩)

end OMA.S_mo_455686

open Filter MeasureTheory GenContFract OMA.S_mo_455686 in
theorem OMA.solution : type_of% @OMA.S_mo_455686.main := by
  refine ⟨fun x hx _ => (asymptotic_iff hx).trans (tendsto_iff_of_dist ?_), ?_⟩
  · refine squeeze_zero' (g := fun n : ℕ => Real.log n / Real.log (q x n) * Real.log 2)
      (.of_forall fun _ => dist_nonneg) ?_ (by simpa using (weight_zero hx).mul_const (Real.log 2))
    filter_upwards [(logDen_tendsto_atTop hx).eventually_gt_atTop 0, eventually_ge_atTop 1] with n hl hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hw := div_nonneg (Real.log_natCast_nonneg (k+1)) hl.le
    rw [Real.dist_eq, mul_div_right_comm, ← mul_sub, abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (digit_bounds hx k) hw
  · filter_upwards [ae_rationalApproximation_lower, (Set.countable_range ((↑) : ℚ → ℝ)).ae_notMem volume]
      with x hx hi
    refine ⟨hi, subpolynomial_growth hi ?_⟩
    obtain ⟨D, hD⟩ := eventually_atTop.1 hx
    filter_upwards [(logDen_tendsto_atTop hi).eventually_ge_atTop ((D : ℝ) + 1)] with n hn
    obtain ⟨a, b, h⟩ := integerContinuants hi (n+1)
    have ha : (GenContFract.of x).nums n = a := by rw [num_eq_conts_a, nth_cont_eq_succ_nth_contAux, h]
    have hb : q x n = b := by rw [q, den_eq_conts_b, nth_cont_eq_succ_nth_contAux, h]
    have hq := qpos x n
    have hqn := qpos x (n+1)
    have hln : 0 < Real.log (q x n) := by linarith [D.cast_nonneg (α := ℝ)]
    have hd : (b.natAbs : ℝ) = q x n := by rw [Nat.cast_natAbs, Int.cast_abs, ← hb, abs_of_pos hq]
    have hdD : D ≤ b.natAbs := by
      have := Real.log_le_self hq.le
      exact_mod_cast (show (D:ℝ) ≤ b.natAbs by linarith)
    have he := (hD _ hdD a).trans (show |x - a / (b.natAbs : ℝ)| ≤ 1 / (q x n * q x (n+1)) by
      simpa only [hd, q, conv_eq_num_div_den, ha] using abs_sub_convs_le (nonterminal hi n))
    rw [hd, one_div, inv_le_inv₀ (by positivity) (by positivity), sq (q x n), mul_assoc] at he
    exact le_of_mul_le_mul_left he hq
