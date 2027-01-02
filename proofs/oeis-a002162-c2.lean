import OMAStatements.S_oeis_a002162_c2

open OMA.S_oeis_a002162_c2 Finset Filter Topology
namespace Bala

set_option maxHeartbeats 1200000 in
lemma base : Tendsto (fun N => ∑ n ∈ range N, (term 0 n : ℝ)) atTop (𝓝 (Real.log 2)) := by
  have eq (n : ℕ) : (term 0 n : ℝ) = (-1 : ℝ)^n / (n+1) := by
    simp [term, C, P, pow_succ]
    field_simp
  simp_rw [eq]
  obtain ⟨l,h⟩ : ∃ l, Tendsto (fun N => ∑ n ∈ range N, (-1 : ℝ)^n / (n+1)) atTop (𝓝 l) := by
    apply Antitone.tendsto_alternating_series_of_tendsto_zero
    · exact antitone_iff_forall_lt.mpr fun _ _ _ => by gcongr
    · apply Tendsto.inv_tendsto_atTop
      apply tendsto_atTop_add_const_right
      exact tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id
  have he (n : ℕ) : ∑ i ∈ range (2*n), (-1 : ℝ)^i / (i+1) =
      (harmonic (2*n) : ℝ) - harmonic n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, harmonic_succ,
        harmonic_succ (2*n), harmonic_succ n, pow_succ, pow_mul]
      push_cast
      norm_num
      field_simp
      ring
  have ht := ((Real.tendsto_harmonic_sub_log.comp hd).sub Real.tendsto_harmonic_sub_log).add
    (tendsto_const_nhds (x := Real.log 2))
  rw [sub_self, zero_add] at ht
  have hl : l = Real.log 2 := by
    apply tendsto_nhds_unique (h.comp hd)
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply, he, Nat.cast_mul, Nat.cast_ofNat]
    rw [Real.log_mul (by norm_num) (by positivity)]
    ring
  exact hl ▸ h

def D (k n : ℕ) : ℚ := ∏ i ∈ range (2*k+2), ((n : ℚ)+1+i)
def Q (a x : ℚ) := (x-1/2)^3/2 - 3*(2*a-1)^2*(x-1/2)/8
def G (k n : ℕ) := C k * (-1)^(n+2+k+1) * Q (k+1) (n+2+k) / D k n ^ 2

set_option maxHeartbeats 1200000 in
lemma leftD (k n : ℕ) : D k n = (n+1 : ℚ) * P k (n+1) := by
  unfold D P
  rw [prod_range_succ', mul_comm]
  push_cast
  simp only [add_zero]
  congr 1
  apply prod_congr rfl
  intros
  ring

set_option maxHeartbeats 1200000 in
lemma rightP (k n : ℕ) : P (k+1) n = D k n * ((n : ℚ)+2*k+3) := by
  unfold P D
  rw [show 2*(k+1)+1 = 2*k+2+1 by omega, prod_range_succ]
  push_cast
  ring

set_option maxHeartbeats 1200000 in
lemma leftP (k n : ℕ) : P (k+1) n = ((n : ℚ)+1) * D k (n+1) := by
  unfold P D
  rw [show 2*(k+1)+1 = 2*k+2+1 by omega, prod_range_succ', mul_comm]
  push_cast
  simp only [add_zero]
  congr 1
  apply prod_congr rfl
  intros
  ring

set_option maxHeartbeats 1200000 in
lemma coeff (k : ℕ) : C (k+1) = C k * ((k : ℚ)+1)*(2*k+1)^3/2 := by
  unfold C
  rw [Nat.mul_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ (16 : ℚ) k]
  push_cast
  have h : (0 : ℚ) < k.factorial := by positivity
  field_simp
  ring

set_option maxHeartbeats 1200000 in
lemma step (k n : ℕ) : term k (n+1) - term (k+1) n = G k n - G k (n+1) := by
  have hp : 0 < P k (n+1) := prod_pos fun i _ => by positivity
  have hd : D k (n+1) = D k n * ((n : ℚ)+2*k+3) / (n+1) := by
    rw [eq_div_iff (by positivity), mul_comm, ← leftP, rightP]
  unfold term G
  rw [coeff, rightP, hd, leftD,
    show n+1+1+k+1 = n+2+k+1 by omega,
    show n+1+(k+1)+1 = n+2+k+1 by omega,
    show n+1+2+k+1 = n+2+k+1+1 by omega,
    pow_succ (-1 : ℚ) (n+2+k+1)]
  unfold Q
  push_cast
  field_simp
  ring

set_option maxHeartbeats 1200000 in
lemma bound (k n : ℕ) : ((n : ℝ)+1)^2 ≤ (D k n : ℝ) := by
  unfold D
  push_cast
  calc
    _ ≤ ((n : ℝ)+1)^(2*k+2) := pow_le_pow_right₀ (by simp) (by omega)
    _ = ∏ _i ∈ range (2*k+2), ((n : ℝ)+1) := by simp
    _ ≤ _ := prod_le_prod (by intros; positivity) (by intros; simp)

set_option maxHeartbeats 1200000 in
lemma decay (k : ℕ) : Tendsto (fun n => (G k n : ℝ)) atTop (𝓝 0) := by
  let f (t : ℝ) := (C k : ℝ) * (((1 + (k+1/2 : ℝ)*t)^3 / 2) * t -
    3*(2*(k : ℝ)+1)^2*(1 + (k+1/2 : ℝ)*t)*t^3/8)
  have hi : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) := by
    apply Tendsto.inv_tendsto_atTop
    apply tendsto_atTop_add_const_right
    exact tendsto_natCast_atTop_atTop
  have hf : Continuous f := by unfold f; fun_prop
  have ht := ((hf.continuousAt (x := 0)).tendsto |>.comp hi).norm
  rw [show f 0 = 0 by simp [f], norm_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  change ‖(G k n : ℝ)‖ ≤ ‖f ((n : ℝ)+1)⁻¹‖
  have e : f ((n : ℝ)+1)⁻¹ =
      (C k : ℝ) * (Q (k+1) (n+2+k) : ℝ) / (((n : ℝ)+1)^2)^2 := by
    unfold f Q
    push_cast
    field_simp
    ring
  rw [e]
  unfold G
  push_cast
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  have hb := bound k n
  rw [Real.norm_of_nonneg (show 0 ≤ (D k n : ℝ) by exact le_trans (sq_nonneg _) hb),
    Real.norm_of_nonneg (show 0 ≤ (n : ℝ)+1 by positivity)]
  gcongr

set_option maxHeartbeats 1200000 in
lemma partialSum (k N : ℕ) (c : ℚ) :
    ((c + term k 0 + G k 0 : ℚ) : ℝ) + ∑ n ∈ range N, (term (k+1) n : ℝ) =
    ((c : ℝ) + ∑ n ∈ range (N+1), (term k n : ℝ)) + (G k N : ℝ) := by
  have h := sum_congr (s₁ := range N) rfl (fun n _ => step k n)
  rw [sum_sub_distrib, sum_range_sub'] at h
  rw [sum_range_succ']
  exact_mod_cast (show c + term k 0 + G k 0 + ∑ n ∈ range N, term (k+1) n =
    c + ((∑ n ∈ range N, term k (n+1)) + term k 0) + G k N by linear_combination -h)

end Bala

theorem OMA.solution : type_of% @OMA.S_oeis_a002162_c2.main := by
  intro k
  induction k with
  | zero =>
    refine ⟨0, fun _ => rfl, ?_⟩
    simpa using Bala.base
  | succ k ih =>
    obtain ⟨c, _, hc⟩ := ih
    refine ⟨c + term k 0 + Bala.G k 0, by simp, ?_⟩
    simp_rw [Bala.partialSum]
    simpa only [Function.comp_def, add_zero] using
      (hc.comp (tendsto_add_atTop_nat 1)).add (Bala.decay k)
