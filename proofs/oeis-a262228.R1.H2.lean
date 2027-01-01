import OMAReductions.R_oeis_a262228_R1

-- Credit: @ordinarybob
-- Shorter proof by @sashaMSU. Two corrections suffice:
-- add the log of the prefix product for the upper estimate, and
-- subtract an affine function of the index to obtain monotonicity.

open Real Filter Topology Finset

theorem OMA.solution : OMA.R_oeis_a262228_R1.H2 := by
  intro C x g hx hg recu poly prod
  let y (n : ℕ) := log (x n)
  have xp (n) : 0 < x n := by linarith [hx n]
  have yp (n) : 0 ≤ y n := log_nonneg (hx n)
  have eqn (n) : y (n+1) = y n + log (x n + g n + 1) - log (g n) := by
    have := xp n
    have := hg n
    unfold y
    rw [recu, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  let K := 2 * ((C : ℝ) + 1)
  have kp : 0 < K := by unfold K; positivity
  let B := C * log K + 1
  have lg (n) : log (g n) ≤ y n / 2 + B := by
    have hn := yp n
    have h := log_le_log (hg n) (poly n)
    rw [log_pow] at h
    have l := log_le_sub_one_of_pos (show 0 < (y n + 2) / K by positivity)
    rw [log_div (by positivity) kp.ne'] at l
    have d : (C : ℝ) * ((y n + 2) / K) ≤ (y n + 2) / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ kp (by norm_num)]
      unfold K
      nlinarith
    change log (g n) ≤ (C : ℝ) * log (y n + 2) at h
    unfold B
    linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) C)]
  have gbound (n) : g n ≤ exp B * x n := by
    apply (log_le_log_iff (hg n) (mul_pos (exp_pos _) (xp n))).mp
    rw [log_mul (exp_pos _).ne' (xp n).ne', log_exp]
    change log (g n) ≤ B + y n
    linarith [lg n, yp n]
  let D := log (exp B + 2)
  have dp : 0 ≤ D := log_nonneg (by linarith [exp_pos B])
  have upper (n) : log (x n + g n + 1) ≤ D + y n := by
    have := xp n
    have := hg n
    unfold D y
    rw [← log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) (by linarith [gbound n, hx n])
  have lower (n) : y n ≤ log (x n + g n + 1) :=
    log_le_log (xp n) (by linarith [hg n])
  -- The product condition makes the extra term nonnegative.
  let s (n : ℕ) := log (∏ j ∈ range n, g j)
  have sp (n) : 0 ≤ s n := by
    cases n with
    | zero => simp [s]
    | succ k => exact log_nonneg (prod k)
  let U := y 0 + D
  have up : 0 ≤ U := add_nonneg (yp 0) dp
  have bound (n : ℕ) : y n + s n + D ≤ U * 2^n := by
    induction n with
    | zero => simp [s, U]
    | succ n ih =>
      have hs : s (n+1) = s n + log (g n) := by
        unfold s
        rw [prod_range_succ, log_mul (prod_pos (fun i _ => hg i)).ne' (hg n).ne']
      rw [hs, eqn, pow_succ]
      linarith [sp n, upper n]
  let A := (C : ℝ) * log (U + 2)
  have ap : 0 ≤ A := mul_nonneg (by positivity) (log_nonneg (by linarith))
  have aff (n : ℕ) : log (g n) ≤ A + C * (n : ℝ) := by
    have h := log_le_log (hg n) (poly n)
    rw [log_pow] at h
    have h' : y n + 2 ≤ (U + 2) * 2^n := by
      linarith [bound n, sp n, one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := n)]
    have l := log_le_log (by linarith [yp n] : 0 < y n + 2) h'
    rw [log_mul (by positivity) (by positivity), log_pow] at l
    refine h.trans ?_
    unfold A
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply l.trans
    have ht : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    gcongr
    exact mul_le_of_le_one_right (by positivity) ht
  let f (n : ℕ) := (y n - (A + C * ((n : ℝ) + 1))) / 2^n
  have mono : Monotone f := by
    apply monotone_nat_of_le_succ
    intro n
    unfold f
    rw [pow_succ, Nat.cast_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← mul_assoc, mul_right_comm _ ((2:ℝ)^n)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [eqn n, lower n, aff n]
  have bd : BddAbove (Set.range f) := by
    refine ⟨U, ?_⟩
    rintro _ ⟨n, rfl⟩
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr
    linarith [bound n, sp n, show 0 ≤ (C : ℝ) * ((n:ℝ)+1) by positivity]
  have lim := tendsto_atTop_ciSup mono bd
  refine ⟨⨆ i, f i, ?_, ?_⟩
  · -- The log increments are first uniformly positive, then larger than C + 1.
    let δ := log (1 + (exp B)⁻¹)
    have δp : 0 < δ := log_pos (by have := exp_pos B; exact lt_add_of_pos_right _ (by positivity))
    have drift (n) : n * δ ≤ y n := by
      induction n with
      | zero => simpa using yp 0
      | succ n ih =>
        have h : (exp B)⁻¹ * g n ≤ x n :=
          (inv_mul_le_iff₀ (exp_pos B)).mpr (gbound n)
        have gp := hg n
        have h' := log_le_log (show 0 < (1 + (exp B)⁻¹) * g n by positivity)
          (show (1 + (exp B)⁻¹) * g n ≤ x n + g n + 1 by linarith)
        rw [log_mul (by positivity) gp.ne'] at h'
        rw [Nat.cast_succ, eqn]
        unfold δ at *
        linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (B + C + 1) / δ)
    have hN' := (div_lt_iff₀ δp).mp hN
    have fast (m : ℕ) : ((m:ℝ) * (C + 1)) ≤ y (N + m) := by
      induction m with
      | zero => simpa using yp N
      | succ m ih =>
        have h := drift (N+m)
        rw [Nat.cast_add] at h
        rw [← Nat.add_assoc, Nat.cast_succ]
        linarith [eqn (N+m), lower (N+m), lg (N+m), show 0 ≤ (m:ℝ) * δ by positivity]
    obtain ⟨m, hm⟩ := exists_nat_gt (A + C * ((N:ℝ) + 1))
    apply lt_of_lt_of_le _ (mono.ge_of_tendsto lim (N+m))
    unfold f
    apply div_pos _ (by positivity)
    rw [Nat.cast_add]
    linarith [fast m]
  · have small (k : ℕ) := tendsto_pow_const_div_const_pow_of_one_lt k
      (show (1:ℝ) < 2 by norm_num)
    have err : Tendsto (fun n : ℕ => (A + C + D + (C:ℝ) * n) / 2^n) atTop (𝓝 0) := by
      simpa only [pow_zero, pow_one, ← add_div, ← mul_div_assoc, mul_zero, mul_one, add_zero]
        using ((small 0).const_mul (A + C + D)).add ((small 1).const_mul (C:ℝ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le lim
      (show Tendsto (fun n => f n + (A + C + D + (C:ℝ) * n) / 2^n) atTop (𝓝 (⨆ i, f i))
        from by simpa only [add_zero] using lim.add err)
    · intro n
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h : y n ≤ log (x n + g n) := log_le_log (xp n) (by linarith [hg n])
      exact le_trans (sub_le_self _ (by positivity)) h
    · intro n
      change _ ≤ f n + _
      unfold f
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h := log_le_log (add_pos (xp n) (hg n)) (le_add_of_nonneg_right zero_le_one)
      linarith [upper n]
