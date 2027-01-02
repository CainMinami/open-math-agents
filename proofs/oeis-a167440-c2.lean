import OMAStatements.S_oeis_a167440_c2

open OMA.S_oeis_a167440_c2 Filter Topology PowerSeries

private noncomputable def regular (x t : ℝ) : ℝ :=
  (t+1)*(t+2)*(4/3*(t+3)*(t+4)*x^5 - 20/3*(t+3)*x^3 + 5*x)

private theorem convergence (n : ℕ) :
    Tendsto (sample (n+1)) (𝓝[≠] (0 : ℝ)) (𝓝 (regular (2^n) 0)) := by
  have h : Continuous (regular (2^n)) := by unfold regular; fun_prop
  refine (h.continuousAt.continuousWithinAt (s := {0}ᶜ)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  simp only [sample, Nat.add_sub_cancel, regular, gegenbauer]
  apply (eq_div_iff ht).2
  norm_num
  ring

private theorem formula (n : ℕ) (hn : 1 ≤ n) :
    a n = 2 ^ n * (5 - 5 * 4 ^ n + 16 ^ n) := by
  cases n with
  | zero => omega
  | succ m =>
    unfold a
    rw [(convergence m).limUnder_eq]
    unfold regular
    simp only [pow_succ]
    rw [show (4 : ℝ) = 2^2 by norm_num, show (16 : ℝ) = 2^4 by norm_num]
    simp only [← pow_mul]
    ring

private theorem modes (n : ℕ) (hn : 1 ≤ n) :
    a n = 5 * 2^n - 5 * 8^n + 32^n := by
  rw [formula n hn, show (8 : ℝ) = 2*4 by norm_num,
    show (32 : ℝ) = 2*16 by norm_num, mul_pow, mul_pow]
  ring

private noncomputable def geo (r : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => r^n

private theorem geom (r : ℝ) : geo r * (C r * X - 1) = -1 := by
  rw [mul_sub, ← mul_assoc, mul_one]
  ext n
  cases n with
  | zero => simp [geo]
  | succ n => simp [coeff_succ_mul_X, coeff_mul_C, geo, pow_succ]

theorem OMA.solution : type_of% @OMA.S_oeis_a167440_c2.main := by
  refine ⟨?_, formula, ?_, ?_⟩
  · rintro (_ | n) hn
    · omega
    unfold a
    rw [(convergence n).limUnder_eq]
    exact convergence n
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 4 m]
    simp only [show m+4-1 = m+3 by omega, show m+4-2 = m+2 by omega,
      show m+4-3 = m+1 by omega]
    rw [modes _ (by omega), modes _ (by omega), modes _ (by omega), modes _ (by omega)]
    simp only [pow_add]
    ring
  · have e : PowerSeries.mk (fun n => if n = 0 then 0 else a n) =
        5 * geo 2 - 5 * geo 8 + geo 32 - 1 := by
      ext n
      cases n with
      | zero => norm_num [geo]
      | succ n => simp [← show C (5 : ℝ) = (5 : PowerSeries ℝ) from map_ofNat C 5, coeff_C_mul, geo, modes (n+1) (by omega)]
    rw [e]
    have h₂ := geom 2
    have h₈ := geom 8
    have h₃ := geom 32
    simp only [map_ofNat] at h₂ h₈ h₃
    linear_combination
      5 * (8*X-1) * (32*X-1) * h₂ -
      5 * (2*X-1) * (32*X-1) * h₈ +
      (2*X-1) * (8*X-1) * h₃
