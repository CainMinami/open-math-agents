import OMAStatements.S_mo_247123_c2
open OMA.S_mo_247123_c2 Polynomial

private theorem binSeries (a u : ℝ) (hu : 0 < u) (h : u < 1) :
    HasSum (fun n : ℕ => Ring.multichoose a n * u^n) (1 / (1-u)^a) := by
  have hm : u ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [Metric.mem_eball, edist_eq_enorm_sub, Real.enorm_eq_ofReal_abs,
      abs_of_pos hu] using h
  simpa only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    Ring.multichoose_eq] using (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum_sub hm

private theorem coeffPos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < Ring.multichoose a n := by
  have hp : 0 < (ascPochhammer ℕ n).smeval a := by
    induction n with
    | zero => simp [smeval_one]
    | succ n ih =>
      rw [ascPochhammer_succ_right, smeval_mul, smeval_add, smeval_X,
        ← C_eq_natCast, smeval_C]
      simp only [pow_one, pow_zero, nsmul_eq_mul, mul_one]
      positivity
  rw [← Ring.factorial_nsmul_multichoose_eq_ascPochhammer, nsmul_eq_mul] at hp
  exact pos_of_mul_pos_right hp (by positivity)

private theorem jackPos {a u v : ℝ} (ha : 0 < a) (hu : 0 < u) (hv : 0 < v)
    (k d : ℕ) : 0 < jack a k d u v := by
  apply mul_pos (by positivity : 0 < (u*v)^k)
  apply Finset.sum_pos
  · intro i _
    exact mul_pos (mul_pos (coeffPos (inv_pos.mpr ha) _) (pow_pos hu _))
      (mul_pos (coeffPos (inv_pos.mpr ha) _) (pow_pos hv _))
  · exact ⟨(d,0), by simp⟩

private theorem convolution {f g : ℕ → ℝ} {u v : ℝ}
    (A : HasSum f u) (B : HasSum g v) :
    HasSum (fun n => ∑ i ∈ Finset.HasAntidiagonal.antidiagonal n, f i.1 * g i.2) (u*v) := by
  have M := summable_mul_of_summable_norm A.summable.norm B.summable.norm
  rw [← A.tsum_eq, ← B.tsum_eq,
    A.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal B.summable M]
  exact (summable_sum_mul_antidiagonal_of_summable_mul (f := f) (g := g) M).hasSum

private theorem prodSeries {f g : ℕ → ℝ} {u v : ℝ}
    (A : HasSum f u) (B : HasSum g v) (c : ℝ) :
    HasSum (fun p : ℕ × ℕ => f p.1 * g p.2 * c) (u*v*c) :=
  (A.mul B (summable_mul_of_summable_norm (f := f) (g := g)
    A.summable.norm B.summable.norm)).mul_right c

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_247123_c2.main := by
  intro a t x z y w ha ht hx hz hy hw hg h₁ h₂
  constructor
  · have A := binSeries a⁻¹ _ (by positivity) h₁
    have B := binSeries a⁻¹ _ (by positivity) h₂
    have C := convolution A B
    have G := hasSum_geometric_of_lt_one (by positivity) hg
    have H := prodSeries G C
      (jack a⁻¹ 0 2 y w)
    apply HasSum.congr_fun H
    intro p
    have scale : jack a 0 p.2 (x*(t*(y*w))) (z*(t*(y*w))) =
        (t*(y*w))^p.2 * jack a 0 p.2 x z := by
      simp only [jack, pow_zero, one_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have e : i.1 + i.2 = p.2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
      rw [← e, pow_add, mul_pow x, mul_pow z]
      ring
    simp only [jack, pow_zero, one_mul] at scale ⊢
    rw [scale]
    simp only [mul_pow, pow_add]
    ring
  · intro k d
    exact mul_pos (mul_pos (pow_pos ht _) (jackPos ha hx hz k d))
      (jackPos (inv_pos.mpr ha) hy hw _ _)
