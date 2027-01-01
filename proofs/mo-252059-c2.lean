import OMAStatements.S_mo_252059_c2

open Real OMA.S_mo_252059_c2

private def angle (t : ℝ) : Prop :=
  IsAlgebraic ℚ (Complex.exp (t * Complex.I))

private lemma algI : IsAlgebraic ℚ Complex.I := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [Complex.I_sq]
  exact isAlgebraic_one.neg

private lemma angle_iff (t : ℝ) : angle t ↔ IsAlgebraic ℚ (sin t) := by
  let f := IsScalarTower.toAlgHom ℚ ℝ ℂ
  rw [← isAlgebraic_algHom_iff f f.injective]
  change angle t ↔ IsAlgebraic ℚ (↑(sin t) : ℂ)
  rw [Complex.ofReal_sin]
  unfold angle
  constructor
  · intro h
    rw [Complex.sin, neg_mul, Complex.exp_neg, div_eq_mul_inv]
    have h2 : IsAlgebraic ℚ (2 : ℂ) := by
      rw [← one_add_one_eq_two]
      exact isAlgebraic_one.add isAlgebraic_one
    exact ((h.inv.sub h).mul algI).mul h2.inv
  · intro h
    rw [Complex.exp_mul_I]
    refine IsAlgebraic.add ?_ (h.mul algI)
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Complex.cos_sq']
    exact isAlgebraic_one.sub (h.pow 2)

private lemma shrink {t : ℝ} (h : angle t) {n : ℕ} (hn : 0 < n) :
    angle (t / n) := by
  unfold angle
  apply IsAlgebraic.of_pow hn
  rw [← Complex.exp_nat_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    ← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)]
  exact h

private lemma lin {t u : ℝ} (ht : angle t) (hu : angle u) (a b : ℤ) :
    angle (a * t + b * u) := by
  unfold angle at *
  push_cast
  rw [add_mul, mul_assoc, mul_assoc (b : ℂ), Complex.exp_add,
    Complex.exp_int_mul, Complex.exp_int_mul]
  rw [← mem_algebraicClosure_iff] at ht hu ⊢
  exact mul_mem (zpow_mem ht _) (zpow_mem hu _)

private lemma ratio {t u : ℝ} (ht : angle t) (hu : angle u) (hne : u ≠ 0) :
    t / u ∈ X := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max |t| |u| / π)
  have hn' : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hp : 0 < n := by exact_mod_cast hn'
  rw [div_lt_iff₀ pi_pos, mul_comm (n : ℝ), max_lt_iff] at hn
  have small (v : ℝ) (hv : |v| < π * n) : v / n ∈ Set.Ioc (-π) π := by
    rw [abs_lt] at hv
    exact ⟨(lt_div_iff₀ hn').2 (by rw [neg_mul]; exact hv.1),
      ((div_lt_iff₀ hn').2 hv.2).le⟩
  exact ⟨_, _, shrink ht hp, shrink hu hp, small t hn.1, small u hn.2,
    div_ne_zero hne hn'.ne', (div_div_div_cancel_right₀ hn'.ne' t u).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_252059_c2.main := by
  constructor
  · ext r
    constructor
    · rintro ⟨t, u, ht, hu, bt, bu, hne, rfl⟩
      have half (v : ℝ) (hv : v ∈ Set.Ioc (-π) π) :
          arcsin (sin (v / 2)) = v / 2 :=
        arcsin_sin (by linarith [hv.1]) (by linarith [hv.2])
      have alg (v : ℝ) (hv : angle v) : IsAlgebraic ℚ (sin (v / 2)) := by
        apply (angle_iff _).mp
        simpa using shrink hv (n := 2) (by decide)
      refine ⟨_, _, alg t ht, alg u hu, sin_mem_Icc _, sin_mem_Icc _, ?_, ?_⟩
      · intro hz
        have he := half u bu
        rw [hz, arcsin_zero] at he
        exact hne (by linarith)
      · rw [half t bt, half u bu, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
    · rintro ⟨x, y, hx, hy, bx, by', hne, rfl⟩
      apply ratio
      · rwa [angle_iff, sin_arcsin' bx]
      · rwa [angle_iff, sin_arcsin' by']
      · intro hz
        exact hne (by rw [← sin_arcsin' by', hz, sin_zero])
  · rintro _ ⟨t, u, ht, hu, _, _, hne, rfl⟩ a b c d h
    have combine (m n : ℤ) :
        (m : ℝ) * (t / u) + n = (m * t + n * u) / u := by
      rw [add_div, mul_div_cancel_right₀ _ hne, mul_div_assoc]
    rw [combine c d] at h
    rw [combine a b, combine c d, div_div_div_cancel_right₀ hne]
    exact ratio (lin ht hu a b) (lin ht hu c d) (fun hz => h (by rw [hz, zero_div]))
