import OMAReductions.R_Buchi_buchi_problem_M5_R1_H2_R1
import Mathlib

-- Proof of step Buchi.buchi_problem_M5.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `Buchi.buchi_problem_M5.R1.H2.R1.H1`

With `f t = √((x + t) ^ 2 - D)`, four applications of the mean value theorem equate the fourth
forward difference `y4 - 4 * y3 + 6 * y2 - 4 * y1 + y0` to
`-3 * D * (4 * (x + t) ^ 2 + D) / f t ^ 7` for some `t ∈ (0, 4)`. This is a negative integer,
hence at most `-1`, and so `y0 ^ 7 ≤ f t ^ 7 ≤ 15 * (x + 4) ^ 4`.
-/

private lemma buchi_mvt {f f' : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) :
    ∃ c, a < c ∧ c < a + 1 ∧ f (a + 1) - f a = f' c := by
  have hd' : ∀ t, a ≤ t → HasDerivAt f (f' t) t := fun t ht => hd t (ha.trans ht)
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope f f' (lt_add_one a)
    (HasDerivAt.continuousOn fun t ht => hd' t ht.1) fun t ht => hd' t ht.1.le
  exact ⟨c, hc.1, hc.2, by simp [h]⟩

private lemma buchi_delta {g g' : ℝ → ℝ} (hd : ∀ t, 0 ≤ t → HasDerivAt g (g' t) t)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => g (s + 1) - g s) (g' (t + 1) - g' t) t :=
  ((hd _ (by linarith)).comp_add_const t 1).sub (hd t ht)

theorem OMA.solution : OMA.R_Buchi_buchi_problem_M5_R1_H2_R1.H1 := by
  intro x D y0 y1 y2 y3 y4 hx hD hy0 hy1 hy2 hy3 hy4 h0 h1 h2 h3 h4
  rcases eq_or_lt_of_le hy0 with rfl | hy0_pos
  · simp; positivity
  have hxr : (0:ℝ) < x := by exact_mod_cast hx
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  have h0r : (0:ℝ) < x ^ 2 - D := by exact_mod_cast h0 ▸ pow_pos hy0_pos 2
  have hsq : ∀ t : ℝ, 0 ≤ t → 0 < (x + t) ^ 2 - (D:ℝ) := fun t ht => by nlinarith
  let f : ℝ → ℝ := fun t => Real.sqrt ((x + t) ^ 2 - D)
  have hf : ∀ t, 0 ≤ t → 0 < f t := fun t ht => Real.sqrt_pos.mpr (hsq t ht)
  have hf2 : ∀ t, 0 ≤ t → f t ^ 2 = (x + t) ^ 2 - D := fun t ht => Real.sq_sqrt (hsq t ht).le
  have hu : ∀ t : ℝ, HasDerivAt (fun s => (x:ℝ) + s) 1 t :=
    fun t => (hasDerivAt_id t).const_add _
  have hd0 : ∀ t, 0 ≤ t → HasDerivAt f ((x + t) / f t ^ 1) t := fun t ht => by
    refine ((((hu t).fun_pow 2).sub_const _).sqrt (hsq t ht).ne').congr_deriv ?_
    simp [f, mul_div_mul_left]
  have hq : ∀ (a : ℝ → ℝ) (a' t : ℝ) (n : ℕ), 0 ≤ t → HasDerivAt a a' t →
      HasDerivAt (fun s => a s / f s ^ (n + 1))
        ((a' * f t ^ 2 - (n + 1) * a t * (x + t)) / f t ^ (n + 3)) t := by
    intro a a' t n ht ha
    have := (hf t ht).ne'
    refine (ha.fun_div ((hd0 t ht).fun_pow (n + 1)) (pow_ne_zero _ this)).congr_deriv ?_
    simp
    field_simp
    ring
  have hd1 : ∀ t, 0 ≤ t → HasDerivAt (fun s => (x + s) / f s ^ 1) (-D / f t ^ 3) t :=
    fun t ht => (hq _ _ t 0 ht (hu t)).congr_deriv (by rw [hf2 t ht]; norm_num; ring)
  have hd2 : ∀ t, 0 ≤ t → HasDerivAt (fun s => -D / f s ^ 3) (3 * D * (x + t) / f t ^ 5) t :=
    fun t ht => (hq _ _ t 2 ht (hasDerivAt_const t _)).congr_deriv (by norm_num)
  have hd3 : ∀ t, 0 ≤ t → HasDerivAt (fun s => 3 * D * (x + s) / f s ^ 5)
      (-3 * D * (4 * (x + t) ^ 2 + D) / f t ^ 7) t :=
    fun t ht => (hq _ _ t 4 ht ((hu t).const_mul _)).congr_deriv
      (by rw [hf2 t ht]; norm_num; ring)
  obtain ⟨t1, a1, b1, e1⟩ := buchi_mvt le_rfl (buchi_delta (buchi_delta (buchi_delta hd0)))
  obtain ⟨t2, a2, b2, e2⟩ := buchi_mvt a1.le (buchi_delta (buchi_delta hd1))
  obtain ⟨t3, a3, b3, e3⟩ := buchi_mvt (a1.trans a2).le (buchi_delta hd2)
  obtain ⟨t, a4, b4, e4⟩ := buchi_mvt ((a1.trans a2).trans a3).le hd3
  have ht : 0 < t := by linarith
  have hk : ∀ (k : ℝ) (y : ℤ), 0 ≤ y → (y:ℝ) ^ 2 = (x + k) ^ 2 - D → f k = y :=
    fun k y hy h => by
    simp only [f, ← h]; exact Real.sqrt_sq (by exact_mod_cast hy)
  have k0 := hk 0 y0 hy0 (by simpa using mod_cast h0)
  set z : ℤ := y4 - 4 * y3 + 6 * y2 - 4 * y1 + y0
  have hz_eq : (z:ℝ) = -3 * D * (4 * (x + t) ^ 2 + D) / f t ^ 7 := by
    have : f (0+1+1+1+1) - 4 * f (0+1+1+1) + 6 * f (0+1+1) - 4 * f (0+1) + f 0
        = -3 * D * (4 * (x + t) ^ 2 + D) / f t ^ 7 := by linarith
    norm_num only at this
    rw [k0, hk 1 y1 hy1 (mod_cast h1), hk 2 y2 hy2 (mod_cast h2),
      hk 3 y3 hy3 (mod_cast h3), hk 4 y4 hy4 (mod_cast h4)] at this
    exact_mod_cast this
  have hp := pow_pos (hf t ht.le) 7
  have hneg : (z:ℝ) < 0 := hz_eq ▸ div_neg_of_neg_of_pos (by nlinarith) hp
  have : (z:ℝ) ≤ -1 := by
    exact_mod_cast Int.le_sub_one_of_lt (show z < 0 by exact_mod_cast hneg)
  rw [hz_eq, div_le_iff₀ hp] at this
  have hy : (y0:ℝ) ≤ f t := k0 ▸ Real.sqrt_le_sqrt (by nlinarith)
  have h7 := pow_le_pow_left₀ (by exact_mod_cast hy0) hy 7
  have hD' : (D:ℝ) ≤ (x + 4) ^ 2 := by nlinarith
  have hu' : (x + t) ^ 2 ≤ ((x:ℝ) + 4) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have := mul_le_mul hD' (show 4 * (x + t) ^ 2 + D ≤ 5 * ((x:ℝ) + 4) ^ 2 by linarith)
    (by positivity) (by positivity)
  exact_mod_cast (show (y0:ℝ) ^ 7 ≤ 15 * (x + 4) ^ 4 by linarith)
