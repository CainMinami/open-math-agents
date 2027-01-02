import OMAStatements.S_mo_440864_c2

open Real OMA.S_mo_440864_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_440864_c2.main) := by
  intro h
  let u : (Fin 16 → ℝ) → ℝ := fun x => exp ((1 / 4 : ℝ) * ∑ i : Fin 16, x i)
  have hu_smooth : ContDiff ℝ 2 u := by
    refine contDiff_exp.comp (contDiff_const.mul ?_)
    exact ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i
  have hu_bound : ∀ x : Fin 16 → ℝ, u x ≤ 1 * exp ((1 / 4 : ℝ) * ∑ i : Fin 16, |x i|) := by
    intro x
    rw [one_mul]
    apply exp_le_exp.mpr
    gcongr with i
    exact le_abs_self (x i)
  have hu_pde : ∀ x : Fin 16 → ℝ, -laplacian u x + u x ≤ 0 := by
    intro x
    have hline (i : Fin 16) :
        (fun t : ℝ => u (x + Pi.single i t)) =
          fun t : ℝ => u x * exp ((1 / 4 : ℝ) * t) := by
      funext t
      simp only [u]
      have hsum : (∑ j : Fin 16, (x + (Pi.single i t : Fin 16 → ℝ)) j) = (∑ j : Fin 16, x j) + t := by
        simp [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply]
      rw [hsum, mul_add, exp_add]
    have hd1 (c : ℝ) : deriv (fun t : ℝ => c * exp ((1 / 4 : ℝ) * t)) =
        fun t : ℝ => (c * (1 / 4)) * exp ((1 / 4 : ℝ) * t) := by
      funext t
      have hda : HasDerivAt (fun t : ℝ => c * exp ((1 / 4 : ℝ) * t))
          (c * (exp ((1 / 4 : ℝ) * t) * (1 / 4))) t := by
        have h1 : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * t) (1 / 4 : ℝ) t := by
          simpa using (hasDerivAt_id t).const_mul (1 / 4 : ℝ)
        exact (h1.exp).const_mul c
      rw [hda.deriv]
      ring
    have hlap : laplacian u x = u x := by
      simp only [laplacian]
      have hterm (i : Fin 16) :
          deriv (deriv (fun t : ℝ => u (x + Pi.single i t))) 0 = u x * (1 / 16 : ℝ) := by
        rw [hline i, hd1 (u x), hd1 (u x * (1 / 4))]
        simp
        ring
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hlap]
    linarith
  have hsqrt : (1 / 4 : ℝ) ≤ sqrt (1 - 3 / 4) / 2 := by
    have : sqrt (1 - 3 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 - 3 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [this]
    norm_num
  have key := h 16 (by decide) (3 / 4) (1 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
    hsqrt one_pos u hu_smooth hu_bound hu_pde 0
  have h0 : u 0 = 1 := by simp [u]
  linarith
