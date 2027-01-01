import OMAStatements.S_oeis_a101248_c2

open OMA.S_oeis_a101248_c2 Filter

private theorem lower (n : ℕ) (hn : 0 < n) : 2 ^ n ≤ count n := by
  classical
  let enc : (Fin n → Bool) → Fin n → Fin 10 := fun x i => if x i then 1 else 2
  have inj : Function.Injective enc := by
    intro x y h
    funext i
    have hi := congrFun h i
    simp only [enc] at hi
    cases hx : x i <;> cases hy : y i <;> simp_all
  have hc : ∀ x, contingent (List.ofFn (enc x)) := by
    intro x
    refine ⟨_, .relax (i := 3) (by decide) (.atom ?_ ?_), ⟨fun _ => true, rfl⟩,
      ⟨fun _ => false, rfl⟩⟩
    · intro h
      have := congrArg List.length h
      simp [hn.ne'] at this
    · intro d hd
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      simp only [enc]
      split <;> simp
  unfold count
  have h := Finset.card_le_card (s := Finset.univ.image enc)
    (t := Finset.univ.filter (fun w : Fin n → Fin 10 => contingent (List.ofFn w))) (by
      intro w hw
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc x⟩)
  simpa [Finset.card_image_of_injective _ inj] using h

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a101248_c2.main) := by
  rintro ⟨D, c, C, _, hC, h⟩
  obtain ⟨k, hk⟩ := exists_nat_gt D
  have small := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
    (show (1 : ℝ) < 2 by norm_num)).const_mul_left C
  obtain ⟨n, hn, bounds, hs⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (h.and (small.bound (show (0 : ℝ) < 1 / 2 by norm_num)))).exists
  change ‖C * (n : ℝ) ^ k‖ ≤ 1 / 2 * ‖(2 : ℝ) ^ n‖ at hs
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hs
  have contra : (2 : ℝ) ^ n ≤ 1 / 2 * 2 ^ n := calc
    _ ≤ (count n : ℝ) := by exact_mod_cast lower n hn
    _ ≤ C * (n : ℝ) ^ D := bounds.2
    _ ≤ C * (n : ℝ) ^ (k : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hk.le) hC.le
    _ ≤ _ := by rw [Real.rpow_natCast]; exact hs
  linarith [show (0 : ℝ) < 2 ^ n by positivity]
