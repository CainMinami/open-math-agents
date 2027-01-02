import OMAStatements.S_oeis_a172505_c2

open OMA.S_oeis_a172505_c2

private def value (n : ℕ) : ℚ :=
  (C n : ℚ) * (1 - ((10 : ℚ) ^ L n)⁻¹)⁻¹

private theorem expansion (n : ℕ) (hn : 1 ≤ n) : whole n (value n) := by
  have hc : C n ≠ 0 := by
    cases n with
    | zero => omega
    | succ m => rw [C]; omega
  have hl : L n ≠ 0 := by
    simpa [L] using (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr hc
  have h : 1 < (10 : ℝ) ^ L n := one_lt_pow₀ (by norm_num) hl
  simpa [whole, value, div_eq_mul_inv, inv_pow] using
    (hasSum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ h)).mul_left (C n : ℝ)

private theorem shift (n : ℕ) (y : ℚ) :
    fractional n y ↔ whole n (y + C n) := by
  simpa [fractional, whole] using
    (hasSum_nat_add_iff (f := fun i => (C n : ℝ) / (10 ^ L n) ^ i) (g := (y : ℝ)) 1)

private theorem uniqueWhole {n : ℕ} {x y : ℚ} (hx : whole n x) (hy : whole n y) :
    x = y := Rat.cast_injective (α := ℝ) (HasSum.unique hx hy)

theorem OMA.solution : type_of% @OMA.S_oeis_a172505_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hx := expansion n hn
    refine ⟨(value n, value n - C n), ⟨hx, (shift _ _).mpr ?_⟩, ?_⟩
    · simpa using hx
    · rintro ⟨x, y⟩ ⟨hu, hv⟩
      exact Prod.ext (uniqueWhole hu hx)
        (eq_sub_iff_add_eq.mpr (uniqueWhole ((shift n y).mp hv) hx))
  · intro n _ x y hx hy
    rw [uniqueWhole hx ((shift n y).mp hy), Rat.add_natCast_den]
  all_goals
    refine ⟨_, expansion _ (by decide), ?_⟩
    decide +kernel
