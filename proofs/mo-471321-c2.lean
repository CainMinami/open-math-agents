import OMAStatements.S_mo_471321_c2

open Finset OMA.S_mo_471321_c2

private theorem digit_iff (a : ℤ) (m : ℕ) : a ∈ digits m ↔ a.natAbs ^ 2 ≤ m := by
  rw [digits, mem_Icc, pow_two, ← Nat.le_sqrt]
  omega

private theorem orthogonal {N e m : ℕ} (he : e < N) (hm : m < N) :
    (∑ k ∈ range N, ((root N ^ m)⁻¹ * root N ^ e) ^ k) =
      if e = m then (N : ℂ) else 0 := by
  have hn : N ≠ 0 := by omega
  have hw : IsPrimitiveRoot (root N) N := Complex.isPrimitiveRoot_exp N hn
  have hu : root N ^ m ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  split_ifs with h
  · subst e
    simp [hu]
  · have hne : (root N ^ m)⁻¹ * root N ^ e ≠ 1 := by
      intro ha
      apply h
      apply hw.pow_inj he hm
      calc
        _ = root N ^ m * ((root N ^ m)⁻¹ * root N ^ e) := by rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
        _ = _ := by rw [ha, mul_one]
    refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hne)
    rw [geom_sum_mul, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm m N,
      mul_comm e N, pow_mul, pow_mul, hw.pow_eq_one]
    simp

private theorem factor {n : ℕ} (v : Fin n → ℤ) (y : Fin n → ℝ) (w z : ℂ) (k : ℕ) :
    (∏ i, (w ^ ((v i).natAbs ^ 2)) ^ k *
      Complex.exp (z * ((v i : ℂ) * (y i : ℂ)))) =
    (w ^ energy v) ^ k * Complex.exp (z * (projection y v : ℂ)) := by
  rw [prod_mul_distrib, prod_pow, prod_pow_eq_pow_sum, ← Complex.exp_sum]
  simp only [energy, projection, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast, mul_sum]

private theorem evaluate {n : ℕ} (m : ℕ) (y : Fin n → ℝ) (z : ℂ) :
    spectrum m y z = (period n m : ℂ) *
      ∑ v ∈ sphere n m, Complex.exp (z * (projection y v : ℂ)) := by
  unfold OMA.S_mo_471321_c2.spectrum
  dsimp only
  simp_rw [prod_univ_sum, factor, mul_sum]
  rw [sum_comm, sphere, sum_filter]
  refine sum_congr rfl fun v hv => ?_
  have he : energy v ≤ n * m := by
    calc
      _ ≤ ∑ _i : Fin n, m := sum_le_sum fun i _ =>
        (digit_iff _ _).mp (Fintype.mem_piFinset.mp hv i)
      _ = _ := by simp
  simp_rw [← mul_assoc, ← mul_pow, ← sum_mul]
  rw [orthogonal (N := period n m) (e := energy v) (m := m) (by unfold period; omega) (by unfold period; omega)]
  split <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_471321_c2.main := by
  intro n m y hex
  have hs : ∀ v : Fin n → ℤ, v ∈ sphere n m ↔ energy v = m := by
    intro v
    rw [sphere, mem_filter, and_iff_right_of_imp]
    intro h
    apply Fintype.mem_piFinset.mpr
    intro i
    rw [digit_iff, ← h]
    exact single_le_sum (f := fun j => (v j).natAbs ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ i)
  obtain ⟨v, hv⟩ := hex
  have hc := card_pos.mpr (show (sphere n m).Nonempty from ⟨v, (hs v).mpr hv⟩)
  have hp : (period n m : ℂ) ≠ 0 := by exact_mod_cast (show period n m ≠ 0 by unfold period; omega)
  have hz : spectrum m y 0 = (period n m : ℂ) * (sphere n m).card := by
    rw [evaluate]
    simp
  refine ⟨hs, ?_, fun z => ?_⟩
  · rw [hz]
    exact mul_ne_zero hp (by exact_mod_cast hc.ne')
  · rw [hz, evaluate, mul_div_mul_left _ _ hp]
