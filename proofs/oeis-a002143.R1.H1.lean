import OMAReductions.R_oeis_a002143_R1

open Real in
theorem OMA.solution : OMA.R_oeis_a002143_R1.H1 := by
  intro p _ hp3 h8
  obtain ⟨m, hm⟩ : ∃ m, p = m + m + 1 := ⟨p / 2, by omega⟩
  let f (a : ZMod p) := cot (π * a.val / p)
  have hf (n : ℕ) : f n = cot (π * n / p) := by
    simp only [f, ZMod.val_natCast]
    refine Function.Periodic.map_mod_nat (f := fun n : ℕ => cot (π * n / p)) (fun x => ?_) n
    simp only [Nat.cast_add, mul_add, add_div, mul_div_cancel_right₀ π (NeZero.ne (p : ℝ)), ← tan_inv_eq_cot,
      tan_add_pi]
  have A (F : ZMod p → ℝ) : ∑ a, F a = ∑ k ∈ Finset.range p, F k :=
    Finset.sum_nbij' ZMod.val Nat.cast (by simp [ZMod.val_lt]) (by simp) (by simp)
      (by simp +contextual [Nat.mod_eq_of_lt]) (by simp)
  let χ (a : ZMod p) : ℝ := quadraticChar (ZMod p) a
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have S (g : ZMod p → ℝ) : ∑ a, g (a ^ 2) = ∑ x, (χ x + 1) * g x := by
    rw [← Finset.sum_fiberwise' Finset.univ (· ^ 2) g]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    simpa [χ] using congrArg (Int.cast (R := ℝ)) (quadraticChar_card_sqrts hc x)
  have h2 (x : ZMod p) : χ (2 * x) = -χ x := by
    simp only [χ, map_mul, quadraticChar_two hc, ZMod.card, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [h8, show p % 2 = 1 by omega]
  have h2ne : (2 : ZMod p) ≠ 0 := fun h => by simpa [χ, h] using h2 1
  have T (n : ℕ) : 1 / sin (2 * π * n / p) = f n - f (2 * n : ℕ) := by
    rw [mul_assoc, mul_div_assoc, hf, hf, Nat.cast_mul, Nat.cast_two, mul_left_comm, mul_div_assoc 2,
      cot_eq_cos_div_sin, cot_eq_cos_div_sin, sin_two_mul, cos_two_mul]
    by_cases h : sin (π * n / p) = 0
    · simp [h]
    by_cases h' : cos (π * n / p) = 0
    · simp [h']
    field_simp
    ring
  let G (a : ZMod p) := f (a ^ 2) - f (2 * a ^ 2)
  have E : ∑ a, G a = 2 * ∑ k ∈ Finset.range m, G (1 + k : ℕ) := by
    rw [A, congrArg Finset.range hm, Finset.sum_range_succ', Finset.sum_range_add, two_mul,
      show G (0 : ℕ) = 0 by simp [G], add_zero]
    congr 1
    · simp only [add_comm]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp at hk
    rw [show G (1 + k : ℕ) = G (-(1 + k : ℕ)) by simp only [G, neg_sq]]
    congr 1
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add, show m + (m - 1 - k) + 1 + (1 + k) = p by omega, ZMod.natCast_self]
  have h1 : ∑ x, (χ x + 1) * f (2 * x) = ∑ x, (1 - χ x) * f x := by
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ 2 h2ne) fun x => (1 - χ x) * f x]
    simp [h2, add_comm]
  have R : ∑ k ∈ Finset.Icc 1 (p - 1), (legendreSym p k : ℝ) * cot (π * k / p) = ∑ x, χ x * f x := by
    rw [A, Finset.sum_range_eq_add_Ico _ (by omega)]
    simp [χ, hf, legendreSym]
    rfl
  have L : ∑ a, G a = 2 * ∑ x, χ x * f x := by
    rw [Finset.sum_sub_distrib, S f, S fun x => f (2 * x), h1, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [R, show (p - 1) / 2 = m by omega, show Finset.Icc 1 m = Finset.Ico 1 (m + 1) from rfl,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans (mul_left_cancel₀ two_ne_zero (E.symm.trans L))
  simp only [G]
  exact_mod_cast T ((1 + k) ^ 2)
