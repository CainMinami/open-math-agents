import OMAStatements.S_mo_71856_c2

private theorem zsix : riemannZeta 6 = (Real.pi : ℂ)^6 / 945 := by
  have h := sum_bernoulli' 7
  norm_num [Finset.sum_range_succ, Nat.choose, bernoulli'_eq_zero_of_odd
    (by decide : Odd 5) (by decide)] at h
  have hb : bernoulli 6 = 1 / 42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 6 ≠ 1)]
    linarith
  have hz := riemannZeta_two_mul_nat (by decide : 3 ≠ 0)
  norm_num [hb, Nat.factorial] at hz
  rw [hz]
  ring

private theorem ep (n : ℕ) (hn : 1 < n) :
    HasProd (fun p : Nat.Primes ↦ (1 - ((p : ℂ)^n)⁻¹)⁻¹) (riemannZeta n) := by
  simpa only [Complex.cpow_neg, Complex.cpow_natCast] using
    (riemannZeta_eulerProduct_hasProd (s := n) (by simpa using hn))

private theorem localFactor (p : Nat.Primes) :
    (1 - ((p : ℂ)^2)⁻¹)⁻¹ * (1 - ((p : ℂ)^3)⁻¹)⁻¹ /
      (1 - ((p : ℂ)^6)⁻¹)⁻¹ = 1 - 1 / ((p : ℂ) - (p : ℂ)^2) := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast p.property.one_lt
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hpow (n : ℕ) (h : n ≠ 0) : (p : ℂ)^n - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (one_lt_pow₀ hp h).ne'
  have h1 : (1 : ℂ) - (p : ℂ) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast hp.ne)
  have h2 := hpow 2 (by decide)
  have h3 := hpow 3 (by decide)
  have h6 := hpow 6 (by decide)
  simp only [← one_div, one_sub_div (pow_ne_zero _ hn)]
  field_simp [h1]
  <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_71856_c2.main := by
  intro f
  have h2 := ep 2 (by decide)
  have h3 := ep 3 (by decide)
  have h6 := ep 6 (by decide)
  norm_num at h2 h3 h6
  have n2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have n3 : riemannZeta 3 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have n6 : riemannZeta 6 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have H : HasProd f (riemannZeta 2 * riemannZeta 3 / riemannZeta 6) := by
    have H' := (h2.mul h3).div₀ h6 n6
    simp_rw [localFactor] at H'
    exact H'
  refine ⟨?_, H.multipliable, ?_⟩
  · rw [show riemannZeta 6 / riemannZeta 2 / riemannZeta 3 =
        (riemannZeta 2 * riemannZeta 3 / riemannZeta 6)⁻¹ by field_simp]
    exact H.inv₀ (div_ne_zero (mul_ne_zero n2 n3) n6)
  · rw [H.tprod_eq, riemannZeta_two, zsix]
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    <;> ring
