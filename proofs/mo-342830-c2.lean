import OMAStatements.S_mo_342830_c2

open Complex ModularForm EisensteinSeries UpperHalfPlane ModularGroup
  SlashInvariantForm CongruenceSubgroup MatrixGroups OMA.S_mo_342830_c2
open scoped Real ArithmeticFunction.sigma

private lemma lsum (p : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (lambert p q) (∑' k : ℕ+, σ p k * q ^ (k : ℕ)) := by
  rw [← tsum_pow_div_one_sub_eq_tsum_sigma hq p]
  apply Summable.hasSum
  apply (summable_prod_mul_pow p hq).prod_symm.prod.congr
  intro k
  have h : ‖q ^ (k : ℕ)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (NeZero.ne _)
  simp only [lambert, div_eq_mul_inv, ← tsum_geometric_of_norm_lt_one h,
    ← tsum_mul_left, mul_assoc, ← _root_.pow_succ',
    ← tsum_pnat_eq_tsum_succ (f := fun m ↦ (k : ℕ) ^ p * (q ^ (k : ℕ)) ^ m)]
  exact tsum_congr fun j ↦ by simp [mul_comm j.val k.val, pow_mul]

private lemma transE {k : ℕ} (hk : 3 ≤ k) (z : ℍ) :
    E hk (S • z) = (z : ℂ)^k * E hk z := by
  have : SlashInvariantFormClass (ModularForm 𝒮ℒ k) Γ(1) k :=
    Gamma_one_coe_eq_SL ▸ (inferInstance : SlashInvariantFormClass (ModularForm 𝒮ℒ k) 𝒮ℒ k)
  simpa only [denom_S, zpow_natCast] using slash_action_eqn_SL'' (E hk) (mem_Gamma_one S) z

private lemma solveCoeff (a b d x y : ℂ) (ha : a ≠ 1) (hd : d ≠ 0)
    (h : 1 - 2 * d / b * x = a * (1 - 2 * d / b * y)) :
    x - a * y = (a - 1) * (-1 * b / d) / 2 := by
  have hb : b ≠ 0 := by
    intro e
    subst b
    simp at h
    exact ha h.symm
  field_simp at h ⊢
  linear_combination -h

theorem OMA.solution : type_of% @OMA.S_mo_342830_c2.main := by
  intro n
  dsimp only
  let z : ℍ := ⟨-1 + Complex.I, by simp⟩
  let p := 4*n+3
  let k := p+1
  let a := (-4 : ℂ)^(n+1)
  have hk : 3 ≤ k := by unfold k p; omega
  have he : Even k := ⟨2*n+2, by unfold k p; omega⟩
  have ha : a ≠ 1 := by
    intro e
    have h := congrArg norm e
    simp [a, norm_pow] at h
    exact (ne_of_gt (one_lt_pow₀ (by norm_num : (1 : ℝ) < 4) (Nat.succ_ne_zero n))) h
  have hz : (z : ℂ)^k = a := by
    rw [show k = 4*(n+1) by unfold k p; omega, pow_mul]
    change ((-1 + Complex.I)^4) ^ (n+1) = a
    have h : (-1 + Complex.I)^4 = -4 := by
      rw [show (-1 + Complex.I)^4 = ((-1 + Complex.I)^2)^2 by ring]
      have hs : (-1 + Complex.I)^2 = -2 * Complex.I := by linear_combination Complex.I_sq
      rw [hs, mul_pow, Complex.I_sq]; norm_num
    rw [h]
  have hq : cexp (2 * π * Complex.I * z) = cexp (-2 * π) := by
    change cexp (2 * π * Complex.I * (-1 + Complex.I)) = _
    rw [show 2 * (π : ℂ) * Complex.I * (-1 + Complex.I) =
        -2 * π + -(2 * π * Complex.I) by linear_combination 2 * (π : ℂ) * Complex.I_sq,
      Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  have hs : cexp (2 * π * Complex.I * ↑(S • z)) = -cexp (-π) := by
    rw [modular_S_smul]
    change cexp (2 * π * Complex.I * (-(-1 + Complex.I))⁻¹) = _
    have hi : (-(-1 + Complex.I))⁻¹ = (1 + Complex.I)/2 := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination -Complex.I_sq / 2
    rw [hi, show 2 * (π : ℂ) * Complex.I * ((1 + Complex.I)/2) =
        -(π : ℂ) + π * Complex.I by linear_combination (π : ℂ) * Complex.I_sq,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have h := transE hk z
  rw [hz, q_expansion_bernoulli hk he, q_expansion_bernoulli hk he] at h
  simp only [zpow_natCast, show k - 1 = p by simp [k]] at h
  have t := solveCoeff a (bernoulli k) k _ _ ha (by exact_mod_cast (show k ≠ 0 by omega)) h
  have s := (lsum p (norm_exp_two_pi_I_lt_one (S • z))).sub
    ((lsum p (norm_exp_two_pi_I_lt_one z)).mul_left a)
  rw [t] at s
  simp only [hs, hq] at s
  have ho : Odd p := ⟨2*n+1, by unfold p; omega⟩
  rw [riemannZeta_neg_nat_eq_bernoulli, ho.neg_one_pow]
  simpa only [k, Nat.cast_add, Nat.cast_one, p, a, ofReal_neg] using s
