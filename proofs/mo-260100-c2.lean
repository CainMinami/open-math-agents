import OMAStatements.S_mo_260100_c2
open OMA.S_mo_260100_c2 ModularForm Filter Topology Complex UpperHalfPlane

private lemma cfDenom (q : ℂ) (n : ℕ) : continuant q 1 1 n = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h k => rw [continuant, h, k]; ring

private lemma numer {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    continuant q 1 (1+q+q^2) n =
      ∏ i ∈ Finset.range n, (1+q^(i+1)+(q^(i+1))^2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [continuant]
  | one => simp [continuant]
  | more n h k =>
    have hx : 1 + q^(n+1) ≠ 0 := by
      intro he
      have lt : ‖q^(n+1)‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
      rw [show q^(n+1) = -1 by linear_combination he] at lt
      simp at lt
    rw [continuant, h, k, Finset.prod_range_succ _ (n+1), Finset.prod_range_succ _ n,
      pow_succ q (n+1)]
    unfold ratio
    dsimp only
    generalize q^(n+1) = x at *
    field_simp
    ring

private lemma partialEta {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    Tendsto (fun n => ∏ i ∈ Finset.range n, (1 - eta_q i z)) atTop
      (𝓝 (∏' i, (1 - eta_q i z))) := by
  apply HasProd.tendsto_prod_nat
  apply Multipliable.hasProd
  apply multipliable_one_sub_pow
  simpa [Function.Periodic.qParam] using norm_exp_two_pi_I_lt_one ⟨z, hz⟩

theorem OMA.solution : type_of% @OMA.S_mo_260100_c2.main := by
  intro τ ht q
  have ht3 : 3*τ ∈ upperHalfPlaneSet := by
    change 0 < (3*τ).im
    simpa using ht
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one ⟨τ, ht⟩
  refine ⟨fun n => by rw [cfDenom]; exact one_ne_zero, ?_⟩
  have hp : exp (-(2 * Real.pi * Complex.I * τ) / 12) *
      Function.Periodic.qParam 24 (3*τ) = Function.Periodic.qParam 24 τ := by
    unfold Function.Periodic.qParam
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hn : Function.Periodic.qParam 24 τ ≠ 0 := Complex.exp_ne_zero _
  unfold ModularForm.eta
  rw [← mul_assoc, hp, mul_div_mul_left _ _ hn]
  refine ((partialEta ht3).div (partialEta (z := τ) ht) (eta_tprod_ne_zero (z := τ) ht)).congr' ?_
  filter_upwards with n
  rw [cfDenom, div_one, numer hq, Pi.div_apply, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  apply (div_eq_iff (one_sub_eta_q_ne_zero i (z := τ) ht)).mpr
  have e : eta_q i (3*τ) = (q^(i+1))^3 := by
    rw [eta_q_eq_pow, show 2 * (Real.pi : ℂ) * Complex.I * (3*τ) =
      (↑(3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * τ) by push_cast; ring,
      Complex.exp_nat_mul, ← pow_mul, Nat.mul_comm, pow_mul]
  rw [e, eta_q_eq_pow]
  unfold q
  ring
