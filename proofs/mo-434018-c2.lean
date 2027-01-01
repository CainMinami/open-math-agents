import OMAStatements.S_mo_434018_c2

open ArithmeticFunction Real
open scoped ArithmeticFunction.zeta

namespace HyperbolicWeights

private theorem lambert (f : ℕ → ℝ) (hf : ∀ n : ℕ, 0 < n → |f n| ≤ n)
    {q : ℝ} (hq : 0 < q) (h : q < 1) :
    HasSum (fun n : ℕ => f n * (q^n / (1 - q^n)))
      (∑' n : ℕ, (∑ d ∈ n.divisors, f d) * q^n) := by
  let F := fun c : ℕ+ × ℕ+ => f c.2 * q^(c.1.val * c.2.val)
  have hs : Summable F := by
    apply Summable.of_norm_bounded (summable_prod_mul_pow 1
      (show ‖q‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hq]))
    intro c
    simp only [F, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hq, pow_one]
    exact mul_le_mul_of_nonneg_right (hf _ c.2.pos) (by positivity)
  have ht := sigmaAntidiagonalEquivProd.summable_iff.mpr hs
  have he (n : ℕ+) : (∑' d : ℕ+, F (d,n)) = f n * (q^n.val / (1 - q^n.val)) := by
    simp only [F, tsum_mul_left]
    simp_rw [mul_comm _ n.val, pow_mul]
    rw [tsum_pnat_eq_tsum_succ (f := fun m => (q^n.val)^m)]
    simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one
      (by positivity : 0 ≤ q^n.val) (pow_lt_one₀ hq.le h n.pos.ne'), div_eq_mul_inv]
  have hd (n : ℕ+) : (∑' c : n.val.divisorsAntidiagonal,
      (F ∘ sigmaAntidiagonalEquivProd) ⟨n,c⟩) =
      (∑ d ∈ n.val.divisors, f d) * q^n.val := by
    rw [tsum_fintype, Finset.univ_eq_attach]
    change ∑ c ∈ n.val.divisorsAntidiagonal.attach,
      f c.val.2 * q^(c.val.1 * c.val.2) = _
    rw [Finset.sum_attach _ (fun p : ℕ × ℕ => f p.2 * q^(p.1*p.2)),
      Nat.sum_divisorsAntidiagonal' (fun x y => f y * q^(x*y)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by
      rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hi)]
  have hl : Summable (fun n : ℕ => f n * (q^n / (1 - q^n))) :=
    summable_pnat_iff_summable_nat.mp (hs.prod_symm.prod.congr he)
  have hr : Summable (fun n : ℕ => (∑ d ∈ n.divisors, f d) * q^n) :=
    summable_pnat_iff_summable_nat.mp (ht.sigma.congr hd)
  convert hl.hasSum using 1
  symm
  rw [← tsum_zero_pnat_eq_tsum_nat hl, ← tsum_zero_pnat_eq_tsum_nat hr]
  simp only [pow_zero, sub_self, div_zero, mul_zero, Nat.divisors_zero, Finset.sum_empty,
    zero_mul, zero_add, ← he, ← hd]
  exact (Summable.tsum_comm (f := fun d n => F (d,n)) hs).trans (hs.tsum_prod.symm.trans
    ((sigmaAntidiagonalEquivProd.tsum_eq F).symm.trans ht.tsum_sigma))

private theorem weight (y : ℝ) : 1 - tanh y = 2 / (exp (2*y) + 1) := by
  rw [tanh_eq, exp_neg, two_mul, exp_add]
  have hp := exp_pos y
  field_simp
  ring

private theorem transform (f : ℕ → ℝ) (hf : ∀ n : ℕ, 0 < n → |f n| ≤ n)
    (hz : f 0 = 0) (x : ℝ) (hx : 0 < x) :
    let q := exp (-2 / x)
    HasSum (fun n : ℕ => (1 - tanh (n / x)) * f n)
      (2 * (∑' n : ℕ, (∑ d ∈ n.divisors, f d) * q^n) -
       4 * (∑' n : ℕ, (∑ d ∈ n.divisors, f d) * (q^2)^n)) := by
  intro q
  have hp : 0 < q := exp_pos _
  have h : q < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hx)
  refine (((lambert f hf hp h).mul_left 2).sub
    ((lambert f hf (sq_pos_of_pos hp) (pow_lt_one₀ hp.le h (by decide : 2 ≠ 0))).mul_left 4)).congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [hn, hz]
  have h1 := pow_lt_one₀ hp.le h hn
  have h2 := pow_lt_one₀ (sq_nonneg q) (pow_lt_one₀ hp.le h (by decide : 2 ≠ 0)) hn
  rw [weight, show exp (2*(n/x)) = (q^n)⁻¹ by
    dsimp [q]; rw [← exp_nat_mul, ← exp_neg]; congr 1; ring]
  rw [← pow_mul, mul_comm 2 n, pow_mul] at h2 ⊢
  have ha := (sub_pos.mpr h1).ne'
  have hb := (sub_pos.mpr h2).ne'
  field_simp
  ring

private theorem identities (x : ℝ) (hx : 0 < x) :
    let q := exp (-2 / x)
    HasSum (fun n : ℕ => (1 - tanh (n / x)) * (moebius n : ℝ)) (2*q - 4*q^2) ∧
    HasSum (fun n : ℕ => (1 - tanh (n / x)) * vonMangoldt n)
      (2 * (∑' n : ℕ, Real.log n * q^n) - 4 * (∑' n : ℕ, Real.log n * (q^2)^n)) := by
  have hm (q : ℝ) : (∑' n : ℕ, (∑ d ∈ n.divisors, (moebius d : ℝ)) * q^n) = q := by
    have hd (n : ℕ) : (∑ d ∈ n.divisors, (moebius d : ℝ)) =
        if n = 1 then 1 else 0 := by
      have t := congrArg (fun g : ArithmeticFunction ℤ => g n) moebius_mul_coe_zeta
      simp only [coe_mul_zeta_apply, one_apply] at t
      rw [← Int.cast_sum, t]
      simp
    simp [hd, ite_mul]
  constructor
  · have h := transform (fun n => (moebius n : ℝ)) (by
      intro n hn
      have h1 : |(moebius n : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := n))
      exact h1.trans (by exact_mod_cast hn)) (by simp) x hx
    simpa only [hm] using h
  · have h := transform vonMangoldt (by
      intro n hn
      rw [abs_of_nonneg vonMangoldt_nonneg]
      exact vonMangoldt_le_log.trans ((log_le_sub_one_of_pos (by positivity)).trans (by linarith)))
      (by simp) x hx
    simpa only [vonMangoldt_sum] using h

private theorem logs {q : ℝ} (hp : 0 < q) (h : q < 1) :
    Summable (fun n : ℕ => Real.log n * q^n) := by
  apply Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) * q^n)
  · simpa [abs_of_pos hp] using summable_norm_pow_mul_geometric_of_norm_lt_one 1
      (show ‖q‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hp])
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg hn1), abs_of_pos (by positivity : 0 < q^n)]
  exact mul_le_mul_of_nonneg_right
    ((log_le_sub_one_of_pos (by linarith)).trans (by linarith)) (by positivity)

private theorem paired {q : ℝ} (hp : 0 < q) (h : q < 1) :
    2 * (∑' n : ℕ, Real.log n * q^n) - 4 * (∑' n : ℕ, Real.log n * (q^2)^n) ≤
      4 * Real.log 3 * ((1-q^2)⁻¹ - 1) := by
  let L := fun n : ℕ => Real.log n * q^n
  let R := fun n : ℕ => Real.log n * (q^2)^n
  have he : Summable (fun n => L (2*n)) :=
    (logs hp h).comp_injective (fun a b hab => by omega)
  have ho : Summable (fun n => L (2*n+1)) :=
    (logs hp h).comp_injective (fun a b hab => by omega)
  have hr := pow_lt_one₀ hp.le h (by decide : 2 ≠ 0)
  have hs : Summable R := logs (by positivity) hr
  have hg := hasSum_geometric_of_lt_one (sq_nonneg q) hr
  have hg' : HasSum (fun n : ℕ => if n = 0 then (0 : ℝ) else (q^2)^n)
      ((1-q^2)⁻¹ - 1) := by
    refine (hg.sub (hasSum_ite_eq 0 (1 : ℝ))).congr_fun ?_
    intro n
    by_cases hn : n = 0 <;> simp [hn]
  have ht := ((he.add ho).hasSum.mul_left 2).sub (hs.hasSum.mul_left 4)
  rw [he.tsum_add ho, tsum_even_add_odd (f := L) he ho] at ht
  refine hasSum_le (fun n => ?_) ht (hg'.mul_left (4 * Real.log 3))
  by_cases hn : n = 0
  · simp [hn, L, R]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hlog (a : ℝ) (ha : 1 ≤ a) (hb : a ≤ 3*n) :
      Real.log a ≤ Real.log 3 + Real.log n := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by linarith) hb
  simp only [L, R, if_neg hn, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    pow_succ q (2*n), pow_mul q 2 n]
  have hA := mul_le_mul_of_nonneg_right (hlog (2*n) (by linarith) (by linarith))
    (show 0 ≤ (q^2)^n by positivity)
  have hB := mul_le_mul_of_nonneg_right (hlog (2*n+1) (by linarith) (by linarith))
    (show 0 ≤ (q^2)^n by positivity)
  have hC := mul_le_mul_of_nonneg_left h.le (show 0 ≤ Real.log (2*n+1) * (q^2)^n from
    mul_nonneg (Real.log_nonneg (by linarith)) (by positivity))
  linarith

private theorem geometric_bound (x : ℝ) (hx : 0 < x) :
    4 * Real.log 3 * ((1 - exp (-2 / x)^2)⁻¹ - 1) ≤ Real.log 3 * x := by
  have he : exp (-2 / x)^2 = (exp (4/x))⁻¹ := by
    rw [← exp_neg, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  have ha := Real.add_one_le_exp (4/x)
  have hb : 0 < exp (4/x) - 1 := by linarith [show 0 < 4/x by positivity]
  have hc : 0 < 1 - (exp (4/x))⁻¹ := by
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  rw [he, show (1 - (exp (4/x))⁻¹)⁻¹ - 1 = 1 / (exp (4/x) - 1) by
    field_simp; ring, ← mul_div_assoc]
  apply (div_le_iff₀ hb).mpr
  have hd := (div_le_iff₀ hx).mp (show 4/x ≤ exp (4/x) - 1 by linarith)
  linarith [mul_le_mul_of_nonneg_left hd (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3))]

end HyperbolicWeights

open HyperbolicWeights

theorem OMA.solution : type_of% @OMA.S_mo_434018_c2.main := by
  constructor
  · intro x hx q
    have hp : 0 < q := exp_pos _
    have h : q < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hx)
    refine ⟨(identities x hx).1, (identities x hx).2, ?_, logs hp h,
      logs (by positivity) (pow_lt_one₀ hp.le h (by decide : 2 ≠ 0))⟩
    have e (t : ℝ) : HasSum (fun k : ℕ => t^k / k.factorial) (exp t) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp t
    have hq : q^2 = exp (-4 / x) := by
      dsimp [q]
      rw [← exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hq]
    refine (((e (-2 / x)).mul_left 2).sub ((e (-4 / x)).mul_left 4)).congr_fun ?_
    intro k
    simp only [div_pow, one_pow]
    ring
  intro N
  by_cases hN : N = 0
  · simp [hN]
  have hx : 0 < (N : ℝ) := by positivity
  have hs := (identities N hx).2
  have hq : exp (-2 / (N : ℝ)) < 1 :=
    exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hx)
  have ht := hs.summable.sum_le_tsum (Finset.range (N+1)) (fun n _ =>
    mul_nonneg (sub_nonneg.mpr (tanh_lt_one _).le) vonMangoldt_nonneg)
  rw [hs.tsum_eq] at ht
  have hu := ht.trans ((paired (exp_pos _) hq).trans (geometric_bound N hx))
  have hl : 2 / (exp 2 + 1) * (∑ n ∈ Finset.range (N+1), vonMangoldt n) ≤
      Real.log 3 * N := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun n hn => ?_) hu
    apply mul_le_mul_of_nonneg_right _ vonMangoldt_nonneg
    rw [weight]
    have hn' : (n : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hd := (div_le_one hx).mpr hn'
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (add_le_add_left (exp_le_exp.mpr (by linarith)) _)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hl
  linarith
