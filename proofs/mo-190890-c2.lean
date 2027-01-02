import OMAStatements.S_mo_190890_c2

open Complex ArithmeticFunction OMA.S_mo_190890_c2
noncomputable section
namespace DoubleEuler

def ell := LSeries (fun n : ℕ => (vonMangoldt n : ℂ) / Real.log n)

lemma ell_eq {z : ℂ} (hz : 1 < z.re) :
    ell z = ∑' p : Nat.Primes, -log (1 - (p : ℂ) ^ (-z)) := by
  simpa [ell, MulChar.one_apply (isUnit_of_subsingleton _)] using
    (DirichletCharacter.eulerProduct_log_eq_LSeries (1 : DirichletCharacter ℂ 1) hz).symm

lemma ell_spec : ZetaLog ell := by
  refine ⟨?_, ?_, fun z hz => riemannZeta_eq_exp_LSeries hz⟩
  · intro z hz
    change 1 < z.re at hz
    apply ContinuousAt.continuousWithinAt
    unfold ell
    apply HasDerivAt.continuousAt (LSeries_hasDerivAt _)
    refine lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (x := 1) ?_) (EReal.coe_lt_coe_iff.mpr hz)
    intro y hy
    refine LSeriesSummable_of_le_const_mul_rpow (x := 1) hy ⟨1, fun n hn => ?_⟩
    rcases eq_or_ne n 1 with rfl | h
    · simp
    have hp := Real.log_pos (x := n) (by exact_mod_cast (show 1 < n by omega))
    simp only [norm_div, norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg,
      abs_of_pos hp, sub_self, Real.rpow_zero, one_mul]
    exact div_le_one_of_le₀ vonMangoldt_le_log hp.le
  · have hi : (ell 2).im = 0 := by
      unfold ell
      rw [LSeries_def₀ (by simp)]
      have he : (∑' n : ℕ, (vonMangoldt n : ℂ) / Real.log n / (n : ℂ) ^ (2 : ℂ)) =
          ((∑' n : ℕ, vonMangoldt n / Real.log n / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
        rw [ofReal_tsum]
        exact tsum_congr fun n => by simp
      rw [he, ofReal_im]
    rw [← show exp (ell 2) = riemannZeta 2 from riemannZeta_eq_exp_LSeries (by norm_num),
      log_exp (by rw [hi]; linarith [Real.pi_pos]) (by rw [hi]; exact Real.pi_pos.le)]

lemma branch {L : ℂ → ℂ} (hL : ZetaLog L) :
    Set.EqOn L ell {z | 1 < z.re} := by
  apply isCoveringMap_exp.eqOn_of_comp_eqOn (convex_halfSpace_re_gt 1).isPreconnected
    hL.1 ell_spec.1 _ (a := 2) (by simp) (hL.2.1.trans ell_spec.2.1.symm)
  exact fun z hz => Subtype.ext ((hL.2.2 z hz).trans (ell_spec.2.2 z hz).symm)

lemma taylor {x : ℂ} (hx : ‖x‖ < 1) :
    ∑' n : ℕ+, x ^ (n : ℕ) / (n : ℕ) = -log (1 - x) := by
  rw [tsum_pnat_eq_tsum_succ (f := fun n => x ^ n / (n : ℂ))]
  simpa using (hasSum_taylorSeries_neg_log' hx).tsum_eq

lemma mu_bound (m : ℕ+) : ‖(moebius m : ℂ)‖ ≤ 1 := by
  rcases moebius_eq_or m with h|h|h <;> simp [h]

lemma denom (m : ℕ+) : 1 ≤ ‖((m : ℕ) : ℂ)‖ := by
  rw [norm_natCast]
  exact_mod_cast m.pos

/-- 将两层级数按指数的乘积重新分组。 -/
def grid (x : ℂ) (a : ℕ+ × ℕ+) :=
  (moebius a.1 : ℂ) * (x ^ ((a.1 : ℕ) * (a.2 : ℕ)) / ((a.1 : ℕ) * (a.2 : ℕ) : ℕ))

lemma grid_sum {x : ℂ} (hx : ‖x‖ < 1) : Summable (grid x) := by
  have hh : Summable (fun a : ℕ+ × ℕ+ => x ^ ((a.1 : ℕ) * (a.2 : ℕ))) := by
    simpa using summable_prod_mul_pow 0 hx
  apply hh.norm.of_norm_bounded
  intro a
  simp only [grid, norm_mul, norm_div]
  refine (mul_le_of_le_one_left (by positivity) (mu_bound _)).trans ?_
  exact div_le_self (norm_nonneg _) (denom (a.1 * a.2))


lemma grouped (x : ℂ) (n : ℕ+) :
    (∑' a : (n : ℕ).divisorsAntidiagonal, grid x (divisorsAntidiagonalFactors n a)) =
      if n = 1 then x else 0 := by
  have H : (∑ i ∈ (n : ℕ).divisors, (moebius i : ℂ)) =
      (1 : ArithmeticFunction ℂ) n := by
    rw [← coe_moebius_mul_coe_zeta (R := ℂ), coe_mul_zeta_apply]
    simp
  rw [tsum_fintype, Finset.univ_eq_attach]
  calc
    _ = ∑ a ∈ (n : ℕ).divisorsAntidiagonal, (moebius a.1 : ℂ) * (x ^ (n : ℕ) / (n : ℕ)) := by
      rw [← (n : ℕ).divisorsAntidiagonal.sum_attach (fun a => (moebius a.1 : ℂ) * (x ^ (n : ℕ) / (n : ℕ)))]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [grid, divisorsAntidiagonalFactors, (Nat.mem_divisorsAntidiagonal.mp a.prop).1]
    _ = _ := by
      rw [← Finset.sum_mul, Nat.sum_divisorsAntidiagonal (fun i _ => (moebius i : ℂ)), H]
      by_cases hn : n = 1
      · simp [hn]
      · have h : (n : ℕ) ≠ 1 := fun e => hn (PNat.eq e)
        simp [h, hn]

/-- 单个 Euler 因子的 Möbius 反演。 -/
lemma invert {x : ℂ} (hx : ‖x‖ < 1) :
    ∑' m : ℕ+, (moebius m : ℂ) / (m : ℕ) * -log (1 - x ^ (m : ℕ)) = x := by
  have hg := grid_sum hx
  calc
    _ = ∑' a, grid x a := by
      rw [hg.tsum_prod]
      refine tsum_congr fun m => ?_
      rw [← taylor (show ‖x ^ (m : ℕ)‖ < 1 by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx m.pos.ne'), ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      simp only [grid, Nat.cast_mul, pow_mul, div_eq_mul_inv, mul_inv_rev]
      ring
    _ = x := by
      erw [← sigmaAntidiagonalEquivProd.tsum_eq,
        (sigmaAntidiagonalEquivProd.summable_iff.mpr hg).tsum_sigma]
      change (∑' n : ℕ+, ∑' a, grid x (divisorsAntidiagonalFactors n a)) = x
      simp_rw [grouped]
      simp


/-- 用共同的几何级数控制所有正整数次幂，供两次换序使用。 -/
lemma powers {ι : Type} {f : ι → ℂ} (hf : Summable f) (hb : ∀ i, ‖f i‖ ≤ 1 / 2) :
    Summable (fun a : ℕ+ × ι => f a.2 ^ (a.1 : ℕ)) := by
  have h : Summable (fun n : ℕ+ => 2 * (1 / 2 : ℝ) ^ (n : ℕ)) :=
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)).mul_left 2).subtype (fun n => 0 < n)
  refine (h.mul_of_nonneg hf.norm (fun n => by dsimp; positivity)
    (fun i => norm_nonneg _)).of_norm_bounded ?_
  rintro ⟨m,i⟩
  dsimp
  rw [norm_pow]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero m.pos.ne'
  rw [hk, pow_succ, pow_succ, show 2 * ((1 / 2 : ℝ) ^ k * (1 / 2)) = (1 / 2) ^ k by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb _) _) (norm_nonneg _)

def w (s : ℂ) (p : Nat.Primes) := (p : ℂ) ^ (-s)

lemma ws {s : ℂ} (hs : 1 < s.re) : Summable (w s) :=
  (summable_riemannZetaSummand hs).of_norm.subtype Nat.Prime

lemma scale {s : ℂ} (hs : 1 < s.re) (k : ℕ+) : 1 < ((k : ℕ) * s : ℂ).re := by
  simp only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
  exact hs.trans_le (le_mul_of_one_le_left (by linarith) (by exact_mod_cast k.pos))

lemma wpow (s : ℂ) (k : ℕ+) (p : Nat.Primes) :
    w ((k : ℕ) * s) p = w s p ^ (k : ℕ) := by
  simp only [w, ← mul_neg, cpow_nat_mul]

/-- 从 ζ 的连续对数恢复素数 Dirichlet 级数。 -/
lemma prime {L : ℂ → ℂ} (hL : ZetaLog L) {s : ℂ} (hs : 1 < s.re) :
    Summable (term L s) ∧ ∑' m, term L s m = ∑' p, w s p := by
  let F := fun (m : ℕ+) (p : Nat.Primes) =>
    (moebius m : ℂ) / (m : ℕ) * -log (1 - w s p ^ (m : ℕ))
  have hb : ∀ p, ‖w s p‖ ≤ 1/2 := fun p => norm_prime_cpow_le_one_half p hs
  have hF : Summable (Function.uncurry F) := by
    refine ((powers (ws hs) hb).norm.mul_left (3/2)).of_norm_bounded ?_
    rintro ⟨m,p⟩
    have h : ‖-(w s p ^ (m : ℕ))‖ ≤ 1/2 := by
      rw [norm_neg, norm_pow]
      exact (pow_le_of_le_one (norm_nonneg _) ((hb p).trans (by norm_num)) m.pos.ne').trans (hb p)
    simp only [Function.uncurry, F, norm_mul, norm_div, norm_neg]
    refine (mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀
      ((mu_bound m).trans (denom m)) (norm_nonneg _))).trans ?_
    simpa only [norm_neg, sub_eq_add_neg] using norm_log_one_add_half_le_self h
  have e : term L s = fun m => ∑' p, F m p := by
    funext m
    rw [term, branch hL (show (↑(m : ℕ) * s : ℂ) ∈ {z : ℂ | 1 < z.re} from scale hs m),
      ell_eq (scale hs m), ← tsum_mul_left]
    exact tsum_congr fun p => by simp [F, w, ← mul_neg, cpow_nat_mul]
  rw [e]
  refine ⟨hF.prod, hF.tsum_comm.symm.trans ?_⟩
  exact tsum_congr fun p => invert ((hb p).trans_lt (by norm_num))


def pairW (s : ℂ) (a : Nat.Primes × Nat.Primes) := w s a.1 * w s a.2

lemma pair_bound {s : ℂ} (hs : 1 < s.re) (a : Nat.Primes × Nat.Primes) :
    ‖pairW s a‖ ≤ 1/2 := by
  rw [pairW, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_prime_cpow_le_one_half a.2 hs).trans
    (by norm_num))).trans (norm_prime_cpow_le_one_half a.1 hs)

lemma pair_eq (s : ℂ) (a : Nat.Primes × Nat.Primes) :
    pairW s a = ((a.1 : ℂ) * (a.2 : ℂ)) ^ (-s) := by
  simpa [pairW, w] using (mul_cpow_ofReal_nonneg
    (Nat.cast_nonneg (a.1 : ℕ)) (Nat.cast_nonneg (a.2 : ℕ)) (-s)).symm

lemma answer {L : ℂ → ℂ} (hL : ZetaLog L) {s : ℂ} (hs : 1 < s.re) :
    Summable (coeff L s) ∧ HasProd (fun a : Nat.Primes × Nat.Primes =>
      (1 - ((a.1 : ℂ) * (a.2 : ℂ)) ^ (-s))⁻¹) (exp (∑' k, coeff L s k)) := by
  let F := fun (k : ℕ+) (a : Nat.Primes × Nat.Primes) =>
    pairW s a ^ (k : ℕ) / (k : ℕ)
  have h : Summable (pairW s) := summable_mul_of_summable_norm (ws hs).norm (ws hs).norm
  have hF : Summable (Function.uncurry F) := by
    refine (powers h (pair_bound hs)).norm.of_norm_bounded ?_
    rintro ⟨k,a⟩
    simp only [Function.uncurry, F, norm_div]
    exact div_le_self (norm_nonneg _) (denom k)
  have e : coeff L s = fun k => ∑' a, F k a := by
    funext k
    have hk := (ws (scale hs k)).norm
    rw [coeff, (prime hL (scale hs k)).2, sq, tsum_mul_tsum_of_summable_norm hk hk,
      ← tsum_div_const]
    exact tsum_congr fun a => by simp only [F, pairW, wpow, mul_pow]
  rw [e, ← hF.tsum_comm]
  have hb (a) : ‖pairW s a‖ < 1 := (pair_bound hs a).trans_lt (by norm_num)
  have ht (a) : ∑' k, F k a = -log (1 - pairW s a) := taylor (hb a)
  simp_rw [ht]
  refine ⟨hF.prod, ?_⟩
  have H := h.clog_one_sub.neg.hasSum.cexp
  convert H using 1
  funext a
  have hn : 1 - pairW s a ≠ 0 := sub_ne_zero.mpr fun he =>
    (hb a).ne (by rw [← he, norm_one])
  simp only [Function.comp_apply, ← pair_eq, exp_neg, exp_log hn]

end DoubleEuler

open DoubleEuler in
theorem OMA.solution : type_of% @OMA.S_mo_190890_c2.main :=
  ⟨⟨ell, ell_spec⟩, fun _ hL _ hs => ⟨fun k => (prime hL (scale hs k)).1, answer hL hs⟩⟩

