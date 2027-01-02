import OMAStatements.S_oeis_a138320
import Mathlib

section
open ArithmeticFunction Finset Filter Topology

namespace A138320

noncomputable def iota : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ)⁻¹, by simp⟩
noncomputable def muI : ArithmeticFunction ℝ := ⟨fun n => (moebius n : ℝ) / n, by simp⟩
noncomputable def A : ArithmeticFunction ℝ :=
  ⟨fun n => (moebius n : ℝ) ^ 2 / (Nat.totient n : ℝ), by simp⟩
noncomputable def g : ArithmeticFunction ℝ := A * muI
noncomputable def c (p : ℕ) : ℝ := ((p : ℝ) * ((p : ℝ) - 1))⁻¹

lemma A_eq : g * iota = A := by
  have h : iota * muI = 1 := by
    ext n
    have e : (iota * muI) n = ((zeta * moebius : ArithmeticFunction ℤ) n : ℝ) / n := by
      rw [mul_apply, mul_apply]
      push_cast
      rw [sum_div]
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨rfl, h⟩ := Nat.mem_divisorsAntidiagonal.1 hx
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
      simp [iota, muI, h1]
      ring
    rw [e, coe_zeta_mul_moebius]
    rcases eq_or_ne n 1 with rfl | hn <;> simp [one_apply, *]
  rw [g, mul_assoc, mul_comm muI, h, mul_one]

lemma isMult_g : g.IsMultiplicative := by
  refine IsMultiplicative.mul ⟨by simp [A], fun h => ?_⟩ ⟨by simp [muI], fun h => ?_⟩ <;>
    simp [A, muI, isMultiplicative_moebius.map_mul_of_coprime h, Nat.totient_mul h] <;> ring

lemma g_pp {p : ℕ} (hp : p.Prime) (k : ℕ) : g (p ^ k) = [1, c p, -c p].getD k 0 := by
  have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  have e (m) : p ^ (m + 1) / p = p ^ m := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  rcases k with _ | k
  · exact isMult_g.map_one
  rw [g, mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => A a * muI b),
    Nat.sum_divisors_prime_pow hp, sum_range_succ', sum_range_succ', sum_eq_zero]
  · rcases k with _ | _ | k <;>
      simp [A, muI, c, e, hp.pos, moebius_apply_prime_pow hp, moebius_apply_prime hp,
        Nat.totient_prime hp, hp.one_le] <;> field_simp <;> ring
  · simp [A, moebius_apply_prime_pow hp]

lemma g_p3 {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 3 ≤ k) : g (p ^ k) = 0 :=
  (g_pp hp k).trans (List.getD_eq_default _ _ hk)

lemma summable_w : Summable (fun n => |g n| * (n : ℝ) ^ (4⁻¹ : ℝ)) := by
  let w : ℕ → ℝ := fun n => |g n| * (n : ℝ) ^ (4⁻¹ : ℝ)
  change Summable w
  have h0 (n) : 0 ≤ w n := by positivity
  have h3 {p : ℕ} (hp : p.Prime) : ∀ k ∉ range 3, w (p ^ k) = 0 := fun k hk => by
    simp [w, g_p3 hp (by simpa using hk : 3 ≤ k)]
  have hx : Summable fun n : ℕ => 4 * (n : ℝ) ^ (-(3 / 2) : ℝ) :=
    (Real.summable_nat_rpow.2 (by norm_num)).mul_left 4
  refine summable_of_sum_range_le h0
    (c := Real.exp (∑' n : ℕ, 4 * (n : ℝ) ^ (-(3 / 2) : ℝ))) fun N => ?_
  obtain ⟨-, hS⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := w) (by simp [w, isMult_g.map_one])
    (fun h => by simp [w, isMult_g.map_mul_of_coprime h, Real.mul_rpow]; ring)
    (fun hp => summable_of_ne_finset_zero (s := range 3) fun k hk => by simp [h3 hp k hk])
    (range N)
  calc ∑ i ∈ range N, w i
      = ∑ i ∈ (range N).subtype (· ∈ Nat.factoredNumbers (range N)), w i := by
        rw [sum_subtype_eq_sum_filter, sum_filter_of_ne]
        intro n hn h
        exact Nat.mem_factoredNumbers_of_primeFactors_subset (by rintro rfl; simp [w] at h)
          fun p hp => mem_range.2 ((Nat.le_of_mem_primeFactors hp).trans_lt (mem_range.1 hn))
    _ ≤ ∏ p ∈ range N with p.Prime, ∑' k : ℕ, w (p ^ k) := sum_le_hasSum _ (fun _ _ => h0 _) hS
    _ ≤ ∏ p ∈ range N with p.Prime, Real.exp (4 * (p : ℝ) ^ (-(3 / 2) : ℝ)) := by
        refine prod_le_prod (fun _ _ => tsum_nonneg fun _ => h0 _) fun p hp => ?_
        have hp := (mem_filter.1 hp).2
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        have hc : 0 ≤ c p := inv_nonneg.2 (by nlinarith)
        have hc2 : c p ≤ 2 / (p : ℝ) ^ 2 := by
          rw [c, inv_eq_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
          nlinarith
        have h1 : (p : ℝ) ^ (4⁻¹ : ℝ) ≤ (p : ℝ) ^ (2⁻¹ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h2 : ((p : ℝ) ^ 2) ^ (4⁻¹ : ℝ) = (p : ℝ) ^ (2⁻¹ : ℝ) := by
          rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
        have h32 : (p : ℝ) ^ (-(3 / 2) : ℝ) = (p : ℝ) ^ (2⁻¹ : ℝ) / (p : ℝ) ^ 2 := by
          rw [← Real.rpow_sub_natCast (by positivity)]; norm_num
        have e1 : g p = c p := by simpa using g_pp hp 1
        have e2 : g (p ^ 2) = -c p := g_pp hp 2
        rw [tsum_eq_sum (h3 hp)]
        refine le_trans ?_ (Real.add_one_le_exp _)
        simp [sum_range_succ, w, isMult_g.map_one, e1, e2, abs_of_nonneg hc, h2, h32]
        have := mul_le_mul hc2 h1 (by positivity) (by positivity)
        have := mul_le_mul_of_nonneg_right hc2 (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (2⁻¹ : ℝ))
        ring_nf at *
        linarith
    _ ≤ _ := by
        rw [← Real.exp_sum]
        exact Real.exp_le_exp.2 (hx.sum_le_tsum _ fun _ _ => by positivity)

lemma summable_bound : Summable (fun n => |g n| * (1 + Real.log n)) := by
  refine (summable_w.mul_left 5).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hl := Real.log_le_rpow_div n.cast_nonneg (by norm_num : (0 : ℝ) < 4⁻¹)
  rw [div_inv_eq_mul] at hl
  have hr := Real.one_le_rpow (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn))
    (by norm_num : (0 : ℝ) ≤ 4⁻¹)
  nlinarith [mul_le_mul_of_nonneg_left
    (show 1 + Real.log n ≤ 5 * (n : ℝ) ^ (4⁻¹ : ℝ) by linarith) (abs_nonneg (g n))]

lemma summable_abs_g : Summable (fun n => |g n|) :=
  summable_bound.of_nonneg_of_le (fun _ => abs_nonneg _) fun n =>
    le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (Real.log_natCast_nonneg n))

lemma g_cubefree {n p : ℕ} (hp : p.Prime) (hg : g n ≠ 0) : n.factorization p ≤ 2 := by
  have hn : n ≠ 0 := by rintro rfl; simp at hg
  by_contra! hc
  refine hg ?_
  rw [← Nat.ordProj_mul_ordCompl_eq_self n p,
    isMult_g.map_mul_of_coprime ((Nat.coprime_ordCompl hp hn).pow_left _), g_p3 hp hc, zero_mul]

noncomputable def gz (p : ℕ) (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => g n * z ^ (n.factorization p), by simp⟩

lemma isMult_gz (p : ℕ) (z : ℝ) : (gz p z).IsMultiplicative :=
  IsMultiplicative.iff_ne_zero.2 ⟨by simp [gz, isMult_g.map_one], fun hm hn h => by
    simp [gz, isMult_g.map_mul_of_coprime h, Nat.factorization_mul hm hn, pow_add]; ring⟩

lemma hasSum_gz {p : ℕ} (hp : p.Prime) {z : ℝ} (hz : |z| ≤ 2) :
    HasSum (gz p z) (1 + c p * z - c p * z ^ 2) := by
  have hs : Summable (fun n => ‖gz p z n‖) := by
    refine (summable_abs_g.mul_left 4).of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
    rcases eq_or_ne (g n) 0 with hg | hg
    · simp [gz, hg]
    have := (pow_le_pow_left₀ (abs_nonneg z) hz _).trans
      (pow_le_pow_right₀ one_le_two (g_cubefree hp hg))
    show ‖g n * z ^ n.factorization p‖ ≤ 4 * |g n|
    rw [norm_mul, norm_pow, mul_comm 4]
    exact mul_le_mul_of_nonneg_left (this.trans_eq (by norm_num)) (abs_nonneg _)
  suffices ∑' n, gz p z n = 1 + c p * z - c p * z ^ 2 from this ▸ hs.of_norm.hasSum
  refine ((isMult_gz p z).eulerProduct_hasProd hs).unique ?_
  refine (hasProd_ite_eq (⟨p, hp⟩ : Nat.Primes) (1 + c p * z - c p * z ^ 2)).congr_fun fun q => ?_
  have e (k) : gz p z ((q : ℕ) ^ k) = g ((q : ℕ) ^ k) * (if q = ⟨p, hp⟩ then z else 1) ^ k := by
    simp [gz, q.2.factorization_pow, Finsupp.single_apply, Subtype.ext_iff, pow_ite, ite_pow]
  have sum_g (y : ℝ) : ∑' k, g ((q : ℕ) ^ k) * y ^ k = 1 + c q * y - c q * y ^ 2 := by
    rw [tsum_eq_sum (s := range 3) fun k hk => by simp [g_p3 q.2 (by simpa using hk : 3 ≤ k)],
      sum_range_succ, sum_range_succ, sum_range_one, g_pp q.2 0, g_pp q.2 1, g_pp q.2 2]
    simp
    ring
  rw [tsum_congr e, sum_g]
  split_ifs with h
  · subst h; rfl
  · ring

lemma tsum_g_val {p : ℕ} (hp : p.Prime) : ∑' n, g n * (n.factorization p : ℝ) = -c p := by
  refine (((hasSum_gz hp (z := 2) (by norm_num)).sub (hasSum_gz hp (z := 0)
    (by norm_num))).div_const 2 |>.congr_fun fun n => ?_).tsum_eq.trans (by ring)
  rcases eq_or_ne (g n) 0 with hg | hg
  · simp [gz, hg]
  have := g_cubefree hp hg
  simp only [gz, coe_mk]
  interval_cases n.factorization p <;> simp <;> ring

lemma hasSum_log (n : ℕ) :
    HasSum (fun p : ℕ => (n.factorization p : ℝ) * Real.log p) (Real.log n) := by
  rw [Real.log_nat_eq_sum_factorization]
  exact hasSum_sum_of_ne_finset_zero fun p hp => by simp [Finsupp.notMem_support_iff.1 hp]

lemma tsum_g_log :
    ∑' n, g n * -Real.log n = ∑' p : Nat.Primes, c p * Real.log (p : ℕ) := by
  have hF : Summable (Function.uncurry fun n p : ℕ =>
      g n * ((n.factorization p : ℝ) * Real.log p)) := by
    refine Summable.of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).2 ?_)
    have h (n : ℕ) : HasSum (fun p : ℕ => ‖g n * ((n.factorization p : ℝ) * Real.log p)‖)
        (|g n| * Real.log n) := by
      simpa [abs_of_nonneg, Real.log_natCast_nonneg] using (hasSum_log n).mul_left |g n|
    refine ⟨fun n => (h n).summable, summable_bound.of_nonneg_of_le
      (fun n => tsum_nonneg fun _ => norm_nonneg _) fun n => ?_⟩
    simp only [Function.uncurry, (h n).tsum_eq]
    nlinarith [abs_nonneg (g n)]
  simp_rw [mul_neg, tsum_neg]
  rw [← tsum_congr fun n => ((hasSum_log n).mul_left (g n)).tsum_eq, ← hF.tsum_comm,
    ← tsum_subtype_eq_of_support_subset (s := {p : ℕ | p.Prime}), ← tsum_neg]
  · refine tsum_congr fun p => ?_
    simp_rw [← mul_assoc]
    rw [tsum_mul_right, tsum_g_val p.2, neg_mul, neg_neg]
  · intro p hp
    by_contra h
    simp [Nat.factorization_eq_zero_of_not_prime _ h] at hp

lemma harm_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    |(harmonic (n / d) : ℝ) - harmonic n| ≤ 1 + Real.log d := by
  have hm : harmonic (n / d) ≤ harmonic n := monotone_nat_of_le_succ (f := harmonic)
    (fun _ => by rw [harmonic_succ]; exact le_add_of_nonneg_right (by positivity))
    (Nat.div_le_self n d)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Rat.cast_le.2 hm))]
  have h := Real.log_le_log (Nat.cast_pos.2 hn)
    (Nat.cast_le.2 (Nat.lt_mul_div_succ n hd).le)
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.2 hd).ne' (by positivity)] at h
  linarith [harmonic_le_one_add_log n, log_add_one_le_harmonic (n / d)]

lemma harm_tendsto {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => (harmonic (n / d) : ℝ) - harmonic n) atTop (𝓝 (-Real.log d)) := by
  have hr : Tendsto (fun n : ℕ => ((n / d : ℕ) : ℝ) / n) atTop (𝓝 (d : ℝ)⁻¹) := by
    simpa [Function.comp_def, inv_mul_eq_div, Nat.floor_div_eq_div] using
      (tendsto_nat_floor_mul_div_atTop (inv_nonneg.2 (d.cast_nonneg (α := ℝ)))).comp
        tendsto_natCast_atTop_atTop
  have := ((Real.tendsto_harmonic_sub_log.comp (Nat.tendsto_div_const_atTop (by omega : d ≠ 0))).sub
    Real.tendsto_harmonic_sub_log).add (hr.log (inv_ne_zero (Nat.cast_ne_zero.2 (by omega))))
  rw [sub_self, zero_add, Real.log_inv] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop d] with n hn
  have h1 : ((n / d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.div_pos hn hd).ne'
  have h2 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [Function.comp_apply, Real.log_div h1 h2]
  ring

lemma FH_eq (n : ℕ) : ((OMA.S_oeis_a138320.F n - OMA.S_oeis_a138320.H n : ℚ) : ℝ) =
    ∑' d, g d * ((harmonic (n / d) : ℝ) - harmonic n) := by
  have hF : (OMA.S_oeis_a138320.F n : ℝ) = ∑ d ∈ Ioc 0 n, g d * (harmonic (n / d) : ℝ) := by
    have : (OMA.S_oeis_a138320.F n : ℝ) = ∑ k ∈ Ioc 0 n, (g * iota) k := by
      rw [A_eq]
      push_cast [OMA.S_oeis_a138320.F]
      rfl
    rw [this, sum_Ioc_mul_eq_sum_sum]
    simp [iota, harmonic_eq_sum_Icc]
    rfl
  have hH : OMA.S_oeis_a138320.H n = harmonic n := by
    simp [OMA.S_oeis_a138320.H, harmonic_eq_sum_Icc]
  have hs : HasSum (fun d => g d * (harmonic (n / d) : ℝ)) (OMA.S_oeis_a138320.F n : ℝ) :=
    hF ▸ hasSum_sum_of_ne_finset_zero fun d hd => by
      rcases eq_or_ne d 0 with rfl | h0
      · simp
      rw [Nat.div_eq_of_lt (by simp at hd; omega)]
      simp
  have hg : HasSum g 1 := by
    simpa [gz] using hasSum_gz Nat.prime_two (z := 1) (by norm_num)
  simp_rw [mul_sub]
  rw [(hs.sub (hg.mul_right _)).tsum_eq, one_mul, Rat.cast_sub, hH]

end A138320

open A138320

theorem OMA.solution : type_of% @OMA.S_oeis_a138320.main := by
  have h : Tendsto (fun n => ∑' d, g d * ((harmonic (n / d) : ℝ) - harmonic n)) atTop
      (𝓝 (∑' d, g d * -Real.log d)) := by
    refine tendsto_tsum_of_dominated_convergence summable_bound (fun d => ?_) ?_
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · exact (harm_tendsto hd).const_mul (g d)
    · filter_upwards [eventually_ge_atTop 1] with n hn d
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (harm_bound hn hd) (abs_nonneg _)
  rw [tsum_g_log] at h
  simpa only [FH_eq, div_eq_inv_mul, c] using h

end
