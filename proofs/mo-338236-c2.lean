import OMAStatements.S_mo_338236_c2
import Mathlib

open Filter Topology Asymptotics OMA.S_mo_338236_c2

namespace Fir

/-- natural number version -/
noncomputable def q (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

lemma p_eq (n : ℕ) : p n = (q n : ℝ) := rfl

lemma q_prime (n : ℕ) : (q n).Prime := Nat.prime_nth_prime _

lemma q_lt {n : ℕ} (hn : 1 ≤ n) : q n < q (n + 1) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

lemma q_ge {n : ℕ} (hn : 1 ≤ n) : n + 1 ≤ q n := by
  have := Nat.add_two_le_nth_prime (n - 1)
  unfold q; omega

lemma q_succ_le {n : ℕ} (hn : 1 ≤ n) : q (n + 1) ≤ 2 * q n := by
  obtain ⟨r, hr, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (q n) (q_prime n).ne_zero
  refine le_trans ?_ h2
  by_contra hc
  rw [not_le] at hc
  have h3 : r < Nat.nth Nat.Prime ((n - 1) + 1) := by
    have : (n - 1) + 1 = n + 1 - 1 := by omega
    rw [this]; exact hc
  exact absurd (Nat.le_nth_of_lt_nth_succ h3 hr) (not_le.2 h1)

lemma q_le_pow {n : ℕ} (hn : 1 ≤ n) : q n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp [q, Nat.nth_prime_zero_eq_two]
  | succ k hk ih => exact (q_succ_le hk).trans (by rw [pow_succ]; omega)

lemma pi_q {n : ℕ} (hn : 1 ≤ n) : Nat.primeCounting (q n) = n := by
  have h1 : Nat.primeCounting' (q n) = n - 1 := Nat.primeCounting'_nth_eq (n - 1)
  have h2 : Nat.primeCounting (q n) = Nat.primeCounting' (q n + 1) := rfl
  rw [h2, Nat.primeCounting', Nat.count_succ, if_pos (q_prime n)]
  have h3 : Nat.count Nat.Prime (q n) = n - 1 := h1
  omega

lemma p_pos (n : ℕ) : 0 < p n := by rw [p_eq]; exact_mod_cast (q_prime n).pos

lemma p_tend : Tendsto p atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [p_eq]; exact_mod_cast (Nat.le_succ n).trans (q_ge hn)

/-- Chebyshev's lower bound, for the `n`-th prime -/
lemma cheb {n : ℕ} (hn : 1 ≤ n) : p n * Real.log 2 - Real.log (p n + 1) ≤ n * Real.log (p n) := by
  have h := Chebyshev.pi_ge (q n)
  rw [pi_q hn] at h
  have h2 : 0 < Real.log (q n : ℝ) := Real.log_pos (by exact_mod_cast (q_prime n).one_lt)
  rw [div_le_iff₀ h2] at h
  exact h

lemma factor_one_le (n : ℕ) : 1 ≤ factor n := by
  have := p_pos n; have := p_pos (n + 1)
  unfold factor
  have : 0 ≤ p (n + 1) ^ n / p n ^ (n + 1) := by positivity
  linarith

lemma cramer (h : Conjecture1) :
    (fun n : ℕ => p (n + 1) - p n) =O[atTop] fun n : ℕ => Real.log (p n) ^ 2 := by
  obtain ⟨C, hC, h1⟩ := h.exists_pos
  rw [IsBigOWith] at h1
  have hlogt : Tendsto (fun n => Real.log (p n)) atTop atTop := Real.tendsto_log_atTop.comp p_tend
  refine IsBigO.of_bound (2 * 4 * 4) ?_
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hdec : ∀ᶠ n : ℕ in atTop, Real.log (p n + 1) ≤ 1 / 4 * p n := by
    have h3 := (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 8 by norm_num))
    have h4 := (tendsto_atTop_add_const_right atTop (1 : ℝ) p_tend).eventually h3
    filter_upwards [h4, p_tend.eventually_ge_atTop 1] with n h4 h5
    have h6 : Real.log (p n + 1) ≤ 1 / 8 * (p n + 1) := by
      have := (le_abs_self _).trans h4
      simpa [abs_of_pos (show 0 < p n + 1 by linarith)] using this
    linarith
  filter_upwards [h1, eventually_ge_atTop 1, hlogt.eventually_ge_atTop (Real.log C), hdec,
    hlogt.eventually_ge_atTop 1] with n h1 hn hCn hdec hL1
  have hp := p_pos n
  have hp' := p_pos (n + 1)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (n : ℝ) ≤ p n := by rw [p_eq]; exact_mod_cast (Nat.le_succ n).trans (q_ge hn)
  have hlt : p n < p (n + 1) := by rw [p_eq, p_eq]; exact_mod_cast q_lt hn
  have hle : p (n + 1) ≤ 2 * p n := by rw [p_eq, p_eq]; exact_mod_cast q_succ_le hn
  -- the last factor is bounded by the product
  have h2 : p (n + 1) ^ n / p n ^ (n + 1) ≤ C * (n * Real.log n) := by
    have h3 : factor n ≤ ∏ k ∈ Finset.Icc 1 n, factor k := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_Icc.2 ⟨hn, le_rfl⟩)]
      refine le_mul_of_one_le_right (by linarith [factor_one_le n]) ?_
      exact Finset.prod_induction _ (fun z : ℝ => 1 ≤ z)
        (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl (fun k _ => factor_one_le k)
    have h4 : ∏ k ∈ Finset.Icc 1 n, factor k ≤ C * (n * Real.log n) := by
      have h5 := (le_abs_self _).trans h1
      rwa [Real.norm_of_nonneg (mul_nonneg hn0.le (Real.log_nonneg hn1))] at h5
    have h5 : p (n + 1) ^ n / p n ^ (n + 1) ≤ factor n := by unfold factor; linarith
    linarith
  have h3 : (p (n + 1) / p n) ^ n ≤ C * p n ^ 3 := by
    have e : p (n + 1) ^ n / p n ^ (n + 1) = (p (n + 1) / p n) ^ n / p n := by
      rw [div_pow, pow_succ]; field_simp
    rw [e, div_le_iff₀ hp] at h2
    refine h2.trans ?_
    have h4 : Real.log n ≤ p n := (Real.log_le_self hn0.le).trans hnp
    calc C * (n * Real.log n) * p n ≤ C * (p n * p n) * p n := by
          have := Real.log_nonneg hn1
          gcongr
      _ = _ := by ring
  have h4 : n * Real.log (p (n + 1) / p n) ≤ 4 * Real.log (p n) := by
    have h5 := Real.log_le_log (by positivity) h3
    rw [Real.log_pow, Real.log_mul hC.ne' (by positivity), Real.log_pow] at h5
    push_cast at h5
    linarith
  set g := p (n + 1) - p n with hg
  have hg0 : 0 < g := by linarith
  have h5 : g / (2 * p n) ≤ Real.log (p (n + 1) / p n) := by
    have h6 := Real.one_sub_inv_le_log_of_pos (show 0 < p (n + 1) / p n by positivity)
    refine le_trans ?_ h6
    rw [inv_div, show 1 - p n / p (n + 1) = g / p (n + 1) by rw [hg]; field_simp]
    gcongr
  have h6 := cheb hn
  have h7 : p n ≤ 4 * (n * Real.log (p n)) := by nlinarith
  have h8 : n * g ≤ 8 * p n * Real.log (p n) := by
    have h9 := (mul_le_mul_of_nonneg_left h5 hn0.le).trans h4
    have e : n * (g / (2 * p n)) = n * g / (2 * p n) := by ring
    rw [e, div_le_iff₀ (by positivity)] at h9
    linarith
  have hL0 : 0 < Real.log (p n) := by linarith
  have h9 : n * g ≤ n * (2 * 4 * 4 * Real.log (p n) ^ 2) := by
    refine h8.trans ?_
    calc 8 * p n * Real.log (p n) ≤ 8 * (4 * (n * Real.log (p n))) * Real.log (p n) := by gcongr
      _ = _ := by ring
  rw [Real.norm_of_nonneg hg0.le, Real.norm_of_nonneg (by positivity)]
  exact le_of_mul_le_mul_left h9 hn0

lemma firo : Firoozbakht ↔ ∀ n : ℕ, 1 ≤ n → factor n < 2 := by
  refine forall_congr' fun n => forall_congr' fun hn => ?_
  have hp := p_pos n
  have hp' := p_pos (n + 1)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : factor n < 2 ↔ p (n + 1) ^ n < p n ^ (n + 1) := by
    unfold factor
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_lt_add_iff_left, div_lt_one (by positivity)]
  rw [h1]
  have e1 : (p (n + 1) ^ (1 / ((n : ℝ) + 1))) ^ (n * (n + 1)) = p (n + 1) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp'.le]
    push_cast
    rw [show 1 / ((n : ℝ) + 1) * (n * (n + 1)) = n by field_simp, Real.rpow_natCast]
  have e2 : (p n ^ (1 / (n : ℝ))) ^ (n * (n + 1)) = p n ^ (n + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    push_cast
    rw [show 1 / (n : ℝ) * (n * (n + 1)) = ((n + 1 : ℕ) : ℝ) by push_cast; field_simp, Real.rpow_natCast]
  rw [← e1, ← e2]
  exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by positivity)).symm

lemma t_nonneg (n : ℕ) : 0 ≤ t n := by
  have := p_pos (n - 1); unfold t; positivity

lemma t_succ (m : ℕ) (hm : 1 ≤ m) : t (m + 1) = (m + 1) * (p m)⁻¹ * p m ^ (-(1 / (m : ℝ))) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold t
  push_cast
  rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add (p_pos m)]
  congr 2
  rw [add_sub_cancel_right]
  have := hm0.ne'
  field_simp
  ring

lemma density : Tendsto (fun m : ℕ => (m : ℝ) / p m) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log 4 / Real.log √x + (√x)⁻¹) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => √x) atTop atTop := Real.tendsto_sqrt_atTop
    have h3 := (Real.tendsto_log_atTop.comp h2).const_div_atTop (Real.log 4)
    have h4 := tendsto_inv_atTop_zero.comp h2
    simpa using h3.add h4
  refine squeeze_zero' (Eventually.of_forall fun m => by have := p_pos m; positivity) ?_ (h1.comp p_tend)
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hp := p_pos m
  have h2 := Chebyshev.pi_le_log4_mul_div (x := p m) (by rw [p_eq]; exact_mod_cast (q_prime m).one_lt)
  have h3 : ⌊p m⌋₊ = q m := by rw [p_eq]; exact Nat.floor_natCast _
  rw [h3, pi_q hm] at h2
  simp only [Function.comp]
  rw [div_le_iff₀ hp]
  refine h2.trans (le_of_eq ?_)
  have h4 : √(p m) * √(p m) = p m := Real.mul_self_sqrt hp.le
  have h5 : 0 < √(p m) := Real.sqrt_pos.2 hp
  rw [add_mul]
  congr 1
  · ring
  · rw [eq_comm, inv_mul_eq_div, div_eq_iff h5.ne', h4]

lemma t_lim : Tendsto t atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 : Tendsto (fun m : ℕ => (m : ℝ) / p m + (p m)⁻¹) atTop (𝓝 0) := by
    simpa using density.add (tendsto_inv_atTop_zero.comp p_tend)
  refine squeeze_zero' (Eventually.of_forall fun m => t_nonneg _) ?_ h1
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hp := p_pos m
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hp1 : 1 ≤ p m := by rw [p_eq]; exact_mod_cast (q_prime m).one_lt.le
  rw [t_succ m hm]
  have h2 : p m ^ (-(1 / (m : ℝ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hp1 (by have : 0 ≤ 1 / (m : ℝ) := by positivity
                                                 linarith)
  calc (m + 1) * (p m)⁻¹ * p m ^ (-(1 / (m : ℝ))) ≤ (m + 1) * (p m)⁻¹ * 1 := by gcongr
    _ = _ := by ring

lemma not_abs : ¬ Summable fun n : ℕ => (-1 : ℝ) ^ (n + 2) * t (n + 2) := by
  intro h
  have h1 := h.norm
  have h2 : ∀ n : ℕ, 1 / ((Nat.nth Nat.Prime n : ℕ) : ℝ) ≤ ‖(-1 : ℝ) ^ (n + 2) * t (n + 2)‖ := by
    intro n
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (t_nonneg _),
      t_succ (n + 1) (by omega)]
    have hp := p_pos (n + 1)
    have e : ((Nat.nth Nat.Prime n : ℕ) : ℝ) = p (n + 1) := rfl
    rw [e]
    have h3 : p (n + 1) ≤ 2 ^ (n + 1) := by rw [p_eq]; exact_mod_cast q_le_pow (by omega : 1 ≤ n + 1)
    have h4 : (1 : ℝ) / 2 ≤ p (n + 1) ^ (-(1 / ((n + 1 : ℕ) : ℝ))) := by
      have h5 : p (n + 1) ^ (1 / ((n + 1 : ℕ) : ℝ)) ≤ 2 := by
        have h6 := Real.rpow_le_rpow hp.le h3 (show 0 ≤ 1 / ((n + 1 : ℕ) : ℝ) by positivity)
        refine h6.trans (le_of_eq ?_)
        rw [one_div, Real.pow_rpow_inv_natCast (by norm_num) (by omega)]
      rw [Real.rpow_neg hp.le, one_div]
      exact inv_anti₀ (by positivity) h5
    have h5 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc 1 / p (n + 1) = 2 * (p (n + 1))⁻¹ * (1 / 2) := by field_simp
      _ ≤ _ := by gcongr
  have h3 : Summable fun n : ℕ => 1 / ((Nat.nth Nat.Prime n : ℕ) : ℝ) :=
    Summable.of_nonneg_of_le (fun n => by positivity) h2 h1
  refine Nat.Primes.not_summable_one_div ?_
  have h4 : ∀ r : Nat.Primes, Nat.nth Nat.Prime (Nat.count Nat.Prime r) = r := fun r => Nat.nth_count r.2
  have h5 : Function.Injective fun r : Nat.Primes => Nat.count Nat.Prime r := by
    intro r s hrs
    apply Subtype.ext
    rw [← h4 r, ← h4 s]; exact congrArg _ hrs
  refine (h3.comp_injective h5).congr fun r => ?_
  simp only [Function.comp]; rw [h4]

lemma pair (K : ℕ) : ∑ n ∈ Finset.Icc 2 (2 * K + 1), (-1 : ℝ) ^ n * t n =
    ∑ k ∈ Finset.Icc 1 K, (t (2 * k) - t (2 * k + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1), ← ih, show 2 * (K + 1) + 1 = (2 * K + 1) + 1 + 1 by ring,
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    have e1 : (-1 : ℝ) ^ (2 * K + 1 + 1) = 1 := by
      rw [show 2 * K + 1 + 1 = 2 * (K + 1) by ring, pow_mul]; simp
    have e2 : (-1 : ℝ) ^ (2 * K + 1 + 1 + 1) = -1 := by rw [pow_succ, e1]; ring
    rw [e1, e2, show 2 * (K + 1) = 2 * K + 1 + 1 by ring]; ring

lemma conj2 : Conjecture2 ↔ ∃ l : ℝ,
    Tendsto (fun K : ℕ => ∑ k ∈ Finset.Icc 1 K, (t (2 * k) - t (2 * k + 1))) atTop (𝓝 l) := by
  refine exists_congr fun l => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : Tendsto (fun K : ℕ => 2 * K + 1) atTop atTop :=
      tendsto_atTop_mono (fun K => by omega : ∀ K, K ≤ 2 * K + 1) tendsto_id
    exact (h.comp h1).congr pair
  · have h1 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 (N / 2), (t (2 * k) - t (2 * k + 1))) atTop (𝓝 l) :=
      h.comp (Nat.tendsto_div_const_atTop two_ne_zero)
    have h2 : Tendsto (fun N : ℕ => t (N + 1)) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).2 t_lim
    rw [Metric.tendsto_nhds] at h1 h2 ⊢
    intro ε hε
    filter_upwards [h1 (ε / 2) (by linarith), h2 (ε / 2) (by linarith), eventually_ge_atTop 2] with N h1 h2 hN
    rw [Real.dist_eq] at h1 h2 ⊢
    rw [sub_zero, abs_lt] at h2
    rw [abs_lt] at h1 ⊢
    rcases Nat.even_or_odd' N with ⟨K, rfl | rfl⟩
    · have e : 2 * K / 2 = K := by omega
      rw [e, ← pair, Finset.sum_Icc_succ_top (by omega)] at h1
      have e1 : (-1 : ℝ) ^ (2 * K + 1) = -1 := by rw [pow_succ, pow_mul]; simp
      rw [e1] at h1
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · have e : (2 * K + 1) / 2 = K := by omega
      rw [e, ← pair] at h1
      constructor <;> linarith [h1.1, h1.2]

end Fir

theorem OMA.solution : type_of% @OMA.S_mo_338236_c2.main :=
  ⟨Fir.cramer, Fir.firo, Fir.not_abs, Fir.t_lim, Fir.conj2⟩
