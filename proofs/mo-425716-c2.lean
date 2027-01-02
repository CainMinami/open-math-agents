import OMAStatements.S_mo_425716_c2
/-
# Proof sketch (the answer is NO)

Fix `c₁, c₂ > 0`. Write `K_W = ∏_{p ≤ W} (1 - 1/p)⁻¹`, which tends to infinity with `W`
because `∏ (1 - 1/p)⁻¹ ≥ 1 + ∑ 1/p` and `∑ 1/p` diverges (`not_summable_one_div_on_primes`).
Let `D = ⌈c₁ log 4⌉ + 1`, pick `W` with `K_W ≥ 32 e² (D log 4 + 2) / c₂`, put `M = 2^(W+2) + W + 3`,
`y = M⁴`, `x = D y`, and let `n` be the product of the primes `p` with `W < p ≤ y`.

* Size: `log n ≤ θ(y) ≤ y log 4` (Chebyshev, `theta_le_log4_mul_x`), so `c₁ log n ≤ D y = x`.
* Counting: an `m ∈ [1, x]` coprime to `n` has no prime factor in `(W, y]`, so either all its
  prime factors are `≤ W` or it has one `> y`. The first kind number at most `2^(W+1) √x`
  (`smoothNumbersUpTo_card_le`). The second kind number at most `∑_{y < q ≤ x} ⌊x/q⌋`
  (`roughNumbersUpTo_card_le`), and `⌊x/q⌋ ≤ D ≤ D log q / log y`, so at most
  `D θ(x) / log y ≤ D x log 4 / log y`. Since `2^W log y = 2^W · 4 log M < 2^(W+2) M ≤ M² ≤ √x`,
  the first count is `< 2x / log y`. Hence `φ(n, x) < (D log 4 + 2) x / log y`.
* Density: `φ(n)/n = ∏_{W<p≤y} (1 - 1/p) = K_W / ∏_{p≤y} (1 - 1/p)⁻¹`. A Mertens-type upper bound
  `∏_{p≤y} (1 - 1/p)⁻¹ ≤ 32 e² log y` (for `y ≥ 3`) is proved by Rankin's trick: with
  `σ = 1/log y`, `(1 - 1/p)⁻¹ ≤ (1 - p^{-1-σ})⁻¹ exp(2σ log p / p)`; the Euler product over
  `y`-smooth numbers gives `∏_{p≤y} (1 - p^{-1-σ})⁻¹ ≤ ∑ m^{-1-σ} ≤ 1 + 1/σ` (telescoping),
  and Legendre's formula for `y!` gives `∑_{p≤y} log p / p ≤ log y + log 4`.
  So `c₂ x φ(n)/n ≥ c₂ x K_W / (32 e² log y) ≥ (D log 4 + 2) x / log y > φ(n, x)`.
Thus `φ(n, x)/φ(n) < c₂ x / n` although `x ≥ c₁ log n`, for every choice of `c₁, c₂`.

Prior work: the question (MathOverflow 425716, Chao Xu) has no answer; the asker's later paper
with Ke Shi (arXiv:2207.05017, Thm 3) proves the bound only for `ℓ > c log⁵ n`, and Lucia's answer on MathOverflow 252846 (fundamental
lemma of sieve theory) gives the asymptotic only for `x ≥ (log n)^{2u}`, `u` growing. The construction
(sieving out all primes in `(W, x/D]` with `W` a large constant) and this Lean proof are ours.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA_mo_425716_c2_aux

open OMA.S_mo_425716_c2

lemma tele {σ t : ℝ} (hσ : 0 < σ) (ht : 1 ≤ t) :
    σ * (t+1) ^ (-(1+σ)) ≤ t ^ (-σ) - (t+1) ^ (-σ) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t + 1 := by linarith
  rw [Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos ht1, Real.rpow_def_of_pos ht1]
  set a := Real.log t with ha
  set b := Real.log (t+1) with hb
  have hba : 1/(t+1) ≤ b - a := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (t+1)/t) (by positivity)
    rw [Real.log_div ht1.ne' ht0.ne', inv_div] at h
    have : 1 - t/(t+1) = 1/(t+1) := by field_simp; ring
    linarith
  have hexp : Real.exp (b * -(1+σ)) = Real.exp (b * -σ) * (1/(t+1)) := by
    rw [show b * -(1+σ) = b * -σ + (-b) by ring, Real.exp_add, Real.exp_neg, hb, Real.exp_log ht1]
    ring
  have key : Real.exp (a * -σ) = Real.exp (b * -σ) * Real.exp (σ * (b - a)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : σ * (b - a) + 1 ≤ Real.exp (σ*(b-a)) := Real.add_one_le_exp _
  rw [hexp, key]
  have hE : 0 < Real.exp (b * -σ) := Real.exp_pos _
  have h3 : σ * (1/(t+1)) ≤ Real.exp (σ*(b-a)) - 1 := by nlinarith
  nlinarith

lemma zeta_partial {σ : ℝ} (hσ : 0 < σ) (M : ℕ) :
    ∑ m ∈ Finset.range (M+2), (m:ℝ) ^ (-(1+σ)) ≤ 1 + 1/σ - ((M:ℝ)+1) ^ (-σ) / σ := by
  induction M with
  | zero =>
    simp [Finset.sum_range_succ]
    rw [Real.zero_rpow (by linarith)]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have := tele hσ (t := (k:ℝ)+1) (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    push_cast
    have e : ((k:ℝ) + 1 + 1) = (k:ℝ) + 2 := by ring
    rw [e] at this
    have e2 : ((k:ℝ) + 2 : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [show ((k:ℝ) + 1 + 1) = (k:ℝ) + 2 by ring]
    have hdiv : ((k:ℝ) + 2) ^ (-(1+σ)) ≤ (((k:ℝ)+1) ^ (-σ) - ((k:ℝ)+2) ^ (-σ)) / σ := by
      rw [le_div_iff₀ hσ]; linarith
    have : (1:ℝ) + 1/σ - ((k:ℝ)+1) ^ (-σ) / σ + (((k:ℝ)+1) ^ (-σ) - ((k:ℝ)+2) ^ (-σ)) / σ
        = 1 + 1/σ - ((k:ℝ)+2) ^ (-σ) / σ := by ring
    linarith

lemma zeta_le {σ : ℝ} (hσ : 0 < σ) :
    ∑' m : ℕ, (m:ℝ) ^ (-(1+σ)) ≤ 1 + 1/σ := by
  apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
  intro M
  have h1 : ∑ m ∈ Finset.range M, (m:ℝ) ^ (-(1+σ)) ≤ ∑ m ∈ Finset.range (M+2), (m:ℝ) ^ (-(1+σ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
  have h2 := zeta_partial hσ M
  have h3 : 0 ≤ ((M:ℝ)+1) ^ (-σ) / σ := by positivity
  linarith

/-- The completely multiplicative function `m ↦ m^{-(1+σ)}`. -/
noncomputable def rk (σ : ℝ) : ℕ →* ℝ where
  toFun m := (m:ℝ) ^ (-(1+σ))
  map_one' := by simp
  map_mul' a b := by push_cast; exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma euler_le {σ : ℝ} (hσ : 0 < σ) (N : ℕ) :
    ∏ p ∈ N.primesBelow, (1 - (p:ℝ) ^ (-(1+σ)))⁻¹ ≤ 1 + 1/σ := by
  have hs : Summable (rk σ) := by
    show Summable (fun m : ℕ => (m:ℝ) ^ (-(1+σ)))
    exact Real.summable_nat_rpow.mpr (by linarith)
  have h := EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers hs N
  have h' : ∏ p ∈ N.primesBelow, (1 - (p:ℝ) ^ (-(1+σ)))⁻¹ = ∑' m : N.smoothNumbers, (m:ℝ) ^ (-(1+σ)) := h
  rw [h']
  have hs' : Summable (fun m : ℕ => (m:ℝ) ^ (-(1+σ))) := hs
  calc _ ≤ ∑' m : ℕ, (m:ℝ)^(-(1+σ)) :=
        Summable.tsum_subtype_le (fun m : ℕ => (m:ℝ)^(-(1+σ))) _ (fun _ => by positivity) hs'
    _ ≤ 1 + 1/σ := zeta_le hσ

/-- Per-prime comparison. -/
lemma per_prime {σ p : ℝ} (hσ : 0 < σ) (hp : 2 ≤ p) :
    (1 - 1/p)⁻¹ ≤ (1 - p ^ (-(1+σ)))⁻¹ * Real.exp (2 * σ * Real.log p / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hlog : 0 < Real.log p := Real.log_pos hp1
  -- p^{-(1+σ)} = p⁻¹ * p^{-σ}
  have hps : p ^ (-(1+σ)) = p⁻¹ * p ^ (-σ) := by
    rw [show -(1+σ) = (-1) + (-σ) by ring, Real.rpow_add hp0, Real.rpow_neg_one]
  set u := p ^ (-σ) with hu
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by linarith)
  -- 1 - u ≤ σ log p
  have h1u : 1 - u ≤ σ * Real.log p := by
    have : u = Real.exp (-(σ * Real.log p)) := by
      rw [hu, Real.rpow_def_of_pos hp0]; ring_nf
    have := Real.add_one_le_exp (-(σ * Real.log p))
    linarith
  have hA : 0 < 1 - p⁻¹ * u := by
    have : p⁻¹ * u ≤ p⁻¹ := by
      calc p⁻¹ * u ≤ p⁻¹ * 1 := by gcongr
        _ = p⁻¹ := mul_one _
    have : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    linarith
  have hB : 0 < 1 - 1/p := by
    have : 1/p < 1 := by rw [div_lt_one hp0]; exact hp1
    linarith
  rw [hps]
  -- (1 - 1/p)⁻¹ = (1 - u/p)⁻¹ * ((1 - u/p)/(1 - 1/p)), and (1-u/p)/(1-1/p) = 1 + (1-u)/(p-1)
  have hratio : (1 - p⁻¹ * u) / (1 - 1/p) = 1 + (1 - u)/(p - 1) := by
    have hp1' : p - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hle : 1 + (1 - u)/(p - 1) ≤ Real.exp (2 * σ * Real.log p / p) := by
    have h2 : (1 - u)/(p - 1) ≤ 2 * σ * Real.log p / p := by
      rw [div_le_div_iff₀ (by linarith) hp0]
      have : 0 ≤ σ * Real.log p := by positivity
      nlinarith
    have := Real.add_one_le_exp (2 * σ * Real.log p / p)
    linarith
  calc (1 - 1/p)⁻¹ = (1 - p⁻¹ * u)⁻¹ * ((1 - p⁻¹ * u) / (1 - 1/p)) := by
        rw [mul_div_assoc', inv_mul_cancel₀ hA.ne', one_div (1 - 1/p)]
    _ ≤ (1 - p⁻¹ * u)⁻¹ * Real.exp (2 * σ * Real.log p / p) := by
        rw [hratio]; gcongr


lemma mertens1 (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ (N+1).primesBelow, Real.log p / p ≤ Real.log N + Real.log 4 := by
  have hfac : ∀ p ∈ (N+1).primesBelow, N / p ≤ (N.factorial).factorization p := by
    intro p hp
    rw [Nat.mem_primesBelow] at hp
    rw [Nat.factorization_factorial hp.2 (Nat.lt_succ_self (Nat.log p N))]
    have hlog : 1 ≤ Nat.log p N := Nat.log_pos hp.2.one_lt (by omega)
    have : N / p ^ 1 ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p N + 1), N / p ^ i :=
      Finset.single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _)
        (by simp only [Finset.mem_Ico]; omega)
    simpa using this
  have hsub : (N.factorial).factorization.support ⊆ (N+1).primesBelow := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    obtain ⟨hp, hdvd, _⟩ := hp
    rw [Nat.mem_primesBelow]
    exact ⟨Nat.lt_succ_of_le ((Nat.Prime.dvd_factorial hp).mp hdvd), hp⟩
  have hlogfac : Real.log (N.factorial) =
      ∑ p ∈ (N+1).primesBelow, ((N.factorial).factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ hsub]
    intro i _
    simp
  have hlogN : Real.log (N.factorial) ≤ N * Real.log N := by
    have : (N.factorial : ℝ) ≤ (N:ℝ)^N := by exact_mod_cast Nat.factorial_le_pow N
    calc Real.log N.factorial ≤ Real.log ((N:ℝ)^N) :=
          Real.log_le_log (by exact_mod_cast N.factorial_pos) this
      _ = N * Real.log N := Real.log_pow _ _
  have htheta : ∑ p ∈ (N+1).primesBelow, Real.log p ≤ Real.log 4 * N := by
    have := Chebyshev.theta_le_log4_mul_x (x := (N:ℝ)) (Nat.cast_nonneg N)
    rw [Chebyshev.theta_eq_sum_primesLE_log] at this
    exact this
  have hfl : ∀ p ∈ (N+1).primesBelow, (N:ℝ)/p ≤ ((N/p : ℕ) : ℝ) + 1 := by
    intro p hp
    have hpp := (Nat.mem_primesBelow.mp hp).2
    have hp0 : (0:ℝ) < p := by exact_mod_cast hpp.pos
    have h1 : N < (N / p + 1) * p := by
      have := Nat.div_add_mod N p
      have := Nat.mod_lt N hpp.pos
      nlinarith
    have h2 : (N:ℝ) < (((N/p : ℕ) : ℝ) + 1) * p := by exact_mod_cast h1
    rw [div_le_iff₀ hp0]; linarith
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have key : (N:ℝ) * ∑ p ∈ (N+1).primesBelow, Real.log p / p ≤ N * Real.log N + Real.log 4 * N := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ (N+1).primesBelow, (N:ℝ) * (Real.log p / p)
        = ∑ p ∈ (N+1).primesBelow, ((N:ℝ)/p) * Real.log p := by
          apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ ∑ p ∈ (N+1).primesBelow, (((N/p : ℕ) : ℝ) + 1) * Real.log p := by
          apply Finset.sum_le_sum; intro p hp
          have hpp := (Nat.mem_primesBelow.mp hp).2
          have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
          exact mul_le_mul_of_nonneg_right (hfl p hp) this
      _ = ∑ p ∈ (N+1).primesBelow, ((N/p : ℕ) : ℝ) * Real.log p
            + ∑ p ∈ (N+1).primesBelow, Real.log p := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ ∑ p ∈ (N+1).primesBelow, ((N.factorial).factorization p : ℝ) * Real.log p
            + Real.log 4 * N := by
          have : ∑ p ∈ (N+1).primesBelow, ((N/p : ℕ) : ℝ) * Real.log p ≤
              ∑ p ∈ (N+1).primesBelow, ((N.factorial).factorization p : ℝ) * Real.log p := by
            apply Finset.sum_le_sum; intro p hp
            have hpp := (Nat.mem_primesBelow.mp hp).2
            have h0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
            have h1 : ((N/p : ℕ) : ℝ) ≤ ((N.factorial).factorization p : ℝ) := by
              exact_mod_cast hfac p hp
            exact mul_le_mul_of_nonneg_right h1 h0
          linarith
      _ ≤ N * Real.log N + Real.log 4 * N := by rw [← hlogfac]; linarith
  have : ∑ p ∈ (N+1).primesBelow, Real.log p / p ≤ (N * Real.log N + Real.log 4 * N) / N := by
    rw [le_div_iff₀ hNpos]; linarith
  have e : (N * Real.log N + Real.log 4 * N) / N = Real.log N + Real.log 4 := by
    field_simp
  linarith


lemma one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

lemma mertens_prod (N : ℕ) (hN : 3 ≤ N) :
    ∏ p ∈ (N+1).primesBelow, (1 - 1/(p:ℝ))⁻¹ ≤ 32 * Real.exp 2 * Real.log N := by
  set L := Real.log N with hL
  have hL1 : 1 ≤ L := by
    have : Real.log 3 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    linarith [one_lt_log_three]
  have hL0 : 0 < L := by linarith
  set σ := 1 / L with hσdef
  have hσ : 0 < σ := by positivity
  have hprime : ∀ p ∈ (N+1).primesBelow, (2:ℝ) ≤ p := by
    intro p hp
    exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
  have hpos1 : ∀ p ∈ (N+1).primesBelow, 0 ≤ (1 - (p:ℝ) ^ (-(1+σ)))⁻¹ := by
    intro p hp
    have h2 := hprime p hp
    have : (p:ℝ) ^ (-(1+σ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    have : 0 < 1 - (p:ℝ) ^ (-(1+σ)) := by linarith
    positivity
  have step1 : ∏ p ∈ (N+1).primesBelow, (1 - 1/(p:ℝ))⁻¹ ≤
      ∏ p ∈ (N+1).primesBelow, ((1 - (p:ℝ) ^ (-(1+σ)))⁻¹ * Real.exp (2 * σ * Real.log p / p)) := by
    apply Finset.prod_le_prod
    · intro p hp
      have h2 := hprime p hp
      have : 1/(p:ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have : 0 < 1 - 1/(p:ℝ) := by linarith
      positivity
    · intro p hp
      exact per_prime hσ (hprime p hp)
  rw [Finset.prod_mul_distrib, ← Real.exp_sum] at step1
  have hsum : ∑ p ∈ (N+1).primesBelow, 2 * σ * Real.log p / p =
      2 * σ * ∑ p ∈ (N+1).primesBelow, Real.log p / p := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
  rw [hsum] at step1
  have hm := mertens1 N (by omega)
  have he := euler_le hσ (N+1)
  have hexp : Real.exp (2 * σ * ∑ p ∈ (N+1).primesBelow, Real.log p / p) ≤
      Real.exp 2 * 16 := by
    have h4 : Real.log 4 ≤ Real.log 4 * L := by
      have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      nlinarith
    have : 2 * σ * ∑ p ∈ (N+1).primesBelow, Real.log p / p ≤ 2 + 2 * Real.log 4 := by
      calc 2 * σ * ∑ p ∈ (N+1).primesBelow, Real.log p / p ≤ 2 * σ * (L + Real.log 4) := by
            gcongr
        _ = 2 + 2 * Real.log 4 / L := by rw [hσdef]; field_simp
        _ ≤ 2 + 2 * Real.log 4 := by
            have : 2 * Real.log 4 / L ≤ 2 * Real.log 4 := by
              rw [div_le_iff₀ hL0]; linarith
            linarith
    calc Real.exp (2 * σ * ∑ p ∈ (N+1).primesBelow, Real.log p / p) ≤ Real.exp (2 + 2 * Real.log 4) :=
          Real.exp_le_exp.mpr this
      _ = Real.exp 2 * 16 := by
          rw [Real.exp_add, show 2 * Real.log 4 = Real.log (4^2) by rw [Real.log_pow]; norm_num,
            Real.exp_log (by norm_num)]
          norm_num
  have hprodnn : 0 ≤ ∏ p ∈ (N+1).primesBelow, (1 - (p:ℝ) ^ (-(1+σ)))⁻¹ :=
    Finset.prod_nonneg hpos1
  have h1σ : 1 + 1/σ ≤ 2 * L := by rw [hσdef, one_div_one_div]; linarith
  calc ∏ p ∈ (N+1).primesBelow, (1 - 1/(p:ℝ))⁻¹ ≤ _ := step1
    _ ≤ (1 + 1/σ) * (Real.exp 2 * 16) := by
        apply mul_le_mul he hexp (Real.exp_nonneg _) (by positivity)
    _ ≤ (2 * L) * (Real.exp 2 * 16) := by
        apply mul_le_mul_of_nonneg_right h1σ (by positivity)
    _ = 32 * Real.exp 2 * L := by ring


lemma one_add_sum_le_prod (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have haj := ha j (Finset.mem_insert_self j s)
    have hs : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    nlinarith

lemma KW_unbounded (T : ℝ) : ∃ W : ℕ, T ≤ ∏ p ∈ (W+1).primesBelow, (1 - 1/(p:ℝ))⁻¹ := by
  have hns := not_summable_one_div_on_primes
  have hnn : ∀ n, 0 ≤ Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ) / n) n := by
    intro n; apply Set.indicator_nonneg; intro _ _; positivity
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg hnn] at hns
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp hns T).exists
  have hconv : ∑ i ∈ Finset.range n, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ) / n) i
      = ∑ p ∈ n.primesBelow, (1:ℝ) / p := by
    rw [Nat.primesBelow, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro i _
    simp [Set.indicator_apply]
  rw [hconv] at hn
  refine ⟨n, ?_⟩
  have hsub : n.primesBelow ⊆ (n+1).primesBelow := by
    intro p hp; rw [Nat.mem_primesBelow] at hp ⊢; exact ⟨by omega, hp.2⟩
  have h1 : ∑ p ∈ n.primesBelow, (1:ℝ) / p ≤ ∑ p ∈ (n+1).primesBelow, (1:ℝ) / p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 := one_add_sum_le_prod (n+1).primesBelow (fun p => (1:ℝ)/p) (fun _ _ => by positivity)
  have h3 : ∏ p ∈ (n+1).primesBelow, (1 + (1:ℝ)/p) ≤ ∏ p ∈ (n+1).primesBelow, (1 - 1/(p:ℝ))⁻¹ := by
    apply Finset.prod_le_prod
    · intro p _; positivity
    · intro p hp
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
      have hq : 0 < 1 - 1/(p:ℝ) := by
        have : 1/(p:ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      rw [le_inv_comm₀ (by positivity) hq]
      rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      have : (1 - 1/(p:ℝ)) * (1 + 1/p) = 1 - 1/(p:ℝ)^2 := by ring
      rw [this]
      have : 0 < 1/(p:ℝ)^2 := by positivity
      linarith
  linarith



lemma count_le (W y x : ℕ) :
    relTot (∏ p ∈ (y+1).primesBelow \ (W+1).primesBelow, p) x ≤
      (Nat.smoothNumbersUpTo x (W+1)).card + (Nat.roughNumbersUpTo x (y+1)).card := by
  set S := (y+1).primesBelow \ (W+1).primesBelow with hS
  unfold relTot
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro m hm
  rw [Finset.mem_filter, Finset.mem_Icc] at hm
  obtain ⟨⟨hm1, hmx⟩, hcop⟩ := hm
  rw [Finset.mem_union]
  by_cases hsm : m ∈ Nat.smoothNumbers (W+1)
  · left
    exact Nat.mem_smoothNumbersUpTo.mpr ⟨hmx, hsm⟩
  · right
    unfold Nat.roughNumbersUpTo
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, by omega, ?_⟩
    intro hsy
    rw [Nat.mem_smoothNumbers'] at hsm hsy
    push Not at hsm
    obtain ⟨q, hq, hqm, hqW⟩ := hsm
    have hqy := hsy q hq hqm
    have hqS : q ∈ S := by
      rw [hS, Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow]
      exact ⟨⟨hqy, hq⟩, fun h => by omega⟩
    have hqn : q ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem _ hqS
    exact hq.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hqm hcop) hqn)

lemma smooth_le (W x : ℕ) :
    ((Nat.smoothNumbersUpTo x (W+1)).card : ℝ) ≤ 2 ^ (W+1) * Real.sqrt x := by
  have h1 := Nat.smoothNumbersUpTo_card_le x (W+1)
  have h2 : (W+1).primesBelow.card ≤ W + 1 := by
    unfold Nat.primesBelow
    exact (Finset.card_filter_le _ _).trans (by simp)
  have h3 : 2 ^ (W+1).primesBelow.card ≤ 2 ^ (W+1) := Nat.pow_le_pow_right (by norm_num) h2
  have h4 : (Nat.smoothNumbersUpTo x (W+1)).card ≤ 2 ^ (W+1) * x.sqrt :=
    h1.trans (Nat.mul_le_mul_right _ h3)
  calc ((Nat.smoothNumbersUpTo x (W+1)).card : ℝ) ≤ ((2 ^ (W+1) * x.sqrt : ℕ) : ℝ) := by
        exact_mod_cast h4
    _ = 2 ^ (W+1) * (x.sqrt : ℝ) := by push_cast; ring
    _ ≤ 2 ^ (W+1) * Real.sqrt x := by
        gcongr
        exact Real.nat_sqrt_le_real_sqrt

lemma rough_le (D y : ℕ) (hy : 2 ≤ y) :
    ((Nat.roughNumbersUpTo (D*y) (y+1)).card : ℝ) ≤ D * (D*y : ℕ) * Real.log 4 / Real.log y := by
  have hly : 0 < Real.log y := Real.log_pos (by exact_mod_cast hy)
  have h1 := Nat.roughNumbersUpTo_card_le (D*y) (y+1)
  set P := (D * y + 1).primesBelow \ (y+1).primesBelow with hP
  have hmem : ∀ p ∈ P, p.Prime ∧ y + 1 ≤ p := by
    intro p hp
    rw [hP, Finset.mem_sdiff, Nat.mem_primesBelow, Nat.mem_primesBelow] at hp
    exact ⟨hp.1.2, by by_contra h; exact hp.2 ⟨by omega, hp.1.2⟩⟩
  have h2 : ∀ p ∈ P, (((D*y) / p : ℕ) : ℝ) ≤ D * Real.log p / Real.log y := by
    intro p hp
    obtain ⟨hpp, hpy⟩ := hmem p hp
    have hdiv : (D*y) / p ≤ D := Nat.div_le_of_le_mul (by nlinarith)
    have hlog : Real.log y ≤ Real.log p :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) (by exact_mod_cast (by omega : y ≤ p))
    rw [le_div_iff₀ hly]
    have : (((D*y) / p : ℕ) : ℝ) ≤ D := by exact_mod_cast hdiv
    have hD : (0:ℝ) ≤ D := Nat.cast_nonneg D
    calc (((D*y) / p : ℕ) : ℝ) * Real.log y ≤ D * Real.log y := by gcongr
      _ ≤ D * Real.log p := by gcongr
  have htheta : ∑ p ∈ P, Real.log p ≤ Real.log 4 * (D*y : ℕ) := by
    have hsub : P ⊆ (D*y+1).primesBelow := Finset.sdiff_subset
    have h := Chebyshev.theta_le_log4_mul_x (x := ((D*y : ℕ) : ℝ)) (Nat.cast_nonneg _)
    rw [Chebyshev.theta_eq_sum_primesLE_log] at h
    refine le_trans ?_ h
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_lt.le)
  calc ((Nat.roughNumbersUpTo (D*y) (y+1)).card : ℝ) ≤ ((∑ p ∈ P, (D*y) / p : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = ∑ p ∈ P, (((D*y) / p : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∑ p ∈ P, (D * Real.log p / Real.log y) := Finset.sum_le_sum h2
    _ = D * (∑ p ∈ P, Real.log p) / Real.log y := by
        rw [Finset.mul_sum, Finset.sum_div]
    _ ≤ D * (Real.log 4 * (D*y : ℕ)) / Real.log y := by gcongr
    _ = D * (D*y : ℕ) * Real.log 4 / Real.log y := by ring

lemma totient_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((∏ p ∈ S, p).totient : ℝ) = ((∏ p ∈ S, p : ℕ) : ℝ) * ∏ p ∈ S, (1 - 1/(p:ℝ)) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors (∏ p ∈ S, p))
  rw [Nat.primeFactors_prod hS] at h
  push_cast at h
  rw [h]
  push_cast
  congr 1
  apply Finset.prod_congr rfl; intro p _; rw [one_div]


lemma counterexample (c1 c2 : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2) :
    ∃ n x : ℕ, 1 ≤ n ∧ 1 ≤ x ∧ c1 * Real.log n ≤ x ∧
      (relTot n x : ℝ) / n.totient < c2 * x / n := by
  set C : ℝ := 32 * Real.exp 2 with hC
  have hCpos : 0 < C := by positivity
  set D : ℕ := ⌈c1 * Real.log 4⌉₊ + 1 with hD
  have hD1 : 1 ≤ D := by omega
  have hDc : c1 * Real.log 4 ≤ D := by
    rw [hD]; push_cast
    have := Nat.le_ceil (c1 * Real.log 4)
    linarith
  set T : ℝ := C * (D * Real.log 4 + 2) / c2 with hT
  obtain ⟨W, hW⟩ := KW_unbounded T
  obtain ⟨P2, hP2⟩ : ∃ P2 : ℕ, P2 = 2 ^ (W+2) := ⟨_, rfl⟩
  set M : ℕ := P2 + W + 3 with hM
  set y : ℕ := M ^ 4 with hy
  set x : ℕ := D * y with hx
  set S := (y+1).primesBelow \ (W+1).primesBelow with hS
  have hSprime : ∀ p ∈ S, p.Prime := by
    intro p hp
    rw [hS, Finset.mem_sdiff, Nat.mem_primesBelow] at hp
    exact hp.1.2
  have hM3 : W + 3 ≤ M := by omega
  have hMW : 2 ^ (W+2) ≤ M := by rw [← hP2]; omega
  have hMy : M ≤ y := Nat.le_self_pow (by norm_num) M
  have hy3 : 3 ≤ y := by omega
  have hWy : W ≤ y := by omega
  have hyx : y ≤ x := Nat.le_mul_of_pos_left y (by omega)
  have hx1 : 1 ≤ x := by omega
  have hn1 : 1 ≤ ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hSprime p hp).pos)
  refine ⟨∏ p ∈ S, p, x, hn1, hx1, ?_, ?_⟩
  · -- c1 log n ≤ x
    have hlogn : Real.log ((∏ p ∈ S, p : ℕ) : ℝ) = ∑ p ∈ S, Real.log p := by
      push_cast
      rw [Real.log_prod]
      intro p hp
      exact_mod_cast (hSprime p hp).ne_zero
    have hsub : S ⊆ (y+1).primesBelow := Finset.sdiff_subset
    have h1 : ∑ p ∈ S, Real.log p ≤ ∑ p ∈ (y+1).primesBelow, Real.log p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_lt.le)
    have h2 := Chebyshev.theta_le_log4_mul_x (x := (y : ℝ)) (Nat.cast_nonneg _)
    rw [Chebyshev.theta_eq_sum_primesLE_log] at h2
    have h3 : Real.log ((∏ p ∈ S, p : ℕ) : ℝ) ≤ Real.log 4 * y := by
      rw [hlogn]; exact h1.trans h2
    have hxr : (x : ℝ) = D * y := by rw [hx]; push_cast; ring
    rw [hxr]
    calc c1 * Real.log ((∏ p ∈ S, p : ℕ) : ℝ) ≤ c1 * (Real.log 4 * y) := by gcongr
      _ = (c1 * Real.log 4) * y := by ring
      _ ≤ D * y := by gcongr
  · -- the ratio inequality
    set n : ℕ := ∏ p ∈ S, p with hn
    set Q : ℝ := ∏ p ∈ S, (1 - 1/(p:ℝ)) with hQ
    have hfac_pos : ∀ p ∈ S, 0 < 1 - 1/(p:ℝ) := by
      intro p hp
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hSprime p hp).two_le
      have : 1/(p:ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have hQpos : 0 < Q := Finset.prod_pos hfac_pos
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
    have htot : (n.totient : ℝ) = n * Q := totient_eq S hSprime
    have htotpos : (0:ℝ) < n.totient := by rw [htot]; positivity
    -- lower bound on Q
    have hsubW : (W+1).primesBelow ⊆ (y+1).primesBelow := by
      intro p hp; rw [Nat.mem_primesBelow] at hp ⊢; exact ⟨by omega, hp.2⟩
    have hsplit := Finset.prod_sdiff (f := fun p : ℕ => (1 - 1/(p:ℝ))⁻¹) hsubW
    rw [← hS, Finset.prod_inv_distrib, ← hQ] at hsplit
    have hmert := mertens_prod y hy3
    rw [← hsplit] at hmert
    set K := ∏ p ∈ (W+1).primesBelow, (1 - 1/(p:ℝ))⁻¹ with hK
    have hly : 0 < Real.log y := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
    -- Q⁻¹ * K ≤ C log y  →  T ≤ K ≤ Q * C * log y
    have hKQ : K ≤ Q * (C * Real.log y) := by
      have := mul_le_mul_of_nonneg_left hmert hQpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hQpos.ne', one_mul] at this
      linarith
    have hQlow : D * Real.log 4 + 2 ≤ c2 * Q * Real.log y := by
      have h1 : T ≤ Q * (C * Real.log y) := hW.trans hKQ
      rw [hT, div_le_iff₀ hc2] at h1
      have : C * (D * Real.log 4 + 2) ≤ C * (c2 * Q * Real.log y) := by nlinarith
      exact le_of_mul_le_mul_left this hCpos
    -- upper bound on relTot
    have hcount := count_le W y x
    have hsm := smooth_le W x
    have hro := rough_le D y (by omega)
    rw [← hx] at hro
    have hR : (relTot n x : ℝ) ≤ 2 ^ (W+1) * Real.sqrt x + D * x * Real.log 4 / Real.log y := by
      have : (relTot n x : ℝ) ≤ ((Nat.smoothNumbersUpTo x (W+1)).card : ℝ) +
          ((Nat.roughNumbersUpTo x (y+1)).card : ℝ) := by exact_mod_cast hcount
      linarith
    -- smooth part is small
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < x))
    have hMsq : (M:ℝ)^2 ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have : ((M^4 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hyx
      push_cast at this
      nlinarith
    have hlogy : Real.log y = 4 * Real.log M := by
      rw [hy]; push_cast; rw [Real.log_pow]; push_cast; ring
    have hlogM : Real.log M < M := by
      have := Real.log_le_sub_one_of_pos (x := (M:ℝ)) (by exact_mod_cast (by omega : 0 < M))
      linarith
    have hMW' : (2:ℝ) ^ (W+2) ≤ M := by exact_mod_cast hMW
    have hkey : 2 ^ W * Real.log y < Real.sqrt x := by
      rw [hlogy]
      have h2W : (0:ℝ) < 2 ^ W := by positivity
      calc 2 ^ W * (4 * Real.log M) < 2 ^ W * (4 * M) := by gcongr
        _ = 2 ^ (W+2) * M := by rw [pow_add]; ring
        _ ≤ M * M := by gcongr
        _ = (M:ℝ)^2 := by ring
        _ ≤ Real.sqrt x := hMsq
    have hsmall : 2 ^ (W+1) * Real.sqrt x < 2 * x / Real.log y := by
      rw [lt_div_iff₀ hly]
      calc 2 ^ (W+1) * Real.sqrt x * Real.log y = 2 * Real.sqrt x * (2 ^ W * Real.log y) := by ring
        _ < 2 * Real.sqrt x * Real.sqrt x := by gcongr
        _ = 2 * (Real.sqrt x * Real.sqrt x) := by ring
        _ = 2 * x := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have hRlt : (relTot n x : ℝ) < (D * Real.log 4 + 2) * x / Real.log y := by
      have : (D * Real.log 4 + 2) * x / Real.log y = 2 * x / Real.log y + D * x * Real.log 4 / Real.log y := by
        field_simp; ring
      rw [this]; linarith
    have hfin : (relTot n x : ℝ) < c2 * x * Q := by
      have hxpos : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
      have : (D * Real.log 4 + 2) * x / Real.log y ≤ c2 * x * Q := by
        rw [div_le_iff₀ hly]
        have := mul_le_mul_of_nonneg_right hQlow hxpos.le
        linarith
      linarith
    rw [div_lt_div_iff₀ htotpos hnpos, htot]
    have := mul_lt_mul_of_pos_right hfin hnpos
    linarith

end OMA_mo_425716_c2_aux

open OMA_mo_425716_c2_aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425716_c2.main) := by
  rintro ⟨c1, c2, hc1, hc2, h⟩
  obtain ⟨n, x, hn, hx, hlog, hlt⟩ := counterexample c1 c2 hc1 hc2
  have := h n x hn hx hlog
  linarith
