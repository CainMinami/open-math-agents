import OMAStatements.S_mo_476334_c2

open Finset Real OMA.S_mo_476334_c2

namespace MertensEstimate

/- 对数权重的两个基本估计。 -/

private lemma prime_count (p : ℕ) (hp : 1 < p) :
    (p.primeCounting : ℝ) * log p ≤ 5 * p := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp
  have h0 : 0 ≤ (p : ℝ) := by positivity
  have hs : 0 < √(p : ℝ) := by positivity
  have hl : 0 < log √(p : ℝ) := by rw [log_sqrt h0]; exact half_pos (log_pos h)
  have h4 : log 4 ≤ 3 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have ht := Chebyshev.pi_le_log4_mul_div h
  rw [Nat.floor_natCast] at ht
  have hb := mul_le_mul_of_nonneg_right ht hl.le
  rw [add_mul, div_mul_cancel₀ _ hl.ne'] at hb
  have hsq := mul_le_mul_of_nonneg_left (log_le_self hs.le) hs.le
  rw [← sq, sq_sqrt h0] at hsq
  rw [log_sqrt h0] at hb hsq
  linarith [mul_le_mul_of_nonneg_right h4 h0]

private lemma log_factors (k : ℕ) :
    (∑ q ∈ k.primeFactors, log (q : ℝ)) =
      log (↑(∏ q ∈ k.primeFactors, q) : ℝ) := by
  rw [Nat.cast_prod, log_prod]
  exact fun q hq => Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors hq).ne'

/-- 对 1 到 n 中的每个整数，把不同素因子的对数相加，再交换求和顺序。 -/
private lemma prime_sum (n : ℕ) (hn : 0 < n) :
    (∑ q ∈ n.primesLE, log (q : ℝ) / q) ≤ 2 * log n := by
  have hdouble :
      (∑ q ∈ n.primesLE, log (q : ℝ) * (↑(n / q) : ℝ)) ≤ n * log (n : ℝ) := by
    calc
      _ = ∑ q ∈ n.primesLE, ∑ k ∈ Ioc 0 n, if q ∣ k then log (q : ℝ) else 0 := by
        apply sum_congr rfl
        intro q _
        rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ _k ∈ Ioc 0 n, log (n : ℝ) := by
        rw [sum_comm]
        refine sum_le_sum fun k hk => ?_
        obtain ⟨hk0, hkn⟩ := mem_Ioc.mp hk
        have he : n.primesLE.filter (fun q => q ∣ k) = k.primeFactors := by
          ext q
          simp only [mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
          exact ⟨fun h => ⟨h.1.2, h.2, hk0.ne'⟩,
            fun h => ⟨⟨(Nat.le_of_dvd hk0 h.2.1).trans hkn, h.1⟩, h.2.1⟩⟩
        rw [← sum_filter, he, log_factors]
        have hd := Nat.prod_primeFactors_dvd k
        exact log_le_log (by exact_mod_cast Nat.pos_of_dvd_of_pos hd hk0)
          (by exact_mod_cast (Nat.le_of_dvd hk0 hd).trans hkn)
      _ = _ := by simp
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ q ∈ n.primesLE, 2 * (log (q : ℝ) * (↑(n / q) : ℝ)) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hqn, hq'⟩ := Nat.mem_primesLE.mp hq
      have hq0 := hq'.pos
      have h1 := Nat.div_pos hqn hq0
      have h2 : n ≤ 2 * (n / q) * q := by
        have h3 := Nat.mod_add_div n q
        have h4 := Nat.mod_lt n hq0
        nlinarith
      have h5 : (n : ℝ) ≤ 2 * ↑(n / q) * (q : ℝ) := by exact_mod_cast h2
      calc
        _ ≤ (2 * (↑(n / q) : ℝ) * q) * (log (q : ℝ) / q) :=
          mul_le_mul_of_nonneg_right h5 (div_nonneg (log_natCast_nonneg _) (by positivity))
        _ = _ := by field_simp
    _ ≤ _ := by rw [← mul_sum]; linarith


/- 在同一组中，若 d 整除 k，则 log k = log d + log(k/d)。
   对平方自由的 k，商的对数恰好等于其不同素因子的对数和。 -/
private def GroupCond (p n : ℕ) (s : Finset ℕ) : Prop :=
  ∀ k ∈ s, 0 < k ∧ k ≤ n ∧ Squarefree k ∧ gpf k ≤ p

private lemma expand_log {k d p : ℕ} (hk : 0 < k) (hs : Squarefree k)
    (hg : gpf k ≤ p) (hd : 0 < d) (hdv : d ∣ k) :
    log (k : ℝ) ≤ log (d : ℝ) +
      ∑ q ∈ p.primesLE, if d * q ∣ k then log (q : ℝ) else 0 := by
  have hdiv := Nat.div_dvd_of_dvd hdv
  have hm := Nat.mul_div_cancel' hdv
  have hsub : (k / d).primeFactors ⊆ p.primesLE.filter (fun q => d * q ∣ k) := by
    intro q hq
    have hmem := Nat.primeFactors_mono hdiv hk.ne' hq
    have hle : q ≤ gpf k :=
      le_trans (Finset.le_sup (f := id) hmem) (le_max_right _ _)
    refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨hle.trans hg, Nat.prime_of_mem_primeFactors hq⟩, ?_⟩
    exact hm ▸ Nat.mul_dvd_mul_left d (Nat.dvd_of_mem_primeFactors hq)
  have hl : log (k : ℝ) = log (d : ℝ) + log (↑(k / d) : ℝ) := by
    have hpos := Nat.pos_of_dvd_of_pos hdiv hk
    rw [← log_mul (by positivity) (by positivity), ← Nat.cast_mul, hm]
  rw [hl, ← sum_filter]
  refine add_le_add_right ?_ _
  have he := log_factors (k / d)
  rw [Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd hdiv hs)] at he
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => log_natCast_nonneg q)

/-- 加入一次 log k 权重。将 d 换成 d*q 后，可直接使用上一阶矩估计。 -/
private lemma log_step {p n d : ℕ} {s : Finset ℕ} {f : ℕ → ℝ} {a A : ℝ}
    (hp : 0 < p) (hd : 0 < d) (hs : GroupCond p n s) (hdv : ∀ k ∈ s, d ∣ k)
    (hl : log (d : ℝ) ≤ a * log p) (hA : 0 ≤ A) (hf : ∀ k, 0 ≤ f k)
    (bound : ∀ (e : ℕ), 0 < e → log (e : ℝ) ≤ (a + 1) * log p →
      ∀ t : Finset ℕ, GroupCond p n t → (∀ k ∈ t, e ∣ k) →
        ∑ k ∈ t, f k ≤ A * ((n : ℝ) / e)) :
    ∑ k ∈ s, log (k : ℝ) * f k ≤ ((a + 2) * log p * A) * ((n : ℝ) / d) := by
  have hlog := log_natCast_nonneg p
  have hmain := bound d hd (by linarith) s hs hdv
  let B := A * ((n : ℝ) / d)
  have hB : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ ∑ k ∈ s, (log (d : ℝ) * f k +
          ∑ q ∈ p.primesLE, if d * q ∣ k then log (q : ℝ) * f k else 0) := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨hk0, _, hsq, hg⟩ := hs k hk
      have h := mul_le_mul_of_nonneg_right (expand_log hk0 hsq hg hd (hdv k hk)) (hf k)
      simpa only [add_mul, sum_mul, ite_mul, zero_mul] using h
    _ ≤ a * log p * B + ∑ q ∈ p.primesLE, log (q : ℝ) / q * B := by
      rw [sum_add_distrib, ← mul_sum, sum_comm (s := s) (t := p.primesLE)]
      refine add_le_add ((mul_le_mul_of_nonneg_left hmain (log_natCast_nonneg d)).trans
        (mul_le_mul_of_nonneg_right hl hB)) ?_
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hqp, hq'⟩ := Nat.mem_primesLE.mp hq
      have hq0 := hq'.pos
      have hle : log (↑(d * q) : ℝ) ≤ (a + 1) * log p := by
        rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
        linarith [log_le_log (show 0 < (q : ℝ) by positivity)
          (show (q : ℝ) ≤ p by exact_mod_cast hqp)]
      have h := bound (d * q) (by positivity) hle (s.filter (fun k => d * q ∣ k))
        (fun k hk => hs k (mem_filter.mp hk).1) (fun k hk => (mem_filter.mp hk).2)
      rw [← sum_filter, ← mul_sum]
      refine (mul_le_mul_of_nonneg_left h (log_natCast_nonneg q)).trans_eq ?_
      unfold B
      rw [Nat.cast_mul]
      ring
    _ ≤ _ := by
      rw [← sum_mul]
      have h := mul_le_mul_of_nonneg_right (prime_sum p hp) hB
      unfold B at *
      linarith

private lemma moment {p n : ℕ} {s : Finset ℕ} (hp : 0 < p)
    (hs : GroupCond p n s) (hdv : ∀ k ∈ s, p ∣ k) :
    ∑ k ∈ s, log (k : ℝ) ^ 2 ≤ 12 * log p ^ 2 * ((n : ℝ) / p) := by
  have hl := log_natCast_nonneg p
  have h1 : ∀ d : ℕ, 0 < d → log (d : ℝ) ≤ (1 + 1 : ℝ) * log p →
      ∀ t : Finset ℕ, GroupCond p n t → (∀ k ∈ t, d ∣ k) →
        ∑ k ∈ t, log (k : ℝ) ≤ 4 * log p * ((n : ℝ) / d) := by
    intro d hd hld t ht hdv'
    have h := log_step (f := fun _ => 1) (A := 1) hp hd ht hdv' hld
      (by norm_num) (fun _ => by norm_num)
    norm_num at h
    apply h
    intro e _ _ u hu hev
    have hsub : u ⊆ (Ioc 0 n).filter (fun k => e ∣ k) := fun k hk =>
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hu k hk).1, (hu k hk).2.1⟩, hev k hk⟩
    have hc := card_le_card hsub
    rw [Nat.Ioc_filter_dvd_card_eq_div] at hc
    exact (Nat.cast_le.mpr hc).trans Nat.cast_div_le
  have h := log_step (a := 1) (A := 4 * log p) (f := fun k => log (k : ℝ))
    hp hp hs hdv (by simp) (by positivity) log_natCast_nonneg h1
  simp only [← sq] at h
  exact h.trans_eq (by ring)


private noncomputable def weight (k : ℕ) : ℝ :=
  |(ArithmeticFunction.moebius k : ℝ) * (gpf k).primeCounting|

private lemma weight_le (k : ℕ) : weight k ≤ (gpf k).primeCounting := by
  have h : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))
  unfold weight
  rw [abs_mul, abs_of_nonneg (show 0 ≤ ((gpf k).primeCounting : ℝ) by positivity)]
  exact mul_le_of_le_one_left (by positivity) h

private lemma gpf_mem {k : ℕ} (hk : 1 < k) : gpf k ∈ k.primeFactors := by
  obtain ⟨q, hq, he⟩ := Finset.sup_mem_of_nonempty (f := id)
    (Nat.nonempty_primeFactors.mpr hk)
  change q = _ at he
  rw [gpf, ← he, max_eq_right (Nat.prime_of_mem_primeFactors hq).one_lt.le]
  exact hq

private lemma gpf_le {k : ℕ} (hk : 1 ≤ k) : gpf k ≤ k := by
  rcases hk.eq_or_lt with h|h
  · subst k
    simp [gpf]
  exact Nat.le_of_mem_primeFactors (gpf_mem h)

private lemma weight_le_self {k : ℕ} (hk : 1 ≤ k) : weight k ≤ k := by
  apply (weight_le k).trans
  apply Nat.cast_le.mpr
  refine le_trans ?_ (gpf_le hk)
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Ioc_zero]
  simpa using card_filter_le (Ioc 0 (gpf k)) Nat.Prime

private lemma group_bound {x p : ℕ} {s : Finset ℕ} (hp : p.Prime)
    (hs : ∀ k ∈ s, k ∈ indices x ∧ 1 < k ∧ Squarefree k ∧ gpf k = p) :
    ∑ k ∈ s, log (k : ℝ) ^ 2 * weight k ≤ 60 * x * (log (p : ℝ) / p) := by
  have hp0 := hp.pos
  have hg : GroupCond p (x / p) s := by
    intro k hk
    obtain ⟨hi, hk1, hsq, he⟩ := hs k hk
    have hcut := (mem_filter.mp hi).2
    rw [he, Nat.le_div_iff_mul_le (by omega : 0 < k), mul_comm] at hcut
    exact ⟨by omega, (Nat.le_div_iff_mul_le hp0).mpr hcut, hsq, he.le⟩
  have hd : ∀ k ∈ s, p ∣ k := by
    intro k hk
    obtain ⟨_, hk1, _, he⟩ := hs k hk
    rw [← he]
    exact Nat.dvd_of_mem_primeFactors (gpf_mem hk1)
  have hl := log_natCast_nonneg p
  calc
    _ ≤ ∑ k ∈ s, log (k : ℝ) ^ 2 * p.primeCounting := by
      refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h := weight_le k
      rwa [(hs k hk).2.2.2] at h
    _ ≤ (12 * log p ^ 2 * ((↑(x / p) : ℝ) / p)) * p.primeCounting := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (moment hp0 hg hd) (by positivity)
    _ ≤ (12 * log p ^ 2 * (((x : ℝ) / p) / p)) * p.primeCounting := by
      gcongr
      exact Nat.cast_div_le
    _ = ((p.primeCounting : ℝ) * log p) * (12 * log p * (((x : ℝ) / p) / p)) := by ring
    _ ≤ (5 * p) * (12 * log p * (((x : ℝ) / p) / p)) :=
      mul_le_mul_of_nonneg_right (prime_count p hp.one_lt) (by positivity)
    _ = _ := by field_simp; ring

private lemma weighted_sum {x : ℕ} (hx : 0 < x) :
    ∑ k ∈ indices x, log (k : ℝ) ^ 2 * weight k ≤ 120 * x * log (x : ℝ) := by
  classical
  let s := (indices x).filter fun k => 1 < k ∧ Squarefree k
  have hm : ∀ k ∈ s, gpf k ∈ x.primesLE := by
    intro k hk
    obtain ⟨hi, hk1, _⟩ := mem_filter.mp hk
    exact Nat.mem_primesLE.mpr ⟨(gpf_le hk1.le).trans (mem_Icc.mp (mem_filter.mp hi).1).2,
      Nat.prime_of_mem_primeFactors (gpf_mem hk1)⟩
  calc
    _ = ∑ k ∈ s, log (k : ℝ) ^ 2 * weight k := by
      symm
      apply sum_subset (filter_subset _ _)
      intro k hk hks
      by_cases h : 1 < k
      · have hsq : ¬Squarefree k := fun he => hks (mem_filter.mpr ⟨hk, h, he⟩)
        simp [weight, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      · have hk1 := (mem_Icc.mp (mem_filter.mp hk).1).1
        have : k = 1 := by omega
        simp [this]
    _ ≤ ∑ p ∈ x.primesLE, 60 * x * (log (p : ℝ) / p) := by
      rw [← sum_fiberwise_of_maps_to hm]
      refine sum_le_sum fun p hp => group_bound (Nat.prime_of_mem_primesLE hp) ?_
      intro k hk
      obtain ⟨hk', he⟩ := mem_filter.mp hk
      obtain ⟨hi, h1, hsq⟩ := mem_filter.mp hk'
      exact ⟨hi, h1, hsq, he⟩
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (prime_sum x hx)
        (by positivity : 0 ≤ 60 * (x : ℝ))).trans_eq (by ring)


/-- 用 log(x/k²) ≤ 2√(x/k²) 去掉对数权重，误差只需求调和和。 -/
private lemma remove_log {x k : ℕ} (hx : 0 < x) (hk : 1 ≤ k) :
    log (x : ℝ) ^ 2 * weight k ≤
      8 * (log (k : ℝ) ^ 2 * weight k) + 8 * x * (k : ℝ)⁻¹ := by
  have hk0 : 0 < k := hk
  have hw : 0 ≤ weight k := abs_nonneg _
  let y := (x : ℝ) / (k : ℝ) ^ 2
  have hy : 0 ≤ y := by unfold y; positivity
  have hl : log (x : ℝ) ≤ 2 * log k + 2 * √y := by
    have hz := log_le_self (sqrt_nonneg y)
    rw [log_sqrt hy] at hz
    unfold y at hz ⊢
    rw [log_div (by positivity) (by positivity), log_pow] at hz
    push_cast at hz
    linarith
  have hs : log (x : ℝ) ^ 2 ≤ 8 * (log (k : ℝ) ^ 2 + y) := by
    calc
      _ ≤ (2 * log (k : ℝ) + 2 * √y) ^ 2 := by
        exact pow_le_pow_left₀ (log_natCast_nonneg _) hl _
      _ ≤ _ := by nlinarith [sq_nonneg (log (k : ℝ) - √y), sq_sqrt hy]
  calc
    _ ≤ 8 * (log (k : ℝ) ^ 2 + y) * weight k := mul_le_mul_of_nonneg_right hs hw
    _ = 8 * (log (k : ℝ) ^ 2 * weight k) + 8 * y * weight k := by ring
    _ ≤ 8 * (log (k : ℝ) ^ 2 * weight k) + 8 * y * k := by
      gcongr
      exact weight_le_self hk
    _ = _ := by unfold y; field_simp

private lemma total {x : ℕ} (hx : 2 ≤ x) :
    ∑ k ∈ indices x, weight k ≤ 984 * (x : ℝ) / log x := by
  have hx0 : 0 < x := by omega
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hl : 1 / 2 ≤ log (x : ℝ) := by
    have h := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    have h' := log_le_log (show (0 : ℝ) < 2 by norm_num) hx2
    norm_num at h
    linarith
  have hpos : 0 < log (x : ℝ) := by linarith
  have hh : (∑ k ∈ indices x, (k : ℝ)⁻¹) ≤ 3 * log x := by
    calc
      _ ≤ ∑ k ∈ Icc 1 x, (k : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (harmonic x : ℝ) := by rw [harmonic_eq_sum_Icc]; push_cast; rfl
      _ ≤ _ := by linarith [harmonic_le_one_add_log x]
  apply (le_div_iff₀ hpos).mpr
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = ∑ k ∈ indices x, log (x : ℝ) ^ 2 * weight k := by rw [← mul_sum]; ring
    _ ≤ ∑ k ∈ indices x, (8 * (log (k : ℝ) ^ 2 * weight k) + 8 * x * (k : ℝ)⁻¹) :=
      sum_le_sum fun k hk => remove_log hx0 (mem_Icc.mp (mem_filter.mp hk).1).1
    _ ≤ 8 * (120 * x * log (x : ℝ)) + 8 * x * (3 * log (x : ℝ)) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (weighted_sum hx0) (by norm_num))
        (mul_le_mul_of_nonneg_left hh (by positivity))
    _ = _ := by ring

end MertensEstimate

theorem OMA.solution : type_of% @OMA.S_mo_476334_c2.main := by
  intro x hx
  have h := MertensEstimate.total hx
  exact ⟨(abs_sum_le_sum_abs _ _).trans h, h⟩
