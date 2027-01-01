import OMAStatements.S_mo_254483_c2

open Finset Real Chebyshev OMA.S_mo_254483_c2

private lemma prime_value {p : ℕ} (hp : p.Prime) :
    quasiLambda 1 p = -log p := by
  simp [quasiLambda, hp.divisors, filter_insert, filter_singleton, hp.one_lt, ArithmeticFunction.moebius_apply_prime hp]

private lemma diagonal {N : ℕ} (hN : 0 < N) :
    residueMomentAtReal N N 1 = ∑ n ∈ Icc 1 N, (quasiLambda 1 n)^2 := by
  unfold residueMomentAtReal residueMoment
  rw [Nat.floor_natCast]
  have maps : ∀ n ∈ Icc 1 N, n % N ∈ range N :=
    fun n _ => mem_range.mpr (Nat.mod_lt n hN)
  rw [← sum_fiberwise_of_maps_to maps (fun n => (quasiLambda 1 n)^2)]
  refine sum_congr rfl fun a _ => ?_
  let s := (Icc 1 N).filter (fun n => n % N = a)
  change (∑ n ∈ s, quasiLambda 1 n)^2 = ∑ n ∈ s, (quasiLambda 1 n)^2
  by_cases hs : s.Nonempty
  · obtain ⟨b,hb⟩ := hs
    have he : s = {b} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨hb, fun c hc => ?_⟩
      simp only [s, mem_filter, mem_Icc] at hb hc
      by_cases hb' : b = N <;> by_cases hc' : c = N
      · omega
      · rw [hb', Nat.mod_self] at hb
        rw [Nat.mod_eq_of_lt (by omega : c < N)] at hc
        omega
      · rw [hc', Nat.mod_self] at hc
        rw [Nat.mod_eq_of_lt (by omega : b < N)] at hb
        omega
      · rw [Nat.mod_eq_of_lt (by omega : c < N)] at hc
        rw [Nat.mod_eq_of_lt (by omega : b < N)] at hb
        omega
    rw [he, sum_singleton, sum_singleton]
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty, sum_empty]
    norm_num

private lemma mass (m : ℕ) (hm : (100 : ℝ) ≤ m) :
    (↑(m^4 : ℕ) : ℝ) / 4 ≤ theta (↑(m^4 : ℕ)) - theta m := by
  have mp : (0 : ℝ) < m := by linarith
  have h := theta_ge (m^4)
  push_cast at h ⊢
  rw [show (m : ℝ)^4 = ((m : ℝ)^2)^2 by ring, sqrt_sq (sq_nonneg _),
      ← pow_mul, show 2 * 2 = 4 by rfl, log_pow] at h
  norm_num at h
  have h1 : log ((m : ℝ)^4 + 1) ≤ 4 * m := by
    calc
      _ ≤ log (((m : ℝ)+1)^4) := log_le_log (by positivity)
        (by nlinarith [sq_nonneg (m : ℝ), pow_pos mp 3])
      _ ≤ _ := by
        rw [log_pow]
        norm_num
        linarith [log_le_sub_one_of_pos (x := (m : ℝ)+1) (by positivity)]
  have h2 := theta_le_log4_mul_x mp.le
  rw [show (4 : ℝ) = 2^2 by norm_num, log_pow] at h2
  norm_num at h2
  have h3 : (m : ℝ) ≤ (m : ℝ)^3 := by
    exact le_self_pow₀ (by linarith) (by decide)
  linarith [sq_nonneg (m : ℝ), mul_le_mul_of_nonneg_right (show (0.6 : ℝ) ≤ log 2 by linarith [log_two_gt_d9])
              (show 0 ≤ (m : ℝ)^4 by positivity),
            mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos mp) (sq_nonneg (m : ℝ)),
            mul_le_mul_of_nonneg_right log_two_lt_d9.le mp.le,
            mul_le_mul_of_nonneg_right hm (pow_pos mp 3).le]

private lemma large_primes {m N : ℕ} (hm : 0 < m) (hle : m ≤ N) :
    log m * (theta N - theta m) ≤ residueMomentAtReal N N 1 := by
  rw [diagonal (hm.trans_le hle), theta_eq_sum_primesLE_log, theta_eq_sum_primesLE_log,
      ← eq_sub_of_add_eq (sum_sdiff (f := fun p : ℕ => log p) (Nat.primesLE_mono hle)), mul_sum]
  calc
    _ ≤ ∑ p ∈ N.primesLE \ m.primesLE, (quasiLambda 1 p)^2 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
      obtain ⟨_,hp'⟩ := Nat.mem_primesLE.mp ha
      have lt : m < p := lt_of_not_ge fun he => hb (Nat.mem_primesLE.mpr ⟨he,hp'⟩)
      rw [prime_value hp', neg_sq, sq]
      exact mul_le_mul_of_nonneg_right
        (log_le_log (by exact_mod_cast hm) (by exact_mod_cast lt.le))
        (log_nonneg (by exact_mod_cast hp'.one_le))
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro p hp
      obtain ⟨hle',hp'⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
      exact mem_Icc.mpr ⟨hp'.one_le, hle'⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254483_c2.main) := by
  rintro ⟨C,hC,X,h⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (max 100 (max X (exp (4*C))))
  simp only [max_lt_iff] at hm
  have mp : (0 : ℝ) < m := by linarith [hm.1]
  have ml : 4*C < log m := (lt_log_iff_exp_lt mp).mpr hm.2.2
  let N := m^4
  have mn : m ≤ N := le_self_pow₀ (by exact_mod_cast (show (1 : ℝ) ≤ m by linarith [hm.1]))
    (by decide)
  have np : 0 < N := lt_of_lt_of_le (by exact_mod_cast mp) mn
  have nr : (0 : ℝ) < N := by exact_mod_cast np
  have nx : X ≤ N := hm.2.1.le.trans (by exact_mod_cast mn)
  have upper := h N N 1 nx nr np le_rfl le_rfl (div_self nr.ne').le (by exact_mod_cast np)
  rw [show C * (N : ℝ)^2 / N = C * N by field_simp] at upper
  have lower := (mul_le_mul_of_nonneg_left (mass m hm.1.le)
    (show 0 ≤ log m by linarith)).trans (large_primes (by exact_mod_cast mp) mn)
  change log m * ((N : ℝ) / 4) ≤ _ at lower
  linarith [mul_lt_mul_of_pos_right ml nr]
