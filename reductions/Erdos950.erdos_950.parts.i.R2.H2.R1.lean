import OMAReductions.R_Erdos950_erdos_950_parts_i_R2

/-!
# From short intervals to uniform long gaps in prime rank

Sum the lower estimates on a fixed grid of consecutive cubes.
The two boundary blocks cost at most 14 x^(2/3) in total. Prime powers
are removed only once. For the classical analytic input see Huxley,
On the difference between consecutive primes (1972), or Guth and Maynard,
New large value estimates for Dirichlet polynomials, arXiv:2405.20552,
Corollary 1.3 and its proof in section 13.2.
-/

namespace OMA.R_Erdos950_erdos_950_parts_i_R2_H2_R1

open Filter Finset Real
open scoped Chebyshev

lemma count_endpoint (N : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime N) = N+1 := by
  change Nat.count Nat.Prime (Nat.nth Nat.Prime N + 1) = _
  rw [Nat.count_succ_eq_succ_count (Nat.prime_nth_prime N),
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]

lemma card_endpoint (N : ℕ) : (Nat.primesLE (Nat.nth Nat.Prime N)).card = N+1 := by
  have h := count_endpoint N
  change Nat.count Nat.Prime (Nat.nth Nat.Prime N + 1) = _ at h
  rw [Nat.count_eq_card_filter_range] at h
  have e (n : ℕ) : Icc 0 n = range (n+1) := by
    ext i
    simp only [mem_Icc, mem_range]
    omega
  rw [Nat.primesLE_eq_filter_Icc_zero, e]
  exact h

lemma rank_weight (N k : ℕ) (hk : k ≤ N) :
    θ (Nat.nth Nat.Prime N) - θ (Nat.nth Nat.Prime (N-k)) ≤
      (k : ℝ) * log (Nat.nth Nat.Prime N) := by
  let q := Nat.nth Nat.Prime
  have mono : StrictMono q := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have sub := Nat.primesLE_mono (mono.monotone (Nat.sub_le N k))
  have card : ((q N).primesLE \ (q (N-k)).primesLE).card = k := by
    rw [card_sdiff_of_subset sub, card_endpoint, card_endpoint]
    omega
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    ← sum_sdiff sub, add_sub_cancel_right]
  calc
    _ ≤ ∑ _p ∈ (q N).primesLE \ (q (N-k)).primesLE, log (q N) := by
      refine sum_le_sum fun p hp => ?_
      have h := (mem_sdiff.mp hp).1
      rw [Nat.primesLE_eq_filter_Icc_zero] at h
      obtain ⟨hi,hr⟩ := mem_filter.mp h
      apply log_le_log
      · exact_mod_cast hr.pos
      · exact_mod_cast (mem_Icc.mp hi).2
    _ = _ := by rw [sum_const, card, nsmul_eq_mul]

lemma coarse_bound (N : ℕ) (hn : 1 ≤ N) :
    (Nat.nth Nat.Prime N : ℝ) ≤ 8 * N * log (Nat.nth Nat.Prime N) := by
  let x := (Nat.nth Nat.Prime N : ℝ)
  have hp : 2 ≤ x := by unfold x; exact_mod_cast (Nat.prime_nth_prime N).two_le
  have hx : 0 < x := by linarith
  have hlog : 0 < log x := log_pos (by linarith)
  have h := Chebyshev.pi_ge (Nat.nth Nat.Prime N)
  rw [count_endpoint, Nat.cast_add, Nat.cast_one, div_le_iff₀ hlog] at h
  change x * log 2 - log (x+1) ≤ ((N : ℝ)+1) * log x at h
  have hl : log (x+1) ≤ 2 * log x := by
    have h' := log_le_log (show 0 < x+1 by linarith) (show x+1 ≤ x*x by nlinarith)
    rw [Real.log_mul hx.ne' hx.ne'] at h'
    linarith
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have h2 : 1/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  change x ≤ 8 * N * log x
  nlinarith [mul_le_mul_of_nonneg_left h2 hx.le, mul_le_mul_of_nonneg_right hn' hlog.le]

/-- Only elementary Chebyshev bounds are needed to pass to rank. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
    log (Nat.nth Nat.Prime N) ≤ (1+δ) * log N ∧
    (Nat.nth Nat.Prime N : ℝ) ≤ 16 * N * log N

/-- Only one disjoint grid of intervals is needed. This is the lower
half of the short-interval prime number theorem on consecutive cubes. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
    ((m : ℝ)+1)^3 - (m : ℝ)^3 ≤ (1+δ) * (ψ (((m : ℝ)+1)^3) - ψ ((m : ℝ)^3))

lemma endpoint_tendsto : Tendsto (fun N : ℕ => (Nat.nth Nat.Prime N : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop

theorem elementary_envelope : H1 := by
  intro δ hδ
  let d := min δ 1
  have hd : 0 < d := lt_min hδ one_pos
  have h1 : d ≤ 1 := min_le_right _ _
  have ht : Tendsto (fun N : ℕ => 8 * log (Nat.nth Nat.Prime N)) atTop atTop :=
    (tendsto_log_atTop.comp endpoint_tendsto).const_mul_atTop (by norm_num)
  have tiny := Real.isLittleO_log_id_atTop.bound
    (show 0 < d / (8 * (1+d)) by positivity)
  filter_upwards [ht.eventually tiny, eventually_ge_atTop 1] with N h hn
  let x := (Nat.nth Nat.Prime N : ℝ)
  have hp : 1 < x := by unfold x; exact_mod_cast (Nat.prime_nth_prime N).one_lt
  have hl := Real.log_pos hp
  have nx : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have np : (0 : ℝ) < N := by linarith
  have nl := Real.log_nonneg nx
  change ‖log (8 * log x)‖ ≤ d / (8 * (1+d)) * ‖id (8 * log x)‖ at h
  rw [id_eq, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 8 * log x)] at h
  have ht' := (le_abs_self _).trans h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at ht'
  have co : x ≤ 8 * N * log x := coarse_bound N hn
  have ht'' := Real.log_le_log (by linarith : 0 < x)
    (show x ≤ (N : ℝ) * (8 * log x) by linarith)
  rw [Real.log_mul np.ne' (by positivity)] at ht''
  have key : log x ≤ (1+d) * log N := by
    nlinarith [mul_le_mul_of_nonneg_left ht'' (by positivity : 0 ≤ 1+d)]
  constructor
  · exact key.trans (mul_le_mul_of_nonneg_right (by gcongr; exact min_le_left _ _) nl)
  have l2 : log x ≤ 2 * log N := by nlinarith
  exact co.trans (by nlinarith [mul_le_mul_of_nonneg_left l2 np.le])

lemma two_thirds_cube {t : ℝ} (ht : 0 ≤ t) :
    (t ^ ((2 : ℝ)/3))^3 = t^2 := by
  rw [← Real.rpow_mul_natCast ht, show ((2 : ℝ)/3)*(↑(3 : ℕ)) = ↑(2 : ℕ) by norm_num,
    Real.rpow_natCast]

lemma cube_floor (X : ℕ) (hx : 1 ≤ X) :
    ∃ m : ℕ, 1 ≤ m ∧ m^3 ≤ X ∧ X < (m+1)^3 := by
  have ex : ∃ j : ℕ, X < j^3 :=
    ⟨X+1, lt_of_lt_of_le (Nat.lt_succ_self _) (by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos X) (by decide : 1 ≤ 3))⟩
  have hu := Nat.find_spec ex
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by
    intro e
    rw [e] at hu
    norm_num at hu)
  rw [hm] at hu
  refine ⟨m, ?_, le_of_not_gt (Nat.find_min ex (show m < Nat.find ex by omega)), hu⟩
  by_contra! h
  rw [show m = 0 by omega] at hu
  norm_num at hu
  omega

lemma cube_width (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℝ)+1)^3 - (m : ℝ)^3 ≤ 7 * (m : ℝ)^2 := by
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

/-- Sum over complete cubes. At the lower endpoint a single cut block
is charged at its full width. Below the threshold use monotonicity. -/
lemma cube_chain (F : ℝ → ℝ) (mono : Monotone F) (A : ℕ) (C : ℝ) (hc : 0 ≤ C)
    (step : ∀ m : ℕ, A ≤ m →
      ((m : ℝ)+1)^3 - (m : ℝ)^3 ≤ C * (F (((m : ℝ)+1)^3) - F ((m : ℝ)^3)))
    (a : ℝ) (ha : 0 ≤ a) (m : ℕ) (hm : a ≤ (m : ℝ)^3) :
    (m : ℝ)^3 - a ≤ C * (F ((m : ℝ)^3) - F a) + (A : ℝ)^3 + 7 * (m : ℝ)^2 := by
  induction m with
  | zero =>
    have pos := mul_nonneg hc (sub_nonneg.mpr (mono hm))
    norm_num at *
    linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) A) 3]
  | succ m ih =>
    have pos := mul_nonneg hc (sub_nonneg.mpr (mono hm))
    by_cases h : A ≤ m
    · have s := step m h
      push_cast at hm pos ⊢
      by_cases hh : a ≤ (m : ℝ)^3
      · nlinarith [ih hh, Nat.cast_nonneg (α := ℝ) m]
      have w : ((m : ℝ)+1)^3 - (m : ℝ)^3 ≤ 7 * ((m : ℝ)+1)^2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) A) 3]
    have he : ((↑(m+1) : ℝ))^3 ≤ (A : ℝ)^3 := by
      exact_mod_cast Nat.pow_le_pow_left (show m+1 ≤ A by omega) 3
    linarith [sq_nonneg ((↑(m+1) : ℝ))]

lemma telescope (h : H2) (δ : ℝ) (hd : 0 < δ) :
    ∃ A : ℕ, ∀ X a : ℕ, 1 ≤ X → a ≤ X →
      (X : ℝ) - a ≤ (1+δ) * (ψ X - ψ a) + (A : ℝ)^3 + 14 * (X : ℝ)^((2 : ℝ)/3) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (h δ hd)
  refine ⟨A, fun X a hx ha => ?_⟩
  obtain ⟨m,hm,ml,mu⟩ := cube_floor X hx
  have low : (m : ℝ)^3 ≤ X := by exact_mod_cast ml
  have high : (X : ℝ) < ((m : ℝ)+1)^3 := by exact_mod_cast mu
  have bound : (m : ℝ)^2 ≤ (X : ℝ)^((2 : ℝ)/3) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [two_thirds_cube (by positivity), ← pow_mul, mul_comm (2 : ℕ), pow_mul]
    gcongr
  have w := cube_width m hm
  by_cases h' : (a : ℝ) ≤ (m : ℝ)^3
  · have v := cube_chain Chebyshev.psi Chebyshev.psi_mono A (1+δ) (by positivity)
      hA a (by positivity) m h'
    have hz := mul_le_mul_of_nonneg_left (Chebyshev.psi_mono low)
      (show 0 ≤ 1+δ by positivity)
    linarith
  have pos := mul_nonneg (show 0 ≤ 1+δ by positivity)
    (sub_nonneg.mpr (Chebyshev.psi_mono (show (a : ℝ) ≤ X by exact_mod_cast ha)))
  linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) A) 3, sq_nonneg (m : ℝ)]

lemma remove_higher_powers :
    ∀ᶠ t : ℝ in atTop, ψ t - θ t ≤ t^((2 : ℝ)/3) := by
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/6)).bound
    (show (0 : ℝ) < 1/2 by norm_num)
  filter_upwards [small, eventually_ge_atTop 1] with t h ht
  have tp : 0 < t := by linarith
  rw [Real.norm_of_nonneg (Real.log_nonneg ht), Real.norm_of_nonneg (by positivity)] at h
  apply (Chebyshev.psi_sub_theta_le ht).trans
  rw [Real.sqrt_eq_rpow, show (2 : ℝ)/3 = 1/2 + 1/6 by norm_num, Real.rpow_add tp]
  linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ t^((1 : ℝ)/2))]

lemma long_rank_budget (δ : ℝ) (hd : 0 < δ) (N k t : ℝ)
    (hk : 0 ≤ k) (ht : 0 ≤ t) (hsize : t ≤ 16 * N * log N)
    (hlong : N^2 ≤ k^3) (hl : 256 / δ^3 ≤ log N) :
    t^((2 : ℝ)/3) ≤ δ * k * log N := by
  have logpos : 0 < log N := lt_of_lt_of_le (by positivity) hl
  have coeff := (div_le_iff₀ (by positivity : 0 < δ^3)).mp hl
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
  rw [two_thirds_cube ht]
  calc
    _ ≤ (16 * N * log N)^2 := by gcongr
    _ = 256 * N^2 * (log N)^2 := by ring
    _ ≤ (log N * δ^3) * k^3 * (log N)^2 := by gcongr
    _ = _ := by ring

lemma long_distance (h : H2) (δ : ℝ) (hd : 0 < δ) :
    ∃ A : ℕ, ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, k ≤ N →
      (Nat.nth Nat.Prime N : ℝ) - Nat.nth Nat.Prime (N-k) ≤
        (1+δ) * ((k : ℝ) * log (Nat.nth Nat.Prime N) +
          (Nat.nth Nat.Prime N : ℝ)^((2 : ℝ)/3)) + (A : ℝ)^3 +
          14 * (Nat.nth Nat.Prime N : ℝ)^((2 : ℝ)/3) := by
  obtain ⟨A,chain⟩ := telescope h δ hd
  refine ⟨A, ?_⟩
  filter_upwards [endpoint_tendsto.eventually remove_higher_powers] with N hn
  intro k hk
  let q := Nat.nth Nat.Prime
  have le : q (N-k) ≤ q N :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.sub_le _ _)
  apply (chain (q N) (q (N-k)) (Nat.prime_nth_prime N).pos le).trans
  have hc : ψ (q N) - ψ (q (N-k)) ≤
      (k : ℝ) * log (q N) + (q N : ℝ)^((2 : ℝ)/3) := by
    linarith [rank_weight N k hk, Chebyshev.theta_le_psi (q (N-k))]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity)) le_rfl) le_rfl

lemma budget_algebra (δ ε A B E T : ℝ) (hd : 0 < δ) (h1 : δ ≤ 1)
    (he : 20*δ ≤ ε) (hp : 0 ≤ T) (ha : A ≤ δ*T)
    (hb : B ≤ (1+δ)*T) (hc : E ≤ δ*T) :
    (1+δ) * (B+E) + A + 14*E ≤ (1+ε)*T := by
  calc
    _ ≤ (1+δ) * ((1+δ)*T+δ*T) + δ*T + 14*(δ*T) := by gcongr
    _ = (1+18*δ+2*δ^2)*T := by ring
    _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ hp; nlinarith

theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_parts_i_R2.H2 := by
  intro h1 h2 ε he
  let δ := min (ε/20) 1
  have hd : 0 < δ := lt_min (by positivity) one_pos
  have d1 : δ ≤ 1 := min_le_right _ _
  have de : 20 * δ ≤ ε := by linarith [show δ ≤ ε/20 from min_le_left _ _]
  obtain ⟨A,dist⟩ := long_distance h2 δ hd
  have ht : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h1 δ hd, dist, ht.eventually_ge_atTop (256/δ^3),
    ht.eventually_ge_atTop ((A : ℝ)^3/δ), eventually_ge_atTop 1] with N env bound big ha hn
  intro k hk hr
  have hp : 0 < log (N : ℝ) := lt_of_lt_of_le (by positivity) big
  have kp : 1 ≤ k := by
    by_contra! hz
    have := (one_le_pow₀ hn : 1 ≤ N^2)
    rw [show k = 0 by omega] at hr
    norm_num at hr
    omega
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast kp
  have threshold : (A : ℝ)^3 ≤ δ * ((k : ℝ) * log N) := by
    have t := (div_le_iff₀ hd).mp ha
    have j := mul_le_mul_of_nonneg_right hkr hp.le
    nlinarith [mul_le_mul_of_nonneg_left j hd.le]
  have hE := long_rank_budget δ hd N k (Nat.nth Nat.Prime N)
    (by positivity) (by positivity) env.2 (by exact_mod_cast hr) big
  rw [mul_assoc δ] at hE
  have hB : (k : ℝ) * log (Nat.nth Nat.Prime N) ≤ (1+δ) * ((k : ℝ) * log N) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left env.1 (by positivity)
  apply (bound k hk).trans
  rw [mul_left_comm (k : ℝ) (1+ε)]
  exact budget_algebra δ ε _ _ _ _ hd d1 de (by positivity) threshold hB hE

end OMA.R_Erdos950_erdos_950_parts_i_R2_H2_R1

