import OMAStatements.S_mo_388695_c2
/-
# Proof sketch: the answer to Stanley's question is "no"

Notation. `T_u q (z) = q(z+1) - u q(z-1)`, so `f_{j+1,n} = T_{u_j} ⋯ T_{u_1} z^n`. On coefficients,
`T_u q = D q + (1-u) q(z-1)` with `D q (z) = q(z+1) - q(z-1)`; the coefficient of `z^k` in `D q` is
`d_k = 2 Σ_{j-k odd} C(j,k) q_j = 2(k+1) q_{k+1} + (terms with q_{k+3}, q_{k+5}, …)`, and the top
coefficient of `T_u q` is `(1-u) q_n`.

1. Invariant. For a polynomial `q` of degree `≤ n` with coefficients `c_k`, `Q(n,i,K)` says:
   `c_k ≠ 0` for `n-i ≤ k ≤ n`; `|c_{n-i}| ≥ K |c_{n-i+1}|` (if `i > 0`); and
   `|c_{k+1}|² ≥ K |c_k| |c_{k+2}|` for `n-i ≤ k ≤ n-2`. So the top `i` "root radii"
   `ρ_k = |c_k/c_{k+1}|` are `≥ K` and grow by factors `≥ K`.
2. One step (`step`). If `Q(n,i,K)` holds, `i < n` and `K ≥ 64·4^{n+1}`, then for every `u` on the
   unit circle close enough to `1` (and `≠ 1`), `T_u q` satisfies `Q(n,i+1,K/8)`. Reason: in the
   window the higher terms of `d_k` are at most `4^{n+1}|q_{k+1}|/K ≤ |q_{k+1}|/64`, so
   `d_k = 2(k+1) q_{k+1}(1+η)` with `|η| ≤ 1/128`; hence the ratio conditions for `D q` hold with
   room to spare (strict inequalities), the new top coefficient `(1-u) c_n` tends to `0`, and all
   coefficients of `T_u q` depend continuously on `u`.
3. The sequence (`useq`). Operator number `j = k² + i + 1` with `i < k` serves degree `k` at step
   `i`: it is chosen by step 2 for the polynomial `f_{j,k}` (which depends only on earlier
   operators); all other `u_j` are `-1`. Every `u_j` has modulus `1` and is `≠ 1`. Starting from
   `Q(k,0,·)` (just `c_k ≠ 0`), after the `k` serving operators `p = f_{k²+k+1,k}` satisfies
   `Q(k,k,K_k)` with `K_k = 4^{2k+10}`: all coefficients are nonzero and `ρ_{l+1} ≥ K_k ρ_l`.
4. Roots of such `p` (`root_near`, `roots_lac`). On `|z| ∈ [ρ_l/2, 3ρ_l/2]` the two terms
   `c_l z^l + c_{l+1} z^{l+1} = c_{l+1} z^l (z - z_l)` (`z_l = -c_l/c_{l+1}`) dominate: the rest is
   `≤ (n+1)(2/K)(|c_l||z|^l + |c_{l+1}||z|^{l+1})`. By the minimum modulus principle (maximum
   modulus for `1/p`) `p` has a root in each disc `|z - z_l| ≤ ρ_l/2`, `l = 0, …, n-1`. These `n`
   discs are disjoint and `p` has at most `n` roots, so every root lies in one of them, and any two
   distinct roots satisfy `|z| ≤ (3/K)|z'|` or `|z'| ≤ (3/K)|z|`.
5. No scaled `cosh` (`final`). Suppose `|b p(a w + s) - cosh w| < 1/8` for `|w| ≤ 6`. Around each
   of the zeros `iπ/2, -iπ/2, 3iπ/2` of `cosh`, `|cosh| ≥ 1/4` on the circle of radius `1/2`
   (since `cosh(ζ+v) = sinh ζ sinh v` and `|sinh v - v| ≤ |v|²`), so by minimum modulus
   `g(w) = b p(a w + s)` has a zero in each of the three discs. Then `a, b ≠ 0` and we get three
   distinct roots of `p` whose mutual distances all lie in `[|a|(π-1), |a|(2π+1)]`, within a factor
   `4` of each other. With the largest of the three (in the order of step 4) called `c` and the
   others `x, y`: `|x - y| ≤ (6/K)|c|` while `|c - x| ≥ (1-3/K)|c|`, impossible for `K ≥ 100`.
6. If `main` held for `useq`, local uniform convergence on the compact disc `|w| ≤ 6` along the
   pairs `(m,n) = (k²+k+1, k)`, which tend to infinity in `ℕ × ℕ`, would contradict step 5.

Prior work: none found for this question. Alexandre Eremenko's comment on the source (the answer
depends on `u_j` and on how `m, n` tend to infinity) is what the counterexample confirms; an
internal note by another agent suggested taking `u_j` very close to `1`. The root-location and
minimum-modulus arguments above are standard.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

open Filter Topology Polynomial

namespace OMA_mo_388695_c2_aux
open OMA.S_mo_388695_c2

/-- One step of the recursion, on polynomials. -/
noncomputable def T (u : ℂ) (q : ℂ[X]) : ℂ[X] := taylor 1 q - C u * taylor (-1) q

/-- `P u n j` is the polynomial `f_{j+1,n}`. -/
noncomputable def P (u : ℕ → ℂ) (n : ℕ) : ℕ → ℂ[X]
  | 0 => X ^ n
  | j + 1 => T (u (j + 1)) (P u n j)
lemma f_eq (u : ℕ → ℂ) (n j : ℕ) (z : ℂ) : f u n (j + 1) z = (P u n j).eval z := by
  induction j generalizing z with
  | zero => simp [f, P]
  | succ j ih =>
    show f u n (j + 2) z = _
    rw [f, ih, ih]
    simp [P, T, taylor_eval, sub_eq_add_neg]

lemma coeff_taylor_sum (r : ℂ) (q : ℂ[X]) (N : ℕ) (hq : q.natDegree < N) (k : ℕ) :
    (taylor r q).coeff k = ∑ j ∈ Finset.range N, q.coeff j * (r ^ (j - k) * (j.choose k)) := by
  conv_lhs => rw [as_sum_range' q N hq]
  simp [map_sum, taylor_monomial, coeff_C_mul, coeff_X_add_C_pow]

lemma natDegree_T (u : ℂ) (q : ℂ[X]) : (T u q).natDegree ≤ q.natDegree := by
  unfold T
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [natDegree_taylor]
  · refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_taylor]

lemma coeff_T (u : ℂ) (q : ℂ[X]) (k : ℕ) :
    (T u q).coeff k = (taylor 1 q).coeff k - u * (taylor (-1) q).coeff k := by
  simp [T, coeff_C_mul]

lemma coeff_T_top (u : ℂ) (q : ℂ[X]) (n : ℕ) (hq : q.natDegree ≤ n) :
    (T u q).coeff n = (1 - u) * q.coeff n := by
  rw [coeff_T, coeff_taylor_sum 1 q (n+1) (by omega), coeff_taylor_sum (-1) q (n+1) (by omega)]
  rw [Finset.sum_eq_single n, Finset.sum_eq_single n]
  · simp; ring
  · intro j hj hjn
    have : j < n := by simp at hj; omega
    simp [Nat.choose_eq_zero_of_lt this]
  · simp
  · intro j hj hjn
    have : j < n := by simp at hj; omega
    simp [Nat.choose_eq_zero_of_lt this]
  · simp

lemma P_natDegree (u : ℕ → ℂ) (n j : ℕ) : (P u n j).natDegree ≤ n := by
  induction j with
  | zero => simp [P]
  | succ j ih => exact (natDegree_T _ _).trans ih

lemma P_coeff_top (u : ℕ → ℂ) (hu : Admissible u) (n j : ℕ) : (P u n j).coeff n ≠ 0 := by
  induction j with
  | zero => simp [P]
  | succ j ih =>
    simp only [P]
    rw [coeff_T_top _ _ _ (P_natDegree u n j)]
    refine mul_ne_zero ?_ ih
    exact sub_ne_zero.mpr (hu (j+1) (by omega)).2.symm

lemma P_congr (u v : ℕ → ℂ) (n J : ℕ) (h : ∀ l, 1 ≤ l → l ≤ J → u l = v l) :
    P u n J = P v n J := by
  induction J with
  | zero => simp [P]
  | succ J ih =>
    simp only [P]
    rw [ih (fun l h1 h2 => h l h1 (by omega)), h (J+1) (by omega) le_rfl]

/-- The invariant: the top `i` coefficient ratios of `q` (degree `≤ n`) are lacunary with
factor `K`. -/
def Q (n i : ℕ) (K : ℝ) (q : ℂ[X]) : Prop :=
  q.natDegree ≤ n ∧
  (∀ k, n ≤ k + i → k ≤ n → q.coeff k ≠ 0) ∧
  (∀ k, k + i = n → 0 < i → K * ‖q.coeff (k+1)‖ ≤ ‖q.coeff k‖) ∧
  (∀ k, n ≤ k + i → k + 2 ≤ n → K * ‖q.coeff k‖ * ‖q.coeff (k+2)‖ ≤ ‖q.coeff (k+1)‖ ^ 2)

lemma Q_ratio {n i : ℕ} {K : ℝ} {q : ℂ[X]} (hQ : Q n i K q) (hi : i ≤ n) (hK : 1 ≤ K) :
    ∀ j, n ≤ j + i → j + 1 ≤ n → K * ‖q.coeff (j+1)‖ ≤ ‖q.coeff j‖ := by
  obtain ⟨_, hnz, hlow, hmid⟩ := hQ
  intro j
  induction j with
  | zero => intro h1 h2; exact hlow 0 (by omega) (by omega)
  | succ j ih =>
    intro h1 h2
    by_cases hb : j + 1 + i = n
    · exact hlow (j+1) hb (by omega)
    · have h3 := ih (by omega) (by omega)
      have h4 := hmid j (by omega) (by omega)
      have hpos : 0 < ‖q.coeff (j+1)‖ := norm_pos_iff.mpr (hnz (j+1) (by omega) (by omega))
      have ha : 0 ≤ ‖q.coeff (j+1+1)‖ := norm_nonneg _
      have h5 : K * K * ‖q.coeff (j+1+1)‖ * ‖q.coeff (j+1)‖ ≤ ‖q.coeff (j+1)‖ * ‖q.coeff (j+1)‖ := by
        have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ K * ‖q.coeff (j+1+1)‖)
        nlinarith
      have h6 : K * K * ‖q.coeff (j+1+1)‖ ≤ ‖q.coeff (j+1)‖ := le_of_mul_le_mul_right h5 hpos
      nlinarith

lemma Q_decay {n i : ℕ} {K : ℝ} {q : ℂ[X]} (hQ : Q n i K q) (hi : i ≤ n) (hK : 1 ≤ K) :
    ∀ t m, n ≤ m + i → m + t + 1 ≤ n → K * ‖q.coeff (m+t+1)‖ ≤ ‖q.coeff m‖ := by
  have hr := Q_ratio hQ hi hK
  intro t
  induction t with
  | zero => intro m h1 h2; simpa using hr m h1 (by omega)
  | succ t ih =>
    intro m h1 h2
    have a1 := hr (m+t+1) (by omega) (by omega)
    have a2 := ih m h1 (by omega)
    have : ‖q.coeff (m + t + 1)‖ ≤ K * ‖q.coeff (m + t + 1)‖ := by
      nlinarith [norm_nonneg (q.coeff (m+t+1))]
    have e : m + (t + 1) + 1 = m + t + 1 + 1 := by omega
    rw [e]; linarith

/-- The central difference coefficients `(q(z+1) - q(z-1))`. -/
noncomputable def dd (q : ℂ[X]) (k : ℕ) : ℂ := (taylor 1 q).coeff k - (taylor (-1) q).coeff k

lemma dd_est {n i : ℕ} {K : ℝ} {q : ℂ[X]} (hQ : Q n i K q) (hi : i ≤ n) (hK : 1 ≤ K)
    (k : ℕ) (hk1 : n ≤ k + 1 + i) (hk2 : k + 1 ≤ n) :
    ‖dd q k - (2 * ((k:ℂ) + 1)) * q.coeff (k+1)‖ ≤ 4 ^ (n+1) * ‖q.coeff (k+1)‖ / K := by
  have hdeg : q.natDegree < n + 1 := by have := hQ.1; omega
  set tt : ℕ → ℂ := fun j => q.coeff j * ((1:ℂ) ^ (j - k) * (j.choose k)) -
    q.coeff j * ((-1:ℂ) ^ (j - k) * (j.choose k)) with htt
  have hsum : dd q k = ∑ j ∈ Finset.range (n+1), tt j := by
    simp only [dd, coeff_taylor_sum _ q (n+1) hdeg, htt, Finset.sum_sub_distrib]
  have hmem : k + 1 ∈ Finset.range (n+1) := by simp; omega
  rw [hsum, ← Finset.add_sum_erase _ _ hmem]
  have htk : tt (k+1) = (2 * ((k:ℂ) + 1)) * q.coeff (k+1) := by
    simp only [htt, Nat.choose_succ_self_right, show k + 1 - k = 1 by omega]
    push_cast; ring
  rw [htk, add_sub_cancel_left]
  have hdec := Q_decay hQ hi hK
  have hKpos : 0 < K := by linarith
  have hb : ∀ j ∈ (Finset.range (n+1)).erase (k+1), ‖tt j‖ ≤ 2 ^ (n+1) * ‖q.coeff (k+1)‖ / K := by
    intro j hj
    simp only [Finset.mem_erase, Finset.mem_range] at hj
    rcases lt_trichotomy j k with hjk | hjk | hjk
    · simp [htt, Nat.choose_eq_zero_of_lt hjk]; positivity
    · subst hjk; simp [htt]; positivity
    · -- j ≥ k + 2
      obtain ⟨t, rfl⟩ : ∃ t, j = (k + 1) + t + 1 := ⟨j - k - 2, by omega⟩
      have h1 := hdec t (k+1) (by omega) (by omega)
      have hq : ‖q.coeff (k + 1 + t + 1)‖ ≤ ‖q.coeff (k+1)‖ / K := by
        rw [le_div_iff₀ hKpos]; linarith
      have hc : ((k + 1 + t + 1).choose k : ℝ) ≤ 2 ^ n := by
        have := Nat.choose_le_two_pow (k + 1 + t + 1) k
        have h2 : 2 ^ (k + 1 + t + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast this.trans h2
      have hs : ‖((1:ℂ) ^ (k + 1 + t + 1 - k) - (-1:ℂ) ^ (k + 1 + t + 1 - k))‖ ≤ 2 := by
        calc _ ≤ ‖(1:ℂ) ^ (k + 1 + t + 1 - k)‖ + ‖(-1:ℂ) ^ (k + 1 + t + 1 - k)‖ := norm_sub_le _ _
          _ = 2 := by simp; norm_num
      have : tt (k + 1 + t + 1) = q.coeff (k + 1 + t + 1) * ((k + 1 + t + 1).choose k : ℂ) *
          ((1:ℂ) ^ (k + 1 + t + 1 - k) - (-1:ℂ) ^ (k + 1 + t + 1 - k)) := by
        simp only [htt]; ring
      rw [this, norm_mul, norm_mul, Complex.norm_natCast]
      calc ‖q.coeff (k + 1 + t + 1)‖ * ((k + 1 + t + 1).choose k : ℝ) *
            ‖((1:ℂ) ^ (k + 1 + t + 1 - k) - (-1:ℂ) ^ (k + 1 + t + 1 - k))‖
          ≤ (‖q.coeff (k+1)‖ / K) * 2 ^ n * 2 := by
            gcongr
        _ = 2 ^ (n+1) * ‖q.coeff (k+1)‖ / K := by ring
  calc ‖∑ j ∈ (Finset.range (n+1)).erase (k+1), tt j‖
      ≤ ∑ j ∈ (Finset.range (n+1)).erase (k+1), ‖tt j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ (Finset.range (n+1)).erase (k+1), 2 ^ (n+1) * ‖q.coeff (k+1)‖ / K :=
        Finset.sum_le_sum hb
    _ = ((Finset.range (n+1)).erase (k+1)).card * (2 ^ (n+1) * ‖q.coeff (k+1)‖ / K) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n + 1 : ℝ) * (2 ^ (n+1) * ‖q.coeff (k+1)‖ / K) := by
        gcongr
        have := Finset.card_erase_le (s := Finset.range (n+1)) (a := k+1)
        simp at this
        exact_mod_cast this
    _ ≤ 2 ^ (n+1) * (2 ^ (n+1) * ‖q.coeff (k+1)‖ / K) := by
        gcongr
        exact_mod_cast (Nat.lt_two_pow_self (n := n+1)).le
    _ = 4 ^ (n+1) * ‖q.coeff (k+1)‖ / K := by
        rw [show (4:ℝ) = 2 * 2 by norm_num, mul_pow]; ring

lemma dd_bounds {n i : ℕ} {K : ℝ} {q : ℂ[X]} (hQ : Q n i K q) (hi : i ≤ n)
    (hK : 64 * 4 ^ (n+1) ≤ K)
    (k : ℕ) (hk1 : n ≤ k + 1 + i) (hk2 : k + 1 ≤ n) :
    (127/128) * (2 * (k+1) * ‖q.coeff (k+1)‖) ≤ ‖dd q k‖ ∧
      ‖dd q k‖ ≤ (129/128) * (2 * (k+1) * ‖q.coeff (k+1)‖) := by
  have h4 : (0:ℝ) < 4 ^ (n+1) := by positivity
  have hK1 : 1 ≤ K := by nlinarith [one_le_pow₀ (show (1:ℝ) ≤ 4 by norm_num) (n := n+1)]
  have hKpos : 0 < K := by linarith
  have he := dd_est hQ hi hK1 k hk1 hk2
  have hn : ‖(2 * ((k:ℂ) + 1)) * q.coeff (k+1)‖ = 2 * (k+1) * ‖q.coeff (k+1)‖ := by
    rw [norm_mul]
    congr 1
    rw [show (2 * ((k:ℂ) + 1)) = ((2 * k + 2 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  have herr : 4 ^ (n+1) * ‖q.coeff (k+1)‖ / K ≤ (1/128) * (2 * (k+1) * ‖q.coeff (k+1)‖) := by
    rw [div_le_iff₀ hKpos]
    have hk0 : (1:ℝ) ≤ k + 1 := by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith
    have hq0 := norm_nonneg (q.coeff (k+1))
    have a1 := mul_le_mul_of_nonneg_right hK hq0
    have a2 : K * ‖q.coeff (k+1)‖ ≤ (k + 1) * (K * ‖q.coeff (k+1)‖) := by
      have : 0 ≤ K * ‖q.coeff (k+1)‖ := by positivity
      nlinarith
    nlinarith
  have t1 := norm_sub_norm_le (dd q k) ((2 * ((k:ℂ) + 1)) * q.coeff (k+1))
  have t2 := norm_sub_le_norm_sub_add_norm_sub ((2 * ((k:ℂ) + 1)) * q.coeff (k+1)) (dd q k) 0
  rw [hn] at t1
  have t3 : ‖(2 * ((k:ℂ) + 1)) * q.coeff (k+1) - dd q k‖ = ‖dd q k - (2 * ((k:ℂ) + 1)) * q.coeff (k+1)‖ :=
    norm_sub_rev _ _
  simp only [sub_zero] at t2
  rw [hn, t3] at t2
  constructor <;> linarith

lemma dd_top {n : ℕ} (q : ℂ[X]) (hq : q.natDegree ≤ n) : dd q n = 0 := by
  have := coeff_T_top 1 q n hq
  rw [coeff_T] at this
  simpa [dd] using this

lemma exists_circle_near_one (S : Set ℂ) (hS : S ∈ 𝓝 (1:ℂ)) :
    ∃ u ∈ S, ‖u‖ = 1 ∧ u ≠ 1 := by
  have hc : Tendsto (fun t : ℝ => Complex.exp (t * Complex.I)) (𝓝 0) (𝓝 1) := by
    have : Continuous (fun t : ℝ => Complex.exp (t * Complex.I)) := by fun_prop
    simpa using this.tendsto 0
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), Complex.exp ((t:ℂ) * Complex.I) ∈ S :=
    nhdsWithin_le_nhds (hc hS)
  have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1 := by
    have a : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    have b : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
      nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0:ℝ) < 1))
    exact a.and b
  obtain ⟨t, ht1, ht2, ht3⟩ := (h1.and h2).exists
  refine ⟨_, ht1, Complex.norm_exp_ofReal_mul_I t, ?_⟩
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  have hm' : (t : ℂ) = m * (2 * Real.pi) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have := hm
    field_simp at this
    linear_combination this
  have hre : t = m * (2 * Real.pi) := by exact_mod_cast hm'
  have hpi := Real.pi_gt_three
  rcases lt_trichotomy m 0 with h | h | h
  · have : (m:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    nlinarith
  · subst h; simp at hre; linarith
  · have : (1:ℝ) ≤ m := by exact_mod_cast h
    nlinarith

lemma step (n i : ℕ) (hi : i < n) (K : ℝ) (hK : 64 * 4 ^ (n+1) ≤ K) (q : ℂ[X])
    (hq : Q n i K q) : ∃ u : ℂ, ‖u‖ = 1 ∧ u ≠ 1 ∧ Q n (i+1) (K/8) (T u q) := by
  have h4 : (0:ℝ) < 4 ^ (n+1) := by positivity
  have hK1 : 1 ≤ K := by nlinarith [one_le_pow₀ (show (1:ℝ) ≤ 4 by norm_num) (n := n+1)]
  have hKpos : 0 < K := by linarith
  obtain ⟨hdeg, hnz, hlow, hmid⟩ := hq
  have hB := dd_bounds ⟨hdeg, hnz, hlow, hmid⟩ hi.le hK
  have hd0 : dd q n = 0 := dd_top q hdeg
  have hnorm : ∀ k, 0 < ‖q.coeff k‖ ↔ q.coeff k ≠ 0 := fun k => norm_pos_iff
  -- limit facts
  have L1 : ∀ k, n ≤ k + i + 1 → k < n → dd q k ≠ 0 := by
    intro k h1 h2 h
    have := (hB k (by omega) (by omega)).1
    rw [h, norm_zero] at this
    have hp : 0 < ‖q.coeff (k+1)‖ := (hnorm _).2 (hnz (k+1) (by omega) (by omega))
    have : (0:ℝ) < (127/128) * (2 * (k+1) * ‖q.coeff (k+1)‖) := by positivity
    linarith
  have L2 : ∀ k, k + (i+1) = n → K / 8 * ‖dd q (k+1)‖ < ‖dd q k‖ := by
    intro k hk
    have hdk : 0 < ‖dd q k‖ := norm_pos_iff.mpr (L1 k (by omega) (by omega))
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      have : k + 1 = n := by omega
      rw [this, hd0, norm_zero, mul_zero]; exact hdk
    · have b1 := (hB k (by omega) (by omega)).1
      have b2 := (hB (k+1) (by omega) (by omega)).2
      have r := hlow (k+1) (by omega) hpos
      have hp : 0 < ‖q.coeff (k+1)‖ := (hnorm _).2 (hnz (k+1) (by omega) (by omega))
      have hp2 := norm_nonneg (q.coeff (k+1+1))
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      push_cast at b2
      have e1 : K / 8 * ‖dd q (k+1)‖ ≤ (129/1024) * (2 * (k+2)) * (K * ‖q.coeff (k+1+1)‖) := by
        have := mul_le_mul_of_nonneg_left b2 (by positivity : (0:ℝ) ≤ K / 8)
        nlinarith
      have e2 : (129/1024) * (2 * (k+2)) * (K * ‖q.coeff (k+1+1)‖) ≤
          (129/1024) * (2 * (k+2)) * ‖q.coeff (k+1)‖ :=
        mul_le_mul_of_nonneg_left r (by positivity)
      have e3 : (129/1024) * (2 * ((k:ℝ)+2)) * ‖q.coeff (k+1)‖ <
          (127/128) * (2 * (k+1) * ‖q.coeff (k+1)‖) := by nlinarith
      linarith
  have L3 : ∀ k, n ≤ k + i + 1 → k + 2 ≤ n →
      K / 8 * ‖dd q k‖ * ‖dd q (k+2)‖ < ‖dd q (k+1)‖ ^ 2 := by
    intro k h1 h2
    have hd1 : 0 < ‖dd q (k+1)‖ := norm_pos_iff.mpr (L1 (k+1) (by omega) (by omega))
    rcases Nat.lt_or_ge (k+2) n with h3 | h3
    · have b0 := (hB k (by omega) (by omega)).2
      have b1 := (hB (k+1) (by omega) (by omega)).1
      have b2 := (hB (k+2) (by omega) (by omega)).2
      have m1 := hmid (k+1) (by omega) (by omega)
      have hp : 0 < ‖q.coeff (k+1+1)‖ := (hnorm _).2 (hnz (k+1+1) (by omega) (by omega))
      have hq1 := norm_nonneg (q.coeff (k+1))
      have hq3 := norm_nonneg (q.coeff (k+1+2))
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      push_cast at b0 b1 b2
      have e0 : 0 ≤ ‖dd q k‖ := norm_nonneg _
      have e0' : 0 ≤ ‖dd q (k+2)‖ := norm_nonneg _
      have s1 : ‖dd q k‖ * ‖dd q (k+2)‖ ≤
          ((129/128) * (2 * (k+1) * ‖q.coeff (k+1)‖)) * ((129/128) * (2 * (k+2+1) * ‖q.coeff (k+2+1)‖)) :=
        mul_le_mul b0 b2 e0' (by positivity)
      have s2 : K * (‖q.coeff (k+1)‖ * ‖q.coeff (k+2+1)‖) ≤ ‖q.coeff (k+1+1)‖ ^ 2 := by
        have : k + 1 + 2 = k + 2 + 1 := by omega
        rw [this] at m1; linarith
      have s3 : ((127/128) * (2 * (k+1+1) * ‖q.coeff (k+1+1)‖)) ^ 2 ≤ ‖dd q (k+1)‖ ^ 2 := by
        have : 0 ≤ (127/128) * (2 * ((k:ℝ)+1+1) * ‖q.coeff (k+1+1)‖) := by positivity
        exact pow_le_pow_left₀ this b1 2
      have s4 : K / 8 * ‖dd q k‖ * ‖dd q (k+2)‖ ≤
          (1/8) * (129/128)^2 * (4 * ((k+1) * (k+3))) * (K * (‖q.coeff (k+1)‖ * ‖q.coeff (k+2+1)‖)) := by
        have := mul_le_mul_of_nonneg_left s1 (by positivity : (0:ℝ) ≤ K / 8)
        nlinarith
      have s5 : (1/8) * (129/128)^2 * (4 * ((k+1) * (k+3))) * (K * (‖q.coeff (k+1)‖ * ‖q.coeff (k+2+1)‖))
          ≤ (1/8) * (129/128)^2 * (4 * ((k+1) * (k+3))) * ‖q.coeff (k+1+1)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left s2 (by positivity)
      have s6 : (1/8) * (129/128)^2 * (4 * (((k:ℝ)+1) * (k+3))) * ‖q.coeff (k+1+1)‖ ^ 2 <
          ((127/128) * (2 * (k+1+1) * ‖q.coeff (k+1+1)‖)) ^ 2 := by
        have hp2 : 0 < ‖q.coeff (k+1+1)‖ ^ 2 := by positivity
        nlinarith
      linarith
    · have : k + 2 = n := by omega
      rw [this, hd0, norm_zero, mul_zero]; positivity
  -- continuity
  have hcont : ∀ k, Tendsto (fun u : ℂ => (T u q).coeff k) (𝓝 1) (𝓝 (dd q k)) := by
    intro k
    simp only [coeff_T]
    have : Continuous (fun u : ℂ => (taylor 1 q).coeff k - u * (taylor (-1) q).coeff k) := by
      fun_prop
    simpa [dd] using this.tendsto 1
  have hnc : ∀ k, Tendsto (fun u : ℂ => ‖(T u q).coeff k‖) (𝓝 1) (𝓝 ‖dd q k‖) :=
    fun k => (hcont k).norm
  have E1 : ∀ᶠ u in 𝓝 (1:ℂ), ∀ k ∈ Finset.range n, n ≤ k + i + 1 → (T u q).coeff k ≠ 0 := by
    rw [eventually_all_finset]
    intro k hk
    by_cases hc : n ≤ k + i + 1
    · exact ((hcont k).eventually_ne (L1 k hc (by simpa using hk))).mono (fun u hu _ => hu)
    · exact Eventually.of_forall (fun u h => absurd h hc)
  have E2 : ∀ᶠ u in 𝓝 (1:ℂ), K / 8 * ‖(T u q).coeff (n - i - 1 + 1)‖ < ‖(T u q).coeff (n - i - 1)‖ :=
    Tendsto.eventually_lt ((hnc _).const_mul (K/8)) (hnc _) (L2 (n - i - 1) (by omega))
  have E3 : ∀ᶠ u in 𝓝 (1:ℂ), ∀ k ∈ Finset.range n, n ≤ k + i + 1 → k + 2 ≤ n →
      K / 8 * ‖(T u q).coeff k‖ * ‖(T u q).coeff (k+2)‖ < ‖(T u q).coeff (k+1)‖ ^ 2 := by
    rw [eventually_all_finset]
    intro k hk
    by_cases hc : n ≤ k + i + 1 ∧ k + 2 ≤ n
    · have := Tendsto.eventually_lt (((hnc k).const_mul (K/8)).mul (hnc (k+2)))
        ((hnc (k+1)).pow 2) (L3 k hc.1 hc.2)
      exact this.mono (fun u hu _ _ => hu)
    · exact Eventually.of_forall (fun u h1 h2 => absurd ⟨h1, h2⟩ hc)
  obtain ⟨u, ⟨hu1, hu2, hu3⟩, hun, hu1'⟩ := exists_circle_near_one _ (E1.and (E2.and E3))
  refine ⟨u, hun, hu1', ?_, ?_, ?_, ?_⟩
  · exact (natDegree_T u q).trans hdeg
  · intro k h1 h2
    rcases Nat.lt_or_ge k n with hk | hk
    · exact hu1 k (by simpa using hk) (by omega)
    · have : k = n := by omega
      subst this
      rw [coeff_T_top u q k hdeg]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hu1')) (hnz k (by omega) le_rfl)
  · intro k hk _
    have : k = n - i - 1 := by omega
    subst this
    exact hu2.le
  · intro k h1 h2
    exact (hu3 k (by simp; omega) (by omega) h2).le

/-- The lacunarity constant reached for degree `n`. -/
noncomputable def Kf (n : ℕ) : ℝ := 4 ^ (2 * n + 10)

/-- The constant used at step `i` for degree `n`. -/
noncomputable def Kst (n i : ℕ) : ℝ := Kf n * 8 ^ (n - i)

lemma Kst_ge (n i : ℕ) : 64 * 4 ^ (n+1) ≤ Kst n i := by
  unfold Kst Kf
  have h1 : (1:ℝ) ≤ 8 ^ (n - i) := one_le_pow₀ (by norm_num)
  have h2 : (64:ℝ) * 4 ^ (n+1) ≤ 4 ^ (2*n+10) := by
    rw [show (64:ℝ) = 4^3 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith [pow_pos (show (0:ℝ) < 4 by norm_num) (2*n+10)]

lemma Kst_succ (n i : ℕ) (h : i < n) : Kst n i / 8 = Kst n (i+1) := by
  unfold Kst
  obtain ⟨t, ht⟩ : ∃ t, n - i = t + 1 := ⟨n - i - 1, by omega⟩
  rw [ht, show n - (i+1) = t by omega, pow_succ]; ring

open scoped Classical in
/-- The choice of the operator `u_j`: if `j - 1 = k² + i` with `i < k`, the `j`-th operator serves
degree `k` at step `i`; otherwise `u_j = -1`. -/
noncomputable def choice (v : ℕ → ℂ) (j : ℕ) : ℂ :=
  if h : 1 ≤ j ∧ j - 1 - Nat.sqrt (j-1) * Nat.sqrt (j-1) < Nat.sqrt (j-1) ∧
      Q (Nat.sqrt (j-1)) (j - 1 - Nat.sqrt (j-1) * Nat.sqrt (j-1))
        (Kst (Nat.sqrt (j-1)) (j - 1 - Nat.sqrt (j-1) * Nat.sqrt (j-1)))
        (P v (Nat.sqrt (j-1)) (j-1)) then
    Classical.choose (step _ _ h.2.1 _ (Kst_ge _ _) _ h.2.2)
  else -1

lemma choice_adm (v : ℕ → ℂ) (j : ℕ) : ‖choice v j‖ = 1 ∧ choice v j ≠ 1 := by
  unfold choice
  split_ifs with h
  · have := Classical.choose_spec (step _ _ h.2.1 _ (Kst_ge _ _) _ h.2.2)
    exact ⟨this.1, this.2.1⟩
  · norm_num

lemma choice_spec (v : ℕ → ℂ) (k i : ℕ) (hik : i < k)
    (hQ : Q k i (Kst k i) (P v k (k*k+i))) :
    Q k (i+1) (Kst k (i+1)) (T (choice v (k*k+i+1)) (P v k (k*k+i))) := by
  unfold choice
  have hs : Nat.sqrt (k*k+i+1-1) = k := by
    rw [show k*k+i+1-1 = k*k+i by omega]; exact Nat.sqrt_add_eq k (by omega)
  have hi' : k*k+i+1-1 - k*k = i := by omega
  have hcond : 1 ≤ k*k+i+1 ∧ k*k+i+1-1 - Nat.sqrt (k*k+i+1-1) * Nat.sqrt (k*k+i+1-1) <
      Nat.sqrt (k*k+i+1-1) ∧
      Q (Nat.sqrt (k*k+i+1-1)) (k*k+i+1-1 - Nat.sqrt (k*k+i+1-1) * Nat.sqrt (k*k+i+1-1))
        (Kst (Nat.sqrt (k*k+i+1-1)) (k*k+i+1-1 - Nat.sqrt (k*k+i+1-1) * Nat.sqrt (k*k+i+1-1)))
        (P v (Nat.sqrt (k*k+i+1-1)) (k*k+i+1-1)) := by
    rw [hs, hi', show k*k+i+1-1 = k*k+i by omega]
    exact ⟨by omega, hik, hQ⟩
  rw [dif_pos hcond]
  have spec := (Classical.choose_spec (step _ _ hcond.2.1 _ (Kst_ge _ _) _ hcond.2.2)).2.2
  generalize Classical.choose (step _ _ hcond.2.1 _ (Kst_ge _ _) _ hcond.2.2) = c at spec ⊢
  rw [hs, hi', show k*k+i+1-1 = k*k+i by omega, Kst_succ k i hik] at spec
  exact spec

/-- Prefixes of the sequence, built one term at a time. -/
noncomputable def pre : ℕ → ℕ → ℂ
  | 0 => fun _ => 0
  | j + 1 => Function.update (pre j) j (choice (pre j) j)

/-- The counterexample sequence. -/
noncomputable def useq (j : ℕ) : ℂ := choice (pre j) j

lemma pre_eq : ∀ j l, l < j → pre j l = useq l
  | 0, l, h => absurd h (Nat.not_lt_zero _)
  | j+1, l, h => by
    simp only [pre]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · rw [Function.update_of_ne (by omega)]; exact pre_eq j l h'
    · subst h'; rw [Function.update_self]; rfl

lemma useq_adm : Admissible useq := fun _ _ => choice_adm _ _

lemma P_pre (n j : ℕ) : P (pre (j+1)) n j = P useq n j :=
  P_congr _ _ n j (fun l _ hl => pre_eq (j+1) l (by omega))

lemma path_Q (k : ℕ) : ∀ i, i ≤ k → Q k i (Kst k i) (P useq k (k*k+i)) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨P_natDegree _ _ _, ?_, ?_, ?_⟩
    · intro k' h1 h2
      have : k' = k := by omega
      subst this; exact P_coeff_top useq useq_adm _ _
    · intro k' _ h; omega
    · intro k' h1 h2; omega
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    rw [← P_pre] at h1
    have h2 := choice_spec (pre (k*k+i+1)) k i (by omega) h1
    rw [P_pre] at h2
    have e : P useq k (k*k+(i+1)) = T (useq (k*k+i+1)) (P useq k (k*k+i)) := by
      rw [show k*k+(i+1) = (k*k+i)+1 by omega]; rfl
    rw [e]
    exact h2

lemma path_final (k : ℕ) : Q k k (Kf k) (P useq k (k*k+k)) := by
  have := path_Q k k le_rfl
  simpa [Kst] using this

/-- Minimum modulus: if `|g|` at the centre is below its minimum on a circle, `g` vanishes
in the closed disc. -/
lemma exists_zero_of_small_center (g : ℂ → ℂ) (hg : Differentiable ℂ g) (c : ℂ) (r m : ℝ)
    (hr : 0 < r) (hc : ‖g c‖ < m) (hs : ∀ z, ‖z - c‖ = r → m ≤ ‖g z‖) :
    ∃ z, ‖z - c‖ ≤ r ∧ g z = 0 := by
  by_contra hne
  push Not at hne
  have hm : 0 < m := lt_of_le_of_lt (norm_nonneg _) hc
  have hd : DiffContOnCl ℂ (fun z => (g z)⁻¹) (Metric.ball c r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball c hr.ne']
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.inv (hg z)
    exact hne z (by rw [Metric.mem_closedBall, dist_eq_norm] at hz; exact hz)
  have key := Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball) hd
    (C := m⁻¹) ?_ (subset_closure (Metric.mem_ball_self hr))
  · rw [norm_inv] at key
    have hgc : 0 < ‖g c‖ := norm_pos_iff.mpr (hne c (by simp; linarith))
    have := (inv_le_inv₀ hgc hm).mp key
    linarith
  · intro z hz
    rw [frontier_ball c hr.ne', mem_sphere_iff_norm] at hz
    rw [norm_inv]
    exact inv_anti₀ hm (hs z hz)

/-- The root radii. -/
noncomputable def rho (p : ℂ[X]) (k : ℕ) : ℝ := ‖p.coeff k‖ / ‖p.coeff (k+1)‖

section lac
variable {n : ℕ} {K : ℝ} {p : ℂ[X]}

lemma lac_nz (hp : Q n n K p) (k : ℕ) (hk : k ≤ n) : p.coeff k ≠ 0 :=
  hp.2.1 k (by omega) hk

lemma rho_pos (hp : Q n n K p) (k : ℕ) (hk : k < n) : 0 < rho p k :=
  div_pos (norm_pos_iff.mpr (lac_nz hp k (by omega))) (norm_pos_iff.mpr (lac_nz hp (k+1) (by omega)))

lemma rho_step (hp : Q n n K p) (k : ℕ) (hk : k + 2 ≤ n) : K * rho p k ≤ rho p (k+1) := by
  have h0 := norm_pos_iff.mpr (lac_nz hp k (by omega))
  have h1 := norm_pos_iff.mpr (lac_nz hp (k+1) (by omega))
  have h2 := norm_pos_iff.mpr (lac_nz hp (k+2) (by omega))
  have m := hp.2.2.2 k (by omega) hk
  unfold rho
  rw [mul_div_assoc', div_le_div_iff₀ h1 h2]
  nlinarith

lemma rho_mono (hp : Q n n K p) (hK : 1 ≤ K) (k : ℕ) :
    ∀ d, k + d + 1 < n → K * rho p k ≤ rho p (k + d + 1) := by
  intro d
  induction d with
  | zero => intro h; simpa using rho_step hp k (by omega)
  | succ d ih =>
    intro h
    have a := ih (by omega)
    have b := rho_step hp (k + d + 1) (by omega)
    have c := rho_pos hp (k + d + 1) (by omega)
    have : rho p (k+d+1) ≤ K * rho p (k+d+1) := by nlinarith
    rw [show k + (d+1) + 1 = k + d + 1 + 1 by omega]
    linarith

lemma rho_lt (hp : Q n n K p) (hK : 1 ≤ K) (k l : ℕ) (hkl : k < l) (hl : l < n) :
    K * rho p k ≤ rho p l := by
  obtain ⟨d, rfl⟩ : ∃ d, l = k + d + 1 := ⟨l - k - 1, by omega⟩
  exact rho_mono hp hK k d hl

/-- Two-term estimate on the annulus around the `k`-th root radius. -/
lemma two_term (hp : Q n n K p) (hK : 2 ≤ K) (k : ℕ) (hk : k < n) (z : ℂ)
    (hz1 : rho p k / 2 ≤ ‖z‖) (hz2 : ‖z‖ ≤ 3 * rho p k / 2) :
    ‖p.eval z - (p.coeff k * z ^ k + p.coeff (k+1) * z ^ (k+1))‖ ≤
      (n + 1) * (2 / K) * (‖p.coeff k‖ * ‖z‖ ^ k + ‖p.coeff (k+1)‖ * ‖z‖ ^ (k+1)) := by
  have hK1 : 1 ≤ K := by linarith
  have hKpos : 0 < K := by linarith
  set a : ℕ → ℝ := fun j => ‖p.coeff j‖ * ‖z‖ ^ j with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => by positivity
  have hrk := rho_pos hp k hk
  -- going up
  have up1 : ∀ j, k + 1 ≤ j → j + 1 ≤ n → a (j+1) ≤ (3 / (2 * K)) * a j := by
    intro j h1 h2
    have hr := rho_lt hp hK1 k j (by omega) (by omega)
    have hcj := norm_pos_iff.mpr (lac_nz hp j (by omega))
    have hcj1 := norm_pos_iff.mpr (lac_nz hp (j+1) (by omega))
    have e : ‖z‖ * ‖p.coeff (j+1)‖ ≤ (3 / (2 * K)) * ‖p.coeff j‖ := by
      have : ‖z‖ ≤ (3 / (2 * K)) * rho p j := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      unfold rho at this
      rw [mul_div_assoc', le_div_iff₀ hcj1] at this
      linarith
    simp only [ha, pow_succ]
    have hz0 : 0 ≤ ‖z‖ ^ j := by positivity
    nlinarith [mul_le_mul_of_nonneg_left e hz0]
  have upc : ∀ d, k + 2 + d ≤ n → a (k + 2 + d) ≤ (3 / (2 * K)) * a (k+1) := by
    intro d
    induction d with
    | zero => intro h; simpa using up1 (k+1) le_rfl (by omega)
    | succ d ih =>
      intro h
      have b := up1 (k + 2 + d) (by omega) (by omega)
      have c := ih (by omega)
      have hθ : 3 / (2 * K) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have : (3 / (2 * K)) * a (k + 2 + d) ≤ a (k + 2 + d) := by
        nlinarith [ha0 (k+2+d)]
      rw [show k + 2 + (d+1) = k + 2 + d + 1 by omega]
      linarith
  -- going down
  have dn1 : ∀ j, j + 1 ≤ k → a j ≤ (2 / K) * a (j+1) := by
    intro j h1
    have hr := rho_lt hp hK1 j k (by omega) hk
    have hcj1 := norm_pos_iff.mpr (lac_nz hp (j+1) (by omega))
    have e : ‖p.coeff j‖ ≤ (2 / K) * (‖p.coeff (j+1)‖ * ‖z‖) := by
      have : rho p j ≤ (2 / K) * ‖z‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hKpos]
        nlinarith
      unfold rho at this
      rw [div_le_iff₀ hcj1] at this
      linarith
    simp only [ha, pow_succ]
    have hz0 : 0 ≤ ‖z‖ ^ j := by positivity
    nlinarith [mul_le_mul_of_nonneg_left e hz0]
  have dnc : ∀ d j, j + 1 + d = k → a j ≤ (2 / K) * a k := by
    intro d
    induction d with
    | zero => intro j h; have := dn1 j (by omega); rwa [show j + 1 = k by omega] at this
    | succ d ih =>
      intro j h
      have b := dn1 j (by omega)
      have c := ih (j+1) (by omega)
      have hθ : 2 / K ≤ 1 := by rw [div_le_one hKpos]; linarith
      have : (2 / K) * a (j+1) ≤ a (j+1) := by nlinarith [ha0 (j+1)]
      linarith
  have hbound : ∀ j ∈ ((Finset.range (n+1)).erase k).erase (k+1),
      ‖p.coeff j * z ^ j‖ ≤ (2 / K) * (a k + a (k+1)) := by
    intro j hj
    simp only [Finset.mem_erase, Finset.mem_range] at hj
    rw [norm_mul, norm_pow]
    change a j ≤ _
    have hak := ha0 k
    have hak1 := ha0 (k+1)
    have h2K : 0 ≤ 2 / K := by positivity
    rcases Nat.lt_or_ge j k with hjk | hjk
    · have := dnc (k - j - 1) j (by omega)
      nlinarith
    · have := upc (j - k - 2) (by omega)
      rw [show k + 2 + (j - k - 2) = j by omega] at this
      have h32 : 3 / (2 * K) ≤ 2 / K := by
        rw [div_le_div_iff₀ (by positivity) hKpos]; nlinarith
      nlinarith
  have hdeg : p.natDegree < n + 1 := by have := hp.1; omega
  rw [eval_eq_sum_range' hdeg]
  have hk1 : k ∈ Finset.range (n+1) := by simp; omega
  have hk2 : k + 1 ∈ (Finset.range (n+1)).erase k := by simp; omega
  rw [← Finset.add_sum_erase _ _ hk1, ← Finset.add_sum_erase _ _ hk2]
  have : p.coeff k * z ^ k + (p.coeff (k + 1) * z ^ (k + 1) +
      ∑ x ∈ ((Finset.range (n + 1)).erase k).erase (k + 1), p.coeff x * z ^ x) -
      (p.coeff k * z ^ k + p.coeff (k + 1) * z ^ (k + 1)) =
      ∑ x ∈ ((Finset.range (n + 1)).erase k).erase (k + 1), p.coeff x * z ^ x := by ring
  rw [this]
  calc ‖∑ x ∈ ((Finset.range (n + 1)).erase k).erase (k + 1), p.coeff x * z ^ x‖
      ≤ ∑ x ∈ ((Finset.range (n + 1)).erase k).erase (k + 1), ‖p.coeff x * z ^ x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ x ∈ ((Finset.range (n + 1)).erase k).erase (k + 1), (2 / K) * (a k + a (k+1)) :=
        Finset.sum_le_sum hbound
    _ = (((Finset.range (n + 1)).erase k).erase (k + 1)).card * ((2 / K) * (a k + a (k+1))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n + 1 : ℝ) * ((2 / K) * (a k + a (k+1))) := by
        have := ha0 k; have := ha0 (k+1)
        gcongr
        have h1 := Finset.card_erase_le (s := (Finset.range (n+1)).erase k) (a := k+1)
        have h2 := Finset.card_erase_le (s := Finset.range (n+1)) (a := k)
        simp at h1 h2
        exact_mod_cast h1.trans h2
    _ = _ := by simp only [ha]; ring

end lac

lemma Kf_big (n : ℕ) : 16 * (n + 1) * 2 ^ n < Kf n ∧ 100 ≤ Kf n ∧ 40 * (n+1) ≤ Kf n := by
  unfold Kf
  have h1 : (n + 1 : ℝ) ≤ 2 ^ (n+1) := by exact_mod_cast (Nat.lt_two_pow_self (n := n+1)).le
  have h2 : (4:ℝ) ^ (2*n+10) = 2 ^ (4*n+20) := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul]; ring_nf
  have h3 : (16:ℝ) * 2^(n+1) * 2^n = 2^(2*n+5) := by ring
  have h4 : (2:ℝ)^(2*n+5) < 2^(4*n+20) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have h5 : (2:ℝ)^10 ≤ 2^(4*n+20) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h6 : (0:ℝ) < 2 ^ n := by positivity
  have h7 : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  rw [h2]
  refine ⟨?_, ?_, ?_⟩
  · have : (16:ℝ) * (n+1) * 2^n ≤ 16 * 2^(n+1) * 2^n := by gcongr
    linarith
  · norm_num at h5 ⊢; linarith
  · have e1 : (40:ℝ) * (n+1) ≤ 2^(n+7) := by
      have : (2:ℝ)^(n+7) = 64 * 2^(n+1) := by ring
      nlinarith
    have e2 : (2:ℝ)^(n+7) ≤ 2^(4*n+20) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith

section lac2
variable {n : ℕ} {K : ℝ} {p : ℂ[X]}

lemma root_near (hp : Q n n K p) (hK : Kf n ≤ K) (k : ℕ) (hk : k < n) :
    ∃ ζ, p.eval ζ = 0 ∧ ‖ζ - (-(p.coeff k / p.coeff (k+1)))‖ ≤ rho p k / 2 := by
  obtain ⟨hb1, hb2, hb3⟩ := Kf_big n
  have hK2 : 2 ≤ K := by linarith
  have hKpos : 0 < K := by linarith
  set c0 := p.coeff k with hc0def
  set c1 := p.coeff (k+1) with hc1def
  set R := rho p k with hRdef
  have hc1 : c1 ≠ 0 := lac_nz hp (k+1) (by omega)
  have hX : 0 < ‖c1‖ := norm_pos_iff.mpr hc1
  have hR : 0 < R := rho_pos hp k hk
  have hc0 : ‖c0‖ = ‖c1‖ * R := by
    have hX' : ‖p.coeff (k+1)‖ ≠ 0 := hX.ne'
    simp only [hRdef, rho, hc0def, hc1def]; field_simp
  set z0 := -(c0 / c1) with hz0def
  have hz0 : ‖z0‖ = R := by rw [hz0def, norm_neg, norm_div, hRdef, rho]
  have hbin : ∀ z : ℂ, c0 * z ^ k + c1 * z ^ (k+1) = c1 * z ^ k * (z - z0) := by
    intro z; rw [hz0def]; field_simp; ring
  set E : ℝ := (n + 1) * (2 / K) with hE
  have hE0 : 0 ≤ E := by positivity
  have hE1 : E ≤ 1 / 20 := by
    rw [hE, mul_div_assoc', div_le_iff₀ hKpos]; nlinarith
  have hE2 : 8 * 2 ^ k * E < 1 := by
    have h2k : (2:ℝ) ^ k ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hk.le
    rw [hE, show 8 * 2 ^ k * ((n + 1) * (2 / K)) = 16 * (n+1) * 2 ^ k / K by ring,
      div_lt_one hKpos]
    have : (16:ℝ) * (n+1) * 2^k ≤ 16 * (n+1) * 2^n := by gcongr
    linarith
  have h2k : (0:ℝ) < 2 ^ k := by positivity
  suffices key : ∃ z, ‖z - z0‖ ≤ R / 2 ∧ p.eval z = 0 by
    obtain ⟨z, h1, h2⟩ := key; exact ⟨z, h2, h1⟩
  apply exists_zero_of_small_center (fun z => p.eval z) p.differentiable z0 (R/2)
    (‖c1‖ * (R/2) ^ k * R / 4) (by positivity)
  · -- centre
    have tt := two_term hp hK2 k hk z0 (by rw [hz0]; linarith) (by rw [hz0]; linarith)
    rw [hbin z0, sub_self, mul_zero, sub_zero, hc0, hz0] at tt
    show ‖p.eval z0‖ < _
    have e : E * (‖c1‖ * R * R ^ k + ‖c1‖ * R ^ (k + 1)) = 2 * E * (‖c1‖ * R ^ k * R) := by ring
    rw [← hE, e] at tt
    have e2 : ‖c1‖ * (R / 2) ^ k * R / 4 = (‖c1‖ * R ^ k * R) / (4 * 2 ^ k) := by
      rw [div_pow]; field_simp
    rw [e2, lt_div_iff₀ (by positivity)]
    have hY : 0 < ‖c1‖ * R ^ k * R := by positivity
    calc ‖p.eval z0‖ * (4 * 2 ^ k) ≤ 2 * E * (‖c1‖ * R ^ k * R) * (4 * 2 ^ k) := by gcongr
      _ = (8 * 2 ^ k * E) * (‖c1‖ * R ^ k * R) := by ring
      _ < 1 * (‖c1‖ * R ^ k * R) := by gcongr
      _ = _ := one_mul _
  · -- circle
    intro z hz
    have hzl : R / 2 ≤ ‖z‖ := by
      have := norm_sub_norm_le z0 z
      rw [norm_sub_rev, hz, hz0] at this; linarith
    have hzu : ‖z‖ ≤ 3 * R / 2 := by
      have := norm_sub_norm_le z z0
      rw [hz, hz0] at this; linarith
    have tt := two_term hp hK2 k hk z hzl hzu
    rw [hbin z, hc0, ← hc1def, ← hE] at tt
    show _ ≤ ‖p.eval z‖
    have hnb : ‖c1 * z ^ k * (z - z0)‖ = ‖c1‖ * ‖z‖ ^ k * (R / 2) := by
      rw [norm_mul, norm_mul, norm_pow, hz]
    have tri := norm_sub_norm_le (c1 * z ^ k * (z - z0)) (p.eval z)
    rw [norm_sub_rev, hnb] at tri
    set s := ‖z‖ with hs
    have hs0 : 0 ≤ s := norm_nonneg z
    have hsk : (R/2) ^ k ≤ s ^ k := pow_le_pow_left₀ (by positivity) hzl k
    have hsk0 : 0 ≤ s ^ k := by positivity
    have hrhs : E * (‖c1‖ * R * s ^ k + ‖c1‖ * s ^ (k + 1)) ≤ (1/20) * (‖c1‖ * s ^ k * (5 * R / 2)) := by
      have : ‖c1‖ * R * s ^ k + ‖c1‖ * s ^ (k + 1) ≤ ‖c1‖ * s ^ k * (5 * R / 2) := by
        rw [pow_succ]
        have : ‖c1‖ * s ^ k * s ≤ ‖c1‖ * s ^ k * (3 * R / 2) := by gcongr
        nlinarith
      have hpos : 0 ≤ ‖c1‖ * s ^ k * (5 * R / 2) := by positivity
      calc E * (‖c1‖ * R * s ^ k + ‖c1‖ * s ^ (k + 1)) ≤ E * (‖c1‖ * s ^ k * (5 * R / 2)) := by
            gcongr
        _ ≤ (1/20) * (‖c1‖ * s ^ k * (5 * R / 2)) := by gcongr
    have hM : 0 ≤ ‖c1‖ * s ^ k * R := by positivity
    have hmain : ‖c1‖ * s ^ k * R / 4 ≤ ‖p.eval z‖ := by nlinarith
    have : ‖c1‖ * (R / 2) ^ k * R / 4 ≤ ‖c1‖ * s ^ k * R / 4 := by gcongr
    linarith

lemma roots_lac (hp : Q n n K p) (hK : Kf n ≤ K) :
    ∀ z z', p.eval z = 0 → p.eval z' = 0 → z ≠ z' →
      ‖z‖ ≤ (3 / K) * ‖z'‖ ∨ ‖z'‖ ≤ (3 / K) * ‖z‖ := by
  obtain ⟨_, hb2, _⟩ := Kf_big n
  have hK1 : 1 ≤ K := by linarith
  have hKpos : 0 < K := by linarith
  have hex : ∀ k, ∃ ζ, k < n → (p.eval ζ = 0 ∧
      ‖ζ - (-(p.coeff k / p.coeff (k+1)))‖ ≤ rho p k / 2) := by
    intro k
    by_cases hk : k < n
    · obtain ⟨ζ, h⟩ := root_near hp hK k hk; exact ⟨ζ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose ζ hζ using hex
  have hbd : ∀ k, k < n → rho p k / 2 ≤ ‖ζ k‖ ∧ ‖ζ k‖ ≤ 3 * rho p k / 2 := by
    intro k hk
    have h := (hζ k hk).2
    have hz0 : ‖-(p.coeff k / p.coeff (k+1))‖ = rho p k := by rw [norm_neg, norm_div, rho]
    constructor
    · have := norm_sub_norm_le (-(p.coeff k / p.coeff (k+1))) (ζ k)
      rw [norm_sub_rev, hz0] at this; linarith
    · have := norm_sub_norm_le (ζ k) (-(p.coeff k / p.coeff (k+1)))
      rw [hz0] at this; linarith
  have hlt : ∀ k l, k < l → l < n → ‖ζ k‖ ≤ (3 / K) * ‖ζ l‖ ∧ ‖ζ k‖ < ‖ζ l‖ := by
    intro k l hkl hl
    have a1 := hbd k (by omega)
    have a2 := hbd l hl
    have r := rho_lt hp hK1 k l hkl hl
    have hr := rho_pos hp k (by omega)
    constructor
    · rw [div_mul_eq_mul_div, le_div_iff₀ hKpos]; nlinarith
    · nlinarith
  have hp0 : p ≠ 0 := by
    intro h; exact lac_nz hp n le_rfl (by rw [h, coeff_zero])
  set S := (Finset.range n).image ζ with hS
  have hsub : S ⊆ p.roots.toFinset := by
    intro x hx
    rw [hS, Finset.mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def]
    exact (hζ k (by simpa using hk)).1
  have hinj : Set.InjOn ζ (Finset.range n) := by
    intro k hk l hl hkl
    simp only [Finset.coe_range, Set.mem_Iio] at hk hl
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := (hlt k l h hl).2; rw [hkl] at this; exact lt_irrefl _ this
    · have := (hlt l k h hk).2; rw [hkl] at this; exact lt_irrefl _ this
  have hcardS : S.card = n := by
    rw [hS, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hcardR : p.roots.toFinset.card ≤ S.card := by
    rw [hcardS]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' p).trans hp.1)
  have hSeq := Finset.eq_of_subset_of_card_le hsub hcardR
  have hmem : ∀ z, p.eval z = 0 → ∃ k, k < n ∧ ζ k = z := by
    intro z hz
    have : z ∈ p.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def]; exact hz
    rw [← hSeq, hS, Finset.mem_image] at this
    obtain ⟨k, hk, h⟩ := this
    exact ⟨k, by simpa using hk, h⟩
  intro z z' hz hz' hne
  obtain ⟨k, hk, rfl⟩ := hmem z hz
  obtain ⟨l, hl, rfl⟩ := hmem z' hz'
  rcases lt_trichotomy k l with h | h | h
  · exact Or.inl (hlt k l h hl).1
  · subst h; exact absurd rfl hne
  · exact Or.inr (hlt l k h hk).1

end lac2

lemma top3 (K : ℝ) (hK : 100 ≤ K) (a b c : ℂ) (ha : ‖a‖ ≤ (3 / K) * ‖c‖)
    (hb : ‖b‖ ≤ (3 / K) * ‖c‖) (hab : a ≠ b) (hd : ‖c - a‖ ≤ 4 * ‖a - b‖) : False := by
  have hKpos : 0 < K := by linarith
  have ht : 3 / K ≤ 3 / 100 := by gcongr
  have ht0 : 0 ≤ 3 / K := by positivity
  have h1 := norm_sub_le a b
  have h2 := norm_sub_norm_le c a
  have hc0 := norm_nonneg c
  have hc : ‖c‖ ≤ 0 := by nlinarith
  have ha0 : ‖a‖ ≤ 0 := by nlinarith
  have hb0 : ‖b‖ ≤ 0 := by nlinarith
  have : a = 0 := norm_le_zero_iff.mp ha0
  have : b = 0 := norm_le_zero_iff.mp hb0
  exact hab (by simp_all)

lemma three_pt (K : ℝ) (hK : 100 ≤ K) (x y z : ℂ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (Lxy : ‖x‖ ≤ (3 / K) * ‖y‖ ∨ ‖y‖ ≤ (3 / K) * ‖x‖)
    (Lxz : ‖x‖ ≤ (3 / K) * ‖z‖ ∨ ‖z‖ ≤ (3 / K) * ‖x‖)
    (Lyz : ‖y‖ ≤ (3 / K) * ‖z‖ ∨ ‖z‖ ≤ (3 / K) * ‖y‖)
    (lo hi : ℝ) (h4 : hi ≤ 4 * lo)
    (dxy : lo ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ hi) (dxz : lo ≤ ‖x - z‖ ∧ ‖x - z‖ ≤ hi)
    (dyz : lo ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ hi) : False := by
  have hKpos : 0 < K := by linarith
  have ht1 : 3 / K ≤ 1 := by rw [div_le_one hKpos]; linarith
  have ht0 : 0 ≤ 3 / K := by positivity
  have tr : ∀ u v w : ℂ, ‖u‖ ≤ (3 / K) * ‖v‖ → ‖v‖ ≤ (3 / K) * ‖w‖ → ‖u‖ ≤ (3 / K) * ‖w‖ := by
    intro u v w h1 h2
    have := norm_nonneg v
    have := norm_nonneg w
    nlinarith
  have rxy := norm_sub_rev x y
  have rxz := norm_sub_rev x z
  have ryz := norm_sub_rev y z
  rcases Lxz with a | a <;> rcases Lyz with b | b
  · -- z on top
    exact top3 K hK x y z a b hxy (by linarith [dxz.2, dxy.1])
  · -- x ≤ z ≤ y : y on top
    exact top3 K hK x z y (tr x z y a b) b hxz (by linarith [dxy.2, dxz.1])
  · -- z ≤ x, y ≤ z: x on top
    exact top3 K hK y z x (tr y z x b a) a hyz (by linarith [dxy.2, dyz.1])
  · -- z below both
    rcases Lxy with c | c
    · exact top3 K hK x z y c b hxz (by linarith [dxy.2, dxz.1])
    · exact top3 K hK y z x c a hyz (by linarith [dxy.2, dyz.1])

lemma sinh_lower (v : ℂ) (hv : ‖v‖ = 1/2) : 1/4 ≤ ‖Complex.sinh v‖ := by
  have e1 := Complex.norm_exp_sub_one_sub_id_le (x := v) (by rw [hv]; norm_num)
  have e2 := Complex.norm_exp_sub_one_sub_id_le (x := -v) (by rw [norm_neg, hv]; norm_num)
  have h2 := Complex.two_sinh (x := v)
  have hid : Complex.sinh v - v =
      ((Complex.exp v - 1 - v) - (Complex.exp (-v) - 1 - (-v))) / 2 := by
    linear_combination h2 / 2
  have hb : ‖Complex.sinh v - v‖ ≤ 1/4 := by
    rw [hid, norm_div]
    have h22 : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [h22]
    have := norm_sub_le (Complex.exp v - 1 - v) (Complex.exp (-v) - 1 - (-v))
    rw [norm_neg, hv] at e2
    rw [hv] at e1
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have := norm_sub_norm_le v (Complex.sinh v)
  rw [norm_sub_rev, hv] at this
  linarith

lemma cosh_lower (ζ : ℂ) (h0 : Complex.cosh ζ = 0) (h1 : ‖Complex.sinh ζ‖ = 1) (w : ℂ)
    (hw : ‖w - ζ‖ = 1/2) : 1/4 ≤ ‖Complex.cosh w‖ := by
  have e : w = ζ + (w - ζ) := by ring
  rw [e, Complex.cosh_add, h0, zero_mul, zero_add, norm_mul, h1, one_mul]
  exact sinh_lower _ hw

lemma norm_ofReal_mul_I (x : ℝ) : ‖(x : ℂ) * Complex.I‖ = |x| := by
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma zeta_facts (x : ℝ) (hc : Real.cos x = 0) (hs : |Real.sin x| = 1) :
    Complex.cosh (x * Complex.I) = 0 ∧ ‖Complex.sinh (x * Complex.I)‖ = 1 := by
  constructor
  · rw [Complex.cosh_mul_I, ← Complex.ofReal_cos, hc, Complex.ofReal_zero]
  · rw [Complex.sinh_mul_I, ← Complex.ofReal_sin, norm_ofReal_mul_I, hs]

lemma dist_helper (wi wj : ℂ) (xi xj : ℝ) (hi : ‖wi - xi * Complex.I‖ ≤ 1/2)
    (hj : ‖wj - xj * Complex.I‖ ≤ 1/2) :
    |xi - xj| - 1 ≤ ‖wi - wj‖ ∧ ‖wi - wj‖ ≤ |xi - xj| + 1 := by
  have e : wi - wj = ((xi - xj : ℝ) : ℂ) * Complex.I + (wi - xi * Complex.I) - (wj - xj * Complex.I) := by
    push_cast; ring
  have hn := norm_ofReal_mul_I (xi - xj)
  constructor
  · have h1 : ‖((xi - xj : ℝ) : ℂ) * Complex.I‖ ≤ ‖wi - wj‖ + ‖wi - xi * Complex.I‖ + ‖wj - xj * Complex.I‖ := by
      have : ((xi - xj : ℝ) : ℂ) * Complex.I = (wi - wj) - (wi - xi * Complex.I) + (wj - xj * Complex.I) := by
        push_cast; ring
      rw [this]
      calc _ ≤ ‖(wi - wj) - (wi - xi * Complex.I)‖ + ‖wj - xj * Complex.I‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_sub_le _ _
    linarith
  · rw [e]
    calc _ ≤ ‖((xi - xj : ℝ) : ℂ) * Complex.I + (wi - xi * Complex.I)‖ + ‖wj - xj * Complex.I‖ :=
          norm_sub_le _ _
      _ ≤ ‖((xi - xj : ℝ) : ℂ) * Complex.I‖ + ‖wi - xi * Complex.I‖ + ‖wj - xj * Complex.I‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ _ := by linarith

/-- The final contradiction: a polynomial with lacunary coefficients is never uniformly within
`1/8` of `cosh` on the disc of radius `6` after an affine change of variable and a factor. -/
lemma final (n : ℕ) (K : ℝ) (hK : Kf n ≤ K) (p : ℂ[X]) (hp : Q n n K p) (a b s : ℂ)
    (H : ∀ w ∈ Metric.closedBall (0:ℂ) 6, ‖b * p.eval (a * w + s) - Complex.cosh w‖ < 1/8) :
    False := by
  obtain ⟨_, hb2, _⟩ := Kf_big n
  have hK100 : 100 ≤ K := by linarith
  set g : ℂ → ℂ := fun w => b * p.eval (a * w + s) with hg
  have hgd : Differentiable ℂ g := by
    have h1 : Differentiable ℂ (fun w : ℂ => a * w + s) :=
      (differentiable_id.const_mul a).add_const s
    exact (differentiable_const b).mul (p.differentiable.comp h1)
  have Hg : ∀ w, ‖w‖ ≤ 6 → ‖g w - Complex.cosh w‖ < 1/8 := by
    intro w hw; exact H w (by simpa using hw)
  have hpi := Real.pi_gt_three
  have hpi2 := Real.pi_lt_d2
  have zero_near : ∀ x : ℝ, Real.cos x = 0 → |Real.sin x| = 1 → |x| ≤ 5 →
      ∃ w, ‖w - x * Complex.I‖ ≤ 1/2 ∧ g w = 0 := by
    intro x hc hs hx
    obtain ⟨h0, h1⟩ := zeta_facts x hc hs
    have hnx := norm_ofReal_mul_I x
    apply exists_zero_of_small_center g hgd (x * Complex.I) (1/2) (1/8) (by norm_num)
    · have := Hg (x * Complex.I) (by rw [hnx]; linarith)
      rwa [h0, sub_zero] at this
    · intro w hw
      have hw6 : ‖w‖ ≤ 6 := by
        have := norm_sub_norm_le w (x * Complex.I); rw [hw, hnx] at this; linarith
      have h1' := Hg w hw6
      have h2' := cosh_lower _ h0 h1 w hw
      have := norm_sub_norm_le (Complex.cosh w) (g w)
      rw [norm_sub_rev] at this
      linarith
  set x1 : ℝ := Real.pi / 2 with hx1
  set x2 : ℝ := -(Real.pi / 2) with hx2
  set x3 : ℝ := Real.pi / 2 + Real.pi with hx3
  obtain ⟨w1, hw1, hg1⟩ := zero_near x1 Real.cos_pi_div_two (by rw [Real.sin_pi_div_two]; simp)
    (by rw [abs_of_pos (by positivity)]; linarith)
  obtain ⟨w2, hw2, hg2⟩ := zero_near x2 (by rw [Real.cos_neg, Real.cos_pi_div_two])
    (by rw [Real.sin_neg, Real.sin_pi_div_two]; simp)
    (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  obtain ⟨w3, hw3, hg3⟩ := zero_near x3 (by rw [Real.cos_add_pi, Real.cos_pi_div_two, neg_zero])
    (by rw [Real.sin_add_pi, Real.sin_pi_div_two]; simp)
    (by rw [abs_of_pos (by positivity)]; linarith)
  have hb : b ≠ 0 := by
    intro hb0
    have := Hg 0 (by simp)
    simp [hg, hb0] at this
    norm_num at this
  have ha : a ≠ 0 := by
    intro ha0
    have h0 := Hg 0 (by simp)
    have : g 0 = g w1 := by simp [hg, ha0]
    rw [this, hg1] at h0
    simp at h0
    norm_num at h0
  have root : ∀ w, g w = 0 → p.eval (a * w + s) = 0 := fun w h =>
    (mul_eq_zero.mp h).resolve_left hb
  have hdist : ∀ wi wj : ℂ, ‖(a * wi + s) - (a * wj + s)‖ = ‖a‖ * ‖wi - wj‖ := by
    intro wi wj; rw [← norm_mul]; congr 1; ring
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have d12 := dist_helper w1 w2 x1 x2 hw1 hw2
  have d13 := dist_helper w1 w3 x1 x3 hw1 hw3
  have d23 := dist_helper w2 w3 x2 x3 hw2 hw3
  have e12 : |x1 - x2| = Real.pi := by rw [hx1, hx2]; rw [abs_of_pos] <;> linarith
  have e13 : |x1 - x3| = Real.pi := by rw [hx1, hx3]; rw [abs_of_neg] <;> linarith
  have e23 : |x2 - x3| = 2 * Real.pi := by rw [hx2, hx3]; rw [abs_of_neg] <;> linarith
  rw [e12] at d12; rw [e13] at d13; rw [e23] at d23
  set lo := ‖a‖ * (Real.pi - 1) with hlo
  set hi := ‖a‖ * (2 * Real.pi + 1) with hhi
  have h4 : hi ≤ 4 * lo := by rw [hlo, hhi]; nlinarith
  have D : ∀ wi wj : ℂ, Real.pi - 1 ≤ ‖wi - wj‖ → ‖wi - wj‖ ≤ 2 * Real.pi + 1 →
      lo ≤ ‖(a * wi + s) - (a * wj + s)‖ ∧ ‖(a * wi + s) - (a * wj + s)‖ ≤ hi := by
    intro wi wj h1 h2
    rw [hdist, hlo, hhi]
    constructor <;> gcongr
  have D12 := D w1 w2 d12.1 (by linarith [d12.2])
  have D13 := D w1 w3 d13.1 (by linarith [d13.2])
  have D23 := D w2 w3 (by linarith [d23.1]) d23.2
  have hlo0 : 0 < lo := by rw [hlo]; apply mul_pos ha0; linarith
  have ne : ∀ u v : ℂ, lo ≤ ‖u - v‖ → u ≠ v := by
    intro u v h huv; rw [huv, sub_self, norm_zero] at h; linarith
  have L := roots_lac hp hK
  have r1 := root w1 hg1
  have r2 := root w2 hg2
  have r3 := root w3 hg3
  exact three_pt K hK100 _ _ _ (ne _ _ D12.1) (ne _ _ D13.1) (ne _ _ D23.1)
    (L _ _ r1 r2 (ne _ _ D12.1)) (L _ _ r1 r3 (ne _ _ D13.1)) (L _ _ r2 r3 (ne _ _ D23.1))
    lo hi h4 D12 D13 D23

end OMA_mo_388695_c2_aux

open OMA_mo_388695_c2_aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_388695_c2.main) := by
  intro H
  obtain ⟨a, b, s, hT⟩ := H useq useq_adm
  have hU := (tendstoLocallyUniformly_iff_forall_isCompact.mp hT) (Metric.closedBall 0 6)
    (isCompact_closedBall 0 6)
  rw [Metric.tendstoUniformlyOn_iff] at hU
  have hev := hU (1/8) (by norm_num)
  set φ : ℕ → ℕ × ℕ := fun k => (k * k + k + 1, k) with hφdef
  have hφ : Tendsto φ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro ⟨b1, b2⟩
    refine ⟨b1 + b2, fun k hk => ?_⟩
    simp only [hφdef, Prod.mk_le_mk]
    constructor <;> nlinarith
  obtain ⟨k, hk⟩ := (hφ.eventually hev).exists
  apply final k (Kf k) le_rfl (P useq k (k*k+k)) (path_final k) (a (φ k)) (b (φ k)) (s (φ k))
  intro w hw
  have h := hk w hw
  rw [dist_comm, dist_eq_norm] at h
  simpa [hφdef, f_eq] using h
