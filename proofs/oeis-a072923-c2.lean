import OMAStatements.S_oeis_a072923_c2
/-
# Proof sketch

Notation: `v_k = (1 + 1/k)ⁿ` for `1 ≤ k ≤ n`, `F(m) = 1/log m - 1/log (m+1)`, `L = log 2`.

## Part A: `a(n) ~ C₀ n`
1. `1/(k+1) ≤ log (1 + 1/k) ≤ 1/k` (`Real.one_sub_inv_le_log_of_pos`, `Real.log_le_sub_one_of_pos`).
2. For `x` with `log x ≥ 1` let `N_x(n) = #{k ≤ n : v_k ≥ x}`. If `v_k ≥ x` then `log x ≤ n/k`, so
   `k ≤ n / log x`; if `k + 1 ≤ n / log x` then `log v_k ≥ n/(k+1) ≥ log x`. Hence
   `n / log x - 2 ≤ N_x(n) ≤ n / log x` (`Nx_lower`, `Nx_upper`).
3. Bernoulli: `v_k ≥ 1 + n/k ≥ 2`, so `N_2(n) = n`. The number `cnt_m` of `k` with `⌊v_k⌋ = m` is
   `N_m - N_{m+1}`; so `|cnt_m - n F(m)| ≤ 2` for `m ≥ 3` and `cnt_2 = n - N_3` lies in
   `[n(1 - 1/log 3), n(1 - 1/log 3) + 2]`.
4. For `M ≥ 3`, `a(n) = cnt_2 + ∑_{3 ≤ p < M prime} cnt_p + R` with `0 ≤ R ≤ N_M(n) ≤ n / log M`
   (a `k` with a prime value `≥ M` has `v_k ≥ M`).
5. The terms `F(m) ≥ 0` telescope, so the series over primes converges and its tail from `M` is at
   most `1 / log M`. Together: `|a(n) - n C₀| ≤ n / log M + 2M + 2`; choosing `M` with
   `1 / log M < ε/2` and then `n` large gives `a(n)/n → C₀`, hence `a(n) ~ C₀ n` since `C₀ > 0`.
   Any `C` with `a(n) ~ C n` has `a(n)/n → C`, so `C = C₀`.

## Part B: `C₀ < 0.47` (only `0.6931471803 < L < 0.6931471808` from Mathlib is used)
* The summand at `p = 3` is `1/log 3 - 1/log 4`, so `C₀ = 1 - 1/(2L) + mid + tail` with `mid` the
  sum over primes `5 ≤ p < 4096` and `tail` the sum over primes `p ≥ 4096`.
* mid: `F(p) = log (1 + 1/p) / (log p · log (p+1))`. From the series
  `log (1 + 1/p) = ∑ 2 t^{2j+1}/(2j+1)`, `t = 1/(2p+1)` (`Real.hasSum_log_one_add_inv`),
  compared with a geometric series: `log (1 + 1/p) ≤ (12p(p+1)+1) / (6p(p+1)(2p+1))`.
  With integers `Lg p` such that `2^(Lg p) ≤ p^256` (found by bisection; only this inequality is
  used), `log p ≥ Lg p · L / 256`. Every prime passes trial division by the primes up to 61
  (`nsd`), so `mid ≤ (65536 / L²) · U / 10^18` with `U = ∑_{5 ≤ m < 4096, nsd m} ⌈…⌉`, an integer
  evaluated by the kernel (`decide +kernel`): `U = 1285091699690`.
* tail: for primes `p`, `F(p) ≤ 1/(p log² p) = log p · G(p)` with `G(x) = 1/(x log³ x)`.
  Chebyshev's bound `θ(X) ≤ X log 4` (`primorial_le_four_pow`) and summation by parts
  (induction on the upper end `X`, using `G(X+1) ≤ G(X)` and
  `G(X+1) + 1/(2 log² (X+1)) ≤ 1/(2 log² X)`, which follows from `log (X+1) - log X ≥ 1/(X+1)`)
  give `tail ≤ log 4 · (4096 G(4096) + 1/(2 log² 4096)) = 1/(864 L²) + 1/(144 L)`.
* Altogether `C₀ ≤ 1 - 1/(2L) + 65536 U/(10^18 L²) + 1/(864 L²) + 1/(144 L) ≈ 0.46637 < 0.47`.
  (Numerically `C₀ ≈ 0.4609`.)

Prior work: the conjecture is Benoit Cloitre's (OEIS A072923, 2002); Amiram Eldar's b-file;
community review issue 175124 fixed the counting convention. The constant `C₀` and this argument
are new here, as far as we found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/
namespace OMA_oeis_a072923_c2_aux

open OMA.S_oeis_a072923_c2 Real Finset

lemma log_one_add_inv_le {x : ℝ} (hx : 0 < x) :
    Real.log (1 + x⁻¹) ≤ (12 * x * (x + 1) + 1) / (6 * x * (x + 1) * (2 * x + 1)) := by
  set t : ℝ := 1 / (2 * x + 1) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by rw [ht, div_lt_one (by positivity)]; linarith
  have ht2 : t ^ 2 < 1 := by nlinarith
  have hg : HasSum (fun k : ℕ => (2 / 3 * t) * (t ^ 2) ^ k) ((2 / 3 * t) * (1 - t ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) ht2).mul_left (2 / 3 * t)
  have hs : HasSum (fun k : ℕ => (if k = 0 then 4 / 3 * t else 0) + (2 / 3 * t) * (t ^ 2) ^ k)
      (4 / 3 * t + (2 / 3 * t) * (1 - t ^ 2)⁻¹) := (hasSum_ite_eq 0 (4 / 3 * t)).add hg
  have hle := hasSum_le (fun k => ?_) (Real.hasSum_log_one_add_inv hx) hs
  · refine hle.trans (le_of_eq ?_)
    have h1t : (1 - t ^ 2)⁻¹ = (2 * x + 1) ^ 2 / (4 * x * (x + 1)) := by
      rw [inv_eq_iff_eq_inv, inv_div, ht]
      field_simp
      ring
    rw [h1t, ht]
    field_simp
    ring
  · rcases k with _ | k
    · simp only [CharP.cast_eq_zero, mul_zero, zero_add, div_one, mul_one, pow_one, if_true,
        pow_zero]
      rw [← ht]; linarith
    · simp only [Nat.add_one_ne_zero, if_false, zero_add]
      rw [← ht]
      have h3 : (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast; linarith
      have hp : t ^ (2 * (k + 1) + 1) = t * (t ^ 2) ^ (k + 1) := by ring
      rw [hp]
      have : 0 ≤ t * (t ^ 2) ^ (k + 1) := by positivity
      nlinarith

/-- Bisection for a lower bound of `log₂ x`: if `2^j ≤ x` then `2^(lg2 x s j) ≤ x`. -/
def lg2 (x : ℕ) : ℕ → ℕ → ℕ
  | 0, j => j
  | s + 1, j => if 2 ^ (j + 2 ^ s) ≤ x then lg2 x s (j + 2 ^ s) else lg2 x s j

lemma lg2_spec (x : ℕ) : ∀ s j, 2 ^ j ≤ x → 2 ^ (lg2 x s j) ≤ x ∧ j ≤ lg2 x s j
  | 0, j, h => ⟨h, le_rfl⟩
  | s + 1, j, h => by
    simp only [lg2]
    split_ifs with h'
    · have := lg2_spec x s (j + 2 ^ s) h'
      exact ⟨this.1, le_trans (Nat.le_add_right _ _) this.2⟩
    · exact lg2_spec x s j h

/-- `Lg m` is a lower bound for `256 · log₂ m`. -/
def Lg (m : ℕ) : ℕ := lg2 (m ^ 256) 12 1

lemma Lg_spec {m : ℕ} (hm : 2 ≤ m) : 2 ^ (Lg m) ≤ m ^ 256 ∧ 1 ≤ Lg m :=
  lg2_spec _ 12 1 (by
    calc 2 ^ 1 ≤ m := by simpa using hm
      _ ≤ m ^ 256 := Nat.le_self_pow (by norm_num) m)

lemma log_ge_Lg {m : ℕ} (hm : 2 ≤ m) : (Lg m : ℝ) * Real.log 2 ≤ 256 * Real.log m := by
  have h := (Lg_spec hm).1
  have h' : ((2 : ℝ)) ^ (Lg m) ≤ (m : ℝ) ^ 256 := by exact_mod_cast h
  have := Real.log_le_log (by positivity) h'
  rwa [Real.log_pow, Real.log_pow] at this

/-- Trial division by the primes up to `61`. -/
def nsd (n : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61].all
    (fun d => n % d != 0 || n ≤ d)

lemma nsd_of_prime {n : ℕ} (hp : n.Prime) : nsd n = true := by
  unfold nsd
  rw [List.all_eq_true]
  intro d hd
  have hd2 : 2 ≤ d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  by_cases h : n % d = 0
  · have : d ∣ n := Nat.dvd_of_mod_eq_zero h
    rcases hp.eq_one_or_self_of_dvd d this with h1 | h1
    · omega
    · simp [h1]
  · simp [h]

/-- The integer weight: `⌈10^18 · (12m(m+1)+1) / (6m(m+1)(2m+1) · Lg m · Lg (m+1))⌉` at the
`m` that pass the trial division, `0` elsewhere. -/
def wt (m : ℕ) : ℕ :=
  if nsd m then
    (10 ^ 18 * (12 * m * (m + 1) + 1) + 6 * m * (m + 1) * (2 * m + 1) * Lg m * Lg (m + 1) - 1) /
      (6 * m * (m + 1) * (2 * m + 1) * Lg m * Lg (m + 1))
  else 0

lemma U_list : ((List.range 4091).map (fun i => wt (5 + i))).sum = 1285091699690 := by
  decide +kernel

lemma U_eq : ∑ i ∈ Finset.range 4091, wt (5 + i) = 1285091699690 := by
  rw [← U_list]
  rfl


lemma log_pos_nat {m : ℕ} (hm : 2 ≤ m) : 0 < Real.log m :=
  Real.log_pos (by exact_mod_cast (show 1 < m by omega))

lemma log_succ_pos {m : ℕ} (hm : 1 ≤ m) : 0 < Real.log ((m : ℝ) + 1) :=
  Real.log_pos (by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                   linarith)

/-- `1/log m - 1/log (m+1) = log (1 + 1/m) / (log m · log (m+1))`. -/
lemma F_eq {m : ℕ} (hm : 2 ≤ m) :
    1 / Real.log m - 1 / Real.log ((m : ℝ) + 1) =
      Real.log (1 + (m : ℝ)⁻¹) / (Real.log m * Real.log ((m : ℝ) + 1)) := by
  have h1 := log_pos_nat hm
  have h2 := log_succ_pos (show 1 ≤ m by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlog : Real.log (1 + (m : ℝ)⁻¹) = Real.log ((m : ℝ) + 1) - Real.log m := by
    rw [← Real.log_div (by positivity) hm0.ne']
    congr 1
    field_simp
  rw [hlog]
  field_simp

lemma ceil_div_mul (a d : ℕ) (hd : 0 < d) : a ≤ (a + d - 1) / d * d := by
  have h1 := Nat.div_add_mod (a + d - 1) d
  have h2 := Nat.mod_lt (a + d - 1) hd
  have : (a + d - 1) / d * d = d * ((a + d - 1) / d) := Nat.mul_comm _ _
  omega

lemma term_le_wt {m : ℕ} (hm : 2 ≤ m) :
    term m ≤ 65536 / (Real.log 2) ^ 2 * ((wt m : ℝ) / 10 ^ 18) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold term
  split_ifs with hp
  · have hn := nsd_of_prime hp.1
    have hA1 := (Lg_spec hm).2
    have hB1 := (Lg_spec (show 2 ≤ m + 1 by omega)).2
    have hA := log_ge_Lg hm
    have hB := log_ge_Lg (show 2 ≤ m + 1 by omega)
    push_cast at hB
    have hw0 : 10 ^ 18 * (12 * m * (m + 1) + 1) ≤
        wt m * (6 * m * (m + 1) * (2 * m + 1) * Lg m * Lg (m + 1)) := by
      unfold wt
      rw [if_pos hn]
      generalize Lg m = A at hA1 ⊢
      generalize Lg (m + 1) = B at hB1 ⊢
      have : 0 < m := by omega
      have hd : 0 < 6 * m * (m + 1) * (2 * m + 1) * A * B := by positivity
      generalize 6 * m * (m + 1) * (2 * m + 1) * A * B = d at hd ⊢
      generalize 10 ^ 18 * (12 * m * (m + 1) + 1) = c
      exact ceil_div_mul c d hd
    generalize wt m = W at hw0 ⊢
    generalize Lg m = A at hA1 hA hw0
    generalize Lg (m + 1) = B at hB1 hB hw0
    have hA0 : (1 : ℝ) ≤ A := by exact_mod_cast hA1
    have hB0 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hlm := log_pos_nat hm
    have hlm1 := log_succ_pos (show 1 ≤ m by omega)
    have hR := log_one_add_inv_le (x := (m : ℝ)) (by positivity)
    have hR0 : 0 ≤ Real.log (1 + (m : ℝ)⁻¹) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
                          linarith)
    have hw : (10 : ℝ) ^ 18 * (12 * m * (m + 1) + 1) ≤
        (W : ℝ) * (6 * m * (m + 1) * (2 * m + 1) * A * B) := by exact_mod_cast hw0
    rw [F_eq hm]
    -- bound the denominator from below
    have hden : (A * Real.log 2 / 256) * (B * Real.log 2 / 256) ≤
        Real.log m * Real.log ((m : ℝ) + 1) := by
      apply mul_le_mul (by linarith) (by linarith) (by positivity) hlm.le
    have hpos : 0 < (A * Real.log 2 / 256) * (B * Real.log 2 / 256) := by positivity
    calc Real.log (1 + (m : ℝ)⁻¹) / (Real.log m * Real.log ((m : ℝ) + 1))
        ≤ Real.log (1 + (m : ℝ)⁻¹) / ((A * Real.log 2 / 256) * (B * Real.log 2 / 256)) :=
          div_le_div_of_nonneg_left hR0 hpos hden
      _ ≤ ((12 * m * (m + 1) + 1) / (6 * m * (m + 1) * (2 * m + 1))) /
            ((A * Real.log 2 / 256) * (B * Real.log 2 / 256)) :=
          div_le_div_of_nonneg_right hR hpos.le
      _ ≤ 65536 / (Real.log 2) ^ 2 * ((W : ℝ) / 10 ^ 18) := by
          have hD : (0 : ℝ) < 6 * m * (m + 1) * (2 * m + 1) := by positivity
          rw [div_div, div_le_iff₀ (by positivity)]
          have e : 65536 / Real.log 2 ^ 2 * (↑W / 10 ^ 18) *
              (6 * ↑m * (↑m + 1) * (2 * ↑m + 1) * (↑A * Real.log 2 / 256 * (↑B * Real.log 2 / 256)))
              = (W : ℝ) * (6 * m * (m + 1) * (2 * m + 1) * A * B) / 10 ^ 18 := by
            field_simp
            ring
          rw [e, le_div_iff₀ (by positivity)]
          linarith
  · positivity

lemma mid_le : ∑ i ∈ Finset.range 4091, term (5 + i) ≤
    65536 / (Real.log 2) ^ 2 * ((1285091699690 : ℝ) / 10 ^ 18) := by
  calc ∑ i ∈ Finset.range 4091, term (5 + i)
      ≤ ∑ i ∈ Finset.range 4091, 65536 / (Real.log 2) ^ 2 * ((wt (5 + i) : ℝ) / 10 ^ 18) :=
        Finset.sum_le_sum fun i _ => term_le_wt (by omega)
    _ = 65536 / (Real.log 2) ^ 2 * (((∑ i ∈ Finset.range 4091, wt (5 + i) : ℕ) : ℝ) / 10 ^ 18) := by
        rw [← Finset.mul_sum, ← Finset.sum_div]
        push_cast
        rfl
    _ = _ := by rw [U_eq]; norm_num


/-! ### The tail beyond `4096` -/

/-- `G x = 1 / (x log³ x)`. -/
noncomputable def G (x : ℝ) : ℝ := 1 / (x * Real.log x ^ 3)

lemma G_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ G x := by
  unfold G
  have : 0 ≤ Real.log x := Real.log_nonneg hx
  positivity

lemma G_anti {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) : G y ≤ G x := by
  unfold G
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hl : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul hxy (pow_le_pow_left₀ hlx.le hl 3) (by positivity) (by linarith)

lemma G_step {x : ℝ} (hx : 2 ≤ x) :
    G (x + 1) + 1 / (2 * Real.log (x + 1) ^ 2) ≤ 1 / (2 * Real.log x ^ 2) := by
  unfold G
  set a := Real.log x with ha
  set b := Real.log (x + 1) with hb
  have ha0 : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by linarith)
  have hb0 : 0 < b := by linarith
  have hd : 1 ≤ (x + 1) * (b - a) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (x := (x + 1) / x) (by positivity)
    rw [Real.log_div (by linarith) (by linarith), inv_div] at h1
    have h2 : 1 - x / (x + 1) = 1 / (x + 1) := by field_simp; ring
    rw [h2, ← ha, ← hb, div_le_iff₀ (by linarith)] at h1
    linarith
  have key : 1 / ((x + 1) * b ^ 3) ≤ (b - a) * (b + a) / (2 * a ^ 2 * b ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 0 ≤ (b + a) * b ^ 3 := by positivity
    have h4 : 2 * a ^ 2 * b ^ 2 ≤ (b + a) * b ^ 3 := by
      have : 2 * a ^ 2 ≤ (b + a) * b := by nlinarith
      nlinarith [sq_nonneg b]
    nlinarith [mul_le_mul_of_nonneg_right hd h3]
  have e : 1 / (2 * a ^ 2) - 1 / (2 * b ^ 2) = (b - a) * (b + a) / (2 * a ^ 2 * b ^ 2) := by
    field_simp
    ring
  linarith

lemma term_le_G {m : ℕ} (hm : 3 ≤ m) :
    term m ≤ if m.Prime then Real.log m * G m else 0 := by
  unfold term
  split_ifs with h1 h2
  · have hm2 : 2 ≤ m := by omega
    rw [F_eq hm2]
    have hlm := log_pos_nat hm2
    have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hl1 : Real.log m ≤ Real.log ((m : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
    have hR : Real.log (1 + (m : ℝ)⁻¹) ≤ (m : ℝ)⁻¹ := by
      have := Real.log_le_sub_one_of_pos (x := 1 + (m : ℝ)⁻¹) (by positivity)
      linarith
    have hR0 : 0 ≤ Real.log (1 + (m : ℝ)⁻¹) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
                          linarith)
    unfold G
    calc Real.log (1 + (m : ℝ)⁻¹) / (Real.log m * Real.log ((m : ℝ) + 1))
        ≤ (m : ℝ)⁻¹ / (Real.log m * Real.log m) := by
          apply div_le_div₀ (by positivity) hR (by positivity)
          exact mul_le_mul_of_nonneg_left hl1 hlm.le
      _ = Real.log m * (1 / (m * Real.log m ^ 3)) := by
          field_simp
  · exact absurd h1.1 h2
  · have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_nonneg (Real.log_nonneg (by linarith)) (G_nonneg (by linarith))
  · exact le_rfl

lemma theta_le (X : ℕ) :
    ∑ m ∈ Finset.range (X + 1), (if m.Prime then Real.log m else 0) ≤ X * Real.log 4 := by
  rw [← Finset.sum_filter]
  have h1 : ∑ m ∈ (Finset.range (X + 1)).filter Nat.Prime, Real.log m =
      Real.log ((primorial X : ℕ) : ℝ) := by
    unfold primorial
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    have := (Finset.mem_filter.1 hp).2.pos
    positivity
  rw [h1]
  have h2 : ((primorial X : ℕ) : ℝ) ≤ (4 : ℝ) ^ X := by exact_mod_cast primorial_le_four_pow X
  have h3 : (0 : ℝ) < ((primorial X : ℕ) : ℝ) := by exact_mod_cast primorial_pos X
  calc Real.log ((primorial X : ℕ) : ℝ) ≤ Real.log ((4 : ℝ) ^ X) := Real.log_le_log h3 h2
    _ = X * Real.log 4 := by rw [Real.log_pow]

/-- The prime indicator times `log`, shifted to start at `4096`. -/
noncomputable def fl (i : ℕ) : ℝ := if (4096 + i).Prime then Real.log ((4096 + i : ℕ) : ℝ) else 0

lemma fl_nonneg (i : ℕ) : 0 ≤ fl i := by
  unfold fl
  split_ifs
  · exact Real.log_nonneg (by norm_cast; omega)
  · exact le_rfl

lemma S_le (N : ℕ) : ∑ i ∈ Finset.range N, fl i ≤ ((4095 + N : ℕ) : ℝ) * Real.log 4 := by
  have h := theta_le (4095 + N)
  rw [show 4095 + N + 1 = 4096 + N by omega, Finset.sum_range_add] at h
  have h0 : 0 ≤ ∑ m ∈ Finset.range 4096, (if m.Prime then Real.log m else 0) :=
    Finset.sum_nonneg fun m _ => by
      split_ifs with hp
      · exact Real.log_nonneg (Nat.one_le_cast.mpr hp.pos)
      · exact le_rfl
  have : ∑ i ∈ Finset.range N, fl i =
      ∑ x ∈ Finset.range N, (if (4096 + x).Prime then Real.log ((4096 + x : ℕ) : ℝ) else 0) := rfl
  rw [this]
  linarith

lemma abel (N : ℕ) (hN : 1 ≤ N) :
    ∑ i ∈ Finset.range N, fl i * G ((4096 + i : ℕ) : ℝ) +
      (((4095 + N : ℕ) : ℝ) * Real.log 4 - ∑ i ∈ Finset.range N, fl i) * G ((4095 + N : ℕ) : ℝ) +
      Real.log 4 / (2 * Real.log ((4095 + N : ℕ) : ℝ) ^ 2)
      ≤ Real.log 4 * 4096 * G 4096 + Real.log 4 / (2 * Real.log 4096 ^ 2) := by
  induction N, hN using Nat.le_induction with
  | base => simp; ring_nf; rfl
  | succ N hN ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hX : ((4095 + (N + 1) : ℕ) : ℝ) = ((4095 + N : ℕ) : ℝ) + 1 := by push_cast; ring
    have hY : ((4096 + N : ℕ) : ℝ) = ((4095 + N : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hX, hY]
    set X : ℝ := ((4095 + N : ℕ) : ℝ) with hXdef
    have hX2 : 2 ≤ X := by rw [hXdef]; push_cast; linarith
    have hS := S_le N
    rw [← hXdef] at hS
    have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have g1 := G_anti hX2 (by linarith : X ≤ X + 1)
    have g2 := G_step hX2
    have m1 := mul_le_mul_of_nonneg_left g1 (by linarith : 0 ≤ X * Real.log 4 - ∑ i ∈ Finset.range N, fl i)
    have m2 := mul_le_mul_of_nonneg_left g2 hl4
    have e1 : Real.log 4 / (2 * Real.log (X + 1) ^ 2) = Real.log 4 * (1 / (2 * Real.log (X + 1) ^ 2)) := by ring
    have e2 : Real.log 4 / (2 * Real.log X ^ 2) = Real.log 4 * (1 / (2 * Real.log X ^ 2)) := by ring
    rw [e2] at ih
    rw [e1]
    nlinarith

/-! ### Summability and the numerical bound -/

lemma term_nonneg (m : ℕ) : 0 ≤ term m := by
  unfold term
  split_ifs with h
  · have hm2 : 2 ≤ m := by omega
    rw [F_eq hm2]
    have hlm := log_pos_nat hm2
    have hlm1 := log_succ_pos (show 1 ≤ m by omega)
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hR0 : 0 ≤ Real.log (1 + (m : ℝ)⁻¹) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
                          linarith)
    positivity
  · exact le_rfl

lemma term_le_F {m : ℕ} (hm : 2 ≤ m) :
    term m ≤ 1 / Real.log m - 1 / Real.log ((m : ℝ) + 1) := by
  have h := term_nonneg m
  unfold term at h ⊢
  split_ifs with h1
  · exact le_rfl
  · rw [if_neg h1] at h
    rw [F_eq hm]
    have hlm := log_pos_nat hm
    have hlm1 := log_succ_pos (show 1 ≤ m by omega)
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hR0 : 0 ≤ Real.log (1 + (m : ℝ)⁻¹) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ (m : ℝ)⁻¹ := by positivity
                          linarith)
    positivity

lemma sum_term_le (M : ℕ) (hM : 2 ≤ M) (N : ℕ) :
    ∑ i ∈ Finset.range N, term (i + M) ≤ 1 / Real.log M := by
  have h : ∀ i ∈ Finset.range N, term (i + M) ≤
      1 / Real.log ((i + M : ℕ) : ℝ) - 1 / Real.log (((i + 1) + M : ℕ) : ℝ) := by
    intro i _
    have := term_le_F (m := i + M) (by omega)
    have e : (((i + 1) + M : ℕ) : ℝ) = ((i + M : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [e]
    exact this
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_range_sub' (fun i => 1 / Real.log ((i + M : ℕ) : ℝ))]
  simp only [zero_add]
  have : 0 ≤ 1 / Real.log ((N + M : ℕ) : ℝ) := by
    have := log_pos_nat (m := N + M) (by omega)
    positivity
  linarith

lemma summable_term : Summable term :=
  (summable_nat_add_iff 2).mp
    (summable_of_sum_range_le (fun _ => term_nonneg _) (sum_term_le 2 le_rfl))

lemma tail_M (M : ℕ) (hM : 2 ≤ M) : ∑' i, term (i + M) ≤ 1 / Real.log M :=
  Real.tsum_le_of_sum_range_le (fun _ => term_nonneg _) (sum_term_le M hM)

lemma tail_4096 : ∑' i, term (i + 4096) ≤
    1 / (864 * Real.log 2 ^ 2) + 1 / (144 * Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : Real.log 4 * 4096 * G 4096 + Real.log 4 / (2 * Real.log 4096 ^ 2) =
      1 / (864 * Real.log 2 ^ 2) + 1 / (144 * Real.log 2) := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h4096 : Real.log 4096 = 12 * Real.log 2 := by
      rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]; norm_num
    unfold G
    rw [h4, h4096]
    field_simp
    ring
  rw [← hB]
  apply Real.tsum_le_of_sum_range_le (fun _ => term_nonneg _)
  intro N
  have hpos : 0 ≤ Real.log 4 * 4096 * G 4096 + Real.log 4 / (2 * Real.log 4096 ^ 2) := by
    rw [hB]; positivity
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simpa using hpos
  have h1 : ∑ i ∈ Finset.range N, term (i + 4096) ≤
      ∑ i ∈ Finset.range N, fl i * G ((4096 + i : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    rw [add_comm i 4096]
    have := term_le_G (m := 4096 + i) (by omega)
    unfold fl
    split_ifs with hp
    · rw [if_pos hp] at this; exact this
    · rw [if_neg hp] at this; simpa using this
  have h2 := abel N hN
  have hX : (2 : ℝ) ≤ ((4095 + N : ℕ) : ℝ) := by push_cast; linarith
  have h3 : 0 ≤ (((4095 + N : ℕ) : ℝ) * Real.log 4 - ∑ i ∈ Finset.range N, fl i) *
      G ((4095 + N : ℕ) : ℝ) :=
    mul_nonneg (by linarith [S_le N]) (G_nonneg (by linarith))
  have h4 : 0 ≤ Real.log 4 / (2 * Real.log ((4095 + N : ℕ) : ℝ) ^ 2) := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  linarith

lemma sum_five : ∑ m ∈ Finset.range 5, term m = 1 / Real.log 3 - 1 / Real.log 4 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, term]
  norm_num

theorem C₀_lt : C₀ < 47 / 100 := by
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hl2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hsplit := (summable_term.sum_add_tsum_nat_add 4096).symm
  have hr : ∑ m ∈ Finset.range 4096, term m =
      ∑ m ∈ Finset.range 5, term m + ∑ i ∈ Finset.range 4091, term (5 + i) := by
    rw [show 4096 = 5 + 4091 by norm_num, Finset.sum_range_add]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hmid := mid_le
  have htail := tail_4096
  unfold C₀
  rw [hsplit, hr, sum_five, h4]
  set L := Real.log 2 with hL
  have hL0 : 0 < L := by linarith
  have key : 1 - 1 / (2 * L) + 65536 / L ^ 2 * ((1285091699690 : ℝ) / 10 ^ 18) +
      (1 / (864 * L ^ 2) + 1 / (144 * L)) < 47 / 100 := by
    have e : 1 - 1 / (2 * L) + 65536 / L ^ 2 * ((1285091699690 : ℝ) / 10 ^ 18) +
        (1 / (864 * L ^ 2) + 1 / (144 * L)) =
        (L ^ 2 - 71 / 144 * L + (65536 * 1285091699690 / 10 ^ 18 + 1 / 864)) / L ^ 2 := by
      field_simp
      ring
    rw [e, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (sub_pos.2 hl2) (sub_pos.2 hl2')]
  have : 1 - 1 / Real.log 3 + (1 / Real.log 3 - 1 / (2 * L) + ∑ i ∈ Finset.range 4091, term (5 + i) +
      ∑' i, term (i + 4096)) =
      1 - 1 / (2 * L) + ∑ i ∈ Finset.range 4091, term (5 + i) + ∑' i, term (i + 4096) := by ring
  rw [this]
  linarith

/-! ### Counting the `k` by the value of `⌊(1 + 1/k)ⁿ⌋` -/

/-- `v n k = (1 + 1/k)ⁿ`. -/
noncomputable def v (n k : ℕ) : ℝ := (1 + 1 / (k : ℝ)) ^ n

/-- `Nx n x` is the number of `k ∈ [1, n]` with `x ≤ v n k`. -/
noncomputable def Nx (n : ℕ) (x : ℝ) : ℕ := ((Finset.Icc 1 n).filter fun k => x ≤ v n k).card

/-- `cnt n m` is the number of `k ∈ [1, n]` with `⌊v n k⌋₊ = m`. -/
noncomputable def cnt (n m : ℕ) : ℕ := ((Finset.Icc 1 n).filter fun k => ⌊v n k⌋₊ = m).card

lemma v_pos (n k : ℕ) : 0 < v n k := by unfold v; positivity

lemma log_v (n k : ℕ) :
    Real.log (v n k) = n * Real.log (1 + 1 / (k : ℝ)) := by
  unfold v; rw [Real.log_pow]

lemma log_one_add_le {k : ℕ} (hk : 1 ≤ k) : Real.log (1 + 1 / (k : ℝ)) ≤ 1 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have := Real.log_le_sub_one_of_pos (x := 1 + 1 / (k : ℝ)) (by positivity)
  linarith

lemma log_one_add_ge {k : ℕ} (hk : 1 ≤ k) : 1 / ((k : ℝ) + 1) ≤ Real.log (1 + 1 / (k : ℝ)) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 + 1 / (k : ℝ)) (by positivity)
  have e : 1 - (1 + 1 / (k : ℝ))⁻¹ = 1 / ((k : ℝ) + 1) := by
    field_simp
    ring
  linarith

lemma Nx_upper (n : ℕ) {x : ℝ} (hx : 1 < x) : (Nx n x : ℝ) ≤ n / Real.log x := by
  have hlx : 0 < Real.log x := Real.log_pos hx
  have hsub : (Finset.Icc 1 n).filter (fun k => x ≤ v n k) ⊆
      Finset.Icc 1 ⌊(n : ℝ) / Real.log x⌋₊ := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, _⟩, hkx⟩ := hk
    rw [Finset.mem_Icc]
    refine ⟨hk1, Nat.le_floor ?_⟩
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have h1 : Real.log x ≤ n * Real.log (1 + 1 / (k : ℝ)) := by
      rw [← log_v n k]; exact Real.log_le_log (by linarith) hkx
    have h3 : Real.log x ≤ n / k := by
      calc Real.log x ≤ n * Real.log (1 + 1 / (k : ℝ)) := h1
        _ ≤ n * (1 / k) := mul_le_mul_of_nonneg_left (log_one_add_le hk1) (Nat.cast_nonneg _)
        _ = n / k := by ring
    rw [le_div_iff₀ hlx]
    rw [le_div_iff₀ (by linarith)] at h3
    linarith
  calc (Nx n x : ℝ) ≤ ((Finset.Icc 1 ⌊(n : ℝ) / Real.log x⌋₊).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ = ⌊(n : ℝ) / Real.log x⌋₊ := by simp
    _ ≤ n / Real.log x := Nat.floor_le (by positivity)

lemma Nx_lower (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hx : 1 ≤ Real.log x) :
    (n : ℝ) / Real.log x - 2 ≤ Nx n x := by
  have hlx : 0 < Real.log x := by linarith
  have hFle : (⌊(n : ℝ) / Real.log x⌋₊ : ℝ) ≤ n / Real.log x := Nat.floor_le (by positivity)
  have hnx : (n : ℝ) / Real.log x ≤ n := div_le_self (Nat.cast_nonneg _) hx
  have hsub : Finset.Icc 1 (⌊(n : ℝ) / Real.log x⌋₊ - 1) ⊆
      (Finset.Icc 1 n).filter (fun k => x ≤ v n k) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hkF : k + 1 ≤ ⌊(n : ℝ) / Real.log x⌋₊ := by omega
    have hk1 : (k : ℝ) + 1 ≤ n / Real.log x := by
      have : ((k + 1 : ℕ) : ℝ) ≤ ⌊(n : ℝ) / Real.log x⌋₊ := by exact_mod_cast hkF
      push_cast at this; linarith
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hk.1, ?_⟩, ?_⟩
    · have : ((k + 1 : ℕ) : ℝ) ≤ n := by push_cast; linarith
      have := (Nat.cast_le (α := ℝ)).mp this
      omega
    · have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
      have h3 : Real.log x ≤ n / ((k : ℝ) + 1) := by
        rw [le_div_iff₀ (by linarith)]
        rw [le_div_iff₀ hlx] at hk1
        linarith
      have h4 : Real.log x ≤ Real.log (v n k) := by
        rw [log_v n k]
        calc Real.log x ≤ n / ((k : ℝ) + 1) := h3
          _ = n * (1 / ((k : ℝ) + 1)) := by ring
          _ ≤ n * Real.log (1 + 1 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (log_one_add_ge hk.1) (Nat.cast_nonneg _)
      exact (Real.log_le_log_iff hx0 (v_pos n k)).mp h4
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hc' : ((⌊(n : ℝ) / Real.log x⌋₊ - 1 : ℕ) : ℝ) ≤ Nx n x := by
    unfold Nx
    exact_mod_cast (by omega : ⌊(n : ℝ) / Real.log x⌋₊ - 1 ≤ _)
  have hF : (n : ℝ) / Real.log x < ⌊(n : ℝ) / Real.log x⌋₊ + 1 := Nat.lt_floor_add_one _
  have hsubR : (⌊(n : ℝ) / Real.log x⌋₊ : ℝ) - 1 ≤ ((⌊(n : ℝ) / Real.log x⌋₊ - 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos ⌊(n : ℝ) / Real.log x⌋₊ with h | h
    · rw [h]; simp
    · rw [Nat.cast_sub h]; simp
  linarith

lemma cnt_add (n m : ℕ) : cnt n m + Nx n ((m : ℝ) + 1) = Nx n m := by
  unfold cnt Nx
  rw [← Finset.card_filter_add_card_filter_not
    (s := (Finset.Icc 1 n).filter fun k => (m : ℝ) ≤ v n k) (fun k => (m : ℝ) + 1 ≤ v n k),
    Finset.filter_filter, Finset.filter_filter, add_comm]
  congr 2
  · apply Finset.filter_congr
    intro k _
    constructor
    · intro h; exact ⟨by linarith, h⟩
    · intro h; exact h.2
  · apply Finset.filter_congr
    intro k _
    rw [Nat.floor_eq_iff (v_pos n k).le, not_le]

lemma Nx_two (n : ℕ) : Nx n 2 = n := by
  unfold Nx
  rw [Finset.filter_true_of_mem]
  · simp
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk.2
    have h := one_add_mul_le_pow (a := 1 / (k : ℝ)) (by
      have : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      linarith) n
    have : (1 : ℝ) ≤ n * (1 / (k : ℝ)) := by
      rw [mul_one_div, le_div_iff₀ (by linarith)]; linarith
    unfold v
    linarith

lemma log_three_gt_one : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

lemma cnt_bound {n m : ℕ} (hm : 3 ≤ m) :
    |(cnt n m : ℝ) - n * (1 / Real.log m - 1 / Real.log ((m : ℝ) + 1))| ≤ 2 := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hl1 : 1 ≤ Real.log m := by
    have := Real.log_le_log (by norm_num) hmR
    linarith [log_three_gt_one]
  have hl2 : 1 ≤ Real.log ((m : ℝ) + 1) := by
    have := Real.log_le_log (by norm_num) (by linarith : (3 : ℝ) ≤ m + 1)
    linarith [log_three_gt_one]
  have e := cnt_add n m
  have e' : (cnt n m : ℝ) = Nx n m - Nx n ((m : ℝ) + 1) := by
    have : (cnt n m : ℝ) + Nx n ((m : ℝ) + 1) = Nx n m := by exact_mod_cast e
    linarith
  have u1 := Nx_upper n (x := m) (by linarith)
  have u2 := Nx_upper n (x := (m : ℝ) + 1) (by linarith)
  have l1 := Nx_lower n (x := m) (by linarith) hl1
  have l2 := Nx_lower n (x := (m : ℝ) + 1) (by linarith) hl2
  rw [e', abs_le]
  have : (n : ℝ) * (1 / Real.log m - 1 / Real.log ((m : ℝ) + 1)) =
      n / Real.log m - n / Real.log ((m : ℝ) + 1) := by ring
  rw [this]
  constructor <;> linarith

lemma cnt_two (n : ℕ) :
    (n : ℝ) - n / Real.log 3 ≤ cnt n 2 ∧ (cnt n 2 : ℝ) ≤ n - n / Real.log 3 + 2 := by
  have e := cnt_add n 2
  have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h3, h2, Nx_two] at e
  have e' : (cnt n 2 : ℝ) = n - Nx n 3 := by
    have : (cnt n 2 : ℝ) + Nx n 3 = n := by exact_mod_cast e
    linarith
  have u := Nx_upper n (x := 3) (by norm_num)
  have l := Nx_lower n (x := 3) (by norm_num) log_three_gt_one.le
  rw [e']
  constructor <;> linarith

open Filter Asymptotics

lemma a_decomp (n M : ℕ) (hM : 3 ≤ M) : ∃ R : ℝ, 0 ≤ R ∧ R ≤ n / Real.log M ∧
    (a n : ℝ) = cnt n 2 +
      ∑ m ∈ Finset.range M, (if m.Prime ∧ 3 ≤ m then (cnt n m : ℝ) else 0) + R := by
  classical
  set s := Finset.Icc 1 n with hs
  set s' := s.filter (fun k => (⌊v n k⌋₊).Prime) with hs'
  have ha : a n = s'.card := by
    unfold a
    rw [hs', hs]
    rfl
  have hsplit := Finset.card_filter_add_card_filter_not (s := s') (fun k => ⌊v n k⌋₊ < M)
  refine ⟨((s'.filter (fun k => ¬ ⌊v n k⌋₊ < M)).card : ℝ), by positivity, ?_, ?_⟩
  · have hMR : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
    refine le_trans ?_ (Nx_upper n hMR)
    unfold Nx
    norm_cast
    apply Finset.card_le_card
    intro k hk
    simp only [hs', hs, Finset.mem_filter, not_lt] at hk
    rw [Finset.mem_filter]
    exact ⟨hk.1.1, (Nat.le_floor_iff (v_pos n k).le).mp hk.2⟩
  · have hfib := Finset.card_eq_sum_card_fiberwise (f := fun k => ⌊v n k⌋₊)
      (s := s'.filter (fun k => ⌊v n k⌋₊ < M)) (t := (Finset.range M).filter Nat.Prime) (by
        intro k hk
        simp only [Finset.coe_filter, hs', Finset.mem_filter, Set.mem_ofPred_eq] at hk
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
        exact ⟨hk.2, hk.1.2⟩)
    have hfib2 : ∀ m ∈ (Finset.range M).filter Nat.Prime,
        ((s'.filter (fun k => ⌊v n k⌋₊ < M)).filter (fun k => ⌊v n k⌋₊ = m)).card = cnt n m := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_range] at hm
      unfold cnt
      rw [hs', Finset.filter_filter, Finset.filter_filter]
      congr 1
      apply Finset.filter_congr
      intro k _
      by_cases hk : ⌊v n k⌋₊ = m
      · simp [hk, hm.1, hm.2]
      · simp [hk]
    rw [Finset.sum_congr rfl hfib2] at hfib
    have hsum : (∑ m ∈ (Finset.range M).filter Nat.Prime, (cnt n m : ℝ)) =
        cnt n 2 + ∑ m ∈ Finset.range M, (if m.Prime ∧ 3 ≤ m then (cnt n m : ℝ) else 0) := by
      rw [Finset.sum_filter]
      have h2 : (cnt n 2 : ℝ) = ∑ m ∈ Finset.range M, (if m = 2 then (cnt n m : ℝ) else 0) := by
        rw [Finset.sum_ite_eq']
        rw [if_pos (Finset.mem_range.2 (by omega))]
      rw [h2, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hp : m.Prime
      · by_cases h2 : m = 2
        · subst h2; norm_num
        · have : 3 ≤ m := by have := hp.two_le; omega
          simp [hp, h2, this]
      · simp only [hp, false_and, if_false, add_zero]
        split_ifs with h2
        · subst h2; exact absurd Nat.prime_two hp
        · rfl
    rw [ha, ← hsplit]
    push_cast
    rw [hfib]
    push_cast
    rw [hsum]

lemma est (n M : ℕ) (hM : 3 ≤ M) :
    |(a n : ℝ) - n * C₀| ≤ n / Real.log M + 2 * M + 2 := by
  obtain ⟨R, hR0, hR1, ha⟩ := a_decomp n M hM
  have hsplit := (summable_term.sum_add_tsum_nat_add M).symm
  have hT0 : 0 ≤ ∑' i, term (i + M) := tsum_nonneg fun _ => term_nonneg _
  have hT1 := tail_M M (by omega)
  have hD : |∑ m ∈ Finset.range M, (if m.Prime ∧ 3 ≤ m then (cnt n m : ℝ) else 0) -
      n * ∑ m ∈ Finset.range M, term m| ≤ 2 * M := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ m ∈ Finset.range M,
        |(if m.Prime ∧ 3 ≤ m then (cnt n m : ℝ) else 0) - n * term m| ≤ 2 := by
      intro m _
      unfold term
      split_ifs with h
      · exact cnt_bound h.2
      · simp
    refine (Finset.sum_le_sum this).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  have h2 := cnt_two n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hnT0 : 0 ≤ n * ∑' i, term (i + M) := mul_nonneg hn hT0
  have hnT1 : n * ∑' i, term (i + M) ≤ n / Real.log M := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hT1 hn
  have hC : (n : ℝ) * C₀ = n * (1 - 1 / Real.log 3) + n * ∑ m ∈ Finset.range M, term m +
      n * ∑' i, term (i + M) := by
    unfold C₀; rw [hsplit]; ring
  rw [abs_le] at hD ⊢
  rw [ha, hC]
  have e : (n : ℝ) * (1 - 1 / Real.log 3) = n - n / Real.log 3 := by ring
  rw [e]
  constructor <;> linarith [hD.1, hD.2, h2.1, h2.2]

lemma C₀_pos : 0 < C₀ := by
  unfold C₀
  have h1 := log_three_gt_one
  have h2 : 1 / Real.log 3 < 1 := by rw [div_lt_one (by linarith)]; exact h1
  have h3 : 0 ≤ ∑' m, term m := tsum_nonneg term_nonneg
  linarith

lemma tendsto_a : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (nhds C₀) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℕ := ⌈Real.exp (2 / ε)⌉₊ + 3 with hMdef
  have hM3 : 3 ≤ M := by omega
  have hMe : Real.exp (2 / ε) < M := by
    have := Nat.le_ceil (Real.exp (2 / ε))
    rw [hMdef]; push_cast; linarith
  have hlogM : 2 / ε < Real.log M := by
    rw [Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos (2 / ε)])]
    exact hMe
  have hlogM0 : 0 < Real.log M := lt_trans (by positivity) hlogM
  have h1 : 1 / Real.log M < ε / 2 := by
    rw [div_lt_iff₀ hlogM0]
    rw [div_lt_iff₀ hε] at hlogM
    linarith
  refine ⟨⌈(4 * M + 4) / ε⌉₊ + 1, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hn2 : (4 * (M : ℝ) + 4) / ε < n := by
    have := Nat.le_ceil ((4 * (M : ℝ) + 4) / ε)
    have : ((⌈(4 * (M : ℝ) + 4) / ε⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this
    linarith
  have hE := est n M hM3
  rw [Real.dist_eq]
  have e : (a n : ℝ) / n - C₀ = ((a n : ℝ) - n * C₀) / n := by
    field_simp
  rw [e, abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
  have h3 : (n : ℝ) / Real.log M = n * (1 / Real.log M) := by ring
  have h4 : (2 * (M : ℝ) + 2) < ε / 2 * n := by
    rw [div_lt_iff₀ hε] at hn2
    linarith
  have h5 : n * (1 / Real.log M) < n * (ε / 2) := mul_lt_mul_of_pos_left h1 hnpos
  linarith

lemma equiv_a : IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => C₀ * n) := by
  apply isEquivalent_of_tendsto_one
  have h := tendsto_a.div_const C₀
  rw [div_self C₀_pos.ne'] at h
  refine h.congr (fun n => ?_)
  simp only [Pi.div_apply]
  rw [div_div, mul_comm]

lemma const_unique {C : ℝ}
    (h : IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => C * n)) : C = C₀ := by
  have h1 : IsEquivalent atTop (fun n : ℕ => (a n : ℝ) / n) (fun n : ℕ => C * n / n) :=
    h.div IsEquivalent.refl
  have h2 := h1.tendsto_nhds tendsto_a
  have h3 : Tendsto (fun n : ℕ => C * n / n) atTop (nhds C) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  exact tendsto_nhds_unique h3 h2
end OMA_oeis_a072923_c2_aux

theorem OMA.solution : type_of% @OMA.S_oeis_a072923_c2.main := by
  refine ⟨OMA_oeis_a072923_c2_aux.summable_term, OMA_oeis_a072923_c2_aux.equiv_a,
    OMA_oeis_a072923_c2_aux.C₀_lt, ?_⟩
  intro C hC
  rw [OMA_oeis_a072923_c2_aux.const_unique hC]
  exact OMA_oeis_a072923_c2_aux.C₀_lt
