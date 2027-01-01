import OMAStatements.S_mo_183138_c2

/-!
# Estimating singular values of integral operators: proof

Write `K f (x) = ∫ f(y) / (x - y + i k) dy`, so that `T f = w · K f`. Cells are `I_m = [m k, (m+1) k)`
and `a_m` is the `L²` mass of `w` on `I_m`.

1. Existence and uniqueness. `∫ dy / |x - y + i k|² = π / k`, so by Cauchy–Schwarz
   `|K f (x)| ≤ (π/k)^{1/2} ‖f‖`. Hence `f ↦ w · K f` is a bounded operator with norm at most
   `(π/k)^{1/2} ‖w‖₂`. Two operators with the kernel property agree on every `f` almost everywhere,
   hence are equal.
2. Upper bound (cell test implies decay, with exponent `1/(1+γ)`). Take `ε = e^{-L}`, the finite set
   `S` of cells with `a_m > ε` (at most `C L^γ` of them), and `J = ⌈L⌉`. With the midpoint `c` of
   the cell of `x`, `h = c - x` and `κ_c(y) = 1/(c - y + i k)`, the identity
   `κ_x - ∑_{j<J} h^j κ_c^{j+1} = (h κ_c)^J κ_x` holds and `|h κ_c| ≤ 1/2`. The operator `F` with
   kernel `∑_{m ∈ S, j < J} 1_{I_m}(x) w(x) (c_m - x)^j κ_{c_m}(y)^{j+1}` is a sum of `|S| J`
   rank-one operators. The kernel of `T - F` is bounded by `2^{-J} |w(x)| |κ_x(y)|` on cells in `S`
   and by `|w(x)| |κ_x(y)|` elsewhere, so `‖T - F‖² ≤ (π/k) ∫ g` for any `g` dominating the
   square of that factor. Off `S` a cell has mass at most `ε`; since `w` is bounded by `W` and
   `M`-Lipschitz, `|w(x)|³ ≤ 8 (M + W/k) a_m²` on the cell (the function stays above `|w(x)|/2` on
   an interval of length `|w(x)| / (2(M + W/k))` inside the cell), so `|w(x)| ≤ K √ε` there. This
   gives `‖T - F‖ ≤ E₀ e^{-L/4}` with `rank F ≤ 3 C L^{1+γ}`; choosing
   `L = (n / 3C)^{1/(1+γ)}` gives `μ_n(T) ≤ C' exp(-a n^{1/(1+γ)})`, and small `n` are covered by
   `μ_n(T) ≤ ‖T‖`.
3. Lower bound (decay implies cell test, with exponent `2/α`). If `p(4p+1)` cells have mass
   `> ε`, then by pigeonhole on residues mod `4p+1` there are `p` of them with index gaps at least
   `4p+1`. Test on `f = ∑ c_i 1_{I_{m_i}}`. On its own cell `|K 1_I| ≥ |Im K 1_I| ≥ 1/2`; on another
   chosen cell `|K 1_I| ≤ 1/(4p)`. Hence `|K f| ≥ |c_i|/2 - δ` on `I_{m_i}` with
   `δ = ∑ |c_l| / (4p)`, and `‖T f‖² ≥ ε² ∑ ((|c_i|/2 - δ)₊)² ≥ ε² ‖c‖² / 16`, while
   `‖f‖² = k ‖c‖²`. A bounded `F` of rank `≤ p - 1` kills some nonzero `f` of this form (rank and
   nullity), so `μ_{p-1}(T) ≥ ε / (4 √k)`. With `μ_n ≤ C exp(-a n^α)` this bounds `p`, hence the
   number of heavy cells, by `C' (log (1/ε))^{2/α}`.
4. Schwartz functions are continuous, integrable, square integrable, bounded and Lipschitz (their
   derivative is a Schwartz function), so 2 and 3 apply. For `w = exp(-s x²)`:
   `a_m² ≤ k exp(-2 s ((|m| - 1) k)²)`, so heavy cells satisfy
   `|m| ≤ 1 + (( |log k| + 2 log(1/ε)) / (2 s))^{1/2} / k`, a count `O((log 1/ε)^{1/2})`; part 2
   with `γ = 1/2` gives the exponent `2/3`.

Prior work: none found for this operator or this test. The finite-rank expansion of an analytic
kernel and lower bounds from well separated test functions are standard techniques.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA_mo_183138_c2_aux
open OMA.S_mo_183138_c2
open MeasureTheory

/-! ### P1 -/
noncomputable def kern (k x y : ℝ) : ℂ := (((x - y : ℝ) : ℂ) + (k : ℂ) * Complex.I)⁻¹

lemma norm_den_sq (k x y : ℝ) :
    ‖(((x - y : ℝ) : ℂ) + (k : ℂ) * Complex.I)‖ ^ 2 = (x - y) ^ 2 + k ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

lemma den_ne_zero {k : ℝ} (hk : 0 < k) (x y : ℝ) :
    (((x - y : ℝ) : ℂ) + (k : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

lemma norm_kern_sq {k : ℝ} (_hk : 0 < k) (x y : ℝ) :
    ‖kern k x y‖ ^ 2 = ((x - y) ^ 2 + k ^ 2)⁻¹ := by
  rw [kern, norm_inv, inv_pow, norm_den_sq]

lemma norm_kern_le {k : ℝ} (hk : 0 < k) (x y : ℝ) : ‖kern k x y‖ ≤ k⁻¹ := by
  have h1 := norm_kern_sq hk x y
  have h2 : ((x - y) ^ 2 + k ^ 2)⁻¹ ≤ (k ^ 2)⁻¹ := by
    apply inv_anti₀ (by positivity); nlinarith [sq_nonneg (x - y)]
  have h3 : ‖kern k x y‖ ^ 2 ≤ (k⁻¹) ^ 2 := by rw [h1, inv_pow]; exact h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3

lemma norm_kern_le_dist {k : ℝ} (hk : 0 < k) (x y : ℝ) (hxy : x ≠ y) :
    ‖kern k x y‖ ≤ |x - y|⁻¹ := by
  have h1 := norm_kern_sq hk x y
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have h2 : ((x - y) ^ 2 + k ^ 2)⁻¹ ≤ (|x - y| ^ 2)⁻¹ := by
    apply inv_anti₀ (by positivity); rw [sq_abs]; nlinarith
  have h3 : ‖kern k x y‖ ^ 2 ≤ (|x - y|⁻¹) ^ 2 := by rw [h1, inv_pow]; exact h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3

lemma continuous_kern {k : ℝ} (hk : 0 < k) : Continuous (fun p : ℝ × ℝ => kern k p.1 p.2) := by
  unfold kern
  apply Continuous.inv₀
  · fun_prop
  · intro p; exact den_ne_zero hk p.1 p.2

lemma integral_inv_sq_add_sq {k : ℝ} (hk : 0 < k) :
    ∫ y : ℝ, (y ^ 2 + k ^ 2)⁻¹ = Real.pi / k := by
  have h : ∀ y : ℝ, (y ^ 2 + k ^ 2)⁻¹ = (k ^ 2)⁻¹ * (1 + (y / k) ^ 2)⁻¹ := by
    intro y
    field_simp
    ring
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_div (fun t => (1 + t ^ 2)⁻¹) k, integral_univ_inv_one_add_sq,
    abs_of_pos hk, smul_eq_mul]
  field_simp

lemma integrable_inv_sq_add_sq {k : ℝ} (hk : 0 < k) :
    Integrable (fun y : ℝ => (y ^ 2 + k ^ 2)⁻¹) := by
  have h : (fun y : ℝ => (y ^ 2 + k ^ 2)⁻¹) = fun y => (k ^ 2)⁻¹ * (1 + (y / k) ^ 2)⁻¹ := by
    funext y
    field_simp
    ring
  rw [h]
  apply Integrable.const_mul
  exact (integrable_inv_one_add_sq.comp_div (ne_of_gt hk))

lemma integrable_kern_sq {k : ℝ} (hk : 0 < k) (x : ℝ) :
    Integrable (fun y : ℝ => ((x - y) ^ 2 + k ^ 2)⁻¹) := by
  have := (integrable_inv_sq_add_sq hk).comp_sub_left x
  simpa using this

lemma integral_kern_sq {k : ℝ} (hk : 0 < k) (x : ℝ) :
    ∫ y : ℝ, ((x - y) ^ 2 + k ^ 2)⁻¹ = Real.pi / k := by
  have := integral_sub_left_eq_self (fun y : ℝ => (y ^ 2 + k ^ 2)⁻¹) (μ := volume) x
  rw [this, integral_inv_sq_add_sq hk]

lemma memLp_kern {k : ℝ} (hk : 0 < k) (x : ℝ) : MemLp (fun y => kern k x y) 2 := by
  rw [memLp_two_iff_integrable_sq_norm]
  · simp_rw [norm_kern_sq hk]
    exact integrable_kern_sq hk x
  · exact ((continuous_kern hk).comp (Continuous.prodMk_right x)).aestronglyMeasurable

/-- ‖f‖² = ∫ ‖f‖² for f in L². -/
lemma L2_norm_sq (f : L2R) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [Lp.norm_def, toReal_eLpNorm (Lp.aestronglyMeasurable f),
    lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul]
  · norm_num
  · apply integral_nonneg; intro x; positivity

lemma L2_norm_toLp_sq (g : ℝ → ℂ) (hg : MemLp g 2) : ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
  rw [L2_norm_sq]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

/-- Cauchy–Schwarz against an L² element. -/
lemma cs_integral (g : ℝ → ℂ) (hg : MemLp g 2) (f : L2R) :
    Integrable (fun y => g y * f y) ∧
      ‖∫ y, g y * f y‖ ≤ Real.sqrt (∫ y, ‖g y‖ ^ 2) * ‖f‖ := by
  have hg' : MemLp (fun y => (starRingEnd ℂ) (g y)) 2 := by
    have := hg.star
    exact this
  set G : L2R := hg'.toLp _ with hG
  have hinner : ∀ᵐ y ∂volume, inner ℂ (G y) (f y) = g y * f y := by
    filter_upwards [hg'.coeFn_toLp] with y hy
    rw [hy, RCLike.inner_apply']
    simp
  have hI : Integrable (fun y => g y * f y) :=
    (L2.integrable_inner (𝕜 := ℂ) G f).congr hinner
  refine ⟨hI, ?_⟩
  have h1 : inner ℂ G f = ∫ y, g y * f y := by
    rw [L2.inner_def]
    exact integral_congr_ae hinner
  have h2 : ‖G‖ = Real.sqrt (∫ y, ‖g y‖ ^ 2) := by
    have := L2_norm_toLp_sq _ hg'
    rw [← hG] at this
    simp only [RCLike.norm_conj] at this
    rw [← this, Real.sqrt_sq (norm_nonneg _)]
  rw [← h1, ← h2]
  exact norm_inner_le_norm G f

/-! ### P8 -/
lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma one_le_div_log_two_rpow {L r : ℝ} (hL : Real.log 2 ≤ L) (hr : 0 ≤ r) :
    1 ≤ (1 / Real.log 2) ^ r * L ^ r := by
  have hl := log_two_pos'
  rw [← Real.mul_rpow (by positivity) (by linarith)]
  apply Real.one_le_rpow _ hr
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hl]; linarith

/-- From stretched exponential decay of `μ` and the cell lower bound, a polylog count. -/
lemma count_of_decay {C a α B : ℝ} (hC : 0 < C) (ha : 0 < a) (hα : 0 < α) (hB : 0 < B) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (μ : ℕ → ℝ), (∀ n : ℕ, μ n ≤ C * Real.exp (-(a * (n : ℝ) ^ α))) →
      ∀ (N : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      (∀ p : ℕ, 0 < p → p * (4 * p + 1) ≤ N → B * ε ≤ μ (p - 1)) →
      (N : ℝ) ≤ C' * Real.log (1 / ε) ^ (2 / α) := by
  have hl := log_two_pos'
  set c0 := |Real.log (C / B)| with hc0
  set c1 := (1 + c0 / Real.log 2) / a with hc1
  set c2 := (1 / Real.log 2) ^ (1 / α) + c1 ^ (1 / α) with hc2
  have hc1pos : 0 < c1 := by positivity
  have hc2pos : 0 < c2 := by positivity
  refine ⟨20 * c2 ^ 2 + 4 * (1 / Real.log 2) ^ (2 / α), by positivity, ?_⟩
  intro μ hμ N ε hε0 hε1 hN
  set L := Real.log (1 / ε) with hLdef
  have hL : Real.log 2 ≤ L := by
    rw [hLdef]; apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hε0]; linarith
  have hLpos : 0 < L := lt_of_lt_of_le hl hL
  have hL2a : 0 ≤ L ^ (2 / α) := by positivity
  have hbase : 4 ≤ 4 * (1 / Real.log 2) ^ (2 / α) * L ^ (2 / α) := by
    have := one_le_div_log_two_rpow hL (show 0 ≤ 2 / α by positivity)
    nlinarith
  set p := Nat.sqrt (N / 5) with hp
  by_cases hp0 : p = 0
  · have hN5 : N < 5 := by
      have h := Nat.lt_succ_sqrt' (N / 5)
      rw [← hp, hp0] at h
      norm_num at h
      omega
    have : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    nlinarith [sq_nonneg c2, mul_nonneg (sq_nonneg c2) hL2a]
  · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
    have hpp : p * p ≤ N / 5 := Nat.sqrt_le (N / 5)
    have h5 : 5 * (p * p) ≤ N := by
      have := Nat.mul_le_mul_left 5 hpp
      have h2 := Nat.mul_div_le N 5
      omega
    have hcond : p * (4 * p + 1) ≤ N := by nlinarith
    have hlow := hN p (by omega) hcond
    have hup := hμ (p - 1)
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp1]; simp
    rw [hcast] at hup
    have hpm1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (1 : ℝ) ≤ p := by exact_mod_cast hp1
      linarith
    -- a (p-1)^α ≤ L + c0
    have hexp : B * ε ≤ C * Real.exp (-(a * ((p : ℝ) - 1) ^ α)) := hlow.trans hup
    have hlog : a * ((p : ℝ) - 1) ^ α ≤ L + c0 := by
      have h1 : Real.log (B * ε) ≤ Real.log (C * Real.exp (-(a * ((p : ℝ) - 1) ^ α))) :=
        Real.log_le_log (by positivity) hexp
      have hB' : Real.log (B * ε) = Real.log B + Real.log ε := Real.log_mul hB.ne' hε0.ne'
      have hC' : Real.log (C * Real.exp (-(a * ((p : ℝ) - 1) ^ α))) =
          Real.log C + (-(a * ((p : ℝ) - 1) ^ α)) := by
        rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
      rw [hB', hC'] at h1
      have h2 : Real.log ε = -L := by
        rw [hLdef, one_div, Real.log_inv, neg_neg]
      have h3 : Real.log C - Real.log B ≤ c0 := by
        rw [hc0, ← Real.log_div (by positivity) (by positivity)]; exact le_abs_self _
      linarith
    have hc0L : L + c0 ≤ (1 + c0 / Real.log 2) * L := by
      have : c0 ≤ c0 / Real.log 2 * L := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hl]
        exact mul_le_mul_of_nonneg_left hL (abs_nonneg _)
      linarith
    have hpα : ((p : ℝ) - 1) ^ α ≤ c1 * L := by
      rw [hc1, div_mul_eq_mul_div, le_div_iff₀ ha]
      linarith
    have hp1' : (p : ℝ) - 1 ≤ c1 ^ (1 / α) * L ^ (1 / α) := by
      rw [← Real.mul_rpow (by positivity) hLpos.le]
      calc (p : ℝ) - 1 = (((p : ℝ) - 1) ^ α) ^ (1 / α) := by
            rw [← Real.rpow_mul hpm1, mul_one_div_cancel (ne_of_gt hα), Real.rpow_one]
        _ ≤ (c1 * L) ^ (1 / α) :=
            Real.rpow_le_rpow (by positivity) hpα (by positivity)
    have hone := one_le_div_log_two_rpow hL (show 0 ≤ 1 / α by positivity)
    have hpc : (p : ℝ) ≤ c2 * L ^ (1 / α) := by
      rw [hc2, add_mul]; linarith
    have hNlt : N < 5 * ((p + 1) * (p + 1)) := by
      have h := Nat.lt_succ_sqrt' (N / 5)
      rw [← hp] at h
      have := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 5)).mp h
      linarith
    have hN20 : (N : ℝ) ≤ 20 * (p : ℝ) ^ 2 := by
      have : N ≤ 20 * (p * p) := by nlinarith
      have h' : (N : ℝ) ≤ 20 * ((p : ℝ) * p) := by exact_mod_cast this
      nlinarith
    have hsq : (p : ℝ) ^ 2 ≤ c2 ^ 2 * L ^ (2 / α) := by
      have h0 : (0 : ℝ) ≤ p := by positivity
      have := pow_le_pow_left₀ h0 hpc 2
      have e : L ^ (2 / α) = (L ^ (1 / α)) ^ 2 := by
        rw [show (2 : ℝ) / α = 1 / α * 2 by ring, Real.rpow_mul hLpos.le, Real.rpow_two]
      rw [e, ← mul_pow]; exact this
    have h4 : 0 ≤ 4 * (1 / Real.log 2) ^ (2 / α) * L ^ (2 / α) := by positivity
    nlinarith

/-- From a family of bounds at all scales, stretched exponential decay. -/
lemma decay_of_family (μ : ℕ → ℝ) (M0 : ℝ) (hM0 : ∀ n, μ n ≤ M0)
    {A E0 γ : ℝ} (hA : 0 < A) (hγ : 0 < γ) (hE0 : 0 ≤ E0)
    (hfam : ∀ L : ℝ, Real.log 2 ≤ L → ∀ n : ℕ, A * L ^ (1 + γ) ≤ n →
      μ n ≤ E0 * Real.exp (-(L / 4))) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ n : ℕ, μ n ≤ C * Real.exp (-(a * (n : ℝ) ^ (1 / (1 + γ)))) := by
  have hl := log_two_pos'
  set β := 1 / (1 + γ) with hβ
  have hβpos : 0 < β := by positivity
  have hγ1 : (1 + γ) ≠ 0 := by positivity
  set a := (1 / 4) * (1 / A) ^ β with ha
  set n0 := A * Real.log 2 ^ (1 + γ) with hn0
  have hn0pos : 0 < n0 := by positivity
  refine ⟨E0 + |M0| * Real.exp (a * n0 ^ β) + 1, a, by positivity, by positivity, ?_⟩
  intro n
  have hE : 0 ≤ |M0| * Real.exp (a * n0 ^ β) := by positivity
  by_cases hn : n0 ≤ (n : ℝ)
  · set L := ((n : ℝ) / A) ^ β with hLdef
    have hnA : Real.log 2 ^ (1 + γ) ≤ (n : ℝ) / A := by
      rw [le_div_iff₀ hA, mul_comm]; exact hn
    have hL : Real.log 2 ≤ L := by
      have := Real.rpow_le_rpow (by positivity) hnA hβpos.le
      rw [hβ, ← Real.rpow_mul hl.le, mul_one_div_cancel hγ1, Real.rpow_one] at this
      exact this
    have hAL : A * L ^ (1 + γ) ≤ n := by
      rw [hLdef, hβ, ← Real.rpow_mul (by positivity), one_div_mul_cancel hγ1, Real.rpow_one]
      rw [mul_div_cancel₀ _ (ne_of_gt hA)]
    have h1 := hfam L hL n hAL
    have h2 : L / 4 = a * (n : ℝ) ^ β := by
      rw [hLdef, ha, Real.div_rpow (by positivity) hA.le, Real.div_rpow zero_le_one hA.le,
        Real.one_rpow]
      ring
    rw [h2] at h1
    have h3 : 0 ≤ Real.exp (-(a * (n : ℝ) ^ β)) := (Real.exp_pos _).le
    nlinarith
  · push Not at hn
    have h1 : (n : ℝ) ^ β ≤ n0 ^ β := Real.rpow_le_rpow (by positivity) hn.le hβpos.le
    have h2 : Real.exp (-(a * n0 ^ β)) ≤ Real.exp (-(a * (n : ℝ) ^ β)) := by
      apply Real.exp_le_exp.mpr
      have : a * (n : ℝ) ^ β ≤ a * n0 ^ β := mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have h3 : μ n ≤ |M0| * Real.exp (a * n0 ^ β) * Real.exp (-(a * (n : ℝ) ^ β)) := by
      calc μ n ≤ M0 := hM0 n
        _ ≤ |M0| := le_abs_self _
        _ = |M0| * Real.exp (a * n0 ^ β) * Real.exp (-(a * n0 ^ β)) := by
            rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hE
    have h4 : 0 ≤ Real.exp (-(a * (n : ℝ) ^ β)) := (Real.exp_pos _).le
    nlinarith

/-! ### P2 -/
/-- The cell `[m k, (m+1) k)`. -/
def cellSet (k : ℝ) (m : ℤ) : Set ℝ := Set.Ico ((m : ℝ) * k) (((m : ℝ) + 1) * k)

/-- The midpoint of the cell. -/
noncomputable def mid (k : ℝ) (m : ℤ) : ℝ := ((m : ℝ) + 1 / 2) * k

lemma measurableSet_cellSet (k : ℝ) (m : ℤ) : MeasurableSet (cellSet k m) := measurableSet_Ico

lemma mem_cellSet_iff {k : ℝ} (hk : 0 < k) (x : ℝ) (m : ℤ) :
    x ∈ cellSet k m ↔ ⌊x / k⌋ = m := by
  rw [Int.floor_eq_iff, cellSet, Set.mem_Ico, le_div_iff₀ hk, div_lt_iff₀ hk]

lemma mem_cellSet_floor {k : ℝ} (hk : 0 < k) (x : ℝ) : x ∈ cellSet k ⌊x / k⌋ :=
  (mem_cellSet_iff hk x _).mpr rfl

lemma abs_mid_sub_le {k : ℝ} (hk : 0 < k) {x : ℝ} {m : ℤ} (hx : x ∈ cellSet k m) :
    |mid k m - x| ≤ k / 2 := by
  rw [cellSet, Set.mem_Ico] at hx
  rw [mid, abs_le]
  constructor <;> nlinarith

lemma volume_cellSet {k : ℝ} (hk : 0 < k) (m : ℤ) : (volume (cellSet k m)).toReal = k := by
  rw [cellSet, Real.volume_Ico, ENNReal.toReal_ofReal (by nlinarith)]
  ring

lemma cellMass_sq {w : ℝ → ℂ} (k : ℝ) (m : ℤ) :
    cellMass w k m ^ 2 = ∫ x in cellSet k m, ‖w x‖ ^ 2 := by
  rw [cellMass, Real.sq_sqrt]
  · rfl
  · apply setIntegral_nonneg measurableSet_Ico
    intro x _; positivity

lemma cellMass_nonneg (w : ℝ → ℂ) (k : ℝ) (m : ℤ) : 0 ≤ cellMass w k m := Real.sqrt_nonneg _

/-- Pointwise consequence of a small cell mass for a bounded Lipschitz function. -/
lemma cube_le_cellMass {w : ℝ → ℂ} {k M W : ℝ} (hk : 0 < k) (hM : 0 < M) (hW : 0 < W)
    (hw2 : MemLp w 2) (hwb : ∀ x, ‖w x‖ ≤ W) (hwl : ∀ x y, ‖w x - w y‖ ≤ M * |x - y|) (x : ℝ) :
    ‖w x‖ ^ 3 ≤ 8 * (M + W / k) * cellMass w k ⌊x / k⌋ ^ 2 := by
  set m := ⌊x / k⌋ with hm
  set t := ‖w x‖ with ht
  set M' := M + W / k with hM'
  have hM'pos : 0 < M' := by positivity
  have ht0 : 0 ≤ t := norm_nonneg _
  set r := t / (2 * M') with hr
  have hr0 : 0 ≤ r := by positivity
  have hWk : W ≤ M' * k := by
    rw [hM', add_mul, div_mul_cancel₀ _ (ne_of_gt hk)]; nlinarith
  have hrk : 2 * r ≤ k := by
    rw [hr]
    rw [show 2 * (t / (2 * M')) = t / M' by field_simp]
    rw [div_le_iff₀ hM'pos]
    nlinarith [hwb x]
  have hx := mem_cellSet_floor hk x
  rw [← hm] at hx
  have hxc := hx
  rw [cellSet, Set.mem_Ico] at hxc
  -- an interval of length r inside the cell, containing x as an endpoint
  obtain ⟨a, hsub, hlen, hnear⟩ : ∃ a : ℝ, Set.Icc a (a + r) ⊆ cellSet k m ∧ True ∧
      ∀ y ∈ Set.Icc a (a + r), |y - x| ≤ r := by
    by_cases hcase : x + r < ((m : ℝ) + 1) * k
    · refine ⟨x, ?_, trivial, ?_⟩
      · intro y hy
        rw [cellSet, Set.mem_Ico]
        constructor <;> linarith [hy.1, hy.2]
      · intro y hy
        rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    · push Not at hcase
      refine ⟨x - r, ?_, trivial, ?_⟩
      · intro y hy
        rw [cellSet, Set.mem_Ico]
        constructor <;> linarith [hy.1, hy.2]
      · intro y hy
        rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  have hlow : ∀ y ∈ Set.Icc a (a + r), t ^ 2 / 4 ≤ ‖w y‖ ^ 2 := by
    intro y hy
    have h1 : ‖w x - w y‖ ≤ M * |x - y| := hwl x y
    have h2 : |x - y| ≤ r := by rw [abs_sub_comm]; exact hnear y hy
    have h3 : M * r ≤ t / 2 := by
      rw [hr]
      rw [show M * (t / (2 * M')) = (M / M') * (t / 2) by field_simp]
      have : M / M' ≤ 1 := by
        rw [div_le_one hM'pos, hM']; have : 0 ≤ W / k := by positivity
        linarith
      nlinarith [div_nonneg (le_of_lt hM) (le_of_lt hM'pos)]
    have h4 : t - ‖w y‖ ≤ ‖w x - w y‖ := by
      have := norm_sub_norm_le (w x) (w y); linarith
    have h5 : t / 2 ≤ ‖w y‖ := by nlinarith [mul_le_mul_of_nonneg_left h2 (le_of_lt hM)]
    have h6 : 0 ≤ t / 2 := by positivity
    nlinarith
  have hint : IntegrableOn (fun y => ‖w y‖ ^ 2) (cellSet k m) := by
    have : Integrable (fun y => ‖w y‖ ^ 2) := (memLp_two_iff_integrable_sq_norm hw2.1).mp hw2
    exact this.integrableOn
  have hI1 : ∫ y in Set.Icc a (a + r), ‖w y‖ ^ 2 ≤ ∫ y in cellSet k m, ‖w y‖ ^ 2 := by
    apply setIntegral_mono_set hint
    · filter_upwards with y; positivity
    · exact Filter.Eventually.of_forall hsub
  have hI2 : ∫ y in Set.Icc a (a + r), t ^ 2 / 4 ≤ ∫ y in Set.Icc a (a + r), ‖w y‖ ^ 2 := by
    apply setIntegral_mono_on
    · exact integrableOn_const (by simp)
    · exact hint.mono_set hsub
    · exact measurableSet_Icc
    · exact hlow
  have hI3 : ∫ y in Set.Icc a (a + r), t ^ 2 / 4 = r * (t ^ 2 / 4) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  have key : r * (t ^ 2 / 4) ≤ cellMass w k m ^ 2 := by
    rw [cellMass_sq]; linarith
  have : t ^ 3 = 8 * M' * (r * (t ^ 2 / 4)) := by
    rw [hr]; field_simp; ring
  rw [this]
  exact mul_le_mul_of_nonneg_left key (by positivity)

/-- Small cell mass forces `‖w x‖ ≤ K √ε` on that cell. -/
lemma norm_le_of_cellMass_le {w : ℝ → ℂ} {k M W : ℝ} (hk : 0 < k) (hM : 0 < M) (hW : 0 < W)
    (hw2 : MemLp w 2) (hwb : ∀ x, ‖w x‖ ≤ W) (hwl : ∀ x y, ‖w x - w y‖ ≤ M * |x - y|)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : ℝ) (hsmall : cellMass w k ⌊x / k⌋ ≤ ε) :
    ‖w x‖ ≤ (1 + 8 * (M + W / k)) * Real.sqrt ε := by
  have h1 := cube_le_cellMass hk hM hW hw2 hwb hwl x
  set K := 8 * (M + W / k) with hK
  have hK0 : 0 < K := by positivity
  set u := Real.sqrt ε with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu1 : u ≤ 1 := by rw [hu]; exact Real.sqrt_le_one.mpr hε1
  have hεu : ε = u ^ 2 := by rw [hu, Real.sq_sqrt hε0]
  have hm2 : cellMass w k ⌊x / k⌋ ^ 2 ≤ u ^ 4 := by
    have := pow_le_pow_left₀ (cellMass_nonneg w k _) hsmall 2
    rw [hεu] at this; nlinarith
  have h2 : ‖w x‖ ^ 3 ≤ K * u ^ 4 := h1.trans (mul_le_mul_of_nonneg_left hm2 (le_of_lt hK0))
  by_contra hcon
  push Not at hcon
  set t := ‖w x‖
  have hpos : 0 ≤ (1 + K) * u := by positivity
  have h3 : ((1 + K) * u) ^ 3 < t ^ 3 := by
    exact pow_lt_pow_left₀ hcon hpos (by norm_num)
  have h4 : K * u ^ 4 ≤ ((1 + K) * u) ^ 3 := by
    have e1 : u ^ 4 ≤ u ^ 3 := by
      have := pow_le_pow_of_le_one hu0 hu1 (show 3 ≤ 4 by norm_num); exact this
    have e2 : K ≤ (1 + K) ^ 3 := by nlinarith [sq_nonneg K, mul_pos hK0 hK0, pow_pos hK0 3]
    calc K * u ^ 4 ≤ K * u ^ 3 := mul_le_mul_of_nonneg_left e1 (le_of_lt hK0)
      _ ≤ (1 + K) ^ 3 * u ^ 3 := mul_le_mul_of_nonneg_right e2 (by positivity)
      _ = ((1 + K) * u) ^ 3 := by ring
  linarith

/-! ### P3 -/
/-- `K f (x) = ∫ f(y) / (x - y + i k) dy`. -/
noncomputable def Kf (k : ℝ) (f : L2R) (x : ℝ) : ℂ := ∫ y, kern k x y * f y

lemma integrand_eq (w : ℝ → ℂ) (k x y : ℝ) (c : ℂ) :
    w x / (((x - y : ℝ) : ℂ) + (k : ℂ) * Complex.I) * c = w x * (kern k x y * c) := by
  rw [kern, div_eq_mul_inv]; ring

lemma integral_eq_mul_Kf (w : ℝ → ℂ) (k : ℝ) (f : L2R) (x : ℝ) :
    ∫ y, w x / (((x - y : ℝ) : ℂ) + (k : ℂ) * Complex.I) * f y = w x * Kf k f x := by
  simp_rw [integrand_eq]
  rw [integral_const_mul]
  rfl

lemma Kf_integrable {k : ℝ} (hk : 0 < k) (f : L2R) (x : ℝ) :
    Integrable (fun y => kern k x y * f y) :=
  (cs_integral _ (memLp_kern hk x) f).1

lemma norm_Kf_le {k : ℝ} (hk : 0 < k) (f : L2R) (x : ℝ) :
    ‖Kf k f x‖ ≤ Real.sqrt (Real.pi / k) * ‖f‖ := by
  have h := (cs_integral _ (memLp_kern hk x) f).2
  simp_rw [norm_kern_sq hk, integral_kern_sq hk] at h
  exact h

lemma Kf_stronglyMeasurable {k : ℝ} (hk : 0 < k) (f : L2R) : StronglyMeasurable (Kf k f) := by
  unfold Kf
  apply StronglyMeasurable.integral_prod_right (f := fun x y => kern k x y * f y)
  apply StronglyMeasurable.mul
  · exact (continuous_kern hk).stronglyMeasurable
  · exact (Lp.stronglyMeasurable f).comp_measurable measurable_snd

lemma Kf_add {k : ℝ} (hk : 0 < k) (f g : L2R) (x : ℝ) :
    Kf k (f + g) x = Kf k f x + Kf k g x := by
  unfold Kf
  rw [← integral_add (Kf_integrable hk f x) (Kf_integrable hk g x)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add f g] with y hy
  rw [hy]; simp [mul_add]

lemma Kf_smul {k : ℝ} (c : ℂ) (f : L2R) (x : ℝ) :
    Kf k (c • f) x = c * Kf k f x := by
  unfold Kf
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c f] with y hy
  rw [hy]; simp; ring

lemma memLp_Tf {w : ℝ → ℂ} (hwm : AEStronglyMeasurable w) (hw : MemLp w 2) {k : ℝ} (hk : 0 < k)
    (f : L2R) : MemLp (fun x => w x * Kf k f x) 2 := by
  refine MemLp.of_le_mul (c := Real.sqrt (Real.pi / k) * ‖f‖) hw ?_ ?_
  · exact hwm.mul (Kf_stronglyMeasurable hk f).aestronglyMeasurable
  · filter_upwards with x
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_Kf_le hk f x) (norm_nonneg _)

noncomputable def TopL {w : ℝ → ℂ} (hwm : AEStronglyMeasurable w) (hw : MemLp w 2) {k : ℝ}
    (hk : 0 < k) : L2R →ₗ[ℂ] L2R where
  toFun f := (memLp_Tf hwm hw hk f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards with x
    simp [Kf_add hk, mul_add]
  map_smul' c f := by
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards with x
    simp [Kf_smul]; ring

lemma TopL_bound {w : ℝ → ℂ} (hwm : AEStronglyMeasurable w) (hw : MemLp w 2) {k : ℝ}
    (hk : 0 < k) (f : L2R) :
    ‖TopL hwm hw hk f‖ ≤ (Real.sqrt (Real.pi / k) * ‖hw.toLp w‖) * ‖f‖ := by
  have h : ‖TopL hwm hw hk f‖ ≤ (Real.sqrt (Real.pi / k) * ‖f‖) * ‖hw.toLp w‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(memLp_Tf hwm hw hk f).coeFn_toLp, hw.coeFn_toLp] with x hx1 hx2
    change ‖((memLp_Tf hwm hw hk f).toLp _ : ℝ → ℂ) x‖ ≤ _
    rw [hx1, hx2, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_Kf_le hk f x) (norm_nonneg _)
  calc _ ≤ _ := h
    _ = _ := by ring

noncomputable def Top {w : ℝ → ℂ} (hwm : AEStronglyMeasurable w) (hw : MemLp w 2) {k : ℝ}
    (hk : 0 < k) : L2R →L[ℂ] L2R :=
  (TopL hwm hw hk).mkContinuous _ (TopL_bound hwm hw hk)

lemma Top_isCauchy {w : ℝ → ℂ} (hwm : AEStronglyMeasurable w) (hw : MemLp w 2) {k : ℝ}
    (hk : 0 < k) : IsCauchyWeightOp w k (Top hwm hw hk) := by
  intro f
  change ((memLp_Tf hwm hw hk f).toLp _ : ℝ → ℂ) =ᵐ[volume] _
  filter_upwards [(memLp_Tf hwm hw hk f).coeFn_toLp] with x hx
  rw [hx, integral_eq_mul_Kf]

lemma exists_isCauchy {w : ℝ → ℂ} (hwm : AEStronglyMeasurable w) (hw : MemLp w 2) {k : ℝ}
    (hk : 0 < k) : ∃ T, IsCauchyWeightOp w k T := ⟨_, Top_isCauchy hwm hw hk⟩

lemma isCauchy_unique {w : ℝ → ℂ} {k : ℝ} {T₁ T₂ : L2R →L[ℂ] L2R}
    (h₁ : IsCauchyWeightOp w k T₁) (h₂ : IsCauchyWeightOp w k T₂) : T₁ = T₂ := by
  ext1 f
  apply Lp.ext
  filter_upwards [h₁ f, h₂ f] with x hx1 hx2
  rw [hx1, hx2]

/-- For T satisfying the kernel property, T f = w · K f a.e. -/
lemma isCauchy_apply {w : ℝ → ℂ} {k : ℝ} {T : L2R →L[ℂ] L2R} (hT : IsCauchyWeightOp w k T)
    (f : L2R) : (T f : ℝ → ℂ) =ᵐ[volume] fun x => w x * Kf k f x := by
  filter_upwards [hT f] with x hx
  rw [hx, integral_eq_mul_Kf]

/-! ### P4 -/
lemma singVal_set_bdd (T : L2R →L[ℂ] L2R) (n : ℕ) :
    BddBelow {r : ℝ | ∃ F : L2R →L[ℂ] L2R, Module.rank ℂ (LinearMap.range (F : L2R →ₗ[ℂ] L2R)) ≤ n ∧
      ‖T - F‖ = r} := by
  refine ⟨0, ?_⟩
  rintro r ⟨F, -, rfl⟩
  exact norm_nonneg _

lemma singVal_set_nonempty (T : L2R →L[ℂ] L2R) (n : ℕ) :
    {r : ℝ | ∃ F : L2R →L[ℂ] L2R, Module.rank ℂ (LinearMap.range (F : L2R →ₗ[ℂ] L2R)) ≤ n ∧
      ‖T - F‖ = r}.Nonempty := by
  refine ⟨‖T - 0‖, 0, ?_, rfl⟩
  simp

lemma singVal_le (T F : L2R →L[ℂ] L2R) (n : ℕ)
    (hF : Module.rank ℂ (LinearMap.range (F : L2R →ₗ[ℂ] L2R)) ≤ n) : singVal T n ≤ ‖T - F‖ :=
  csInf_le (singVal_set_bdd T n) ⟨F, hF, rfl⟩

lemma singVal_le_norm (T : L2R →L[ℂ] L2R) (n : ℕ) : singVal T n ≤ ‖T‖ := by
  have := singVal_le T 0 n (by simp)
  simpa using this

lemma singVal_nonneg (T : L2R →L[ℂ] L2R) (n : ℕ) : 0 ≤ singVal T n := by
  apply le_csInf (singVal_set_nonempty T n)
  rintro r ⟨F, -, rfl⟩
  exact norm_nonneg _

lemma exists_ker_of_rank_lt {p n : ℕ} (hnp : n < p) (L : (Fin p → ℂ) →ₗ[ℂ] L2R)
    (F : L2R →L[ℂ] L2R) (hF : Module.rank ℂ (LinearMap.range (F : L2R →ₗ[ℂ] L2R)) ≤ n) :
    ∃ c : Fin p → ℂ, c ≠ 0 ∧ F (L c) = 0 := by
  by_contra hcon
  push Not at hcon
  set G : (Fin p → ℂ) →ₗ[ℂ] L2R := (F : L2R →ₗ[ℂ] L2R) ∘ₗ L
  have hinj : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    by_contra hc0
    exact hcon c hc0 hc
  have h1 : Module.rank ℂ (LinearMap.range G) = p := by
    rw [rank_range_of_injective G hinj]
    simp
  have h2 : LinearMap.range G ≤ LinearMap.range (F : L2R →ₗ[ℂ] L2R) := LinearMap.range_comp_le_range _ _
  have h3 := Submodule.rank_mono h2
  rw [h1] at h3
  have h4 : (p : Cardinal) ≤ n := h3.trans hF
  have h5 : p ≤ n := by exact_mod_cast h4
  omega

lemma le_singVal (T : L2R →L[ℂ] L2R) {p n : ℕ} (hnp : n < p) (L : (Fin p → ℂ) →ₗ[ℂ] L2R)
    (A B : ℝ) (hB : 0 < B)
    (hL : ∀ c, ‖L c‖ ≤ B * Real.sqrt (∑ i, ‖c i‖ ^ 2))
    (hT : ∀ c, A * Real.sqrt (∑ i, ‖c i‖ ^ 2) ≤ ‖T (L c)‖) : A / B ≤ singVal T n := by
  apply le_csInf (singVal_set_nonempty T n)
  rintro r ⟨F, hF, rfl⟩
  obtain ⟨c, hc0, hFc⟩ := exists_ker_of_rank_lt hnp L F hF
  have hs : 0 < Real.sqrt (∑ i, ‖c i‖ ^ 2) := by
    apply Real.sqrt_pos.mpr
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra h; push Not at h; exact hc0 (funext h)
    have : 0 < ‖c i‖ ^ 2 := by positivity
    calc 0 < ‖c i‖ ^ 2 := this
      _ ≤ ∑ j, ‖c j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => ‖c j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  have h1 : T (L c) = (T - F) (L c) := by simp [hFc]
  have h2 : ‖T (L c)‖ ≤ ‖T - F‖ * (B * Real.sqrt (∑ i, ‖c i‖ ^ 2)) := by
    rw [h1]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (hL c) (norm_nonneg _))
  have h3 := (hT c).trans h2
  rw [div_le_iff₀ hB]
  have : A * Real.sqrt (∑ i, ‖c i‖ ^ 2) ≤ (‖T - F‖ * B) * Real.sqrt (∑ i, ‖c i‖ ^ 2) := by
    linarith [h3]
  exact le_of_mul_le_mul_right this hs

/-! ### P5 -/
noncomputable def phi (w : ℝ → ℂ) (k : ℝ) (q : ℤ × ℕ) : ℝ → ℂ :=
  (cellSet k q.1).indicator (fun x => w x * ((mid k q.1 - x : ℝ) : ℂ) ^ q.2)

noncomputable def psi (k : ℝ) (q : ℤ × ℕ) (y : ℝ) : ℂ := kern k (mid k q.1) y ^ (q.2 + 1)

lemma kern_sub_kern {k : ℝ} (hk : 0 < k) (a b y : ℝ) :
    kern k a y - kern k b y = ((b - a : ℝ) : ℂ) * kern k b y * kern k a y := by
  have ha := den_ne_zero hk a y
  have hb := den_ne_zero hk b y
  unfold kern
  field_simp
  push_cast
  ring

lemma geom {k : ℝ} (hk : 0 < k) (x c y : ℝ) (J : ℕ) :
    kern k x y - ∑ j ∈ Finset.range J, ((c - x : ℝ) : ℂ) ^ j * kern k c y ^ (j + 1)
      = (((c - x : ℝ) : ℂ) * kern k c y) ^ J * kern k x y := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih]
    have h := kern_sub_kern hk x c y
    linear_combination ((((c - x : ℝ) : ℂ) * kern k c y) ^ J) * h

lemma norm_phi_le {w : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (q : ℤ × ℕ) (x : ℝ) :
    ‖phi w k q x‖ ≤ (k / 2) ^ q.2 * ‖w x‖ := by
  unfold phi
  by_cases hx : x ∈ cellSet k q.1
  · rw [Set.indicator_of_mem hx, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_mid_sub_le hk hx) _)
      (norm_nonneg _)
  · rw [Set.indicator_of_notMem hx, norm_zero]; positivity

lemma memLp_phi {w : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hwc : Continuous w) (hw2 : MemLp w 2)
    (q : ℤ × ℕ) : MemLp (phi w k q) 2 := by
  refine MemLp.of_le_mul (c := (k / 2) ^ q.2) hw2 ?_ ?_
  · unfold phi
    apply AEStronglyMeasurable.indicator _ (measurableSet_cellSet k q.1)
    exact (hwc.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards with x
    exact norm_phi_le hk q x

lemma continuous_psi {k : ℝ} (hk : 0 < k) (q : ℤ × ℕ) : Continuous (psi k q) := by
  unfold psi
  exact ((continuous_kern hk).comp (Continuous.prodMk_right (mid k q.1))).pow _

lemma norm_psi_le {k : ℝ} (hk : 0 < k) (q : ℤ × ℕ) (y : ℝ) :
    ‖psi k q y‖ ≤ (k⁻¹) ^ q.2 * ‖kern k (mid k q.1) y‖ := by
  unfold psi
  rw [norm_pow, pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_kern_le hk _ _) _)
    (norm_nonneg _)

lemma memLp_psi {k : ℝ} (hk : 0 < k) (q : ℤ × ℕ) : MemLp (psi k q) 2 := by
  refine MemLp.of_le_mul (c := (k⁻¹) ^ q.2) (memLp_kern hk (mid k q.1)) ?_ ?_
  · exact (continuous_psi hk q).aestronglyMeasurable
  · filter_upwards with y
    exact norm_psi_le hk q y

lemma memLp_conj {g : ℝ → ℂ} (hg : MemLp g 2) : MemLp (fun y => (starRingEnd ℂ) (g y)) 2 :=
  hg.star

lemma inner_toLp_conj {g : ℝ → ℂ} (hg : MemLp g 2) (f : L2R) :
    inner ℂ ((memLp_conj hg).toLp _ : L2R) f = ∫ y, g y * f y := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_conj hg).coeFn_toLp] with y hy
  rw [hy, RCLike.inner_apply']
  simp

noncomputable def PhiL {w : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hwc : Continuous w) (hw2 : MemLp w 2)
    (q : ℤ × ℕ) : L2R := (memLp_phi hk hwc hw2 q).toLp _

noncomputable def PsiC {k : ℝ} (hk : 0 < k) (q : ℤ × ℕ) : L2R := (memLp_conj (memLp_psi hk q)).toLp _

noncomputable def rk {w : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hwc : Continuous w) (hw2 : MemLp w 2)
    (q : ℤ × ℕ) : L2R →L[ℂ] L2R :=
  (innerSL ℂ (PsiC hk q)).smulRight (PhiL hk hwc hw2 q)

lemma rk_apply {w : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hwc : Continuous w) (hw2 : MemLp w 2)
    (q : ℤ × ℕ) (f : L2R) :
    rk hk hwc hw2 q f = (∫ y, psi k q y * f y) • PhiL hk hwc hw2 q := by
  rw [rk, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, PsiC, inner_toLp_conj (memLp_psi hk q)]

noncomputable def Fop {w : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hwc : Continuous w) (hw2 : MemLp w 2)
    (s : Finset (ℤ × ℕ)) : L2R →L[ℂ] L2R :=
  ∑ q ∈ s, rk hk hwc hw2 q

lemma Fop_apply {w : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hwc : Continuous w) (hw2 : MemLp w 2)
    (s : Finset (ℤ × ℕ)) (f : L2R) :
    Fop hk hwc hw2 s f = ∑ q ∈ s, (∫ y, psi k q y * f y) • PhiL hk hwc hw2 q := by
  rw [Fop, ContinuousLinearMap.sum_apply]
  simp_rw [rk_apply]

lemma coeFn_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℂ) (g : ι → L2R) (gf : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, (g i : ℝ → ℂ) =ᵐ[volume] gf i) :
    (⇑(∑ i ∈ s, c i • g i) : ℝ → ℂ) =ᵐ[volume] fun x => ∑ i ∈ s, c i * gf i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    have ih' := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
    have hi := hg i (Finset.mem_insert_self i s)
    filter_upwards [Lp.coeFn_add (c i • g i) (∑ j ∈ s, c j • g j), Lp.coeFn_smul (c i) (g i), ih', hi]
      with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]

lemma coeFn_Fop {w : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hwc : Continuous w) (hw2 : MemLp w 2)
    (s : Finset (ℤ × ℕ)) (f : L2R) :
    (Fop hk hwc hw2 s f : ℝ → ℂ) =ᵐ[volume]
      fun x => ∑ q ∈ s, (∫ y, psi k q y * f y) * phi w k q x := by
  rw [Fop_apply]
  exact coeFn_sum_smul s _ _ _ (fun q _ => (memLp_phi hk hwc hw2 q).coeFn_toLp)

lemma rank_Fop {w : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hwc : Continuous w) (hw2 : MemLp w 2)
    (s : Finset (ℤ × ℕ)) :
    Module.rank ℂ (LinearMap.range (Fop hk hwc hw2 s : L2R →ₗ[ℂ] L2R)) ≤ s.card := by
  classical
  have hsub : LinearMap.range (Fop hk hwc hw2 s : L2R →ₗ[ℂ] L2R) ≤
      Submodule.span ℂ ((s.image (PhiL hk hwc hw2) : Finset L2R) : Set L2R) := by
    rintro _ ⟨f, rfl⟩
    change Fop hk hwc hw2 s f ∈ _
    rw [Fop_apply]
    apply Submodule.sum_mem
    intro q hq
    apply Submodule.smul_mem
    apply Submodule.subset_span
    simp only [Finset.coe_image]
    exact Set.mem_image_of_mem _ hq
  calc Module.rank ℂ (LinearMap.range (Fop hk hwc hw2 s : L2R →ₗ[ℂ] L2R))
      ≤ Module.rank ℂ (Submodule.span ℂ ((s.image (PhiL hk hwc hw2) : Finset L2R) : Set L2R)) :=
        Submodule.rank_mono hsub
    _ ≤ (s.image (PhiL hk hwc hw2)).card := rank_span_finset_le _
    _ ≤ s.card := by exact_mod_cast Finset.card_image_le

/-- The remainder kernel. -/
noncomputable def Rk (w : ℝ → ℂ) (k : ℝ) (s : Finset (ℤ × ℕ)) (x y : ℝ) : ℂ :=
  w x * kern k x y - ∑ q ∈ s, phi w k q x * psi k q y

lemma sum_phi_psi {w : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (S : Finset ℤ) (J : ℕ) (x y : ℝ) :
    ∑ q ∈ S ×ˢ Finset.range J, phi w k q x * psi k q y =
      if ⌊x / k⌋ ∈ S then
        w x * ∑ j ∈ Finset.range J, ((mid k ⌊x / k⌋ - x : ℝ) : ℂ) ^ j * kern k (mid k ⌊x / k⌋) y ^ (j + 1)
      else 0 := by
  classical
  rw [Finset.sum_product]
  have hinner : ∀ m ∈ S, ∑ j ∈ Finset.range J, phi w k (m, j) x * psi k (m, j) y =
      if ⌊x / k⌋ = m then
        w x * ∑ j ∈ Finset.range J, ((mid k ⌊x / k⌋ - x : ℝ) : ℂ) ^ j * kern k (mid k ⌊x / k⌋) y ^ (j + 1)
      else 0 := by
    intro m _
    by_cases hm : ⌊x / k⌋ = m
    · rw [if_pos hm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hx : x ∈ cellSet k m := (mem_cellSet_iff hk x m).mpr hm
      rw [phi, Set.indicator_of_mem hx, psi, hm]
      ring
    · rw [if_neg hm]
      apply Finset.sum_eq_zero
      intro j _
      have hx : x ∉ cellSet k m := fun h => hm ((mem_cellSet_iff hk x m).mp h)
      rw [phi, Set.indicator_of_notMem hx, zero_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq]

lemma norm_Rk_le {w : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (S : Finset ℤ) (J : ℕ) (x y : ℝ) :
    ‖Rk w k (S ×ˢ Finset.range J) x y‖ ≤
      (‖w x‖ * (if ⌊x / k⌋ ∈ S then (1 / 2 : ℝ) ^ J else 1)) * ‖kern k x y‖ := by
  unfold Rk
  rw [sum_phi_psi hk]
  split_ifs with hS
  · rw [← mul_sub, geom hk, norm_mul, norm_mul, norm_pow]
    have hx := mem_cellSet_floor hk x
    have h1 : ‖((mid k ⌊x / k⌋ - x : ℝ) : ℂ) * kern k (mid k ⌊x / k⌋) y‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |mid k ⌊x / k⌋ - x| * ‖kern k (mid k ⌊x / k⌋) y‖ ≤ (k / 2) * k⁻¹ :=
            mul_le_mul (abs_mid_sub_le hk hx) (norm_kern_le hk _ _) (norm_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 J
    calc ‖w x‖ * (‖((mid k ⌊x / k⌋ - x : ℝ) : ℂ) * kern k (mid k ⌊x / k⌋) y‖ ^ J * ‖kern k x y‖)
        ≤ ‖w x‖ * ((1 / 2) ^ J * ‖kern k x y‖) := by gcongr
      _ = _ := by ring
  · rw [sub_zero, norm_mul, mul_one]

lemma memLp_Rk {w : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (s : Finset (ℤ × ℕ)) (x : ℝ) :
    MemLp (fun y => Rk w k s x y) 2 := by
  unfold Rk
  apply MemLp.sub
  · exact (memLp_kern hk x).const_mul (w x)
  · apply memLp_finsetSum
    intro q _
    exact (memLp_psi hk q).const_mul _

lemma integral_Rk_mul {w : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (s : Finset (ℤ × ℕ)) (f : L2R) (x : ℝ) :
    ∫ y, Rk w k s x y * f y =
      w x * Kf k f x - ∑ q ∈ s, (∫ y, psi k q y * f y) * phi w k q x := by
  have hpsi : ∀ q ∈ s, Integrable (fun y => phi w k q x * (psi k q y * f y)) :=
    fun q _ => ((cs_integral _ (memLp_psi hk q) f).1).const_mul _
  have e : ∀ y, Rk w k s x y * f y =
      w x * (kern k x y * f y) - ∑ q ∈ s, phi w k q x * (psi k q y * f y) := by
    intro y; unfold Rk; rw [sub_mul, Finset.sum_mul]; congr 1
    · ring
    · apply Finset.sum_congr rfl; intro q _; ring
  simp_rw [e]
  rw [integral_sub ((Kf_integrable hk f x).const_mul _) (integrable_finsetSum s hpsi),
    integral_const_mul, integral_finsetSum s hpsi]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  rw [integral_const_mul, mul_comm]

lemma norm_integral_Rk_le {w : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (S : Finset ℤ) (J : ℕ) (f : L2R)
    (x : ℝ) :
    ‖∫ y, Rk w k (S ×ˢ Finset.range J) x y * f y‖ ≤
      (‖w x‖ * (if ⌊x / k⌋ ∈ S then (1 / 2 : ℝ) ^ J else 1)) * Real.sqrt (Real.pi / k) * ‖f‖ := by
  set c := ‖w x‖ * (if ⌊x / k⌋ ∈ S then (1 / 2 : ℝ) ^ J else 1) with hc
  have hc0 : 0 ≤ c := by rw [hc]; split_ifs <;> positivity
  have h1 := (cs_integral _ (memLp_Rk (w := w) hk (S ×ˢ Finset.range J) x) f).2
  have h2 : ∫ y, ‖Rk w k (S ×ˢ Finset.range J) x y‖ ^ 2 ≤ c ^ 2 * (Real.pi / k) := by
    rw [← integral_kern_sq hk x, ← integral_const_mul]
    apply integral_mono
    · exact (memLp_two_iff_integrable_sq_norm (memLp_Rk (w := w) hk _ x).1).mp (memLp_Rk (w := w) hk _ x)
    · exact (integrable_kern_sq hk x).const_mul _
    · intro y
      have := norm_Rk_le (w := w) hk S J x y
      simp only
      rw [← norm_kern_sq hk x y, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have h3 : Real.sqrt (∫ y, ‖Rk w k (S ×ˢ Finset.range J) x y‖ ^ 2) ≤ c * Real.sqrt (Real.pi / k) := by
    calc _ ≤ Real.sqrt (c ^ 2 * (Real.pi / k)) := Real.sqrt_le_sqrt h2
      _ = c * Real.sqrt (Real.pi / k) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc0]
  exact h1.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))

/-- Core upper bound: a finite-rank approximation with an integrable pointwise majorant. -/
lemma upper_core {w : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hwc : Continuous w) (hw2 : MemLp w 2)
    (T : L2R →L[ℂ] L2R) (hT : IsCauchyWeightOp w k T) (S : Finset ℤ) (J : ℕ)
    (g : ℝ → ℝ) (hg : Integrable g)
    (hwg : ∀ x, (‖w x‖ * (if ⌊x / k⌋ ∈ S then (1 / 2 : ℝ) ^ J else 1)) ^ 2 ≤ g x) :
    singVal T (S.card * J) ≤ Real.sqrt (Real.pi / k) * Real.sqrt (∫ x, g x) := by
  set s := S ×ˢ Finset.range J with hs
  set F := Fop hk hwc hw2 s with hF
  have hrank : Module.rank ℂ (LinearMap.range (F : L2R →ₗ[ℂ] L2R)) ≤ ((S.card * J : ℕ) : Cardinal) := by
    have := rank_Fop hk hwc hw2 s
    rw [hs, Finset.card_product, Finset.card_range] at this
    exact_mod_cast this
  refine (singVal_le T F _ hrank).trans ?_
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  have hae : ((T - F) f : ℝ → ℂ) =ᵐ[volume] fun x => ∫ y, Rk w k s x y * f y := by
    filter_upwards [Lp.coeFn_sub (T f) (F f), isCauchy_apply hT f, coeFn_Fop hk hwc hw2 s f]
      with x h1 h2 h3
    rw [ContinuousLinearMap.sub_apply, h1, Pi.sub_apply, h2, h3, integral_Rk_mul hk]
  have hsq : ‖(T - F) f‖ ^ 2 ≤ (Real.pi / k) * ‖f‖ ^ 2 * ∫ x, g x := by
    rw [L2_norm_sq, ← integral_const_mul]
    apply integral_mono_ae
    · exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    · exact hg.const_mul _
    · filter_upwards [hae] with x hx
      rw [hx]
      have h1 := norm_integral_Rk_le (w := w) hk S J f x
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 := hwg x
      have hpi : 0 ≤ Real.pi / k := by positivity
      calc ‖∫ y, Rk w k s x y * f y‖ ^ 2
          ≤ ((‖w x‖ * (if ⌊x / k⌋ ∈ S then (1 / 2 : ℝ) ^ J else 1)) * Real.sqrt (Real.pi / k) * ‖f‖) ^ 2 := h2
        _ = (‖w x‖ * (if ⌊x / k⌋ ∈ S then (1 / 2 : ℝ) ^ J else 1)) ^ 2 * (Real.pi / k) * ‖f‖ ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hpi]
        _ ≤ g x * (Real.pi / k) * ‖f‖ ^ 2 := by gcongr
        _ = Real.pi / k * ‖f‖ ^ 2 * g x := by ring
  have hg0 : 0 ≤ ∫ x, g x := integral_nonneg (fun x => (sq_nonneg _).trans (hwg x))
  have : ‖(T - F) f‖ ≤ Real.sqrt ((Real.pi / k) * ‖f‖ ^ 2 * ∫ x, g x) :=
    Real.le_sqrt_of_sq_le hsq
  calc ‖(T - F) f‖ ≤ Real.sqrt ((Real.pi / k) * ‖f‖ ^ 2 * ∫ x, g x) := this
    _ = Real.sqrt (Real.pi / k) * Real.sqrt (∫ x, g x) * ‖f‖ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
      ring

/-! ### P6 -/
lemma volume_cellSet_lt_top (k : ℝ) (m : ℤ) : volume (cellSet k m) < ⊤ := by
  rw [cellSet]; exact measure_Ico_lt_top

noncomputable def ind (k : ℝ) (m : ℤ) : L2R :=
  indicatorConstLp 2 (measurableSet_cellSet k m) (volume_cellSet_lt_top k m).ne (1 : ℂ)

lemma cell_disjoint {k : ℝ} (hk : 0 < k) {m m' : ℤ} (h : m ≠ m') :
    Disjoint (cellSet k m) (cellSet k m') := by
  rw [Set.disjoint_left]
  intro x h1 h2
  rw [mem_cellSet_iff hk] at h1 h2
  exact h (h1.symm.trans h2)

lemma integrableOn_kern {k : ℝ} (hk : 0 < k) (x : ℝ) (m : ℤ) :
    IntegrableOn (fun y => kern k x y) (cellSet k m) := by
  apply Measure.integrableOn_of_bounded (M := k⁻¹) (volume_cellSet_lt_top k m).ne
  · exact ((continuous_kern hk).comp (Continuous.prodMk_right x)).aestronglyMeasurable
  · filter_upwards with y
    exact norm_kern_le hk x y

lemma Kf_ind_sum {k : ℝ} (hk : 0 < k) {p : ℕ} (c : Fin p → ℂ) (g : Fin p → ℤ) (x : ℝ) :
    Kf k (∑ i, c i • ind k (g i)) x = ∑ i, c i * ∫ y in cellSet k (g i), kern k x y := by
  have hco := coeFn_sum_smul Finset.univ c (fun i => ind k (g i))
    (fun i => (cellSet k (g i)).indicator (fun _ => (1 : ℂ)))
    (fun i _ => indicatorConstLp_coeFn)
  unfold Kf
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin p)),
      Integrable (fun y => c i * (cellSet k (g i)).indicator (fun y => kern k x y) y) := by
    intro i _
    exact ((integrableOn_kern hk x (g i)).integrable_indicator (measurableSet_cellSet k (g i))).const_mul _
  calc ∫ y, kern k x y * (∑ i, c i • ind k (g i)) y
      = ∫ y, ∑ i, c i * (cellSet k (g i)).indicator (fun y => kern k x y) y := by
        apply integral_congr_ae
        filter_upwards [hco] with y hy
        rw [hy, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hyi : y ∈ cellSet k (g i)
        · rw [Set.indicator_of_mem hyi, Set.indicator_of_mem hyi]; ring
        · rw [Set.indicator_of_notMem hyi, Set.indicator_of_notMem hyi]; ring
    _ = ∑ i, c i * ∫ y in cellSet k (g i), kern k x y := by
        rw [integral_finsetSum _ hint]
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_const_mul, integral_indicator (measurableSet_cellSet k (g i))]

lemma norm_ind_sum_sq {k : ℝ} (hk : 0 < k) {p : ℕ} (c : Fin p → ℂ) (g : Fin p → ℤ)
    (hg : Function.Injective g) :
    ‖∑ i, c i • ind k (g i)‖ ^ 2 = k * ∑ i, ‖c i‖ ^ 2 := by
  have hco := coeFn_sum_smul Finset.univ c (fun i => ind k (g i))
    (fun i => (cellSet k (g i)).indicator (fun _ => (1 : ℂ)))
    (fun i _ => indicatorConstLp_coeFn)
  rw [L2_norm_sq]
  have hpt : ∀ x, ‖∑ i, c i * (cellSet k (g i)).indicator (fun _ => (1 : ℂ)) x‖ ^ 2 =
      ∑ i, ‖c i‖ ^ 2 * (cellSet k (g i)).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hex : ∃ i, x ∈ cellSet k (g i)
    · obtain ⟨i, hi⟩ := hex
      have hother : ∀ j, j ≠ i → x ∉ cellSet k (g j) := by
        intro j hj hxj
        rw [mem_cellSet_iff hk] at hi hxj
        exact hj (hg (hxj.symm.trans hi))
      rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
      · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi]; simp
      · intro j _ hj; rw [Set.indicator_of_notMem (hother j hj)]; simp
      · simp
      · intro j _ hj; rw [Set.indicator_of_notMem (hother j hj)]; simp
      · simp
    · push Not at hex
      simp [Set.indicator_of_notMem (hex _)]
  calc ∫ x, ‖(∑ i, c i • ind k (g i)) x‖ ^ 2
      = ∫ x, ∑ i, ‖c i‖ ^ 2 * (cellSet k (g i)).indicator (fun _ => (1 : ℝ)) x := by
        apply integral_congr_ae
        filter_upwards [hco] with x hx
        rw [hx, hpt]
    _ = ∑ i, ‖c i‖ ^ 2 * k := by
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro i _
          rw [integral_const_mul]
          congr 1
          rw [show (fun x => (cellSet k (g i)).indicator (fun _ => (1 : ℝ)) x) =
            (cellSet k (g i)).indicator 1 from rfl]
          rw [integral_indicator_one (measurableSet_cellSet k (g i))]
          exact volume_cellSet hk (g i)
        · intro i _
          apply Integrable.const_mul
          exact (integrableOn_const (C := (1 : ℝ)) (volume_cellSet_lt_top k (g i)).ne).integrable_indicator
            (measurableSet_cellSet k (g i))
    _ = k * ∑ i, ‖c i‖ ^ 2 := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring

lemma im_kern {k : ℝ} (x y : ℝ) : (kern k x y).im = -(k / ((x - y) ^ 2 + k ^ 2)) := by
  rw [kern, Complex.inv_im, Complex.normSq_apply]
  simp
  ring

lemma own_cell {k : ℝ} (hk : 0 < k) {x : ℝ} {m : ℤ} (hx : x ∈ cellSet k m) :
    1 / 2 ≤ ‖∫ y in cellSet k m, kern k x y‖ := by
  have hI := integrableOn_kern hk x m
  have h1 : ∫ y in cellSet k m, (kern k x y).im = (∫ y in cellSet k m, kern k x y).im := by
    have := integral_im (𝕜 := ℂ) hI
    simpa using this
  have h2 : ∫ y in cellSet k m, (1 / (2 * k)) ≤ ∫ y in cellSet k m, -(kern k x y).im := by
    apply setIntegral_mono_on
    · exact integrableOn_const (volume_cellSet_lt_top k m).ne
    · exact hI.im.neg
    · exact measurableSet_cellSet k m
    · intro y hy
      rw [im_kern, neg_neg]
      have hxc := hx; have hyc := hy
      rw [cellSet, Set.mem_Ico] at hxc hyc
      have hd : (x - y) ^ 2 ≤ k ^ 2 := by
        have : |x - y| ≤ k := by rw [abs_le]; constructor <;> nlinarith
        calc (x - y) ^ 2 = |x - y| ^ 2 := (sq_abs _).symm
          _ ≤ k ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  rw [setIntegral_const, measureReal_def, volume_cellSet hk, smul_eq_mul, integral_neg, h1] at h2
  have h3 : k * (1 / (2 * k)) = 1 / 2 := by field_simp
  rw [h3] at h2
  calc (1 : ℝ) / 2 ≤ -(∫ y in cellSet k m, kern k x y).im := h2
    _ ≤ |(∫ y in cellSet k m, kern k x y).im| := neg_le_abs _
    _ ≤ ‖∫ y in cellSet k m, kern k x y‖ := Complex.abs_im_le_norm _

lemma far_cell {k : ℝ} (hk : 0 < k) {x : ℝ} {m m' : ℤ} (hx : x ∈ cellSet k m') {d : ℤ}
    (hd : 2 ≤ d) (hmm : d ≤ |m - m'|) :
    ‖∫ y in cellSet k m, kern k x y‖ ≤ 1 / (d - 1) := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hfar : ∀ y ∈ cellSet k m, ((d : ℝ) - 1) * k ≤ |x - y| := by
    intro y hy
    have hxc := hx; have hyc := hy
    rw [cellSet, Set.mem_Ico] at hxc hyc
    rcases le_abs'.mp hmm with h | h
    · -- m - m' ≤ -d, i.e. m' - m ≥ d
      have hr : (d : ℝ) ≤ (m' : ℝ) - m := by
        have : d ≤ m' - m := by linarith
        exact_mod_cast this
      rw [le_abs]; left; nlinarith
    · have hr : (d : ℝ) ≤ (m : ℝ) - m' := by exact_mod_cast h
      rw [le_abs]; right; nlinarith
  have hb : ∀ y ∈ cellSet k m, ‖kern k x y‖ ≤ (((d : ℝ) - 1) * k)⁻¹ := by
    intro y hy
    have h1 := hfar y hy
    have hpos : 0 < ((d : ℝ) - 1) * k := by positivity
    have hne : x ≠ y := by
      intro h; rw [h, sub_self, abs_zero] at h1; linarith
    calc ‖kern k x y‖ ≤ |x - y|⁻¹ := norm_kern_le_dist hk x y hne
      _ ≤ (((d : ℝ) - 1) * k)⁻¹ := inv_anti₀ hpos h1
  have := norm_setIntegral_le_of_norm_le_const (volume_cellSet_lt_top k m) hb
  rw [measureReal_def, volume_cellSet hk] at this
  calc ‖∫ y in cellSet k m, kern k x y‖ ≤ (((d : ℝ) - 1) * k)⁻¹ * k := this
    _ = 1 / ((d : ℝ) - 1) := by field_simp

/-! ### P7 -/
lemma sq_max_ge (u δ : ℝ) (hu : 0 ≤ u) (hδ : 0 ≤ δ) : u ^ 2 / 2 - δ ^ 2 ≤ (max (u - δ) 0) ^ 2 := by
  by_cases h : u ≤ δ
  · have : max (u - δ) 0 = 0 := max_eq_right (by linarith)
    rw [this]; nlinarith
  · push Not at h
    have : max (u - δ) 0 = u - δ := max_eq_left (by linarith)
    rw [this]; nlinarith [sq_nonneg (u - 2 * δ)]

lemma lower_core {w : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hw2 : MemLp w 2) (T : L2R →L[ℂ] L2R)
    (hT : IsCauchyWeightOp w k T) {p : ℕ} (hp : 0 < p) (g : Fin p → ℤ)
    (hgap : ∀ i j, i ≠ j → (4 * (p : ℤ) + 1) ≤ |g i - g j|) {ε : ℝ} (hε : 0 ≤ ε)
    (hmass : ∀ i, ε < cellMass w k (g i)) :
    ε / 4 / Real.sqrt k ≤ singVal T (p - 1) := by
  have hginj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have := hgap i j hne
    rw [hij, sub_self, abs_zero] at this
    omega
  set L : (Fin p → ℂ) →ₗ[ℂ] L2R := Fintype.linearCombination ℂ (fun i => ind k (g i)) with hL
  have hLc : ∀ c, L c = ∑ i, c i • ind k (g i) := fun c => rfl
  rw [div_div]
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have := le_singVal T (by omega : p - 1 < p) L (ε / 4) (Real.sqrt k) hsk ?_ ?_
  · rwa [div_div] at this
  · intro c
    have h := norm_ind_sum_sq hk c g hginj
    rw [hLc, ← Real.sqrt_mul hk.le, ← h, Real.sqrt_sq (norm_nonneg _)]
  · intro c
    set f := L c with hf
    set S2 := ∑ i, ‖c i‖ ^ 2 with hS2
    set S1 := ∑ i, ‖c i‖ with hS1
    set δ := S1 / (4 * p) with hδ
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    have hδ0 : 0 ≤ δ := by positivity
    set I : Fin p → ℝ → ℂ := fun i x => ∫ y in cellSet k (g i), kern k x y with hI
    set G : ℝ → ℂ := fun x => ∑ i, c i * I i x with hG
    have hTa : ∀ᵐ x ∂volume, ‖(T f : ℝ → ℂ) x‖ ^ 2 = ‖w x‖ ^ 2 * ‖G x‖ ^ 2 := by
      filter_upwards [isCauchy_apply hT f] with x hx
      rw [hx, hf, hLc, Kf_ind_sum hk c g x, norm_mul, mul_pow]
    -- pointwise lower bound on each chosen cell
    have hGlow : ∀ i, ∀ x ∈ cellSet k (g i), ‖c i‖ / 2 - δ ≤ ‖G x‖ := by
      intro i x hx
      have hsplit : G x = c i * I i x + ∑ l ∈ Finset.univ.erase i, c l * I l x := by
        rw [hG]; simp only
        exact (Finset.add_sum_erase _ (fun l => c l * I l x) (Finset.mem_univ i)).symm
      have hown : ‖c i‖ / 2 ≤ ‖c i * I i x‖ := by
        rw [norm_mul]
        have := own_cell hk hx
        nlinarith [norm_nonneg (c i)]
      have hfar : ‖∑ l ∈ Finset.univ.erase i, c l * I l x‖ ≤ δ := by
        calc ‖∑ l ∈ Finset.univ.erase i, c l * I l x‖
            ≤ ∑ l ∈ Finset.univ.erase i, ‖c l * I l x‖ := norm_sum_le _ _
          _ ≤ ∑ l ∈ Finset.univ.erase i, ‖c l‖ * (1 / (4 * p)) := by
              apply Finset.sum_le_sum
              intro l hl
              rw [norm_mul]
              apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
              have hli : l ≠ i := Finset.ne_of_mem_erase hl
              have hd : (2 : ℤ) ≤ 4 * (p : ℤ) + 1 := by omega
              have hfc := far_cell hk hx hd (hgap l i hli)
              have he : (((4 * (p : ℤ) + 1 : ℤ)) : ℝ) - 1 = 4 * p := by push_cast; ring
              rw [he] at hfc
              exact hfc
          _ ≤ ∑ l, ‖c l‖ * (1 / (4 * p)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                (fun l _ _ => by positivity)
          _ = δ := by rw [← Finset.sum_mul, hδ, hS1]; field_simp
      have h2 : ‖c i * I i x‖ ≤ ‖G x‖ + ‖∑ l ∈ Finset.univ.erase i, c l * I l x‖ := by
        rw [hsplit]
        have := norm_sub_le (c i * I i x + ∑ l ∈ Finset.univ.erase i, c l * I l x)
          (∑ l ∈ Finset.univ.erase i, c l * I l x)
        simp only [add_sub_cancel_right] at this
        exact this
      linarith
    set P : Fin p → ℝ := fun i => (max (‖c i‖ / 2 - δ) 0) ^ 2 with hP
    have hw2i : Integrable (fun x => ‖w x‖ ^ 2) := (memLp_two_iff_integrable_sq_norm hw2.1).mp hw2
    have hTfi : Integrable (fun x => ‖(T f : ℝ → ℂ) x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    have hcell : ∀ i, P i * ε ^ 2 ≤ ∫ x in cellSet k (g i), ‖(T f : ℝ → ℂ) x‖ ^ 2 := by
      intro i
      have h1 : ∫ x in cellSet k (g i), P i * ‖w x‖ ^ 2 ≤
          ∫ x in cellSet k (g i), ‖(T f : ℝ → ℂ) x‖ ^ 2 := by
        apply setIntegral_mono_on_ae
        · exact (hw2i.const_mul _).integrableOn
        · exact hTfi.integrableOn
        · exact measurableSet_cellSet k (g i)
        · filter_upwards [hTa] with x hx hxc
          rw [hx]
          have hg1 := hGlow i x hxc
          have hg2 : max (‖c i‖ / 2 - δ) 0 ≤ ‖G x‖ := max_le hg1 (norm_nonneg _)
          have hg3 : P i ≤ ‖G x‖ ^ 2 :=
            pow_le_pow_left₀ (le_max_right _ _) hg2 2
          rw [mul_comm (P i)]
          exact mul_le_mul_of_nonneg_left hg3 (by positivity)
      have h2 : ∫ x in cellSet k (g i), P i * ‖w x‖ ^ 2 = P i * cellMass w k (g i) ^ 2 := by
        rw [integral_const_mul, cellMass_sq]
      have h3 : ε ^ 2 ≤ cellMass w k (g i) ^ 2 :=
        pow_le_pow_left₀ hε (le_of_lt (hmass i)) 2
      have hP0 : 0 ≤ P i := by positivity
      calc P i * ε ^ 2 ≤ P i * cellMass w k (g i) ^ 2 := mul_le_mul_of_nonneg_left h3 hP0
        _ = _ := h2.symm
        _ ≤ _ := h1
    have hunion : ∑ i, ∫ x in cellSet k (g i), ‖(T f : ℝ → ℂ) x‖ ^ 2 ≤
        ∫ x, ‖(T f : ℝ → ℂ) x‖ ^ 2 := by
      rw [← integral_biUnion_finset Finset.univ (fun i _ => measurableSet_cellSet k (g i))]
      · apply setIntegral_le_integral hTfi
        filter_upwards with x; positivity
      · intro i _ j _ hij
        exact cell_disjoint hk (hginj.ne hij)
      · intro i _; exact hTfi.integrableOn
    have hPsum : S2 / 16 ≤ ∑ i, P i := by
      have hb : ∀ i, ‖c i‖ ^ 2 / 8 - δ ^ 2 ≤ P i := by
        intro i
        have := sq_max_ge (‖c i‖ / 2) δ (by positivity) hδ0
        rw [hP]; simp only
        nlinarith
      have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb i)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Finset.sum_div] at hsum
      have hcs : S1 ^ 2 ≤ p * S2 := by
        have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖c i‖)
        simpa [hS1, hS2] using this
      rw [nsmul_eq_mul] at hsum
      have hpd : (p : ℝ) * δ ^ 2 ≤ S2 / 16 := by
        rw [hδ]
        rw [div_pow, mul_div_assoc']
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      rw [← hS2] at hsum
      linarith
    have hmain : ε ^ 2 / 16 * S2 ≤ ‖T f‖ ^ 2 := by
      rw [L2_norm_sq]
      calc ε ^ 2 / 16 * S2 = ε ^ 2 * (S2 / 16) := by ring
        _ ≤ ε ^ 2 * ∑ i, P i := mul_le_mul_of_nonneg_left hPsum (by positivity)
        _ = ∑ i, P i * ε ^ 2 := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        _ ≤ ∑ i, ∫ x in cellSet k (g i), ‖(T f : ℝ → ℂ) x‖ ^ 2 := Finset.sum_le_sum (fun i _ => hcell i)
        _ ≤ _ := hunion
    have hS20 : 0 ≤ S2 := by positivity
    have : ε / 4 * Real.sqrt S2 = Real.sqrt (ε ^ 2 / 16 * S2) := by
      rw [Real.sqrt_mul (by positivity), show ε ^ 2 / 16 = (ε / 4) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [this]
    calc Real.sqrt (ε ^ 2 / 16 * S2) ≤ Real.sqrt (‖T f‖ ^ 2) := Real.sqrt_le_sqrt hmain
      _ = ‖T f‖ := Real.sqrt_sq (norm_nonneg _)

lemma select_cells {s : Finset ℤ} {p : ℕ} (hp : 0 < p) (hcard : p * (4 * p + 1) ≤ s.card) :
    ∃ g : Fin p → ℤ, (∀ i, g i ∈ s) ∧ ∀ i j, i ≠ j → (4 * (p : ℤ) + 1) ≤ |g i - g j| := by
  set D : ℕ := 4 * p + 1 with hD
  have hDpos : (0 : ℤ) < (D : ℤ) := by positivity
  obtain ⟨y, -, hy⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := s) (t := Finset.range D) (f := fun m : ℤ => (m % (D : ℤ)).toNat) (n := p)
    (by
      intro m _
      rw [Finset.mem_range]
      have h1 := Int.emod_nonneg m (ne_of_gt hDpos)
      have h2 := Int.emod_lt_of_pos m hDpos
      omega)
    ⟨0, by simp [hD]⟩
    (by rw [Finset.card_range, mul_comm]; exact hcard)
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hy
  refine ⟨fun i => t.orderEmbOfFin htcard i, ?_, ?_⟩
  · intro i
    have := t.orderEmbOfFin_mem htcard i
    exact (Finset.mem_filter.mp (hts this)).1
  · intro i j hij
    have hi := Finset.mem_filter.mp (hts (t.orderEmbOfFin_mem htcard i))
    have hj := Finset.mem_filter.mp (hts (t.orderEmbOfFin_mem htcard j))
    set a := t.orderEmbOfFin htcard i
    set b := t.orderEmbOfFin htcard j
    have hab : a ≠ b := fun h => hij ((t.orderEmbOfFin htcard).injective h)
    have hmod : a % (D : ℤ) = b % (D : ℤ) := by
      have h1 := Int.emod_nonneg a (ne_of_gt hDpos)
      have h2 := Int.emod_nonneg b (ne_of_gt hDpos)
      have := hi.2.trans hj.2.symm
      omega
    have hdvd : (D : ℤ) ∣ a - b := Int.ModEq.dvd hmod.symm
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
    have := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdvd)
    simpa [hD] using this

/-! ### P9 -/
lemma singVal_anti (T : L2R →L[ℂ] L2R) {m n : ℕ} (h : m ≤ n) : singVal T n ≤ singVal T m := by
  apply csInf_le_csInf (singVal_set_bdd T n) (singVal_set_nonempty T m)
  rintro r ⟨F, hF, rfl⟩
  refine ⟨F, hF.trans ?_, rfl⟩
  exact_mod_cast h

lemma lip_of_deriv {f : ℝ → ℂ} (hf : Differentiable ℝ f) {M : ℝ} (hM : ∀ x, ‖deriv f x‖ ≤ M) :
    ∀ x y, ‖f x - f y‖ ≤ M * |x - y| := by
  intro x y
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ => hf z) (fun z _ => hM z)
    (Set.mem_univ y) (Set.mem_univ x)
  rwa [Real.norm_eq_abs] at this

lemma sqrt_exp (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  rw [show Real.exp x = Real.exp (x / 2) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
  exact Real.sqrt_sq (Real.exp_pos _).le

lemma quarter_pow_le {L : ℝ} (hL : 0 ≤ L) : (1 / 4 : ℝ) ^ ⌈L⌉₊ ≤ Real.exp (-L) := by
  have h1 : Real.exp 1 ≤ 4 := by
    have := Real.exp_one_lt_d9; linarith
  have h2 : Real.exp L ≤ (4 : ℝ) ^ ⌈L⌉₊ := by
    calc Real.exp L ≤ Real.exp (⌈L⌉₊ : ℝ) := Real.exp_le_exp.mpr (Nat.le_ceil L)
      _ = Real.exp 1 ^ ⌈L⌉₊ := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 4 ^ ⌈L⌉₊ := pow_le_pow_left₀ (Real.exp_pos 1).le h1 _
  rw [div_pow, one_pow, Real.exp_neg]
  exact one_div_le_one_div_of_le (Real.exp_pos L) h2 |>.trans_eq (by rw [one_div])

/-- Upper bound direction, quantitative. -/
lemma upper_quant {w : ℝ → ℂ} {k M W : ℝ} (hk : 0 < k) (hM : 0 < M) (hW : 0 < W)
    (hwc : Continuous w) (hw2 : MemLp w 2) (hw1 : Integrable w) (hwb : ∀ x, ‖w x‖ ≤ W)
    (hwl : ∀ x y, ‖w x - w y‖ ≤ M * |x - y|)
    (T : L2R →L[ℂ] L2R) (hT : IsCauchyWeightOp w k T)
    {C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ) (hcount : CellCountBound w k C γ) :
    DecaysWith T (1 / (1 + γ)) := by
  have hl := log_two_pos'
  set K := 1 + 8 * (M + W / k) with hK
  have hK0 : 0 < K := by positivity
  set Q2 := ∫ x, ‖w x‖ ^ 2 with hQ2
  set Q1 := ∫ x, ‖w x‖ with hQ1
  have hw2i : Integrable (fun x => ‖w x‖ ^ 2) := (memLp_two_iff_integrable_sq_norm hw2.1).mp hw2
  have hQ2n : 0 ≤ Q2 := integral_nonneg (fun x => by positivity)
  have hQ1n : 0 ≤ Q1 := integral_nonneg (fun x => by positivity)
  set E0 := Real.sqrt (Real.pi / k) * Real.sqrt (Q2 + K * Q1) with hE0
  have hE0pos : 0 ≤ E0 := by positivity
  suffices hfam : ∀ L : ℝ, Real.log 2 ≤ L → ∀ n : ℕ, 3 * C * L ^ (1 + γ) ≤ n →
      singVal T n ≤ E0 * Real.exp (-(L / 4)) by
    obtain ⟨C0, a0, hC0, ha0, hdec⟩ := decay_of_family (singVal T) ‖T‖ (singVal_le_norm T)
      (A := 3 * C) (E0 := E0) (γ := γ) (by positivity) hγ hE0pos hfam
    exact ⟨C0, a0, hC0, ha0, hdec⟩
  intro L hL n hn
  have hLpos : 0 < L := lt_of_lt_of_le hl hL
  set ε := Real.exp (-L) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 / 2 := by
    rw [hε]
    calc Real.exp (-L) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hlogε : Real.log (1 / ε) = L := by
    rw [hε, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  -- the finite set of heavy cells
  have hfin : {m : ℤ | ε < cellMass w k m}.Finite := by
    by_contra hinf
    obtain ⟨t, hts, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊C * L ^ γ⌋₊ + 1)
    have := hcount ε hε0 hε1 t (fun m hm => hts hm)
    rw [hlogε, htc] at this
    push_cast at this
    have := Nat.lt_floor_add_one (C * L ^ γ)
    linarith
  set S := hfin.toFinset with hS
  have hScard : (S.card : ℝ) ≤ C * L ^ γ := by
    have := hcount ε hε0 hε1 S (fun m hm => by rwa [hS, Set.Finite.mem_toFinset] at hm)
    rwa [hlogε] at this
  set J := ⌈L⌉₊ with hJ
  set g : ℝ → ℝ := fun x => (1 / 4 : ℝ) ^ J * ‖w x‖ ^ 2 + K * Real.sqrt ε * ‖w x‖ with hg
  have hgi : Integrable g := (hw2i.const_mul _).add (hw1.norm.const_mul _)
  have hwg : ∀ x, (‖w x‖ * (if ⌊x / k⌋ ∈ S then (1 / 2 : ℝ) ^ J else 1)) ^ 2 ≤ g x := by
    intro x
    have hnn : 0 ≤ K * Real.sqrt ε * ‖w x‖ := by positivity
    split_ifs with hxS
    · rw [mul_pow, ← pow_mul, mul_comm J 2, pow_mul]
      norm_num
      rw [hg]; simp only
      rw [mul_comm]; linarith
    · have hsmall : cellMass w k ⌊x / k⌋ ≤ ε := by
        rw [hS, Set.Finite.mem_toFinset] at hxS
        simp only [Set.mem_setOf_eq, not_lt] at hxS
        exact hxS
      have hb := norm_le_of_cellMass_le hk hM hW hw2 hwb hwl hε0.le (by linarith) x hsmall
      rw [← hK] at hb
      have : ‖w x‖ ^ 2 ≤ K * Real.sqrt ε * ‖w x‖ := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hb (norm_nonneg _) |>.trans_eq (by ring)
      rw [mul_one, hg]; simp only
      have : 0 ≤ (1 / 4 : ℝ) ^ J * ‖w x‖ ^ 2 := by positivity
      linarith
  have hcore := upper_core hk hwc hw2 T hT S J g hgi hwg
  -- integral of g
  have hint : ∫ x, g x ≤ (Q2 + K * Q1) * Real.sqrt ε := by
    rw [hg, integral_add (hw2i.const_mul _) (hw1.norm.const_mul _), integral_const_mul,
      integral_const_mul]
    have h1 : (1 / 4 : ℝ) ^ J ≤ Real.sqrt ε := by
      calc (1 / 4 : ℝ) ^ J ≤ ε := quarter_pow_le hLpos.le
        _ ≤ Real.sqrt ε := Real.le_sqrt_self_iff.mpr (by linarith)
    rw [← hQ2, ← hQ1]
    nlinarith [mul_le_mul_of_nonneg_right h1 hQ2n]
  have hsq : Real.sqrt (∫ x, g x) ≤ Real.sqrt (Q2 + K * Q1) * Real.exp (-(L / 4)) := by
    calc Real.sqrt (∫ x, g x) ≤ Real.sqrt ((Q2 + K * Q1) * Real.sqrt ε) := Real.sqrt_le_sqrt hint
      _ = Real.sqrt (Q2 + K * Q1) * Real.sqrt (Real.sqrt ε) := Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (Q2 + K * Q1) * Real.exp (-(L / 4)) := by
          rw [hε, sqrt_exp, sqrt_exp]; ring_nf
  have hrank : S.card * J ≤ n := by
    have hJL : (J : ℝ) ≤ 3 * L := by
      have := Nat.ceil_lt_add_one hLpos.le
      have : (1 : ℝ) ≤ 2 * L := by
        have : (1 : ℝ) / 2 < Real.log 2 := by
          have := Real.log_two_gt_d9; linarith
        linarith
      linarith
    have h1 : ((S.card * J : ℕ) : ℝ) ≤ 3 * C * L ^ (1 + γ) := by
      push_cast
      rw [Real.rpow_add hLpos, Real.rpow_one]
      have hLγ : 0 ≤ L ^ γ := by positivity
      calc (S.card : ℝ) * J ≤ (C * L ^ γ) * (3 * L) :=
            mul_le_mul hScard hJL (by positivity) (by positivity)
        _ = 3 * C * (L * L ^ γ) := by ring
    exact_mod_cast h1.trans hn
  calc singVal T n ≤ singVal T (S.card * J) := singVal_anti T hrank
    _ ≤ Real.sqrt (Real.pi / k) * Real.sqrt (∫ x, g x) := hcore
    _ ≤ Real.sqrt (Real.pi / k) * (Real.sqrt (Q2 + K * Q1) * Real.exp (-(L / 4))) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = E0 * Real.exp (-(L / 4)) := by rw [hE0]; ring

/-- Lower bound direction. -/
lemma lower_dir {w : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hw2 : MemLp w 2)
    (T : L2R →L[ℂ] L2R) (hT : IsCauchyWeightOp w k T) {α : ℝ} (hα : 0 < α)
    (hdec : DecaysWith T α) : ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ CellCountBound w k C γ := by
  obtain ⟨C, a, hC, ha, hμ⟩ := hdec
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  obtain ⟨C', hC', hcnt⟩ := count_of_decay hC ha hα (B := 1 / (4 * Real.sqrt k)) (by positivity)
  refine ⟨C', 2 / α, hC', by positivity, ?_⟩
  intro ε hε0 hε1 s hs
  apply hcnt (singVal T) hμ s.card ε hε0 hε1
  intro p hp hps
  obtain ⟨g, hgs, hgap⟩ := select_cells hp hps
  have := lower_core hk hw2 T hT hp g hgap hε0.le (fun i => hs (g i) (hgs i))
  calc 1 / (4 * Real.sqrt k) * ε = ε / 4 / Real.sqrt k := by field_simp
    _ ≤ _ := this

/-! ### P10 -/
/-! ### Schwartz functions satisfy the hypotheses -/

lemma schwartz_facts (w : SchwartzMap ℝ ℂ) :
    Continuous w ∧ MemLp w 2 ∧ Integrable w ∧
    (∃ W : ℝ, 0 < W ∧ ∀ x, ‖w x‖ ≤ W) ∧
    (∃ M : ℝ, 0 < M ∧ ∀ x y, ‖w x - w y‖ ≤ M * |x - y|) := by
  refine ⟨w.continuous, w.memLp 2, w.integrable, ?_, ?_⟩
  · refine ⟨SchwartzMap.seminorm ℝ 0 0 w + 1, by positivity, fun x => ?_⟩
    have := SchwartzMap.norm_le_seminorm ℝ w x
    linarith
  · refine ⟨SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.derivCLM ℝ ℂ w) + 1, by positivity, ?_⟩
    apply lip_of_deriv w.differentiable
    intro x
    have := SchwartzMap.norm_le_seminorm ℝ (SchwartzMap.derivCLM ℝ ℂ w) x
    rw [SchwartzMap.derivCLM_apply] at this
    linarith

/-! ### The Gaussian -/

noncomputable def gauss (s : ℝ) (x : ℝ) : ℂ := (Real.exp (-(s * x ^ 2)) : ℂ)

lemma norm_gauss (s x : ℝ) : ‖gauss s x‖ = Real.exp (-(s * x ^ 2)) := by
  rw [gauss, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma continuous_gauss (s : ℝ) : Continuous (gauss s) := by
  unfold gauss; fun_prop

lemma integrable_gauss {s : ℝ} (hs : 0 < s) : Integrable (gauss s) := by
  have := (integrable_exp_neg_mul_sq hs).ofReal (𝕜 := ℂ)
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [gauss, neg_mul]

lemma memLp_gauss {s : ℝ} (hs : 0 < s) : MemLp (gauss s) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_gauss s).aestronglyMeasurable]
  have := integrable_exp_neg_mul_sq (show 0 < 2 * s by positivity)
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [norm_gauss, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

lemma lip_gauss {s : ℝ} (hs : 0 < s) : ∀ x y, ‖gauss s x - gauss s y‖ ≤ (2 * s + 2) * |x - y| := by
  intro x y
  have hd : ∀ z, HasDerivAt (gauss s)
      (((Real.exp (-(s * z ^ 2)) * (-(s * (2 * z ^ 1 * 1)))) : ℝ) : ℂ) z := by
    intro z
    have h1 : HasDerivAt (fun z : ℝ => -(s * z ^ 2)) (-(s * (2 * z ^ 1 * 1))) z :=
      (((hasDerivAt_id z).pow 2).const_mul s).neg
    exact (h1.exp).ofReal_comp
  have hb : ∀ z, ‖(((Real.exp (-(s * z ^ 2)) * (-(s * (2 * z ^ 1 * 1)))) : ℝ) : ℂ)‖ ≤ 2 * s + 2 := by
    intro z
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg,
      pow_one, mul_one, abs_mul, abs_of_pos hs, abs_mul, abs_two]
    have h1 := Real.add_one_le_exp (s * z ^ 2)
    have h2 : Real.exp (-(s * z ^ 2)) * Real.exp (s * z ^ 2) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : 2 * s * |z| ≤ (2 * s + 2) * (s * z ^ 2 + 1) := by
      have : |z| ≤ z ^ 2 + 1 := by
        rcases le_total |z| 1 with h | h
        · nlinarith [sq_nonneg z]
        · nlinarith [sq_abs z]
      have e1 : 2 * s * |z| ≤ 2 * s * (z ^ 2 + 1) := mul_le_mul_of_nonneg_left this (by positivity)
      nlinarith [mul_nonneg (mul_nonneg hs.le hs.le) (sq_nonneg z)]
    have h4 := Real.exp_pos (-(s * z ^ 2))
    calc Real.exp (-(s * z ^ 2)) * (s * (2 * |z|))
        = Real.exp (-(s * z ^ 2)) * (2 * s * |z|) := by ring
      _ ≤ Real.exp (-(s * z ^ 2)) * ((2 * s + 2) * Real.exp (s * z ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ h4.le
          exact h3.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ = 2 * s + 2 := by rw [mul_comm (2 * s + 2), ← mul_assoc, h2, one_mul]
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := gauss s) (fun z _ => (hd z).hasDerivWithinAt) (fun z _ => hb z)
    (Set.mem_univ y) (Set.mem_univ x)
  rwa [Real.norm_eq_abs] at this

/-- Distance of a cell from the origin. -/
lemma abs_ge_of_mem_cell {k : ℝ} (hk : 0 < k) {x : ℝ} {m : ℤ} (hx : x ∈ cellSet k m) :
    ((|m| : ℤ) - 1 : ℝ) * k ≤ |x| := by
  rw [cellSet, Set.mem_Ico] at hx
  rcases le_or_gt 0 m with hm | hm
  · have : ((|m| : ℤ) : ℝ) = m := by rw [abs_of_nonneg hm]
    rw [this]
    have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
    rw [abs_of_nonneg hx0]; nlinarith
  · have : ((|m| : ℤ) : ℝ) = -m := by rw [abs_of_neg hm]; push_cast; ring
    rw [this]
    have hm' : (m : ℝ) + 1 ≤ 0 := by
      have : m + 1 ≤ 0 := by omega
      exact_mod_cast this
    have hx0 : x < 0 := by nlinarith
    rw [abs_of_neg hx0]; nlinarith

lemma gauss_cellMass_sq_le {s k : ℝ} (hs : 0 < s) (hk : 0 < k) (m : ℤ) (hm : 1 ≤ |m|) :
    cellMass (gauss s) k m ^ 2 ≤ k * Real.exp (-(2 * s * (((|m| : ℤ) - 1 : ℝ) * k) ^ 2)) := by
  set d := (((|m| : ℤ) - 1 : ℝ) * k) with hd
  have hd0 : 0 ≤ d := by
    have : (1 : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast hm
    rw [hd]; nlinarith
  rw [cellMass_sq]
  have h1 : ∫ x in cellSet k m, ‖gauss s x‖ ^ 2 ≤ ∫ x in cellSet k m, Real.exp (-(2 * s * d ^ 2)) := by
    apply setIntegral_mono_on
    · exact ((memLp_two_iff_integrable_sq_norm (memLp_gauss hs).1).mp (memLp_gauss hs)).integrableOn
    · exact integrableOn_const (volume_cellSet_lt_top k m).ne
    · exact measurableSet_cellSet k m
    · intro x hx
      rw [norm_gauss, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have h2 := abs_ge_of_mem_cell hk hx
      have h3 : d ^ 2 ≤ x ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ hd0 h2 2
      push_cast; nlinarith
  rw [setIntegral_const, measureReal_def, volume_cellSet hk, smul_eq_mul] at h1
  exact h1

lemma gauss_count {s k : ℝ} (hs : 0 < s) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ CellCountBound (gauss s) k C (1 / 2) := by
  have hl := log_two_pos'
  set c := |Real.log k| with hc
  set C := 3 / Real.sqrt (Real.log 2) + 2 * (Real.sqrt ((c / Real.log 2 + 2) / (2 * s)) / k) with hC
  refine ⟨C, by positivity, ?_⟩
  intro ε hε0 hε1 t ht
  set L := Real.log (1 / ε) with hLdef
  have hL : Real.log 2 ≤ L := by
    rw [hLdef]; apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hε0]; linarith
  have hLpos : 0 < L := lt_of_lt_of_le hl hL
  set X := Real.sqrt ((c + 2 * L) / (2 * s)) / k with hX
  have hX0 : 0 ≤ X := by positivity
  have hbound : ∀ m ∈ t, ((|m| : ℤ) : ℝ) ≤ 1 + X := by
    intro m hm
    by_cases h1 : |m| ≤ 1
    · have : ((|m| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h1
      linarith
    · push Not at h1
      have hm1 : 1 ≤ |m| := le_of_lt h1
      have hmass := ht m hm
      have hsq := gauss_cellMass_sq_le hs hk m hm1
      set d := (((|m| : ℤ) - 1 : ℝ) * k) with hd
      have hdpos : 0 < d := by
        have : (1 : ℝ) < ((|m| : ℤ) : ℝ) := by exact_mod_cast h1
        rw [hd]; nlinarith
      have h2 : ε ^ 2 < k * Real.exp (-(2 * s * d ^ 2)) :=
        lt_of_lt_of_le (pow_lt_pow_left₀ hmass hε0.le (by norm_num)) hsq
      have h3 : 2 * Real.log ε < Real.log k - 2 * s * d ^ 2 := by
        have := Real.log_lt_log (by positivity) h2
        rw [Real.log_pow, Real.log_mul hk.ne' (Real.exp_pos _).ne', Real.log_exp] at this
        push_cast at this; linarith
      have h4 : Real.log ε = -L := by rw [hLdef, one_div, Real.log_inv, neg_neg]
      have h5 : d ^ 2 < (c + 2 * L) / (2 * s) := by
        rw [lt_div_iff₀ (by positivity)]
        have : Real.log k ≤ c := le_abs_self _
        nlinarith
      have h6 : d < Real.sqrt ((c + 2 * L) / (2 * s)) := by
        rw [Real.lt_sqrt hdpos.le]; exact h5
      have h7 : ((|m| : ℤ) : ℝ) - 1 < X := by
        rw [hX, lt_div_iff₀ hk]; rw [hd] at h6; linarith
      linarith
  set N0 := ⌊1 + X⌋ with hN0
  have hN0le : (N0 : ℝ) ≤ 1 + X := Int.floor_le _
  have hN0ge : 1 ≤ N0 := by
    rw [hN0, Int.le_floor]; push_cast; linarith
  have hsub : t ⊆ Finset.Icc (-N0) N0 := by
    intro m hm
    have := hbound m hm
    have hmN : |m| ≤ N0 := by rw [hN0, Int.le_floor]; exact this
    rw [Finset.mem_Icc]
    constructor <;> linarith [abs_le.mp hmN]
  have hcard : (t.card : ℝ) ≤ 3 + 2 * X := by
    have h1 := Finset.card_le_card hsub
    rw [Int.card_Icc] at h1
    have h2 : ((N0 + 1 - -N0).toNat : ℤ) = 2 * N0 + 1 := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    have h3 : (t.card : ℤ) ≤ 2 * N0 + 1 := by
      rw [← h2]; exact_mod_cast h1
    have h4 : (t.card : ℝ) ≤ 2 * (N0 : ℝ) + 1 := by exact_mod_cast h3
    linarith
  -- compare with C * L^(1/2)
  rw [← Real.sqrt_eq_rpow]
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hA : 3 ≤ 3 / Real.sqrt (Real.log 2) * Real.sqrt L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hl)]
    have := Real.sqrt_le_sqrt hL
    nlinarith
  have hB : X ≤ Real.sqrt ((c / Real.log 2 + 2) / (2 * s)) / k * Real.sqrt L := by
    rw [hX, div_mul_eq_mul_div, ← Real.sqrt_mul (by positivity)]
    apply div_le_div_of_nonneg_right _ hk.le
    apply Real.sqrt_le_sqrt
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : c ≤ c / Real.log 2 * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl]
      exact mul_le_mul_of_nonneg_left hL (abs_nonneg _)
    nlinarith
  rw [hC]
  nlinarith

/-! ### P11 -/
theorem main_proof :
    (∀ k : ℝ, 0 < k → ∀ w : SchwartzMap ℝ ℂ, ∃! T : L2R →L[ℂ] L2R, IsCauchyWeightOp w k T) ∧
    (∀ k : ℝ, 0 < k → ∀ w : SchwartzMap ℝ ℂ, ∀ T : L2R →L[ℂ] L2R, IsCauchyWeightOp w k T →
      ((∃ α : ℝ, 0 < α ∧ DecaysWith T α) ↔
        (∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ CellCountBound w k C γ))) ∧
    (∀ k : ℝ, 0 < k → ∀ w : SchwartzMap ℝ ℂ, ∀ T : L2R →L[ℂ] L2R, IsCauchyWeightOp w k T →
      ∀ C γ : ℝ, 0 < C → 0 < γ → CellCountBound w k C γ → DecaysWith T (1 / (1 + γ))) ∧
    (∀ k s : ℝ, 0 < k → 0 < s →
      (∃ T : L2R →L[ℂ] L2R, IsCauchyWeightOp (fun x => (Real.exp (-(s * x ^ 2)) : ℂ)) k T) ∧
      ∀ T : L2R →L[ℂ] L2R, IsCauchyWeightOp (fun x => (Real.exp (-(s * x ^ 2)) : ℂ)) k T →
        DecaysWith T (2 / 3)) := by
  have hup : ∀ k : ℝ, 0 < k → ∀ w : SchwartzMap ℝ ℂ, ∀ T : L2R →L[ℂ] L2R,
      IsCauchyWeightOp w k T →
      ∀ C γ : ℝ, 0 < C → 0 < γ → CellCountBound w k C γ → DecaysWith T (1 / (1 + γ)) := by
    intro k hk w T hT C γ hC hγ hcnt
    obtain ⟨hwc, hw2, hw1, ⟨W, hW, hwb⟩, ⟨M, hM, hwl⟩⟩ := schwartz_facts w
    exact upper_quant hk hM hW hwc hw2 hw1 hwb hwl T hT hC hγ hcnt
  refine ⟨?_, ?_, hup, ?_⟩
  · intro k hk w
    obtain ⟨T, hT⟩ := exists_isCauchy w.continuous.aestronglyMeasurable (w.memLp 2) hk
    exact ⟨T, hT, fun T' hT' => isCauchy_unique hT' hT⟩
  · intro k hk w T hT
    constructor
    · rintro ⟨α, hα, hdec⟩
      exact lower_dir hk (w.memLp 2) T hT hα hdec
    · rintro ⟨C, γ, hC, hγ, hcnt⟩
      exact ⟨1 / (1 + γ), by positivity, hup k hk w T hT C γ hC hγ hcnt⟩
  · intro k s hk hs
    have hg : (fun x : ℝ => (Real.exp (-(s * x ^ 2)) : ℂ)) = gauss s := rfl
    rw [hg]
    refine ⟨exists_isCauchy (continuous_gauss s).aestronglyMeasurable (memLp_gauss hs) hk, ?_⟩
    intro T hT
    obtain ⟨C, hC, hcnt⟩ := gauss_count hs hk
    have hb : ∀ x, ‖gauss s x‖ ≤ 1 := by
      intro x
      rw [norm_gauss, Real.exp_le_one_iff]
      have : 0 ≤ s * x ^ 2 := by positivity
      linarith
    have := upper_quant hk (by positivity : (0 : ℝ) < 2 * s + 2) one_pos (continuous_gauss s)
      (memLp_gauss hs) (integrable_gauss hs) hb (lip_gauss hs) T hT hC (by norm_num) hcnt
    have e : (1 : ℝ) / (1 + 1 / 2) = 2 / 3 := by norm_num
    rwa [e] at this

end OMA_mo_183138_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_183138_c2.main :=
  OMA_mo_183138_c2_aux.main_proof
