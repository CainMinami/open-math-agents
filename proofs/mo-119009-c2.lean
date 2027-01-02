import OMAStatements.S_mo_119009_c2
import Mathlib

namespace Pf119009
open OMA.S_mo_119009_c2 Finset

/-- Normalised coefficients: `a n = R_{2n} / k`, `a 0 = 0`. -/
private noncomputable def a (k : ℝ) (R : ℕ → ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else R (2 * n) / k

private lemma split2 (g : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (N + 2), g i = g 0 + ∑ i ∈ range N, g (i + 1) + g (N + 1) := by
  rw [sum_range_succ, sum_range_succ']; ring

private lemma split3 (g : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (N + 3), g i = g 0 + ∑ i ∈ range N, g (i + 1) + g (N + 1) + g (N + 2) := by
  rw [sum_range_succ, split2]

/-- The recurrence as a convolution identity (coefficients of `4 x y'^2 + y^2 = x`). -/
private lemma conv {k : ℝ} {R : ℕ → ℝ} (hk : k ≠ 0) (h : IsCoeffs k R) (M : ℕ) :
    4 * ∑ i ∈ range (M + 2), ((i + 1 : ℕ) * a k R (i + 1)) * ((M + 1 - i + 1 : ℕ) * a k R (M + 1 - i + 1))
      + ∑ i ∈ range (M + 3), a k R i * a k R (M + 2 - i) = 0 := by
  obtain ⟨h2, h4, hr⟩ := h
  have a0 : a k R 0 = 0 := by simp [a]
  have a1 : a k R 1 = 1 / 2 := by simp [a, h2]; field_simp
  have a2 : a k R 2 = -1 / 32 := by simp [a, h4]; field_simp
  rcases M with _ | M
  · simp [sum_range_succ, a0, a1, a2]; norm_num
  · have e := hr (M + 3) (by omega)
    have hR : ∀ n, R (2 * (n + 1)) = k * a k R (n + 1) := fun n => by
      simp [a]; field_simp
    have es : ∑ i ∈ Icc 1 (M + 3 - 2),
        (R (2 * i) + 4 * (i + 1) * ((M + 3 : ℕ) - i) * R (2 * i + 2)) * R (2 * (M + 3) - 2 * i)
        = k ^ 2 * ∑ i ∈ range (M + 1), (a k R (i + 1) * a k R (M + 2 - i)
          + 4 * (((i + 2 : ℕ) * a k R (i + 2)) * ((M + 2 - i : ℕ) * a k R (M + 2 - i)))) := by
      rw [show M + 3 - 2 = M + 1 by omega, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
        mul_sum]
      refine sum_congr (by simp) fun i hi => ?_
      have hi' : i < M + 1 := by simpa using hi
      obtain ⟨j, rfl⟩ : ∃ j, M = i + j := ⟨M - i, by omega⟩
      rw [show 2 * (i + j + 3) - 2 * (1 + i) = 2 * ((j + 1) + 1) by omega,
        show 2 * (1 + i) + 2 = 2 * ((i + 1) + 1) by ring, show 2 * (1 + i) = 2 * (i + 1) by ring,
        show i + j + 2 - i = j + 1 + 1 by omega, hR, hR, hR]
      push_cast
      ring
    rw [es, show 2 * (M + 3) - 2 = 2 * ((M + 1) + 1) by omega, show 2 * (M + 3) = 2 * ((M + 2) + 1) by ring,
      hR, hR] at e
    rw [sum_add_distrib, ← mul_sum] at e
    rw [show M + 1 + 2 = (M + 1) + 2 by rfl, show M + 1 + 3 = (M + 1) + 3 by rfl, split2, split3]
    have s1 : ∑ i ∈ range (M + 1), ((i + 1 + 1 : ℕ) * a k R (i + 1 + 1)) *
          ((M + 1 + 1 - (i + 1) + 1 : ℕ) * a k R (M + 1 + 1 - (i + 1) + 1))
        = ∑ i ∈ range (M + 1), ((i + 2 : ℕ) * a k R (i + 2)) * ((M + 2 - i : ℕ) * a k R (M + 2 - i)) := by
      refine sum_congr rfl fun i hi => ?_
      have hi' : i < M + 1 := by simpa using hi
      rw [show M + 1 + 1 - (i + 1) + 1 = M + 2 - i by omega]
    have s2 : ∑ i ∈ range (M + 1), a k R (i + 1) * a k R (M + 1 + 2 - (i + 1))
        = ∑ i ∈ range (M + 1), a k R (i + 1) * a k R (M + 2 - i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [show M + 1 + 2 - (i + 1) = M + 2 - i by omega]
    rw [s1, s2]
    rw [show M + 1 + 1 - 0 + 1 = M + 3 by omega, show M + 1 + 1 - (M + 1 + 1) + 1 = 1 by omega,
      show M + 1 + 2 - (M + 1 + 1) = 1 by omega, show M + 1 + 2 - (M + 2 + 1) = 0 by omega, a0,
      show M + 1 + 1 + 1 = M + 3 by omega, show M + 1 + 1 = M + 2 by omega, show 0 + 1 = 1 by omega, a1]
    rw [show M + 2 + 1 = M + 3 by omega, show M + 1 + 1 = M + 2 by omega] at e
    have hM : ((M + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    generalize (∑ i ∈ range (M + 1), a k R (i + 1) * a k R (M + 2 - i)) = S at *
    generalize (∑ i ∈ range (M + 1),
      ((i + 2 : ℕ) * a k R (i + 2)) * ((M + 2 - i : ℕ) * a k R (M + 2 - i))) = T at *
    generalize ((M + 3 : ℕ) : ℝ) = q at *
    field_simp at e
    push_cast
    linear_combination e / 8

private lemma cat_ratio (L : ℕ) : 5 * (catalan (L + 2) : ℝ) ≤ 2 * catalan (L + 3) := by
  have h1 := succ_mul_catalan_eq_centralBinom (L + 2)
  have h2 := succ_mul_catalan_eq_centralBinom (L + 3)
  have h3 := Nat.succ_mul_centralBinom_succ (L + 2)
  rw [← h1, ← h2] at h3
  have h4 : (L + 4) * catalan (L + 3) = 2 * (2 * (L + 2) + 1) * catalan (L + 2) := by
    have : (L + 3) * ((L + 4) * catalan (L + 3)) = (L + 3) * (2 * (2 * (L + 2) + 1) * catalan (L + 2)) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have h5 : 5 * catalan (L + 2) ≤ 2 * catalan (L + 3) := by
    have : (L + 4) * (5 * catalan (L + 2)) ≤ (L + 4) * (2 * catalan (L + 3)) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  exact_mod_cast h5

/-- Geometric-type bound for `(n+1) a_{n+1}`, by comparison with the Catalan recurrence. -/
private lemma bnd {k : ℝ} {R : ℕ → ℝ} (hk : k ≠ 0) (h : IsCoeffs k R) (N : ℕ) :
    |((N + 2 : ℕ) : ℝ) * a k R (N + 2)| ≤ 1 / 16 * (catalan N / 9 ^ N) := by
  have a0 : a k R 0 = 0 := by simp [a]
  have a1 : a k R 1 = 1 / 2 := by simp [a, h.1]; field_simp
  have a2 : a k R 2 = -1 / 32 := by simp [a, h.2.1]; field_simp
  have c1 := conv hk h 1
  have c2 := conv hk h 2
  simp [sum_range_succ, a0, a1, a2] at c1 c2
  have a3 : a k R 3 = 1 / 768 := by linarith
  have a4 : a k R 4 = -1 / 49152 := by rw [a3] at c2; linarith
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases N with _ | _ | _ | L
  · norm_num [a2]
  · norm_num [a3]
  · norm_num [a4, abs_le, catalan_two]
  have c := conv hk h (L + 3)
  rw [split2 _ (L + 3), split3 _ (L + 3)] at c
  have b1 : |∑ i ∈ range (L + 3), ((i + 1 + 1 : ℕ) * a k R (i + 1 + 1)) *
      ((L + 3 + 1 - (i + 1) + 1 : ℕ) * a k R (L + 3 + 1 - (i + 1) + 1))| ≤
      1 / 256 * (catalan (L + 3) / 9 ^ (L + 2)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : (catalan (L + 3) : ℝ) = ∑ i ∈ range (L + 3), (catalan i : ℝ) * catalan (L + 2 - i) := by
      rw [catalan_succ', Nat.sum_antidiagonal_eq_sum_range_succ_mk]; push_cast; rfl
    rw [this, sum_div, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi' : i < L + 3 := by simpa using hi
    obtain ⟨j, hj⟩ : ∃ j, L + 2 = i + j := ⟨L + 2 - i, by omega⟩
    rw [show L + 3 + 1 - (i + 1) + 1 = j + 2 by omega, hj, show i + j - i = j by omega, abs_mul]
    refine (mul_le_mul (ih i (by omega)) (ih j (by omega)) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_add]; field_simp; ring
  have half : ∀ n < L + 3, |a k R (n + 2)| ≤ 1 / 32 * (catalan n / 9 ^ n) := by
    intro n hn
    have := ih n hn
    rw [abs_mul, Nat.abs_cast] at this
    have h2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith [abs_nonneg (a k R (n + 2))]
  have b2 : |∑ i ∈ range (L + 2), a k R (i + 2) * a k R (L + 3 - i)| ≤
      1 / 1024 * (catalan (L + 2) / 9 ^ (L + 1)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : (catalan (L + 2) : ℝ) = ∑ i ∈ range (L + 2), (catalan i : ℝ) * catalan (L + 1 - i) := by
      rw [catalan_succ', Nat.sum_antidiagonal_eq_sum_range_succ_mk]; push_cast; rfl
    rw [this, sum_div, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi' : i < L + 2 := by simpa using hi
    obtain ⟨j, hj⟩ : ∃ j, L + 1 = i + j := ⟨L + 1 - i, by omega⟩
    rw [show L + 3 - i = j + 2 by omega, hj, show i + j - i = j by omega, abs_mul]
    refine (mul_le_mul (half i (by omega)) (half j (by omega)) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_add]; field_simp; ring
  have b3 : |a k R (L + 4)| ≤ 1 / 64 * (catalan (L + 2) / 9 ^ (L + 2)) := by
    have := ih (L + 2) (by omega)
    rw [abs_mul, Nat.abs_cast] at this
    have h2 : (4 : ℝ) ≤ ((L + 2 + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    nlinarith [abs_nonneg (a k R (L + 4))]
  have s2 : ∑ i ∈ range (L + 3), a k R (i + 1) * a k R (L + 3 + 2 - (i + 1))
      = ∑ i ∈ range (L + 2), a k R (i + 2) * a k R (L + 3 - i) + 1 / 2 * a k R (L + 4) := by
    rw [sum_range_succ', a1]
    refine congrArg₂ _ (sum_congr rfl fun i hi => ?_) rfl
    rw [show L + 3 + 2 - (i + 1 + 1) = L + 3 - i by omega]
  rw [s2] at c
  simp only [Nat.sub_zero, Nat.sub_self, zero_add, a1, a0, zero_mul, mul_zero, add_zero,
    show L + 3 + 1 + 1 = L + 5 by omega, show L + 3 + 2 - (L + 3 + 1) = 1 by omega,
    show L + 3 + 1 = L + 4 by omega] at c
  simp only [show L + 3 + 1 = L + 4 by omega] at b1
  have r := cat_ratio L
  have p1 : (catalan (L + 3) : ℝ) / 9 ^ (L + 2) = 9 * (catalan (L + 3) / 9 ^ (L + 3)) := by
    rw [pow_succ _ (L + 2)]; field_simp
  have p2 : (catalan (L + 2) : ℝ) / 9 ^ (L + 1) = 81 * (catalan (L + 2) / 9 ^ (L + 3)) := by
    rw [pow_add _ L 1, pow_add _ L 3]; field_simp; norm_num
  have p3 : (catalan (L + 2) : ℝ) / 9 ^ (L + 2) = 9 * (catalan (L + 2) / 9 ^ (L + 3)) := by
    rw [pow_succ _ (L + 2)]; field_simp
  have r' : 5 * ((catalan (L + 2) : ℝ) / 9 ^ (L + 3)) ≤ 2 * (catalan (L + 3) / 9 ^ (L + 3)) := by
    rw [← mul_div_assoc, ← mul_div_assoc]; gcongr
  rw [p1] at b1
  rw [p2] at b2
  rw [p3] at b3
  have pos : 0 ≤ (catalan (L + 2) : ℝ) / 9 ^ (L + 3) := by positivity
  rw [abs_le] at b1 b2 b3 ⊢
  push_cast at c b1 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

section series
variable {𝕜 : Type} [RCLike 𝕜]

/-- Term-by-term differentiation of a power series inside its disk of absolute convergence. -/
private lemma deriv_ser {c : ℕ → 𝕜} {ρ : ℝ} (hs : ∀ x : 𝕜, ‖x‖ < ρ → Summable fun n => ‖c n * x ^ n‖)
    (x : 𝕜) (hx : ‖x‖ < ρ) :
    (Summable fun n : ℕ => ‖(((n + 1 : ℕ) : 𝕜) * c (n + 1)) * x ^ n‖) ∧
    HasDerivAt (fun z => ∑' n, c n * z ^ n) (∑' n : ℕ, (((n + 1 : ℕ) : 𝕜) * c (n + 1)) * x ^ n) x := by
  obtain ⟨s, h1, h2⟩ := exists_between hx
  obtain ⟨s', h3, h4⟩ := exists_between h1
  have hs'0 : 0 ≤ s' := (norm_nonneg x).trans h3.le
  have hs0 : 0 < s := lt_of_le_of_lt hs'0 h4
  have hsum := hs (s : 𝕜) (by simpa [abs_of_pos hs0] using h2)
  obtain ⟨C, hC⟩ := hsum.tendsto_atTop_zero.bddAbove_range
  have hC' : ∀ n, ‖c n‖ * s ^ n ≤ C := fun n => by
    have := hC ⟨n, rfl⟩
    simpa [abs_of_pos hs0] using this
  have hq : ‖s' / s‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_lt_one hs0]; exact h4
  have hgeo : Summable fun n : ℕ => C / s * (((n : ℝ) ^ 1 * (s' / s) ^ n) + (s' / s) ^ n) :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hq).add
      (summable_geometric_of_norm_lt_one hq)).mul_left _
  have hu1 : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ * s' ^ n := by
    refine hgeo.of_nonneg_of_le (fun n => by positivity) fun n => ?_
    have := hC' (n + 1)
    have e : ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ * s' ^ n
        = (‖c (n + 1)‖ * s ^ (n + 1)) * (((n + 1 : ℕ) : ℝ) / s * (s' / s) ^ n) := by
      rw [div_pow, pow_succ]; field_simp
    rw [e]
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq ?_
    push_cast; ring
  have key : ∀ n (y : 𝕜), ‖y‖ ≤ s' →
      ‖(((n + 1 : ℕ) : 𝕜) * c (n + 1)) * y ^ n‖ ≤ ((n + 1 : ℕ) : ℝ) * ‖c (n + 1)‖ * s' ^ n := by
    intro n y hy
    rw [norm_mul, norm_mul, norm_pow, RCLike.norm_natCast]
    gcongr
  refine ⟨hu1.of_nonneg_of_le (fun n => norm_nonneg _) fun n => key n x h3.le, ?_⟩
  have hu : Summable fun n : ℕ => (n : ℝ) * ‖c n‖ * s' ^ (n - 1) :=
    (summable_nat_add_iff 1).1 (by simpa using hu1)
  have hsx : Summable fun n => c n * x ^ n := Summable.of_norm (hs x hx)
  have hxb : x ∈ Metric.ball (0 : 𝕜) s' := mem_ball_zero_iff.2 h3
  have hg' : ∀ (n : ℕ) (y : 𝕜), y ∈ Metric.ball (0 : 𝕜) s' →
      ‖c n * ((n : 𝕜) * y ^ (n - 1))‖ ≤ (n : ℝ) * ‖c n‖ * s' ^ (n - 1) := by
    intro n y hy
    have hy' : ‖y‖ ≤ s' := (mem_ball_zero_iff.1 hy).le
    have h5 : ‖y‖ ^ (n - 1) ≤ s' ^ (n - 1) := pow_le_pow_left₀ (norm_nonneg _) hy' _
    rw [norm_mul, norm_mul, norm_pow, RCLike.norm_natCast, ← mul_assoc, mul_comm ‖c n‖]
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  have hD := hasDerivAt_tsum_of_isPreconnected (g := fun n (z : 𝕜) => c n * z ^ n)
    (g' := fun n (z : 𝕜) => c n * ((n : 𝕜) * z ^ (n - 1))) (t := Metric.ball 0 s') (y₀ := x) (y := x)
    hu Metric.isOpen_ball (Metric.isPreconnected_ball) (fun n y _ => (hasDerivAt_pow n y).const_mul _)
    hg' hxb hsx hxb
  convert! hD using 1
  have hsm : Summable fun n : ℕ => c n * ((n : 𝕜) * x ^ (n - 1)) := by
    exact (hu.of_nonneg_of_le (fun n => norm_nonneg _) fun n => hg' n x hxb).of_norm
  rw [hsm.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
  exact tsum_congr fun n => by ring

/-- The differential equation in the variable `x = t^2`: `4 x y'(x)^2 + y(x)^2 = x`. -/
private lemma ode {c : ℕ → 𝕜} {x : 𝕜} (c0 : c 0 = 0) (c1 : c 1 = 1 / 2)
    (hc : ∀ M : ℕ, 4 * ∑ i ∈ range (M + 2), (((i + 1 : ℕ) : 𝕜) * c (i + 1)) *
        (((M + 1 - i + 1 : ℕ) : 𝕜) * c (M + 1 - i + 1)) + ∑ i ∈ range (M + 3), c i * c (M + 2 - i) = 0)
    (h1 : Summable fun n => ‖c n * x ^ n‖)
    (h2 : Summable fun n : ℕ => ‖(((n + 1 : ℕ) : 𝕜) * c (n + 1)) * x ^ n‖) :
    4 * x * (∑' n : ℕ, (((n + 1 : ℕ) : 𝕜) * c (n + 1)) * x ^ n) ^ 2 + (∑' n, c n * x ^ n) ^ 2 = x := by
  have gen : ∀ d : ℕ → 𝕜, (Summable fun n => ‖d n * x ^ n‖) →
      (Summable fun n => (∑ i ∈ range (n + 1), d i * d (n - i)) * x ^ n) ∧
      (∑' n, d n * x ^ n) ^ 2 = ∑' n, (∑ i ∈ range (n + 1), d i * d (n - i)) * x ^ n := by
    intro d hd
    have e : ∀ n, ∑ i ∈ range (n + 1), (d i * x ^ i) * (d (n - i) * x ^ (n - i))
        = (∑ i ∈ range (n + 1), d i * d (n - i)) * x ^ n := fun n => by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
      conv_rhs => rw [← Nat.add_sub_cancel' this, pow_add, Nat.add_sub_cancel' this]
      ring
    constructor
    · have := (summable_norm_sum_mul_range_of_summable_norm hd hd).of_norm
      simpa only [e] using this
    · rw [sq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hd hd]
      exact tsum_congr e
  obtain ⟨s1, e1⟩ := gen _ h1
  obtain ⟨s2, e2⟩ := gen _ h2
  rw [e1, e2, s2.tsum_eq_zero_add, s1.tsum_eq_zero_add, ((summable_nat_add_iff 1).2 s1).tsum_eq_zero_add,
    mul_add, ← tsum_mul_left]
  have t1 := ((summable_nat_add_iff 1).2 s2).mul_left (4 * x)
  have t2 := (summable_nat_add_iff 2).2 s1
  have : (∑' n, 4 * x * ((∑ i ∈ range (n + 1 + 1), (((i + 1 : ℕ) : 𝕜) * c (i + 1)) *
        (((n + 1 - i + 1 : ℕ) : 𝕜) * c (n + 1 - i + 1))) * x ^ (n + 1)))
      + ∑' n, (∑ i ∈ range (n + 1 + 1 + 1), c i * c (n + 1 + 1 - i)) * x ^ (n + 1 + 1) = 0 := by
    rw [← t1.tsum_add t2]
    refine (tsum_congr fun n => ?_).trans tsum_zero
    have := hc n
    linear_combination x ^ (n + 2) * this
  simp only [zero_add, sum_range_succ, sum_range_zero, c0, c1, Nat.sub_self,
    Nat.sub_zero] at this ⊢
  norm_num at this ⊢
  linear_combination this

end series

/-- A holomorphic solution `y` of `4 x y'^2 + y^2 = x` on the disk `|x| < T^2`, with `y(0) = 0`, `y'(0) = 1/2` and
`y''(0) = -1/16`, forces `T ≤ 16`: the function `f = 2y'` has no zero, grows at most like `exp √|x|`, and the Schwarz
lemma applied to `h/(2T - h)` with `h = log f` bounds `f'(0) = -1/8`. -/
private lemma radius_le {T : ℝ} (hT : 0 < T) {Y D D2 : ℂ → ℂ}
    (hY : ∀ x, ‖x‖ < T ^ 2 → HasDerivAt Y (D x) x) (hD : ∀ x, ‖x‖ < T ^ 2 → HasDerivAt D (D2 x) x)
    (hode : ∀ x, ‖x‖ < T ^ 2 → 4 * x * D x ^ 2 + Y x ^ 2 = x)
    (hY0 : Y 0 = 0) (hD0 : D 0 = 1 / 2) (hD20 : D2 0 = -1 / 16) : T ≤ 16 := by
  have hT2 : 0 < T ^ 2 := by positivity
  have hball : ∀ x : ℂ, x ∈ Metric.ball (0 : ℂ) (T ^ 2) ↔ ‖x‖ < T ^ 2 := fun x => by simp
  -- no zeros
  have hne : ∀ x, ‖x‖ < T ^ 2 → D x ≠ 0 := by
    intro x hx h0
    have hL : HasDerivAt (fun z => 4 * z * D z ^ 2 + Y z ^ 2)
        ((4 * 1) * D x ^ 2 + 4 * x * (2 * D x ^ 1 * D2 x) + 2 * Y x ^ 1 * D x) x := by
      refine ((((hasDerivAt_id' x).const_mul 4).mul ((hD x hx).pow 2)).add ((hY x hx).pow 2)).congr_deriv ?_
      norm_num
    have hR : HasDerivAt (fun z => 4 * z * D z ^ 2 + Y z ^ 2) 1 x := by
      refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds ((hball x).2 hx)] with z hz
      exact hode z ((hball z).1 hz)
    have := hL.unique hR
    simp [h0] at this
  -- growth of `Y` along rays, then of `2 D`
  have hgrow : ∀ x, ‖x‖ < T ^ 2 → ‖2 * D x‖ ≤ Real.exp T := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [hD0]; simpa using hT.le
    set τ := √‖x‖ with hτ
    have hτ2 : τ ^ 2 = ‖x‖ := Real.sq_sqrt (norm_nonneg _)
    have hτ0 : 0 < τ := Real.sqrt_pos.2 (norm_pos_iff.2 hx0)
    have hτT : τ < T := by
      rw [← hτ2] at hx; exact lt_of_pow_lt_pow_left₀ 2 hT.le hx
    have hin : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖(s : ℂ) ^ 2 * x‖ < T ^ 2 := by
      intro s hs
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.1]
      have : s ^ 2 ≤ 1 := pow_le_one₀ hs.1 hs.2
      nlinarith [norm_nonneg x]
    have hder : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => Y ((s : ℂ) ^ 2 * x))
        (D ((s : ℂ) ^ 2 * x) * (2 * (s : ℂ) * x)) s := by
      intro s hs
      have h1 : HasDerivAt (fun z : ℂ => z ^ 2 * x) (2 * (s : ℂ) * x) (s : ℂ) := by
        simpa using (hasDerivAt_pow 2 (s : ℂ)).mul_const x
      exact ((hY _ (hin s hs)).comp (s : ℂ) h1).comp_ofReal
    have hb := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := τ) (ε := τ ^ 2)
      (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hder s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) (by simp [hY0]) (by
        intro s hs
        have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
        have e := hode _ (hin s hs')
        have e2 : 4 * ((s : ℂ) ^ 2 * x) * D ((s : ℂ) ^ 2 * x) ^ 2
            = (s : ℂ) ^ 2 * x - Y ((s : ℂ) ^ 2 * x) ^ 2 := by linear_combination e
        have e3 := congrArg norm e2
        have e4 := norm_sub_le ((s : ℂ) ^ 2 * x) (Y ((s : ℂ) ^ 2 * x) ^ 2)
        rw [← e3] at e4
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.1, ← hτ2] at e4 ⊢
        norm_num at e4 ⊢
        set u := ‖D ((s : ℂ) ^ 2 * x)‖
        set w := ‖Y ((s : ℂ) ^ 2 * x)‖
        have hw : 0 ≤ w := norm_nonneg _
        have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.1 hs.2.le
        refine le_of_sq_le_sq ?_ (by positivity)
        have h5 : (u * (2 * s * τ ^ 2)) ^ 2 ≤ τ ^ 2 * (s ^ 2 * τ ^ 2 + w ^ 2) := by nlinarith [sq_nonneg τ]
        have h6 : s ^ 2 * τ ^ 2 ≤ τ ^ 2 := by nlinarith [sq_nonneg τ]
        have h7 : 0 ≤ w * τ := by positivity
        nlinarith [sq_nonneg τ, mul_nonneg (sq_nonneg τ) h7])
      1 (by simp)
    rw [gronwallBound_of_K_ne_0 hτ0.ne'] at hb
    have hb' : ‖Y x‖ ≤ τ * (Real.exp τ - 1) := by
      have : τ ^ 2 / τ = τ := by field_simp
      simpa [this] using hb
    have e := hode x hx
    have e2 : x * (2 * D x) ^ 2 = x - Y x ^ 2 := by linear_combination e
    have e4 := norm_sub_le x (Y x ^ 2)
    rw [← e2, norm_mul, norm_pow (2 * D x), norm_pow (Y x), ← hτ2] at e4
    have hE : 1 ≤ Real.exp τ := Real.one_le_exp hτ0.le
    have h8 : ‖Y x‖ ^ 2 ≤ (τ * (Real.exp τ - 1)) ^ 2 := by gcongr
    have h9 : τ ^ 2 * ‖2 * D x‖ ^ 2 ≤ τ ^ 2 * Real.exp τ ^ 2 := by nlinarith [sq_nonneg τ]
    have h10 := le_of_mul_le_mul_left h9 (by positivity)
    exact (le_of_sq_le_sq h10 (Real.exp_pos _).le).trans (Real.exp_le_exp.2 hτT.le)
  -- logarithm
  have hDd : DifferentiableOn ℂ D (Metric.ball 0 (T ^ 2)) := fun x hx =>
    (hD x ((hball x).1 hx)).differentiableAt.differentiableWithinAt
  have hqd : DifferentiableOn ℂ (fun x => deriv D x / D x) (Metric.ball 0 (T ^ 2)) :=
    (hDd.deriv Metric.isOpen_ball).div hDd fun x hx => hne x ((hball x).1 hx)
  obtain ⟨h, h0, hh⟩ := hqd.isExactOn_ball.with_val_at 0 0
  have h0m : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (T ^ 2) := by simpa using hT2
  have hexp : ∀ x ∈ Metric.ball (0 : ℂ) (T ^ 2), 2 * D x = Complex.exp (h x) := by
    intro x hx
    have hd : ∀ z ∈ Metric.ball (0 : ℂ) (T ^ 2),
        HasDerivAt (fun z => D z * Complex.exp (-h z)) 0 z := by
      intro z hz
      have hz' := (hball z).1 hz
      have hh' := hh z hz
      rw [(hD z hz').deriv] at hh'
      refine ((hD z hz').mul hh'.neg.cexp).congr_deriv ?_
      have := hne z hz'
      field_simp
      ring
    have := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) (T ^ 2)).isPreconnected
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).deriv) hx h0m
    simp only [h0, hD0, neg_zero, Complex.exp_zero, Complex.exp_neg] at this
    have hne' := Complex.exp_ne_zero (h x)
    field_simp at this
    linear_combination this
  have hre : ∀ x ∈ Metric.ball (0 : ℂ) (T ^ 2), (h x).re ≤ T := by
    intro x hx
    have := hgrow x ((hball x).1 hx)
    rw [hexp x hx, Complex.norm_exp] at this
    exact Real.exp_le_exp.1 this
  have hden : ∀ x ∈ Metric.ball (0 : ℂ) (T ^ 2), (2 * T : ℂ) - h x ≠ 0 := by
    intro x hx e
    have := congrArg Complex.re e
    simp at this
    linarith [hre x hx]
  have hφ : ∀ x ∈ Metric.ball (0 : ℂ) (T ^ 2), HasDerivAt (fun z => h z / ((2 * T : ℂ) - h z))
      ((deriv D x / D x * ((2 * T : ℂ) - h x) - h x * (-(deriv D x / D x))) / ((2 * T : ℂ) - h x) ^ 2) x :=
    fun x hx => (hh x hx).div ((hh x hx).const_sub _) (hden x hx)
  have hS := Complex.norm_deriv_le_div_of_mapsTo_ball (f := fun z => h z / ((2 * T : ℂ) - h z)) (c := 0)
    (R₁ := T ^ 2) (R₂ := 1) (fun x hx => (hφ x hx).differentiableAt.differentiableWithinAt) (by
      intro x hx
      simp only [h0, zero_div, mem_closedBall_zero_iff, norm_div]
      refine div_le_one_of_le₀ ?_ (norm_nonneg _)
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      have := hre x hx
      simp
      nlinarith) hT2
  rw [(hφ 0 h0m).deriv, (hD 0 (by simpa using hT2)).deriv, h0, hD0, hD20] at hS
  have e : (((-1 / 16 : ℂ) / (1 / 2) * ((2 * T : ℂ) - 0) - 0 * (-((-1 / 16) / (1 / 2)))) / ((2 * T : ℂ) - 0) ^ 2)
      = ((-(1 / (16 * T)) : ℝ) : ℂ) := by
    have : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    push_cast; field_simp; ring
  rw [e, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hT2] at hS
  nlinarith

private lemma cat_le (N : ℕ) : (catalan N : ℝ) ≤ 4 ^ N := by
  have h1 := succ_mul_catalan_eq_centralBinom N
  have h2 : Nat.centralBinom N ≤ 4 ^ N := by
    have := Nat.choose_le_two_pow (2 * N) N
    rwa [pow_mul] at this
  exact_mod_cast (by nlinarith [Nat.zero_le (N * catalan N)] : catalan N ≤ 4 ^ N)

private lemma summ_small {k : ℝ} {R : ℕ → ℝ} (hk : k ≠ 0) (h : IsCoeffs k R) (x : ℝ) (hx : ‖x‖ < 9 / 4) :
    Summable fun n => ‖a k R n * x ^ n‖ := by
  refine (summable_nat_add_iff 2).1 ?_
  have hq : ‖4 / 9 * ‖x‖‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]; linarith
  refine ((summable_geometric_of_norm_lt_one hq).mul_left (‖x‖ ^ 2)).of_nonneg_of_le
    (fun n => norm_nonneg _) fun n => ?_
  have h1 := bnd hk h n
  rw [abs_mul, Nat.abs_cast] at h1
  have h2 : |a k R (n + 2)| ≤ catalan n / 9 ^ n := by
    have h3 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h4 : (0 : ℝ) ≤ catalan n / 9 ^ n := by positivity
    nlinarith [abs_nonneg (a k R (n + 2))]
  have h5 : (catalan n : ℝ) / 9 ^ n ≤ (4 / 9) ^ n := by
    rw [div_pow]; gcongr; exact cat_le n
  rw [norm_mul, norm_pow, Real.norm_eq_abs (a k R (n + 2)), mul_pow]
  calc |a k R (n + 2)| * ‖x‖ ^ (n + 2) ≤ (4 / 9) ^ n * ‖x‖ ^ (n + 2) := by gcongr; exact h2.trans h5
    _ = _ := by ring

end Pf119009

open OMA.S_mo_119009_c2 Pf119009 in
theorem OMA.solution : type_of% @OMA.S_mo_119009_c2.main := by
  intro k R hk h
  have a0 : a k R 0 = 0 := by simp [a]
  have a1 : a k R 1 = 1 / 2 := by simp [a, h.1]; field_simp
  have a2 : a k R 2 = -1 / 32 := by simp [a, h.2.1]; field_simp
  have hterm : ∀ (t : ℝ) (n : ℕ), R (2 * (n + 1)) * t ^ (2 * (n + 1)) = k * (a k R (n + 1) * (t ^ 2) ^ (n + 1)) := by
    intro t n
    rw [pow_mul t 2 (n + 1)]
    simp [a]; field_simp
  refine ⟨fun t ht => ?_, by simp [r], fun t ht hs => ?_⟩
  · have hlt : ∀ s : ℝ, |s| < 3 / 2 → ‖s ^ 2‖ < 9 / 4 := fun s hs => by
      rw [norm_pow, Real.norm_eq_abs]; nlinarith [abs_nonneg s]
    have hsum := summ_small hk h
    obtain ⟨hd1, hd2⟩ := deriv_ser hsum (t ^ 2) (hlt t ht)
    have hode := ode a0 a1 (conv hk h) (hsum _ (hlt t ht)) hd1
    have hr : ∀ s : ℝ, |s| < 3 / 2 → r R s = k * ∑' n, a k R n * (s ^ 2) ^ n := by
      intro s hs
      rw [(hsum _ (hlt s hs)).of_norm.tsum_eq_zero_add, a0, zero_mul, zero_add, ← tsum_mul_left]
      exact tsum_congr (hterm s)
    have hder : HasDerivAt (r R) (k * ((∑' n : ℕ, (((n + 1 : ℕ) : ℝ) * a k R (n + 1)) * (t ^ 2) ^ n) * (2 * t))) t := by
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      refine ((HasDerivAt.comp (h₂ := fun z : ℝ => ∑' n, a k R n * z ^ n) (h := fun s : ℝ => s ^ 2) t hd2 h1).const_mul k).congr_of_eventuallyEq ?_
      have : {s : ℝ | |s| < 3 / 2} ∈ nhds t := (isOpen_lt continuous_abs continuous_const).mem_nhds ht
      filter_upwards [this] with s hs
      exact hr s hs
    refine ⟨?_, hder.differentiableAt, ?_⟩
    · simp_rw [hterm t]
      exact ((summable_nat_add_iff 1).2 (hsum _ (hlt t ht)).of_norm).mul_left k
    · rw [hder.deriv, hr t ht]
      linear_combination k ^ 2 * hode
  · simp_rw [hterm t] at hs
    have hs2 : Summable fun n => a k R (n + 1) * (t ^ 2) ^ (n + 1) := (summable_mul_left_iff hk).1 hs
    have hs3 : Summable fun n => a k R n * (t ^ 2) ^ n :=
      (summable_nat_add_iff (f := fun n => a k R n * (t ^ 2) ^ n) 1).1 hs2
    have hs1 : Summable fun n => ‖a k R n * (t ^ 2) ^ n‖ := hs3.norm
    have hsum : ∀ x : ℂ, ‖x‖ < |t| ^ 2 → Summable fun n => ‖((a k R n : ℝ) : ℂ) * x ^ n‖ := by
      intro x hx
      refine hs1.of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, norm_pow, Real.norm_eq_abs t]
      gcongr
    have hconv : ∀ M : ℕ, 4 * ∑ i ∈ Finset.range (M + 2), (((i + 1 : ℕ) : ℂ) * ((a k R (i + 1) : ℝ) : ℂ)) *
        (((M + 1 - i + 1 : ℕ) : ℂ) * ((a k R (M + 1 - i + 1) : ℝ) : ℂ))
        + ∑ i ∈ Finset.range (M + 3), ((a k R i : ℝ) : ℂ) * ((a k R (M + 2 - i) : ℝ) : ℂ) = 0 := fun M => by
      have := congrArg (fun z : ℝ => (z : ℂ)) (conv hk h M)
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast,
        Complex.ofReal_ofNat, Complex.ofReal_zero] using this
    have d1 := deriv_ser (c := fun n => ((a k R n : ℝ) : ℂ)) hsum
    have d2 := deriv_ser (c := fun n => ((n + 1 : ℕ) : ℂ) * ((a k R (n + 1) : ℝ) : ℂ)) fun x hx => (d1 x hx).1
    have ht0 : 0 < |t| := by linarith
    have z0 : ∀ c : ℕ → ℂ, ∑' n, c n * (0 : ℂ) ^ n = c 0 := fun c => by
      rw [tsum_eq_single 0 fun n hn => by simp [hn]]; simp
    have := radius_le ht0 (fun x hx => (d1 x hx).2) (fun x hx => (d2 x hx).2)
      (fun x hx => ode (c := fun n => ((a k R n : ℝ) : ℂ)) (by simp [a0]) (by simp [a1]) hconv (hsum x hx) (d1 x hx).1)
      ((z0 _).trans (by simp [a0])) ((z0 _).trans (by simp [a1])) ((z0 _).trans (by norm_num [a2]))
    linarith
