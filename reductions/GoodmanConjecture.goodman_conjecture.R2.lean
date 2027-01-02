import FormalConjectures.Wikipedia.GoodmanConjecture

/-
Reduction GoodmanConjecture.goodman_conjecture.R2.

Complex-analytic reduction of Goodman's conjecture (1948) via Cauchy's integral formula,
Fourier sine coefficient representation, Rogosinski (1932), and Goodman-Robertson (1951).

Unconditionally proved inside this reduction file:
  1. Positivity of Goodman weights and `0 ≤ goodmanBound f p n`.
  2. Exact closed form for `p = 2` (`goodmanBound_two`):
     `goodmanBound f 2 n = (n * (n^2 - 4) / 3) * ‖coeff f 1‖ + (n * (n^2 - 1) / 6) * ‖coeff f 2‖`.
  3. Universal linear lower bound `n * ‖coeff f 1‖ ≤ goodmanBound f p n` for all `1 ≤ p < n`.
  4. Fourier sine coefficient representation (`pi_mul_pow_mul_coeff_re`):
     for every analytic `f` on `Metric.ball 0 1`, `r ∈ (0, 1)`, and `m ≥ 1`,
     `π * r ^ m * (coeff f m).re = ∫ θ in 0..2*π, Real.sin (m * θ) * (f (r * exp (I * θ))).im`.
  5. Elementary trigonometric bound `|Real.sin (m * θ)| ≤ m * |Real.sin θ|`.
  6. Unconditional closure of all `p`-valent polynomials of degree at most `p` (`∀ k, p < k → coeff f k = 0`).

Zero-over-strengthening split into:
  * H1 (Rogosinski 1932, all `p ≥ 1`, `n > p`): typically-real functions `T_1`
    (`∀ k, (coeff f k).im = 0` and `(f (r * exp (I * θ))).im * sin θ ≥ 0`).
  * H2 (Goodman-Robertson 1951, `p = 2`, all `n > 2`): 2-valent typically-real functions `T_2`
    (`∀ k, (coeff f k).im = 0` and `∃ c ∈ [-1, 1], (cos θ - c) * (f (r * exp (I * θ))).im * sin θ ≥ 0`).
  * H3 (Open core): literal specialization of `GoodmanConjecture.goodman_conjecture` outside
    the H1, H2, and degree-at-most-`p` regimes.
-/

namespace OMA.R_GoodmanConjecture_goodman_conjecture_R2

open Complex Real MeasureTheory GoodmanConjecture

/-- Rogosinski (1932) regime (for all `p ≥ 1` and `n > p`): `p`-valent normalized functions with
    real Taylor coefficients and `(f (r * exp (I * θ))).im * sin θ ≥ 0` on the disk. -/
def H1 : Prop :=
  ∀ (f : ℂ → ℂ) (p n : ℕ), IsPValent f p → IsNormalized f → p < n →
    (∀ k : ℕ, (coeff f k).im = 0) →
    (∀ r : ℝ, 0 < r → r < 1 → ∀ θ : ℝ,
      0 ≤ (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im * Real.sin θ) →
    ‖coeff f n‖ ≤ goodmanBound f p n

/-- Goodman-Robertson (1951) regime (`p = 2`, all `n > 2`): 2-valent normalized functions with
    real Taylor coefficients and at most one sign change in `Im(f(r e^{iθ}))` on `(0, π)`. -/
def H2 : Prop :=
  ∀ (f : ℂ → ℂ) (n : ℕ), IsPValent f 2 → IsNormalized f → 2 < n →
    (∀ k : ℕ, (coeff f k).im = 0) →
    (∃ c : ℝ, -1 ≤ c ∧ c ≤ 1 ∧ ∀ r : ℝ, 0 < r → r < 1 → ∀ θ : ℝ,
      0 ≤ (Real.cos θ - c) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im * Real.sin θ) →
    ‖coeff f n‖ ≤ goodmanBound f 2 n

/-- Open core: literal specialization of `GoodmanConjecture.goodman_conjecture` outside the
    degree-at-most-`p`, `H1`, and `H2` regimes. -/
def H3 : Prop :=
  ∀ (f : ℂ → ℂ) (p n : ℕ), IsPValent f p → IsNormalized f → p < n →
    (∃ k : ℕ, p < k ∧ coeff f k ≠ 0) →
    ¬ ((∀ k : ℕ, (coeff f k).im = 0) ∧
      (∀ r : ℝ, 0 < r → r < 1 → ∀ θ : ℝ,
        0 ≤ (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im * Real.sin θ)) →
    ¬ (p = 2 ∧ (∀ k : ℕ, (coeff f k).im = 0) ∧
      (∃ c : ℝ, -1 ≤ c ∧ c ≤ 1 ∧ ∀ r : ℝ, 0 < r → r < 1 → ∀ θ : ℝ,
        0 ≤ (Real.cos θ - c) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im * Real.sin θ)) →
    ‖coeff f n‖ ≤ goodmanBound f p n

/-- Every summand weight in `goodmanBound f p n` is nonnegative for `1 ≤ k ≤ p < n`. -/
lemma goodmanWeight_nonneg {p k n : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hpn : p < n) :
    0 ≤ (2 * (k : ℝ) * ((n + p).factorial : ℝ)) /
      (((p - k).factorial : ℝ) * ((p + k).factorial : ℝ) * ((n - p - 1).factorial : ℝ) *
        ((n : ℝ) ^ 2 - (k : ℝ) ^ 2)) := by
  have hkn : (k : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_le_of_lt hkp hpn
  have hdiff : (0 : ℝ) < (n : ℝ) ^ 2 - (k : ℝ) ^ 2 := by nlinarith
  have hnum : (0 : ℝ) ≤ 2 * (k : ℝ) * ((n + p).factorial : ℝ) := by positivity
  have hden : (0 : ℝ) < ((p - k).factorial : ℝ) * ((p + k).factorial : ℝ) *
      ((n - p - 1).factorial : ℝ) * ((n : ℝ) ^ 2 - (k : ℝ) ^ 2) := by
    have hf1 : (0 : ℝ) < ((p - k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hf2 : (0 : ℝ) < ((p + k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hf3 : (0 : ℝ) < ((n - p - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    positivity
  exact div_nonneg hnum hden.le

/-- `goodmanBound f p n` is always nonnegative for `p < n`. -/
lemma goodmanBound_nonneg (f : ℂ → ℂ) {p n : ℕ} (hpn : p < n) :
    0 ≤ goodmanBound f p n := by
  unfold goodmanBound
  refine Finset.sum_nonneg fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  exact mul_nonneg (goodmanWeight_nonneg hk.1 hk.2 hpn) (norm_nonneg _)

/-- Exact closed form of `goodmanBound f 2 n` for `2 < n`:
    `goodmanBound f 2 n = (n * (n^2 - 4) / 3) * ‖coeff f 1‖ + (n * (n^2 - 1) / 6) * ‖coeff f 2‖`. -/
lemma goodmanBound_two (f : ℂ → ℂ) {n : ℕ} (hn : 2 < n) :
    goodmanBound f 2 n =
      ((n : ℝ) * ((n : ℝ) ^ 2 - 4) / 3) * ‖coeff f 1‖ +
      ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6) * ‖coeff f 2‖ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  unfold goodmanBound
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have hsub : m + 3 - 2 - 1 = m := by omega
  have hadd : m + 3 + 2 = m + 5 := by omega
  rw [hsub, hadd]
  have hfact : ((m + 5).factorial : ℝ) =
      ((m : ℝ) + 5) * ((m : ℝ) + 4) * ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) *
        (m.factorial : ℝ) := by
    have h1 : (m + 5).factorial = (m + 5) * (m + 4).factorial := rfl
    have h2 : (m + 4).factorial = (m + 4) * (m + 3).factorial := rfl
    have h3 : (m + 3).factorial = (m + 3) * (m + 2).factorial := rfl
    have h4 : (m + 2).factorial = (m + 2) * (m + 1).factorial := rfl
    have h5 : (m + 1).factorial = (m + 1) * m.factorial := rfl
    rw [h1, h2, h3, h4, h5]
    push_cast
    ring
  have hmf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
  have hm4 : ((m : ℝ) + 4) ≠ 0 := by positivity
  have hm5 : ((m : ℝ) + 5) ≠ 0 := by positivity
  have hsq1 : (((m + 3 : ℕ) : ℝ) ^ 2 - (1 : ℕ) ^ 2) = ((m : ℝ) + 2) * ((m : ℝ) + 4) := by
    push_cast; ring
  have hsq2 : (((m + 3 : ℕ) : ℝ) ^ 2 - (2 : ℕ) ^ 2) = ((m : ℝ) + 1) * ((m : ℝ) + 5) := by
    push_cast; ring
  congr 1
  · congr 1
    rw [hfact, hsq1]
    have h21 : (2 - 1 : ℕ).factorial = 1 := by decide
    have h21' : (2 + 1 : ℕ).factorial = 6 := by decide
    rw [h21, h21']
    push_cast
    field_simp
    ring
  · congr 1
    rw [hfact, hsq2]
    have h22 : (2 - 2 : ℕ).factorial = 1 := by decide
    have h22' : (2 + 2 : ℕ).factorial = 24 := by decide
    rw [h22, h22']
    push_cast
    field_simp
    ring

/-- The first Goodman weight `D(p, 1, n)` is at least `n` for all `1 ≤ p < n`. -/
lemma goodmanWeight_one_ge_n {p n : ℕ} (hp : 1 ≤ p) (hpn : p < n) :
    (n : ℝ) ≤ (2 * (1 : ℕ) * ((n + p).factorial : ℝ)) /
      (((p - 1).factorial : ℝ) * ((p + 1).factorial : ℝ) * ((n - p - 1).factorial : ℝ) *
        ((n : ℝ) ^ 2 - (1 : ℕ) ^ 2)) := by
  have hbase : ∀ q : ℕ, 1 ≤ q →
      ((q + 1 : ℕ) : ℝ) ≤ (2 * (1 : ℕ) * ((q + 1 + q).factorial : ℝ)) /
        (((q - 1).factorial : ℝ) * ((q + 1).factorial : ℝ) * ((q + 1 - q - 1).factorial : ℝ) *
          (((q + 1 : ℕ) : ℝ) ^ 2 - (1 : ℕ) ^ 2)) := by
    intro q hq
    induction q with
    | zero => omega
    | succ q ih =>
      by_cases hq0 : q = 0
      · subst hq0
        norm_num [Nat.factorial]
      · have hq1 : 1 ≤ q := by omega
        have ih' := ih hq1
        have hsub0 : q + 1 - q - 1 = 0 := by omega
        have hsub1 : q + 1 + 1 - (q + 1) - 1 = 0 := by omega
        rw [hsub0] at ih'
        rw [hsub1]
        have hrew : q + 1 + 1 + (q + 1) = (q + 1 + q) + 2 := by omega
        rw [hrew]
        have hf_step : (((q + 1 + q) + 2).factorial : ℝ) =
            ((q + 1 + q + 2 : ℕ) : ℝ) * ((q + 1 + q + 1 : ℕ) : ℝ) *
              ((q + 1 + q).factorial : ℝ) := by
          have h1 : ((q + 1 + q) + 2).factorial = ((q + 1 + q) + 2) * ((q + 1 + q) + 1).factorial := rfl
          have h2 : ((q + 1 + q) + 1).factorial = ((q + 1 + q) + 1) * (q + 1 + q).factorial := rfl
          rw [h1, h2]; push_cast; ring
        have hqsub : q + 1 - 1 = q := by omega
        have hqf : (q.factorial : ℝ) = (q : ℝ) * ((q - 1).factorial : ℝ) := by
          have := Nat.mul_factorial_pred hq0
          exact_mod_cast this.symm
        have hq2f : ((q + 1 + 1).factorial : ℝ) = ((q + 2 : ℕ) : ℝ) * ((q + 1).factorial : ℝ) := by
          have : (q + 1 + 1).factorial = (q + 2) * (q + 1).factorial := rfl
          exact_mod_cast this
        have hden_pos : (0 : ℝ) < ((q - 1).factorial : ℝ) * ((q + 1).factorial : ℝ) *
            ((0 : ℕ).factorial : ℝ) * (((q + 1 : ℕ) : ℝ) ^ 2 - (1 : ℕ) ^ 2) := by
          have hf1 : (0 : ℝ) < ((q - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
          have hf2 : (0 : ℝ) < ((q + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
          have hsq : (0 : ℝ) < (((q + 1 : ℕ) : ℝ) ^ 2 - (1 : ℕ) ^ 2) := by
            have : (1 : ℝ) < ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < q + 1)
            simp only [Nat.cast_one, one_pow]
            nlinarith
          simp only [Nat.factorial_zero, Nat.cast_one, mul_one] at hsq ⊢
          exact mul_pos (mul_pos hf1 hf2) hsq
        have hden_pos2 : (0 : ℝ) < ((q + 1 - 1).factorial : ℝ) * ((q + 1 + 1).factorial : ℝ) *
            ((0 : ℕ).factorial : ℝ) * (((q + 1 + 1 : ℕ) : ℝ) ^ 2 - (1 : ℕ) ^ 2) := by
          have hf1 : (0 : ℝ) < ((q + 1 - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
          have hf2 : (0 : ℝ) < ((q + 1 + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
          have hsq : (0 : ℝ) < (((q + 1 + 1 : ℕ) : ℝ) ^ 2 - (1 : ℕ) ^ 2) := by
            have : (1 : ℝ) < ((q + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < q + 1 + 1)
            simp only [Nat.cast_one, one_pow]
            nlinarith
          simp only [Nat.factorial_zero, Nat.cast_one, mul_one] at hsq ⊢
          exact mul_pos (mul_pos hf1 hf2) hsq
        rw [le_div_iff₀ hden_pos] at ih'
        rw [le_div_iff₀ hden_pos2]
        rw [hf_step, hqsub, hqf, hq2f]
        have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        have hfac_nonneg : (0 : ℝ) ≤ ((q - 1).factorial : ℝ) * ((q + 1).factorial : ℝ) := by
          positivity
        have hkey : ((q + 1 + 1 : ℕ) : ℝ) * ((q : ℝ) * ((q + 2 : ℕ) : ℝ) *
            (((q + 1 + 1 : ℕ) : ℝ) ^ 2 - (1 : ℕ) ^ 2)) ≤
            ((q + 1 + q + 2 : ℕ) : ℝ) * ((q + 1 + q + 1 : ℕ) : ℝ) *
            (((q + 1 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) ^ 2 - (1 : ℕ) ^ 2)) := by
          push_cast
          have hdiff_eq : ((q : ℝ) + 1 + (q : ℝ) + 2) * ((q : ℝ) + 1 + (q : ℝ) + 1) *
                (((q : ℝ) + 1) * (((q : ℝ) + 1) ^ 2 - 1 ^ 2)) -
              ((q : ℝ) + 1 + 1) * ((q : ℝ) * ((q : ℝ) + 2) *
                (((q : ℝ) + 1 + 1) ^ 2 - 1 ^ 2)) =
              (q : ℝ) ^ 2 * ((q : ℝ) + 1) * ((q : ℝ) + 2) * (3 * (q : ℝ) + 5) := by ring
          have hdiff_pos : 0 ≤ (q : ℝ) ^ 2 * ((q : ℝ) + 1) * ((q : ℝ) + 2) * (3 * (q : ℝ) + 5) := by
            positivity
          linarith
        have hmul := mul_le_mul_of_nonneg_left hkey hfac_nonneg
        have hih_scaled := mul_le_mul_of_nonneg_left ih'
          (show (0 : ℝ) ≤ ((q + 1 + q + 2 : ℕ) : ℝ) * ((q + 1 + q + 1 : ℕ) : ℝ) by positivity)
        simp only [Nat.factorial_zero, Nat.cast_one, mul_one] at hmul hih_scaled ⊢
        calc ((q + 1 + 1 : ℕ) : ℝ) * (((q : ℝ) * ((q - 1).factorial : ℝ)) *
                (((q + 2 : ℕ) : ℝ) * ((q + 1).factorial : ℝ)) *
                (((q + 1 + 1 : ℕ) : ℝ) ^ 2 - 1 ^ 2))
            = (((q - 1).factorial : ℝ) * ((q + 1).factorial : ℝ)) *
                (((q + 1 + 1 : ℕ) : ℝ) * ((q : ℝ) * ((q + 2 : ℕ) : ℝ) *
                  (((q + 1 + 1 : ℕ) : ℝ) ^ 2 - 1 ^ 2))) := by ring
          _ ≤ (((q - 1).factorial : ℝ) * ((q + 1).factorial : ℝ)) *
                (((q + 1 + q + 2 : ℕ) : ℝ) * ((q + 1 + q + 1 : ℕ) : ℝ) *
                  (((q + 1 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) ^ 2 - 1 ^ 2))) := hmul
          _ = (((q + 1 + q + 2 : ℕ) : ℝ) * ((q + 1 + q + 1 : ℕ) : ℝ)) *
                (((q + 1 : ℕ) : ℝ) * (((q - 1).factorial : ℝ) * ((q + 1).factorial : ℝ) *
                  (((q + 1 : ℕ) : ℝ) ^ 2 - 1 ^ 2))) := by ring
          _ ≤ (((q + 1 + q + 2 : ℕ) : ℝ) * ((q + 1 + q + 1 : ℕ) : ℝ)) *
                (2 * ((q + 1 + q).factorial : ℝ)) := hih_scaled
          _ = 2 * ((((q + 1 + q + 2 : ℕ) : ℝ) * ((q + 1 + q + 1 : ℕ) : ℝ) *
                ((q + 1 + q).factorial : ℝ))) := by ring
  by_cases hp1 : p = 1
  · subst hp1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hsub : m + 2 - 1 - 1 = m := by omega
    have hadd : m + 2 + 1 = m + 3 := by omega
    rw [hsub, hadd]
    have hfact : ((m + 3).factorial : ℝ) =
        ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      have h1' : (m + 3).factorial = (m + 3) * (m + 2).factorial := rfl
      have h2' : (m + 2).factorial = (m + 2) * (m + 1).factorial := rfl
      have h3' : (m + 1).factorial = (m + 1) * m.factorial := rfl
      rw [h1', h2', h3']; push_cast; ring
    have hmf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hm3 : ((m : ℝ) + 3) ≠ 0 := by positivity
    have hsq : (((m + 2 : ℕ) : ℝ) ^ 2 - (1 : ℕ) ^ 2) = ((m : ℝ) + 1) * ((m : ℝ) + 3) := by
      push_cast; ring
    rw [hfact, hsq]
    have h0f : (1 - 1 : ℕ).factorial = 1 := by decide
    have h2f : (1 + 1 : ℕ).factorial = 2 := by decide
    rw [h0f, h2f]
    apply le_of_eq
    push_cast
    field_simp
  · have hp2 : 2 ≤ p := by omega
    obtain ⟨d, rfl⟩ : ∃ d, n = p + 1 + d := ⟨n - p - 1, by omega⟩
    induction d with
    | zero => simpa using hbase p hp
    | succ d ih =>
      have ih' := ih (by omega)
      have hden1 : (0 : ℝ) < ((p - 1).factorial : ℝ) * ((p + 1).factorial : ℝ) *
          ((p + 1 + d - p - 1).factorial : ℝ) * (((p + 1 + d : ℕ) : ℝ) ^ 2 - (1 : ℕ) ^ 2) := by
        have hf1 : (0 : ℝ) < ((p - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
        have hf2 : (0 : ℝ) < ((p + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
        have hf3 : (0 : ℝ) < ((p + 1 + d - p - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
        have hsq : (0 : ℝ) < (((p + 1 + d : ℕ) : ℝ) ^ 2 - (1 : ℕ) ^ 2) := by
          have : (1 : ℝ) < ((p + 1 + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < p + 1 + d)
          simp only [Nat.cast_one, one_pow]
          nlinarith
        positivity
      have hden2 : (0 : ℝ) < ((p - 1).factorial : ℝ) * ((p + 1).factorial : ℝ) *
          ((p + 1 + (d + 1) - p - 1).factorial : ℝ) * (((p + 1 + (d + 1) : ℕ) : ℝ) ^ 2 - (1 : ℕ) ^ 2) := by
        have hf1 : (0 : ℝ) < ((p - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
        have hf2 : (0 : ℝ) < ((p + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
        have hf3 : (0 : ℝ) < ((p + 1 + (d + 1) - p - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
        have hsq : (0 : ℝ) < (((p + 1 + (d + 1) : ℕ) : ℝ) ^ 2 - (1 : ℕ) ^ 2) := by
          have : (1 : ℝ) < ((p + 1 + (d + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < p + 1 + (d + 1))
          simp only [Nat.cast_one, one_pow]
          nlinarith
        positivity
      rw [le_div_iff₀ hden1] at ih'
      rw [le_div_iff₀ hden2]
      have hs1 : p + 1 + d - p - 1 = d := by omega
      have hs2 : p + 1 + (d + 1) - p - 1 = d + 1 := by omega
      have ha1 : p + 1 + (d + 1) + p = (p + 1 + d + p) + 1 := by omega
      rw [hs1] at ih'
      rw [hs2, ha1]
      have hnum_step : (((p + 1 + d + p) + 1).factorial : ℝ) =
          ((p + 1 + d + p + 1 : ℕ) : ℝ) * ((p + 1 + d + p).factorial : ℝ) := by
        have : ((p + 1 + d + p) + 1).factorial = (p + 1 + d + p + 1) * (p + 1 + d + p).factorial := rfl
        exact_mod_cast this
      have hdf : ((d + 1).factorial : ℝ) = ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
        have : (d + 1).factorial = (d + 1) * d.factorial := rfl
        exact_mod_cast this
      rw [hnum_step, hdf]
      have hfac_nonneg : (0 : ℝ) ≤ ((p - 1).factorial : ℝ) * ((p + 1).factorial : ℝ) *
          (d.factorial : ℝ) := by positivity
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hdR : (0 : ℝ) ≤ (d : ℝ) := by positivity
      have hkey : ((p + 1 + (d + 1) : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) *
          (((p + 1 + (d + 1) : ℕ) : ℝ) ^ 2 - (1 : ℕ) ^ 2)) ≤
          ((p + 1 + d + p + 1 : ℕ) : ℝ) * (((p + 1 + d : ℕ) : ℝ) *
          (((p + 1 + d : ℕ) : ℝ) ^ 2 - (1 : ℕ) ^ 2)) := by
        push_cast
        have hdiff_eq : ((p : ℝ) + 1 + (d : ℝ) + (p : ℝ) + 1) *
              (((p : ℝ) + 1 + (d : ℝ)) * (((p : ℝ) + 1 + (d : ℝ)) ^ 2 - 1 ^ 2)) -
            ((p : ℝ) + 1 + ((d : ℝ) + 1)) * (((d : ℝ) + 1) *
              (((p : ℝ) + 1 + ((d : ℝ) + 1)) ^ 2 - 1 ^ 2)) =
            ((p : ℝ) + 1 + (d : ℝ)) * ((p : ℝ) + 1 + (d : ℝ) + 1) *
              (((p : ℝ) - 1) * (2 * ((p : ℝ) + 1 + (d : ℝ)) + 1)) := by ring
        have hdiff_pos : 0 ≤ ((p : ℝ) + 1 + (d : ℝ)) * ((p : ℝ) + 1 + (d : ℝ) + 1) *
            (((p : ℝ) - 1) * (2 * ((p : ℝ) + 1 + (d : ℝ)) + 1)) := by
          have h1 : 0 ≤ (p : ℝ) + 1 + (d : ℝ) := by linarith
          have h2 : 0 ≤ (p : ℝ) + 1 + (d : ℝ) + 1 := by linarith
          have h3 : 0 ≤ (p : ℝ) - 1 := by linarith
          have h4 : 0 ≤ 2 * ((p : ℝ) + 1 + (d : ℝ)) + 1 := by linarith
          positivity
        linarith
      have hmul := mul_le_mul_of_nonneg_left hkey hfac_nonneg
      have hih_scaled := mul_le_mul_of_nonneg_left ih'
        (show (0 : ℝ) ≤ ((p + 1 + d + p + 1 : ℕ) : ℝ) by positivity)
      calc ((p + 1 + (d + 1) : ℕ) : ℝ) * (((p - 1).factorial : ℝ) * ((p + 1).factorial : ℝ) *
              (((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ)) *
              (((p + 1 + (d + 1) : ℕ) : ℝ) ^ 2 - (1 : ℕ) ^ 2))
          = (((p - 1).factorial : ℝ) * ((p + 1).factorial : ℝ) * (d.factorial : ℝ)) *
              (((p + 1 + (d + 1) : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) *
                (((p + 1 + (d + 1) : ℕ) : ℝ) ^ 2 - (1 : ℕ) ^ 2))) := by ring
        _ ≤ (((p - 1).factorial : ℝ) * ((p + 1).factorial : ℝ) * (d.factorial : ℝ)) *
              (((p + 1 + d + p + 1 : ℕ) : ℝ) * (((p + 1 + d : ℕ) : ℝ) *
                (((p + 1 + d : ℕ) : ℝ) ^ 2 - (1 : ℕ) ^ 2))) := hmul
        _ = ((p + 1 + d + p + 1 : ℕ) : ℝ) *
              (((p + 1 + d : ℕ) : ℝ) * (((p - 1).factorial : ℝ) * ((p + 1).factorial : ℝ) *
                (d.factorial : ℝ) * (((p + 1 + d : ℕ) : ℝ) ^ 2 - (1 : ℕ) ^ 2))) := by ring
        _ ≤ ((p + 1 + d + p + 1 : ℕ) : ℝ) *
              (2 * (1 : ℕ) * ((p + 1 + d + p).factorial : ℝ)) := hih_scaled
        _ = 2 * (1 : ℕ) * (((p + 1 + d + p + 1 : ℕ) : ℝ) * ((p + 1 + d + p).factorial : ℝ)) := by
            ring

/-- Universal lower bound `n * ‖coeff f 1‖ ≤ goodmanBound f p n` for all `1 ≤ p < n`. -/
lemma n_mul_coeff_one_le_goodmanBound (f : ℂ → ℂ) {p n : ℕ} (hp : 1 ≤ p) (hpn : p < n) :
    (n : ℝ) * ‖coeff f 1‖ ≤ goodmanBound f p n := by
  unfold goodmanBound
  have h1mem : 1 ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨le_rfl, hp⟩
  have hsingle : (2 * ((1 : ℕ) : ℝ) * ((n + p).factorial : ℝ)) /
      (((p - 1).factorial : ℝ) * ((p + 1).factorial : ℝ) * ((n - p - 1).factorial : ℝ) *
        ((n : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2)) * ‖coeff f 1‖ ≤
      ∑ k ∈ Finset.Icc 1 p,
        (2 * (k : ℝ) * ((n + p).factorial : ℝ)) /
          (((p - k).factorial : ℝ) * ((p + k).factorial : ℝ) * ((n - p - 1).factorial : ℝ) *
            ((n : ℝ) ^ 2 - (k : ℝ) ^ 2)) * ‖coeff f k‖ := by
    refine Finset.single_le_sum (f := fun k : ℕ =>
        (2 * (k : ℝ) * ((n + p).factorial : ℝ)) /
          (((p - k).factorial : ℝ) * ((p + k).factorial : ℝ) * ((n - p - 1).factorial : ℝ) *
            ((n : ℝ) ^ 2 - (k : ℝ) ^ 2)) * ‖coeff f k‖) (fun k hk => ?_) h1mem
    rw [Finset.mem_Icc] at hk
    exact mul_nonneg (goodmanWeight_nonneg hk.1 hk.2 hpn) (norm_nonneg _)
  have hw := goodmanWeight_one_ge_n hp hpn
  exact le_trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) (by simpa using hsingle)

/-- Elementary trigonometric bound `|Real.sin (m * θ)| ≤ m * |Real.sin θ|`. -/
lemma abs_sin_nat_mul_le (m : ℕ) (θ : ℝ) :
    |Real.sin ((m : ℝ) * θ)| ≤ (m : ℝ) * |Real.sin θ| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrew : (((m + 1 : ℕ) : ℝ) * θ) = (m : ℝ) * θ + θ := by push_cast; ring
    rw [hrew, Real.sin_add]
    have h1 : |Real.sin ((m : ℝ) * θ) * Real.cos θ + Real.cos ((m : ℝ) * θ) * Real.sin θ| ≤
        |Real.sin ((m : ℝ) * θ)| * |Real.cos θ| + |Real.cos ((m : ℝ) * θ)| * |Real.sin θ| := by
      simpa [abs_mul] using abs_add_le (Real.sin ((m : ℝ) * θ) * Real.cos θ)
        (Real.cos ((m : ℝ) * θ) * Real.sin θ)
    have hc1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have hc2 : |Real.cos ((m : ℝ) * θ)| ≤ 1 := Real.abs_cos_le_one ((m : ℝ) * θ)
    have hm1 : |Real.sin ((m : ℝ) * θ)| * |Real.cos θ| ≤ |Real.sin ((m : ℝ) * θ)| :=
      mul_le_of_le_one_right (abs_nonneg _) hc1
    have hm2 : |Real.cos ((m : ℝ) * θ)| * |Real.sin θ| ≤ |Real.sin θ| :=
      mul_le_of_le_one_left (abs_nonneg _) hc2
    push_cast
    linarith

/-- Fourier sine coefficient formula for analytic functions on the unit disk:
    for `0 < r < 1` and `m ≥ 1`,
    `π * r ^ m * (coeff f m).re = ∫ θ in 0..2*π, Real.sin (m * θ) * (f (r * exp (I * θ))).im`. -/
lemma pi_mul_pow_mul_coeff_re {f : ℂ → ℂ} (hf : AnalyticOn ℂ f (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {m : ℕ} (hm : 1 ≤ m) :
    Real.pi * r ^ m * (coeff f m).re =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.sin ((m : ℝ) * θ) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im := by
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hr1
  have hdiff : DifferentiableOn ℂ f (Metric.closedBall 0 r) :=
    ((Metric.isOpen_ball.analyticOn_iff_analyticOnNhd.mp hf).differentiableOn).mono hsub
  have hcauchy := hdiff.circleIntegral_one_div_sub_center_pow_smul hr0 m
  have hpos_diff : DifferentiableOn ℂ (fun z : ℂ => z ^ (m - 1) * f z) (Metric.closedBall 0 r) :=
    (differentiableOn_id.pow (m - 1)).mul hdiff
  have hzero : ∮ z in C(0, r), z ^ (m - 1) * f z = 0 :=
    (hpos_diff.mono Metric.closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr0.le
  have hcm : ∀ θ : ℝ, circleMap (0 : ℂ) r θ = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    intro θ
    simp [circleMap, mul_comm]
  have hdcm : ∀ θ : ℝ, deriv (circleMap (0 : ℂ) r) θ =
      (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Complex.I := by
    intro θ
    rw [deriv_circleMap, hcm]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hexp_ne : ∀ θ : ℝ, Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := fun θ => Complex.exp_ne_zero _
  have hneg_int : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ)))) *
        f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
      (2 * (Real.pi : ℂ)) * ((r : ℂ) ^ m) * coeff f m := by
    have h1 : ∮ z in C(0, r), (1 / (z - 0) ^ (m + 1)) • f z =
        (2 * (Real.pi : ℂ) * Complex.I) * coeff f m := by
      rw [hcauchy, coeff, smul_eq_mul]
      ring
    rw [circleIntegral] at h1
    have hintegrand : ∀ θ : ℝ,
        deriv (circleMap (0 : ℂ) r) θ • ((1 / (circleMap (0 : ℂ) r θ - 0) ^ (m + 1)) •
          f (circleMap (0 : ℂ) r θ)) =
        (Complex.I / ((r : ℂ) ^ m)) *
          (Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ)))) *
            f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
      intro θ
      rw [hdcm, hcm, sub_zero, smul_eq_mul, smul_eq_mul, mul_pow, pow_succ, pow_succ]
      have hexp_pow : (Complex.exp (Complex.I * (θ : ℂ))) ^ m =
          Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))) := by
        rw [← Complex.exp_nat_mul]
        congr 1; ring
      rw [hexp_pow, Complex.exp_neg]
      have hrm : (r : ℂ) ^ m ≠ 0 := pow_ne_zero m hrc
      have he1 := hexp_ne θ
      have he2 : Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))) ≠ 0 := Complex.exp_ne_zero _
      field_simp
    simp_rw [hintegrand] at h1
    rw [intervalIntegral.integral_const_mul] at h1
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hrm : (r : ℂ) ^ m ≠ 0 := pow_ne_zero m hrc
    have hmul := congrArg (fun z => ((r : ℂ) ^ m / Complex.I) * z) h1
    field_simp at hmul ⊢
    linear_combination hmul
  have hpos_int : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))) *
        f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) = 0 := by
    rw [circleIntegral] at hzero
    have hintegrand : ∀ θ : ℝ,
        deriv (circleMap (0 : ℂ) r) θ • ((circleMap (0 : ℂ) r θ) ^ (m - 1) *
          f (circleMap (0 : ℂ) r θ)) =
        (Complex.I * ((r : ℂ) ^ m)) *
          (Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))) *
            f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
      intro θ
      rw [hdcm, hcm, smul_eq_mul, mul_pow]
      have hm1 : m - 1 + 1 = m := by omega
      have hrpow : (r : ℂ) * (r : ℂ) ^ (m - 1) = (r : ℂ) ^ m := by
        rw [← pow_succ', hm1]
      have hepow : Complex.exp (Complex.I * (θ : ℂ)) *
          (Complex.exp (Complex.I * (θ : ℂ))) ^ (m - 1) =
          Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))) := by
        rw [← pow_succ', hm1, ← Complex.exp_nat_mul]
        congr 1; ring
      calc (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Complex.I *
            ((r : ℂ) ^ (m - 1) * Complex.exp (Complex.I * (θ : ℂ)) ^ (m - 1) *
              f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
          = Complex.I * ((r : ℂ) * (r : ℂ) ^ (m - 1)) *
            ((Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) ^ (m - 1)) *
              f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by ring
        _ = (Complex.I * ((r : ℂ) ^ m)) *
            (Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))) *
              f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by rw [hrpow, hepow]
    simp_rw [hintegrand] at hzero
    rw [intervalIntegral.integral_const_mul] at hzero
    have hcoeff_ne : Complex.I * (r : ℂ) ^ m ≠ 0 := mul_ne_zero Complex.I_ne_zero (pow_ne_zero m hrc)
    exact (mul_eq_zero.mp hzero).resolve_left hcoeff_ne
  have hcont_f : Continuous (fun θ : ℝ => f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
    have hmap : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
      fun_prop
    refine hdiff.continuousOn.comp_continuous hmap fun θ => ?_
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hint_neg : IntervalIntegrable (fun θ : ℝ =>
      Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ)))) *
        f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) volume 0 (2 * Real.pi) :=
    ((by fun_prop : Continuous (fun θ : ℝ =>
      Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ)))))).mul hcont_f).intervalIntegrable _ _
  have hint_pos : IntervalIntegrable (fun θ : ℝ =>
      Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))) *
        f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) volume 0 (2 * Real.pi) :=
    ((by fun_prop : Continuous (fun θ : ℝ =>
      Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))))).mul hcont_f).intervalIntegrable _ _
  have hsub_int : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ)))) -
        Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ)))) *
        f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
      (2 * (Real.pi : ℂ)) * ((r : ℂ) ^ m) * coeff f m := by
    have heq : (fun θ : ℝ =>
        (Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ)))) -
          Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ)))) *
          f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
        (fun θ : ℝ =>
          Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ)))) *
            f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
          Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))) *
            f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
      ext θ; ring
    rw [heq, intervalIntegral.integral_sub hint_neg hint_pos, hneg_int, hpos_int, sub_zero]
  have hre_lhs : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ)))) -
        Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ)))) *
        f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re) =
      ((2 * (Real.pi : ℂ)) * ((r : ℂ) ^ m) * coeff f m).re := by
    have hint_sub : IntervalIntegrable (fun θ : ℝ =>
        (Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ)))) -
          Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ)))) *
          f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) volume 0 (2 * Real.pi) := by
      have heq : (fun θ : ℝ =>
          (Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ)))) -
            Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ)))) *
            f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
          (fun θ : ℝ =>
            Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ)))) *
              f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
            Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))) *
              f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by ext θ; ring
      rw [heq]
      exact hint_neg.sub hint_pos
    rw [← hsub_int]
    exact Complex.reCLM.intervalIntegral_comp_comm hint_sub
  have hre_term : ∀ θ : ℝ,
      ((Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ)))) -
        Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ)))) *
        f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re =
      2 * (Real.sin ((m : ℝ) * θ) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im) := by
    intro θ
    have hsin : Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ)))) -
        Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))) =
        (-2 : ℂ) * Complex.I * ((Real.sin ((m : ℝ) * θ) : ℝ) : ℂ) := by
      have he1 : Complex.exp (Complex.I * ((m : ℂ) * (θ : ℂ))) =
          ((Real.cos ((m : ℝ) * θ) : ℝ) : ℂ) + ((Real.sin ((m : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
        rw [show Complex.I * ((m : ℂ) * (θ : ℂ)) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      have he2 : Complex.exp (-(Complex.I * ((m : ℂ) * (θ : ℂ)))) =
          ((Real.cos ((m : ℝ) * θ) : ℝ) : ℂ) - ((Real.sin ((m : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
        rw [show -(Complex.I * ((m : ℂ) * (θ : ℂ))) = ((-((m : ℝ) * θ) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [he1, he2]; ring
    rw [hsin]
    set s : ℝ := Real.sin ((m : ℝ) * θ)
    set z : ℂ := f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    simp [Complex.mul_re, Complex.mul_im]
    ring
  simp_rw [hre_term] at hre_lhs
  rw [intervalIntegral.integral_const_mul] at hre_lhs
  have hre_rhs : ((2 * (Real.pi : ℂ)) * ((r : ℂ) ^ m) * coeff f m).re =
      2 * (Real.pi * r ^ m * (coeff f m).re) := by
    have hrpow : ((r : ℂ) ^ m) = ((r ^ m : ℝ) : ℂ) := by norm_cast
    rw [hrpow, show (2 : ℂ) * (Real.pi : ℂ) * ((r ^ m : ℝ) : ℂ) =
      (((2 * Real.pi * r ^ m : ℝ) : ℂ)) by push_cast; ring, Complex.re_ofReal_mul]
    ring
  rw [hre_rhs] at hre_lhs
  linarith

theorem main : H1 → H2 → H3 → type_of% @GoodmanConjecture.goodman_conjecture := by
  intro h1 h2 h3 f p n hf hf' hn
  by_cases hpoly : ∀ k : ℕ, p < k → coeff f k = 0
  · rw [hpoly n hn, norm_zero]
    exact goodmanBound_nonneg f hn
  · have hnotpoly : ∃ k : ℕ, p < k ∧ coeff f k ≠ 0 := by
      by_contra h
      exact hpoly (fun k hk => by
        by_contra hne
        exact h ⟨k, hk, hne⟩)
    by_cases hc1 : (∀ k : ℕ, (coeff f k).im = 0) ∧
        (∀ r : ℝ, 0 < r → r < 1 → ∀ θ : ℝ,
          0 ≤ (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im * Real.sin θ)
    · exact h1 f p n hf hf' hn hc1.1 hc1.2
    · by_cases hc2 : p = 2 ∧ (∀ k : ℕ, (coeff f k).im = 0) ∧
          (∃ c : ℝ, -1 ≤ c ∧ c ≤ 1 ∧ ∀ r : ℝ, 0 < r → r < 1 → ∀ θ : ℝ,
            0 ≤ (Real.cos θ - c) * (f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im *
              Real.sin θ)
      · obtain ⟨rfl, hreal, hc⟩ := hc2
        exact h2 f n hf hf' hn hreal hc
      · exact h3 f p n hf hf' hn hnotpoly hc1 hc2

end OMA.R_GoodmanConjecture_goodman_conjecture_R2
