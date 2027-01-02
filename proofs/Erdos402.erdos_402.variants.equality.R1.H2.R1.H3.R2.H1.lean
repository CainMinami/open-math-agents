import OMAReductions.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2

-- Credit: Balasubramanian and Soundararajan, *On a conjecture of R. L. Graham*, Acta Arith. 75 (1996), §§5–6, https://matwbn.icm.edu.pl/ksiazki/aa/aa75/aa7511.pdf
-- Credit: @MBimrose

/-!
# Reduction of `Erdos402...H3.R2.H1` (short-interval Brun–Titchmarsh in APs)

Split by the size of the interval against the modulus:

* `H1` (deep): `4*k ≤ Y` — the genuinely hard short-interval regime;
* `H2` (marginal): `2*k ≤ Y < 4*k` — the same inequality for intervals of a few moduli;
* `k < Y < 2*k` is proved outright in `main`: at most two members of a residue class,
  and the right-hand side is at least `2`.
-/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2_H1_R1

/-- Short-interval Brun–Titchmarsh in progressions, the regime `4*k ≤ Y`. -/
def H1 : Prop := ∀ B Y k a : ℕ, 0 < B → 0 < k → 4 * k ≤ Y → a.Coprime k →
  (((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card : ℝ) ≤
    2 * Y / ((k.totient : ℝ) * Real.log ((Y : ℝ) / k))

/-- Short-interval Brun–Titchmarsh in progressions, the regime `2*k ≤ Y < 4*k`. -/
def H2 : Prop := ∀ B Y k a : ℕ, 0 < B → 0 < k → 2 * k ≤ Y → Y < 4 * k → a.Coprime k →
  (((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card : ℝ) ≤
    2 * Y / ((k.totient : ℝ) * Real.log ((Y : ℝ) / k))

open Finset

/-- **Counting lemma.**  An interval `(B, B+Y]` of length `Y < 2*k` contains at
most two integers congruent to `a` modulo `k`, i.e. at most one in each of
`(B, B+k)` and `[B+k, B+Y]`.

The two halves have length `< k`, and any two members of the same residue class
differ by a positive multiple of `k`. -/
lemma card_le_two_of_interval (S : Finset ℕ) (B Y k a : ℕ) (_hk : 0 < k) (_hkY : k < Y)
    (hlt : Y < 2 * k) (hS : ∀ p ∈ S, B < p ∧ p ≤ B + Y)
    (hmod : ∀ p ∈ S, p ≡ a [MOD k]) : S.card ≤ 2 := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p < B + k)
  -- Left half `(B, B+k)`: any two members differ by `< k`, hence coincide.
  have h1 : (S.filter (fun p => p < B + k)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    simp only [Finset.mem_filter] at hp hq
    obtain ⟨hpS, hplt⟩ := hp
    obtain ⟨hqS, hqlt⟩ := hq
    obtain ⟨hBp, hpY⟩ := hS p hpS
    obtain ⟨hBq, hqY⟩ := hS q hqS
    have hpq : p ≡ q [MOD k] := (hmod p hpS).trans (hmod q hqS).symm
    rcases le_total p q with hle | hle
    · have hdvd : k ∣ q - p := (Nat.modEq_iff_dvd' hle).mp hpq
      have hlt' : q - p < k := by omega
      have hzero : q - p = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt'
      omega
    · have hdvd : k ∣ p - q := (Nat.modEq_iff_dvd' hle).mp hpq.symm
      have hlt' : p - q < k := by omega
      have hzero : p - q = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt'
      omega
  -- Right half `[B+k, B+Y]`, of length `Y-k < k`: same argument.
  have h2 : (S.filter (fun p => ¬ p < B + k)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    simp only [Finset.mem_filter] at hp hq
    obtain ⟨hpS, hplt⟩ := hp
    obtain ⟨hqS, hqlt⟩ := hq
    obtain ⟨hBp, hpY⟩ := hS p hpS
    obtain ⟨hBq, hqY⟩ := hS q hqS
    have hpq : p ≡ q [MOD k] := (hmod p hpS).trans (hmod q hqS).symm
    rcases le_total p q with hle | hle
    · have hdvd : k ∣ q - p := (Nat.modEq_iff_dvd' hle).mp hpq
      have hlt' : q - p < k := by omega
      have hzero : q - p = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt'
      omega
    · have hdvd : k ∣ p - q := (Nat.modEq_iff_dvd' hle).mp hpq.symm
      have hlt' : p - q < k := by omega
      have hzero : p - q = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt'
      omega
  omega

-- `hB` and `ha` are part of the interface of the reduction (`0 < B`, `a.Coprime k`);
-- they are not needed by the counting argument itself.
/-- **Lemma A.**  In the regime `k < Y < 2*k`, the interval `(B, B+Y]` contains
at most two primes congruent to `a` modulo `k`. -/
lemma ap_card_le_two (B Y k a : ℕ) (_hB : 0 < B) (hk : 0 < k) (hkY : k < Y)
    (hlt : Y < 2 * k) (_ha : a.Coprime k) :
    (((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card : ℝ) ≤ 2 := by
  have h : ((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card ≤ 2 := by
    refine card_le_two_of_interval _ B Y k a hk hkY hlt ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
      exact hp.1
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
      exact hp.2.2
  exact_mod_cast h

/-- **Lemma B.**  For `k < Y < 2*k` the right-hand side
`2*Y/(φ(k)*log(Y/k))` is at least `2`. -/
lemma two_le_rhs (k Y : ℕ) (hk : 0 < k) (hkY : k < Y) (hlt : Y < 2 * k) :
    (2 : ℝ) ≤ 2 * (Y : ℝ) / ((k.totient : ℝ) * Real.log ((Y : ℝ) / k)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkYR : (k : ℝ) < Y := by exact_mod_cast hkY
  have hltR : (Y : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hlt
  have hYk2 : (Y : ℝ) / k < 2 := by
    rw [div_lt_iff₀ hkR]
    linarith
  have h1 : (1 : ℝ) < (Y : ℝ) / k := by
    rw [lt_div_iff₀ hkR]
    linarith
  -- `log (Y/k)` lies strictly between `0` and `1`.
  have hlogpos : 0 < Real.log ((Y : ℝ) / k) := Real.log_pos h1
  have hloglt : Real.log ((Y : ℝ) / k) < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by linarith) (by linarith [Real.exp_one_gt_two])
  -- `φ(k) ≤ k` and `log (Y/k) < 1`, so `φ(k)*log(Y/k) < k < Y`.
  have htpos : (0 : ℝ) < (k.totient : ℝ) := by
    have := Nat.totient_pos.mpr hk
    exact_mod_cast this
  have htle : (k.totient : ℝ) ≤ k := by
    have := Nat.totient_le k
    exact_mod_cast this
  have hkey : (k.totient : ℝ) * Real.log ((Y : ℝ) / k) < (Y : ℝ) := by
    have hmul : (k.totient : ℝ) * Real.log ((Y : ℝ) / k) ≤ (k : ℝ) * 1 :=
      mul_le_mul htle hloglt.le hlogpos.le hkR.le
    linarith
  have hden : 0 < (k.totient : ℝ) * Real.log ((Y : ℝ) / k) := mul_pos htpos hlogpos
  rw [le_div_iff₀ hden]
  linarith

/-- **Combined result (the trivial regime of `H3.R2.H1`).**  For `k < Y < 2*k` the
short-interval Brun–Titchmarsh bound holds unconditionally: at most two primes
`≡ a [MOD k]` in `(B, B+Y]`, while the right-hand side is at least `2`. -/
theorem ap_card_le_bt (B Y k a : ℕ) (_hB : 0 < B) (hk : 0 < k) (hkY : k < Y)
    (hlt : Y < 2 * k) (_ha : a.Coprime k) :
    (((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card : ℝ) ≤
      2 * Y / ((k.totient : ℝ) * Real.log ((Y : ℝ) / k)) := by
  have h1 := ap_card_le_two B Y k a _hB hk hkY hlt _ha
  have h2 := two_le_rhs k Y hk hkY hlt
  linarith
theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2.H1 := by
  intro h1 h2 B Y k a hB hk hkY ha
  by_cases h4 : 4 * k ≤ Y
  · exact h1 B Y k a hB hk h4 ha
  by_cases h2k : 2 * k ≤ Y
  · exact h2 B Y k a hB hk h2k (by omega) ha
  · exact ap_card_le_bt B Y k a hB hk hkY (by omega) ha

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2_H1_R1

/-
Assembly provenance for Erdos402.erdos_402.variants.equality.R1.H2.R1.H3.R2.H1 — 1 point GLUE step, line 1 cycle 68.
Assembly pin 2a03555970098248512f224b29904e7cece983a5.
reduction md5 81f55cc11b24bb53999a61ec36b4a456.
H1 md5 1ea9ec9527185118f8fd3dc333dc450f.
H2 md5 60272eb0abb3a452bf05001e811b61a5.
The reduction import was hoisted above its two credit comments; both comments and all other source text retain their relative order.
Reduction, H1, and H2 are top-level in source order with no added namespace or section; only each reserved final is renamed.
No assembled source has a file-scope open. Every source option value is preserved.
The final glue applies the reduction main theorem to the renamed child finals in source order.
-/

/-! #### Child H1, top-level body with final renamed to m_Erdos402_erdos_402_variants_equality_H1 -/

/-
Explicit Short-Interval Brun-Titchmarsh Theorem in Arithmetic Progressions

Proof of `Erdos402.erdos_402.variants.equality.R1.H2.R1.H3.R2.H1.R1.H1`
(Montgomery-Vaughan 1973, Theorem 2) for `4 * k <= Y`:
- Part 1: Elementary fixed-modulus sifting (mod 2, 6, 30, 210) for `4 <= Y / k <= 3500`.
- Part 2: Shan weighted spacing lemma + Preissmann bootstrap + Hermitian spectral
  bound giving the weighted Hilbert inequality on `R/Z` with constant `177/100`.
- Part 3: Weighted Large Sieve inequality (duality + Farey spacing + CRT sieve).
- Part 4: Explicit lower bound on `G_k(t)` and zero-shift Abel summation for `Y / k >= 3500`.
-/

namespace Erdos402BT

open Finset BigOperators Real Complex
open scoped Matrix

/- ### Part 2A: Circle distance and elementary trigonometric bounds -/

noncomputable def circDist (t : ℝ) : ℝ :=
  min (Int.fract t) (1 - Int.fract t)

lemma circDist_nonneg (t : ℝ) : 0 ≤ circDist t := by
  unfold circDist
  exact le_min (Int.fract_nonneg t) (by linarith [Int.fract_lt_one t])

lemma circDist_le_half (t : ℝ) : circDist t ≤ 1 / 2 := by
  unfold circDist
  rcases le_total (Int.fract t) (1 / 2) with h | h
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by linarith)

lemma exists_int_circDist_eq (t : ℝ) : ∃ n : ℤ, circDist t = |t - n| := by
  unfold circDist
  rcases le_total (Int.fract t) (1 - Int.fract t) with h | h
  · refine ⟨⌊t⌋, ?_⟩
    rw [min_eq_left h, Int.fract]
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le t))]
  · refine ⟨⌊t⌋ + 1, ?_⟩
    rw [min_eq_right h, Int.fract]
    push_cast
    have hlt : t - (⌊t⌋ : ℝ) < 1 := Int.fract_lt_one t
    rw [abs_of_nonpos (by linarith)]
    ring

lemma circDist_le_abs_sub_int (t : ℝ) (n : ℤ) : circDist t ≤ |t - n| := by
  unfold circDist
  have hfl : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have hlt : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
  rcases le_or_gt n ⌊t⌋ with hle | hgt
  · have hleR : (n : ℝ) ≤ (⌊t⌋ : ℝ) := by exact_mod_cast hle
    calc min (Int.fract t) (1 - Int.fract t)
        ≤ Int.fract t := min_le_left _ _
      _ = t - (⌊t⌋ : ℝ) := rfl
      _ ≤ t - (n : ℝ) := by linarith
      _ ≤ |t - (n : ℝ)| := le_abs_self _
  · have hge : ⌊t⌋ + 1 ≤ n := Int.add_one_le_iff.mpr hgt
    have hgeR : (⌊t⌋ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hge
    calc min (Int.fract t) (1 - Int.fract t)
        ≤ 1 - Int.fract t := min_le_right _ _
      _ = (⌊t⌋ : ℝ) + 1 - t := by rw [Int.fract]; ring
      _ ≤ (n : ℝ) - t := by linarith
      _ ≤ |t - (n : ℝ)| := by rw [abs_sub_comm]; exact le_abs_self _

lemma circDist_neg (t : ℝ) : circDist (-t) = circDist t := by
  apply le_antisymm
  · obtain ⟨n, hn⟩ := exists_int_circDist_eq t
    have h1 := circDist_le_abs_sub_int (-t) (-n)
    rw [hn]
    calc circDist (-t) ≤ |-t - ((-n : ℤ) : ℝ)| := h1
      _ = |-(t - (n : ℝ))| := by push_cast; ring_nf
      _ = |t - (n : ℝ)| := abs_neg _
  · obtain ⟨n, hn⟩ := exists_int_circDist_eq (-t)
    have h1 := circDist_le_abs_sub_int t (-n)
    rw [hn]
    calc circDist t ≤ |t - ((-n : ℤ) : ℝ)| := h1
      _ = |-(-t - (n : ℝ))| := by push_cast; ring_nf
      _ = |-t - (n : ℝ)| := abs_neg _

lemma circDist_add_le (a b : ℝ) : circDist (a + b) ≤ circDist a + circDist b := by
  obtain ⟨m, hm⟩ := exists_int_circDist_eq a
  obtain ⟨n, hn⟩ := exists_int_circDist_eq b
  calc circDist (a + b) ≤ |(a + b) - ((m + n : ℤ) : ℝ)| := circDist_le_abs_sub_int (a + b) (m + n)
    _ = |(a - (m : ℝ)) + (b - (n : ℝ))| := by push_cast; ring_nf
    _ ≤ |a - (m : ℝ)| + |b - (n : ℝ)| := abs_add_le _ _
    _ = circDist a + circDist b := by rw [hm, hn]

lemma circDist_sub_triangle (a b c : ℝ) :
    circDist (a - c) ≤ circDist (a - b) + circDist (b - c) := by
  have h : a - c = (a - b) + (b - c) := by ring
  rw [h]
  exact circDist_add_le (a - b) (b - c)

lemma circDist_eq_abs_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) : circDist t = |t| := by
  apply le_antisymm
  · simpa using circDist_le_abs_sub_int t 0
  · obtain ⟨n, hn⟩ := exists_int_circDist_eq t
    rw [hn]
    rcases eq_or_ne n 0 with rfl | hne
    · simp
    · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        have : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
        exact_mod_cast this
      have h2 : |(n : ℝ)| - |t| ≤ |t - (n : ℝ)| := by
        rw [abs_sub_comm]
        exact abs_sub_abs_le_abs_sub (n : ℝ) t
      linarith

lemma circDist_pos_of_unit {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) (hne : x ≠ y) : 0 < circDist (x - y) := by
  obtain ⟨n, hn⟩ := exists_int_circDist_eq (x - y)
  rw [hn, abs_pos]
  intro h0
  have hxy : x - y = (n : ℝ) := sub_eq_zero.mp h0
  have hlt1 : (n : ℝ) < 1 := by linarith
  have hgt1 : (-1 : ℝ) < (n : ℝ) := by linarith
  have hn0 : n = 0 := by
    have h1 : n < 1 := by exact_mod_cast hlt1
    have h2 : -1 < n := by exact_mod_cast hgt1
    omega
  subst hn0
  simp at hxy
  exact hne (sub_eq_zero.mp hxy)

lemma abs_sin_pi_eq_sin_pi_circDist (t : ℝ) :
    |Real.sin (Real.pi * t)| = Real.sin (Real.pi * circDist t) := by
  obtain ⟨n, hn⟩ := exists_int_circDist_eq t
  have h1 : Real.pi * t = Real.pi * (t - n) + n * Real.pi := by ring
  rw [h1, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hn]
  rcases le_total 0 (t - (n : ℝ)) with h | h
  · rw [abs_of_nonneg h]
    have hle : Real.pi * (t - (n : ℝ)) ≤ Real.pi := by
      have : t - (n : ℝ) ≤ 1 / 2 := by rw [← abs_of_nonneg h, ← hn]; exact circDist_le_half t
      nlinarith [Real.pi_pos]
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h) hle)
  · rw [abs_of_nonpos h, mul_neg, Real.sin_neg]
    have hle : Real.pi * (-(t - (n : ℝ))) ≤ Real.pi := by
      have : -(t - (n : ℝ)) ≤ 1 / 2 := by rw [← abs_of_nonpos h, ← hn]; exact circDist_le_half t
      nlinarith [Real.pi_pos]
    have hnn : 0 ≤ Real.sin (Real.pi * (-(t - (n : ℝ)))) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (by linarith)) hle
    have hnp : Real.sin (Real.pi * (t - (n : ℝ))) ≤ 0 := by
      rw [mul_neg, Real.sin_neg] at hnn; linarith
    exact abs_of_nonpos hnp

lemma abs_cos_pi_eq_cos_pi_circDist (t : ℝ) :
    |Real.cos (Real.pi * t)| = Real.cos (Real.pi * circDist t) := by
  obtain ⟨n, hn⟩ := exists_int_circDist_eq t
  have h1 : Real.pi * t = Real.pi * (t - n) + n * Real.pi := by ring
  rw [h1, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hn]
  have hle : Real.pi * |t - (n : ℝ)| ≤ Real.pi / 2 := by
    have : |t - (n : ℝ)| ≤ 1 / 2 := by rw [← hn]; exact circDist_le_half t
    nlinarith [Real.pi_pos]
  have hge : -(Real.pi / 2) ≤ Real.pi * |t - (n : ℝ)| := by
    nlinarith [Real.pi_pos, abs_nonneg (t - (n : ℝ))]
  have hcos_eq : Real.cos (Real.pi * (t - (n : ℝ))) = Real.cos (Real.pi * |t - (n : ℝ)|) := by
    rcases le_total 0 (t - (n : ℝ)) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
  rw [hcos_eq, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨hge, hle⟩)]

lemma sin_sq_ge_sq_mul_cos {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi / 2) :
    y ^ 2 * Real.cos y ≤ Real.sin y ^ 2 := by
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t => Real.sin t ^ 2 - t ^ 2 * Real.cos t)
        (2 * Real.sin x * Real.cos x - (2 * x * Real.cos x - x ^ 2 * Real.sin x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => Real.sin t ^ 2) (2 * Real.sin x ^ (2 - 1) * Real.cos x) x :=
      (Real.hasDerivAt_sin x).pow 2
    have h2 : HasDerivAt (fun t => t ^ 2 * Real.cos t)
        ((2 * x ^ (2 - 1) * 1) * Real.cos x + x ^ 2 * (-Real.sin x)) x :=
      ((hasDerivAt_id x).pow 2).mul (Real.hasDerivAt_cos x)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn (fun t => Real.sin t ^ 2 - t ^ 2 * Real.cos t)
      (Set.Icc 0 (Real.pi / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
    · exact ((Real.continuous_sin.pow 2).sub
        ((continuous_id.pow 2).mul Real.continuous_cos)).continuousOn
    · intro x hx
      exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
      have hcos_nn : 0 ≤ Real.cos x :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hx.1], hx.2.le⟩
      have hsin_nn : 0 ≤ Real.sin x :=
        Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [Real.pi_pos, hx.2])
      -- Need 2*cos x * (sin x - x) + x^2 * sin x >= 0.
      -- Use sin x >= x - x^3/6 (Wait: prove sin x - x + x^3/6 >= 0 and x*cos x <= sin x!)
      have hsin_lb : x - x ^ 3 / 6 ≤ Real.sin x := by
        have h3 : MonotoneOn (fun t => Real.sin t - t + t ^ 3 / 6) (Set.Icc 0 (Real.pi / 2)) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
          · fun_prop
          · intro t _; exact ((Real.hasDerivAt_sin t).sub (hasDerivAt_id t) |>.add
              (((hasDerivAt_id t).pow 3).div_const 6)).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            have hd : HasDerivAt (fun u => Real.sin u - u + u ^ 3 / 6)
                (Real.cos t - 1 + t ^ 2 / 2) t := by
              exact (((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).add
                (((hasDerivAt_id t).pow 3).div_const 6)).congr_deriv (by simp only [id_eq]; ring)
            rw [hd.deriv]
            have hcos_lb : 1 - t ^ 2 / 2 ≤ Real.cos t := by
              have h2 : MonotoneOn (fun u => Real.cos u - 1 + u ^ 2 / 2) (Set.Icc 0 (Real.pi / 2)) := by
                apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
                · fun_prop
                · intro u _; exact (((Real.hasDerivAt_cos u).sub (hasDerivAt_const u 1)).add
                    (((hasDerivAt_id u).pow 2).div_const 2)).differentiableAt.differentiableWithinAt
                · intro u hu
                  rw [interior_Icc] at hu
                  have hd2 : HasDerivAt (fun v => Real.cos v - 1 + v ^ 2 / 2)
                      (-Real.sin u + u) u := by
                    exact (((Real.hasDerivAt_cos u).sub (hasDerivAt_const u 1)).add
                      (((hasDerivAt_id u).pow 2).div_const 2)).congr_deriv (by simp only [id_eq]; ring)
                  rw [hd2.deriv]
                  linarith [Real.sin_le hu.1.le]
              have := h2 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
              simp at this
              linarith
            linarith
        have := h3 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hx.1.le, hx.2.le⟩ hx.1.le
        simp at this
        linarith
      have hxcos : x * Real.cos x ≤ Real.sin x := by
        have h4 : MonotoneOn (fun t => Real.sin t - t * Real.cos t) (Set.Icc 0 (Real.pi / 2)) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
          · fun_prop
          · intro t _; exact ((Real.hasDerivAt_sin t).sub
              ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            have hd4 : HasDerivAt (fun u => Real.sin u - u * Real.cos u) (t * Real.sin t) t := by
              exact ((Real.hasDerivAt_sin t).sub
                ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).congr_deriv (by simp only [id_eq]; ring)
            rw [hd4.deriv]
            exact mul_nonneg ht.1.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le
              (by linarith [Real.pi_pos, ht.2]))
        have := h4 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hx.1.le, hx.2.le⟩ hx.1.le
        simp at this
        linarith
      nlinarith [sq_nonneg x]
  have := hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hy0, hy1⟩ hy0
  simp at this
  linarith

lemma abs_csc_mul_cot_le (t : ℝ) (ht : 0 < circDist t) :
    |Real.cos (Real.pi * t) / Real.sin (Real.pi * t) ^ 2| ≤
      1 / (Real.pi * circDist t) ^ 2 := by
  have hy0 : 0 < Real.pi * circDist t := mul_pos Real.pi_pos ht
  have hy1 : Real.pi * circDist t ≤ Real.pi / 2 := by
    have := circDist_le_half t
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi * circDist t) :=
    Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith [Real.pi_pos])
  rw [abs_div, abs_pow, abs_cos_pi_eq_cos_pi_circDist, abs_sin_pi_eq_sin_pi_circDist]
  rw [div_le_div_iff₀ (pow_pos hsin_pos 2) (pow_pos hy0 2)]
  rw [one_mul, mul_comm]
  exact sin_sq_ge_sq_mul_cos hy0.le hy1

/- ### Part 2B: Shan's Weighted Spacing Lemma (for 1/u^2 and 1/u^4) -/

private lemma natFloor_add_fract (x : ℝ) (hx : 0 ≤ x) :
    (⌊x⌋₊ : ℝ) + Int.fract x = x := by
  have hfl : ⌊x⌋ = (⌊x⌋₊ : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast Nat.floor_le hx, by exact_mod_cast Nat.lt_floor_add_one x⟩
  rw [Int.fract, hfl, Int.cast_natCast]; ring

private lemma shan_equidistance {f : ℝ → ℝ}
    (hconv : ∀ x y θ : ℝ, 1 ≤ x → x ≤ y → 0 ≤ θ → θ ≤ 1 →
      f (θ * x + (1 - θ) * y) ≤ θ * f x + (1 - θ) * f y)
    (hanti : ∀ x y : ℝ, 1 ≤ x → x ≤ y → f y ≤ f x)
    (N : ℕ) (a : ℕ → ℝ) (ha : ∀ n, 1 ≤ a n) :
    let lam := fun n => ∑ m ∈ Finset.Icc 1 n, a m
    ∑ n ∈ Finset.Icc 1 N, a n * f (lam n) ≤
      (∑ j ∈ Finset.Icc 1 ⌊lam N⌋₊, f j) + Int.fract (lam N) * f (⌊lam N⌋₊ + 1) := by
  intro lam
  have hlam0 : lam 0 = 0 := by simp [lam]
  have hlam_succ : ∀ n, lam (n + 1) = lam n + a (n + 1) := by
    intro n
    simp only [lam]
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    ring
  have hlam_ge : ∀ n, 1 ≤ n → 1 ≤ lam n := by
    intro n hn
    cases n with
    | zero => omega
    | succ k =>
      rw [hlam_succ]
      have hk : 0 ≤ lam k := Finset.sum_nonneg (fun m _ => by linarith [ha m])
      linarith [ha (k + 1)]
  have hlam_nonneg : ∀ n, 0 ≤ lam n := fun n =>
    Finset.sum_nonneg (fun m _ => by linarith [ha m])
  have hstep : ∀ n, 1 ≤ n →
      a n * f (lam n) ≤
        (∑ j ∈ Finset.Icc (⌊lam (n - 1)⌋₊ + 1) ⌊lam n⌋₊, f j)
          - Int.fract (lam (n - 1)) * f (⌊lam (n - 1)⌋₊ + 1)
          + Int.fract (lam n) * f (⌊lam n⌋₊ + 1) := by
    intro n hn
    have hln : lam n = lam (n - 1) + a n := by
      have := hlam_succ (n - 1)
      rwa [Nat.sub_add_cancel hn] at this
    have h1 : 1 ≤ lam n := hlam_ge n hn
    have hfl_ge : 1 ≤ ⌊lam n⌋₊ := Nat.le_floor (by simpa using h1)
    have hfl_R : (1 : ℝ) ≤ (⌊lam n⌋₊ : ℝ) := by exact_mod_cast hfl_ge
    have hfr_nn : 0 ≤ Int.fract (lam n) := Int.fract_nonneg _
    have hfr_lt : Int.fract (lam n) < 1 := Int.fract_lt_one _
    have hfr_eq : (⌊lam n⌋₊ : ℝ) + Int.fract (lam n) = lam n :=
      natFloor_add_fract (lam n) (hlam_nonneg n)
    -- Convexity on [floor(lam n), floor(lam n) + 1]
    have hconv1 : f (lam n) ≤
        (1 - Int.fract (lam n)) * f (⌊lam n⌋₊ : ℝ) +
          Int.fract (lam n) * f ((⌊lam n⌋₊ : ℝ) + 1) := by
      have heq : (1 - Int.fract (lam n)) * (⌊lam n⌋₊ : ℝ) +
          (1 - (1 - Int.fract (lam n))) * ((⌊lam n⌋₊ : ℝ) + 1) = lam n := by
        linarith [hfr_eq]
      have hc := hconv (⌊lam n⌋₊ : ℝ) ((⌊lam n⌋₊ : ℝ) + 1) (1 - Int.fract (lam n))
        hfl_R (by linarith) (by linarith) (by linarith)
      rw [heq] at hc
      have h11 : 1 - (1 - Int.fract (lam n)) = Int.fract (lam n) := by ring
      rwa [h11] at hc
    -- Antitonicity: (a n - 1) * f(lam n) <= (a n - 1) * f(floor(lam n))
    have hanti1 : (a n - 1) * f (lam n) ≤ (a n - 1) * f (⌊lam n⌋₊ : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith [ha n])
      exact hanti (⌊lam n⌋₊ : ℝ) (lam n) hfl_R (Nat.floor_le (hlam_nonneg n))
    have h4 : a n * f (lam n) ≤
        (a n - Int.fract (lam n)) * f (⌊lam n⌋₊ : ℝ) +
          Int.fract (lam n) * f ((⌊lam n⌋₊ : ℝ) + 1) := by
      linarith
    -- Now bound (a n - fract(lam n)) * f(floor(lam n))
    have hfl_prev_lt : ⌊lam (n - 1)⌋₊ + 1 ≤ ⌊lam n⌋₊ := by
      have hle : (⌊lam (n - 1)⌋₊ : ℝ) + 1 ≤ lam n := by
        have := Nat.floor_le (hlam_nonneg (n - 1))
        linarith [ha n, hln]
      have hle2 : ((⌊lam (n - 1)⌋₊ + 1 : ℕ) : ℝ) ≤ lam n := by push_cast; linarith
      exact Nat.le_floor hle2
    have hfr_prev_eq : (⌊lam (n - 1)⌋₊ : ℝ) + Int.fract (lam (n - 1)) = lam (n - 1) :=
      natFloor_add_fract (lam (n - 1)) (hlam_nonneg (n - 1))
    have ha_sub : a n - Int.fract (lam n) =
        ((⌊lam n⌋₊ - (⌊lam (n - 1)⌋₊ + 1) : ℕ) : ℝ) + (1 - Int.fract (lam (n - 1))) := by
      rw [Nat.cast_sub hfl_prev_lt]
      push_cast
      linarith
    have hsum_tail :
        ((⌊lam n⌋₊ - (⌊lam (n - 1)⌋₊ + 1) : ℕ) : ℝ) * f (⌊lam n⌋₊ : ℝ) ≤
          ∑ j ∈ Finset.Icc (⌊lam (n - 1)⌋₊ + 2) ⌊lam n⌋₊, f (j : ℝ) := by
      have hcard : (Finset.Icc (⌊lam (n - 1)⌋₊ + 2) ⌊lam n⌋₊).card =
          ⌊lam n⌋₊ - (⌊lam (n - 1)⌋₊ + 1) := by
        rw [Nat.card_Icc]; omega
      calc ((⌊lam n⌋₊ - (⌊lam (n - 1)⌋₊ + 1) : ℕ) : ℝ) * f (⌊lam n⌋₊ : ℝ)
          = ∑ _j ∈ Finset.Icc (⌊lam (n - 1)⌋₊ + 2) ⌊lam n⌋₊, f (⌊lam n⌋₊ : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ ∑ j ∈ Finset.Icc (⌊lam (n - 1)⌋₊ + 2) ⌊lam n⌋₊, f (j : ℝ) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [Finset.mem_Icc] at hj
            exact hanti (j : ℝ) (⌊lam n⌋₊ : ℝ) (by exact_mod_cast (by omega : 1 ≤ j))
              (by exact_mod_cast hj.2)
    have hhead : (1 - Int.fract (lam (n - 1))) * f (⌊lam n⌋₊ : ℝ) ≤
        (1 - Int.fract (lam (n - 1))) * f ((⌊lam (n - 1)⌋₊ : ℝ) + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith [Int.fract_lt_one (lam (n - 1))])
      exact hanti ((⌊lam (n - 1)⌋₊ : ℝ) + 1) (⌊lam n⌋₊ : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) ⌊lam (n - 1)⌋₊])
        (by exact_mod_cast hfl_prev_lt)
    have hsplit : ∑ j ∈ Finset.Icc (⌊lam (n - 1)⌋₊ + 1) ⌊lam n⌋₊, f (j : ℝ) =
        f ((⌊lam (n - 1)⌋₊ : ℝ) + 1) + ∑ j ∈ Finset.Icc (⌊lam (n - 1)⌋₊ + 2) ⌊lam n⌋₊, f (j : ℝ) := by
      have hset : Finset.Icc (⌊lam (n - 1)⌋₊ + 1) ⌊lam n⌋₊ =
          insert (⌊lam (n - 1)⌋₊ + 1) (Finset.Icc (⌊lam (n - 1)⌋₊ + 2) ⌊lam n⌋₊) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp)]
      push_cast; rfl
    have hcast1 : (((⌊lam (n - 1)⌋₊ : ℝ) + 1)) = ((⌊lam (n - 1)⌋₊ + 1 : ℕ) : ℝ) := by push_cast; rfl
    have hcast2 : (((⌊lam n⌋₊ : ℝ) + 1)) = ((⌊lam n⌋₊ + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [ha_sub, add_mul] at h4
    linarith
  -- Induction on N using hstep
  induction N with
  | zero =>
    simp [lam]
  | succ k ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    have hs := hstep (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hs
    have hfl_le : ⌊lam k⌋₊ ≤ ⌊lam (k + 1)⌋₊ := by
      apply Nat.floor_mono
      rw [hlam_succ]; linarith [ha (k + 1)]
    have hsum_cat :
        (∑ j ∈ Finset.Icc 1 ⌊lam k⌋₊, f (j : ℝ)) +
          (∑ j ∈ Finset.Icc (⌊lam k⌋₊ + 1) ⌊lam (k + 1)⌋₊, f (j : ℝ)) =
        ∑ j ∈ Finset.Icc 1 ⌊lam (k + 1)⌋₊, f (j : ℝ) := by
      rw [← Finset.sum_union]
      · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      · rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
    linarith

private noncomputable def shanF (f : ℝ → ℝ) (N : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, min (x n) (x (n + 1)) * f (∑ m ∈ Finset.Icc 1 n, x m)

private lemma shan_monotone_step {f : ℝ → ℝ}
    (hconv : ∀ x y θ : ℝ, 1 ≤ x → x ≤ y → 0 ≤ θ → θ ≤ 1 →
      f (θ * x + (1 - θ) * y) ≤ θ * f x + (1 - θ) * f y)
    (hanti : ∀ x y : ℝ, 1 ≤ x → x ≤ y → f y ≤ f x)
    (hnn : ∀ x : ℝ, 1 ≤ x → 0 ≤ f x)
    (N ν : ℕ) (hν : 2 ≤ ν) (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n) (ha1 : 1 ≤ a 1)
    (hgt : a ν < a (ν - 1)) :
    let eps := a (ν - 1) - a ν
    let b := fun n => if n = ν then a ν + eps else a n
    shanF f N a ≤ shanF f N b := by
  intro eps b
  have heps_pos : 0 < eps := sub_pos.mpr hgt
  by_cases hN : N ≤ ν - 2
  · apply le_of_eq
    unfold shanF
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_Icc] at hn
    have h1 : n ≠ ν := by omega
    have h2 : n + 1 ≠ ν := by omega
    have hsum : ∑ m ∈ Finset.Icc 1 n, a m = ∑ m ∈ Finset.Icc 1 n, b m := by
      apply Finset.sum_congr rfl
      intro m hm; rw [Finset.mem_Icc] at hm
      simp only [b, if_neg (by omega : m ≠ ν)]
    simp only [b, if_neg h1, if_neg h2, hsum]
  · push Not at hN
    set lam := fun n => ∑ m ∈ Finset.Icc 1 n, a m
    have hlam_ge1 : ∀ n, 1 ≤ n → 1 ≤ lam n := by
      intro n hn
      have h1 : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
      calc (1 : ℝ) ≤ a 1 := ha1
        _ ≤ ∑ m ∈ Finset.Icc 1 n, a m :=
            Finset.single_le_sum (fun m _ => (ha_pos m).le) h1
    have hlam_b : ∀ n, (∑ m ∈ Finset.Icc 1 n, b m) = if n < ν then lam n else lam n + eps := by
      intro n
      split_ifs with hlt
      · apply Finset.sum_congr rfl
        intro m hm; rw [Finset.mem_Icc] at hm; simp only [b, if_neg (by omega : m ≠ ν)]
      · push Not at hlt
        have hmem : ν ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hlt⟩
        simp only [lam]
        rw [← Finset.add_sum_erase (Finset.Icc 1 n) b hmem,
          ← Finset.add_sum_erase (Finset.Icc 1 n) a hmem]
        have hrest : ∑ m ∈ (Finset.Icc 1 n).erase ν, b m = ∑ m ∈ (Finset.Icc 1 n).erase ν, a m := by
          apply Finset.sum_congr rfl
          intro m hm; simp only [b, if_neg (Finset.mem_erase.mp hm).1]
        simp only [b, if_pos rfl, hrest]; ring
    -- Slope inequality from convexity: (f(lam n + eps) - f(lam n))/eps >= (f(lam n) - f(lam(n-1))) / a n
    have hslope : ∀ n, ν ≤ n →
        eps * (f (lam n) - f (lam (n - 1))) / a n ≤ f (lam n + eps) - f (lam n) := by
      intro n hn
      have hln : lam n = lam (n - 1) + a n := by
        simp only [lam]
        have hset : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hset, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
      have hpos_an : 0 < a n := ha_pos n
      have hden : 0 < a n + eps := by linarith
      set θ := eps / (a n + eps)
      have hθ0 : 0 ≤ θ := div_nonneg heps_pos.le hden.le
      have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
      have hcomb : θ * lam (n - 1) + (1 - θ) * (lam n + eps) = lam n := by
        have h1 : 1 - θ = a n / (a n + eps) := by
          simp only [θ]; field_simp; ring
        rw [h1, hln]; simp only [θ]; field_simp; ring
      have hc := hconv (lam (n - 1)) (lam n + eps) θ
        (hlam_ge1 (n - 1) (by omega)) (by linarith) hθ0 hθ1
      rw [hcomb] at hc
      have h1 : 1 - θ = a n / (a n + eps) := by simp only [θ]; field_simp; ring
      rw [h1] at hc
      simp only [θ] at hc
      have hc2 : (a n + eps) * f (lam n) ≤ eps * f (lam (n - 1)) + a n * f (lam n + eps) := by
        have := mul_le_mul_of_nonneg_left hc hden.le
        field_simp at this ⊢
        linarith
      rw [div_le_iff₀ hpos_an]
      linarith
    -- Now compare shanF f N b - shanF f N a term by term
    have hdiff : shanF f N b - shanF f N a =
        ∑ n ∈ Finset.Icc 1 N,
          (min (b n) (b (n + 1)) * f (∑ m ∈ Finset.Icc 1 n, b m) -
           min (a n) (a (n + 1)) * f (lam n)) := by
      unfold shanF; rw [Finset.sum_sub_distrib]
    suffices hge : 0 ≤ shanF f N b - shanF f N a by linarith
    rw [hdiff]
    -- Split Icc 1 N into: < ν-1 (0), = ν-1 (eps * f(lam(ν-1))), >= ν (telescoping)
    have hsplit1 : Finset.Icc 1 N =
        Finset.Icc 1 (ν - 2) ∪ ({ν - 1} ∪ Finset.Icc ν N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hsplit1, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
    · -- Part 1: n <= ν - 2 gives 0
      have hp1 : ∑ n ∈ Finset.Icc 1 (ν - 2),
          (min (b n) (b (n + 1)) * f (∑ m ∈ Finset.Icc 1 n, b m) -
           min (a n) (a (n + 1)) * f (lam n)) = 0 := by
        apply Finset.sum_eq_zero
        intro n hn; rw [Finset.mem_Icc] at hn
        rw [hlam_b n, if_pos (by omega)]
        simp only [b, if_neg (by omega : n ≠ ν), if_neg (by omega : n + 1 ≠ ν), sub_self]
      -- Part 2: n = ν - 1 gives eps * f(lam(ν - 1))
      have hp2 : min (b (ν - 1)) (b (ν - 1 + 1)) * f (∑ m ∈ Finset.Icc 1 (ν - 1), b m) -
          min (a (ν - 1)) (a (ν - 1 + 1)) * f (lam (ν - 1)) = eps * f (lam (ν - 1)) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ ν), hlam_b (ν - 1), if_pos (by omega)]
        simp only [b, if_neg (by omega : ν - 1 ≠ ν), if_pos rfl]
        have heq1 : a ν + eps = a (ν - 1) := by simp only [eps]; ring
        rw [heq1, min_self, min_eq_right hgt.le]
        simp only [eps]; ring
      -- Part 3: n >= ν gives >= eps * (f(lam N) - f(lam(ν - 1)))
      have hp3 : eps * (f (lam N) - f (lam (ν - 1))) ≤
          ∑ n ∈ Finset.Icc ν N,
            (min (b n) (b (n + 1)) * f (∑ m ∈ Finset.Icc 1 n, b m) -
             min (a n) (a (n + 1)) * f (lam n)) := by
        have hterm : ∀ n ∈ Finset.Icc ν N,
            eps * (f (lam n) - f (lam (n - 1))) ≤
              min (b n) (b (n + 1)) * f (∑ m ∈ Finset.Icc 1 n, b m) -
              min (a n) (a (n + 1)) * f (lam n) := by
          intro n hn; rw [Finset.mem_Icc] at hn
          rw [hlam_b n, if_neg (by omega)]
          have hmin_ge : min (a n) (a (n + 1)) ≤ min (b n) (b (n + 1)) := by
            apply le_min
            · calc min (a n) (a (n + 1)) ≤ a n := min_le_left _ _
                _ ≤ b n := by
                  simp only [b]; split_ifs with h
                  · rw [h]; linarith
                  · exact le_rfl
            · calc min (a n) (a (n + 1)) ≤ a (n + 1) := min_le_right _ _
                _ ≤ b (n + 1) := by
                  simp only [b]; split_ifs with h
                  · rw [h]; linarith
                  · exact le_rfl
          have hf_nn : 0 ≤ f (lam n + eps) := hnn _ (by linarith [hlam_ge1 n (by omega)])
          have hstep1 : min (a n) (a (n + 1)) * (f (lam n + eps) - f (lam n)) ≤
              min (b n) (b (n + 1)) * f (lam n + eps) - min (a n) (a (n + 1)) * f (lam n) := by
            nlinarith
          have hsl := hslope n hn.1
          have hratio : min (a n) (a (n + 1)) / a n ≤ 1 :=
            (div_le_one (ha_pos n)).mpr (min_le_left _ _)
          have hdiff_le : f (lam n) - f (lam (n - 1)) ≤ 0 := by
            have hln : lam n = lam (n - 1) + a n := by
              simp only [lam]
              have hset : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
                ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hset, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
            have := hanti (lam (n - 1)) (lam n) (hlam_ge1 (n - 1) (by omega))
              (by linarith [ha_pos n])
            linarith
          have hmin_nn : 0 ≤ min (a n) (a (n + 1)) := le_min (ha_pos n).le (ha_pos (n + 1)).le
          have hstep2 : eps * (f (lam n) - f (lam (n - 1))) ≤
              min (a n) (a (n + 1)) * (f (lam n + eps) - f (lam n)) := by
            have hmul := mul_le_mul_of_nonneg_left hsl hmin_nn
            have h2 : min (a n) (a (n + 1)) * (eps * (f (lam n) - f (lam (n - 1))) / a n) =
                (min (a n) (a (n + 1)) / a n) * (eps * (f (lam n) - f (lam (n - 1)))) := by ring
            rw [h2] at hmul
            have h3 : eps * (f (lam n) - f (lam (n - 1))) ≤
                (min (a n) (a (n + 1)) / a n) * (eps * (f (lam n) - f (lam (n - 1)))) := by
              have hneg : eps * (f (lam n) - f (lam (n - 1))) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos heps_pos.le hdiff_le
              nlinarith
            linarith
          linarith
        have htele : ∑ n ∈ Finset.Icc ν N, eps * (f (lam n) - f (lam (n - 1))) =
            eps * (f (lam N) - f (lam (ν - 1))) := by
          rw [← Finset.mul_sum]
          congr 1
          by_cases hle : ν ≤ N
          · clear hN hdiff hsplit1 hp1 hp2 hterm
            induction N, hle using Nat.le_induction with
            | base =>
              rw [Finset.Icc_self, Finset.sum_singleton]
            | succ k hk ih =>
              rw [show Finset.Icc ν (k + 1) = insert (k + 1) (Finset.Icc ν k) by
                ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
              rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
              simp only [Nat.add_sub_cancel]; ring
          · have hN_eq : N = ν - 1 := by omega
            subst hN_eq
            have hemp : Finset.Icc ν (ν - 1) = ∅ := Finset.Icc_eq_empty (by omega)
            rw [hemp, Finset.sum_empty, sub_self]
        calc eps * (f (lam N) - f (lam (ν - 1)))
            = ∑ n ∈ Finset.Icc ν N, eps * (f (lam n) - f (lam (n - 1))) := htele.symm
          _ ≤ _ := Finset.sum_le_sum hterm
      have hfN : 0 ≤ eps * f (lam N) :=
        mul_nonneg heps_pos.le (hnn _ (hlam_ge1 N (by omega)))
      linarith
    · rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [Finset.mem_singleton, Finset.mem_Icc] at hm1 hm2; omega
    · rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hm1 hm2; omega

private lemma shan_upper_bound {f : ℝ → ℝ} {S : ℝ}
    (hconv : ∀ x y θ : ℝ, 1 ≤ x → x ≤ y → 0 ≤ θ → θ ≤ 1 →
      f (θ * x + (1 - θ) * y) ≤ θ * f x + (1 - θ) * f y)
    (hanti : ∀ x y : ℝ, 1 ≤ x → x ≤ y → f y ≤ f x)
    (hnn : ∀ x : ℝ, 1 ≤ x → 0 ≤ f x)
    (hsum : ∀ M : ℕ, ∑ j ∈ Finset.Icc 1 M, f j ≤ S)
    (N : ℕ) (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n) (ha1 : 1 ≤ a 1) :
    shanF f N a ≤ S := by
  -- Iteratively replace a_k by max_{1 <= m <= k} a_m for k = 2, ..., N + 1
  have hrec : ∀ K : ℕ, ∃ b : ℕ → ℝ,
      (∀ n, 0 < b n) ∧ 1 ≤ b 1 ∧
      (∀ n, 1 ≤ n → n ≤ K → b n ≤ b (n + 1)) ∧
      shanF f N a ≤ shanF f N b := by
    intro K
    induction K with
    | zero =>
      exact ⟨a, ha_pos, ha1, fun _ h1 h2 => by omega, le_rfl⟩
    | succ k ih =>
      obtain ⟨b, hb_pos, hb1, hb_mono, hle⟩ := ih
      by_cases hcmp : b (k + 2) < b (k + 1)
      · let eps := b (k + 1) - b (k + 2)
        let b' := fun n => if n = k + 2 then b (k + 2) + eps else b n
        have hstep := shan_monotone_step hconv hanti hnn N (k + 2) (by omega) b hb_pos hb1
          (by simpa [Nat.add_sub_cancel] using hcmp)
        refine ⟨b', ?_, ?_, ?_, hle.trans hstep⟩
        · intro n; simp only [b']; split_ifs <;> linarith [hb_pos n, hb_pos (k + 1)]
        · simp only [b', if_neg (by omega : (1 : ℕ) ≠ k + 2)]; exact hb1
        · intro n hn1 hnk
          by_cases hnk1 : n = k + 1
          · subst hnk1
            simp only [b', if_neg (by omega : k + 1 ≠ k + 2), if_pos rfl, eps]
            linarith
          · have hlt : n ≤ k := by omega
            have h1 : n ≠ k + 2 := by omega
            have h2 : n + 1 ≠ k + 2 := by omega
            simp only [b', if_neg h1, if_neg h2]
            exact hb_mono n hn1 hlt
      · push Not at hcmp
        refine ⟨b, hb_pos, hb1, ?_, hle⟩
        intro n hn1 hnk
        by_cases hnk1 : n = k + 1
        · subst hnk1; exact hcmp
        · exact hb_mono n hn1 (by omega)
  obtain ⟨b, hb_pos, hb1, hb_mono, hle⟩ := hrec N
  have hb_ge1 : ∀ n, 1 ≤ n → n ≤ N + 1 → 1 ≤ b n := by
    intro n hn1 hnk
    induction n, hn1 using Nat.le_induction with
    | base => exact hb1
    | succ m hm ih =>
      exact le_trans (ih (by omega)) (hb_mono m hm (by omega))
  -- Extend b beyond N + 1 to be >= 1 everywhere for shan_equidistance
  let c : ℕ → ℝ := fun n => if 1 ≤ n ∧ n ≤ N + 1 then b n else 1
  have hc_ge1 : ∀ n, 1 ≤ c n := by
    intro n; simp only [c]; split_ifs with h
    · exact hb_ge1 n h.1 h.2
    · exact le_rfl
  have hF_eq : shanF f N b = ∑ n ∈ Finset.Icc 1 N, c n * f (∑ m ∈ Finset.Icc 1 n, c m) := by
    unfold shanF
    apply Finset.sum_congr rfl
    intro n hn; rw [Finset.mem_Icc] at hn
    rw [min_eq_left (hb_mono n hn.1 hn.2)]
    have hc1 : c n = b n := by simp only [c, if_pos (show 1 ≤ n ∧ n ≤ N + 1 by omega)]
    have hsum_eq : ∑ m ∈ Finset.Icc 1 n, b m = ∑ m ∈ Finset.Icc 1 n, c m := by
      apply Finset.sum_congr rfl
      intro m hm; rw [Finset.mem_Icc] at hm
      simp only [c, if_pos (show 1 ≤ m ∧ m ≤ N + 1 by omega)]
    rw [hc1, hsum_eq]
  have heq := shan_equidistance hconv hanti N c hc_ge1
  set lam := ∑ m ∈ Finset.Icc 1 N, c m
  have hfr_le : Int.fract lam * f ((⌊lam⌋₊ : ℝ) + 1) ≤ f ((⌊lam⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    have hnn_f : 0 ≤ f ((⌊lam⌋₊ : ℝ) + 1) := hnn _ (by linarith [Nat.cast_nonneg (α := ℝ) ⌊lam⌋₊])
    have hlt : Int.fract lam ≤ 1 := (Int.fract_lt_one lam).le
    nlinarith
  have hsum_cat : (∑ j ∈ Finset.Icc 1 ⌊lam⌋₊, f j) + f ((⌊lam⌋₊ + 1 : ℕ) : ℝ) =
      ∑ j ∈ Finset.Icc 1 (⌊lam⌋₊ + 1), f j := by
    rw [show Finset.Icc 1 (⌊lam⌋₊ + 1) = insert (⌊lam⌋₊ + 1) (Finset.Icc 1 ⌊lam⌋₊) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    ring
  calc shanF f N a ≤ shanF f N b := hle
    _ = ∑ n ∈ Finset.Icc 1 N, c n * f (∑ m ∈ Finset.Icc 1 n, c m) := hF_eq
    _ ≤ (∑ j ∈ Finset.Icc 1 ⌊lam⌋₊, f j) + Int.fract lam * f (⌊lam⌋₊ + 1) := heq
    _ ≤ (∑ j ∈ Finset.Icc 1 ⌊lam⌋₊, f j) + f ((⌊lam⌋₊ + 1 : ℕ) : ℝ) := by linarith
    _ = ∑ j ∈ Finset.Icc 1 (⌊lam⌋₊ + 1), f j := hsum_cat
    _ ≤ S := hsum (⌊lam⌋₊ + 1)

private lemma inv_pow_convex {k : ℕ} (_hk : 1 ≤ k) :
    ∀ x y θ : ℝ, 1 ≤ x → x ≤ y → 0 ≤ θ → θ ≤ 1 →
      (1 : ℝ) / (θ * x + (1 - θ) * y) ^ k ≤ θ * (1 / x ^ k) + (1 - θ) * (1 / y ^ k) := by
  intro x y θ hx hxy hθ0 hθ1
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hxy0 : 0 < θ * x + (1 - θ) * y := by nlinarith
  have h1 : (1 : ℝ) / (θ * x + (1 - θ) * y) ≤ θ * (1 / x) + (1 - θ) * (1 / y) := by
    rw [mul_one_div, mul_one_div, div_add_div _ _ hx0.ne' hy0.ne',
      div_le_div_iff₀ hxy0 (mul_pos hx0 hy0)]
    nlinarith [sq_nonneg (x - y), mul_nonneg hθ0 (sub_nonneg.mpr hθ1)]
  have h2 : ((1 : ℝ) / (θ * x + (1 - θ) * y)) ^ k ≤ (θ * (1 / x) + (1 - θ) * (1 / y)) ^ k :=
    pow_le_pow_left₀ (by positivity) h1 k
  have h3 : (θ * (1 / x) + (1 - θ) * (1 / y)) ^ k ≤ θ * (1 / x) ^ k + (1 - θ) * (1 / y) ^ k := by
    have hcp := (convexOn_pow (𝕜 := ℝ) k).2
    have hc := hcp (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ 1 / x))
      (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ 1 / y)) hθ0 (by linarith : 0 ≤ 1 - θ)
      (by ring : θ + (1 - θ) = 1)
    simpa only [smul_eq_mul] using hc
  simpa only [one_div, inv_pow] using h2.trans h3

private lemma list_map_sum_eq_Icc {α : Type*} (L : List α) (f : α → ℝ) (d : α) :
    (L.map f).sum =
      ∑ n ∈ Finset.Icc 1 L.length, f (if h : 1 ≤ n ∧ n ≤ L.length then L[n - 1]'(by omega) else d) := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [show Finset.Icc 1 (tl.length + 1) = insert 1 (Finset.Icc 2 (tl.length + 1)) by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [dif_pos (show 1 ≤ 1 ∧ 1 ≤ tl.length + 1 by omega)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    congr 1
    rw [ih]
    apply Finset.sum_bij (fun n _ => n + 1)
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro n1 _ n2 _ h; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn; simp only [Finset.mem_Icc] at hn
      rw [dif_pos (show 1 ≤ n ∧ n ≤ tl.length by omega),
        dif_pos (show 1 ≤ n + 1 ∧ n + 1 ≤ tl.length + 1 by omega)]
      simp only [Nat.add_sub_cancel]
      cases n with
      | zero => omega
      | succ m => rfl

private lemma inv_pow_anti {k : ℕ} :
    ∀ x y : ℝ, 1 ≤ x → x ≤ y → (1 : ℝ) / y ^ k ≤ 1 / x ^ k := by
  intro x y hx hxy
  exact one_div_le_one_div_of_le (pow_pos (by linarith) k) (pow_le_pow_left₀ (by linarith) hxy k)

private lemma sum_inv_sq_le_zeta_two (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
  have hhs := hasSum_zeta_two
  have hle : ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ^ 2 ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 :=
    hhs.summable.sum_le_tsum (Finset.Icc 1 M) (fun n _ => by positivity)
  rwa [hhs.tsum_eq] at hle

private lemma sum_inv_pow4_le_zeta_four (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ^ 4 ≤ Real.pi ^ 4 / 90 := by
  have hhs := hasSum_zeta_four
  have hle : ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ^ 4 ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 4 :=
    hhs.summable.sum_le_tsum (Finset.Icc 1 M) (fun n _ => by positivity)
  rwa [hhs.tsum_eq] at hle

/-- One-sided Shan bound on a finite set of strictly positive reals `u : ι → ℝ` with spacing. -/
private lemma shan_one_sided {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (u δ : ι → ℝ) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hu_inj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → u i ≠ u j)
    (hu_ge : ∀ i ∈ T, δ₀ ≤ u i)
    (hδ_pos : ∀ i ∈ T, 0 < δ i)
    (hgap : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → δ i ≤ |u i - u j|)
    (hgap0 : ∀ i ∈ T, δ i ≤ u i)
    {k : ℕ} (hk : 2 ≤ k) {S : ℝ}
    (hsum : ∀ M : ℕ, ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ^ k ≤ S) :
    ∑ i ∈ T, δ i / (u i) ^ k ≤ S / δ₀ ^ (k - 1) := by
  -- Sort T in increasing order of u
  set L : List ι := T.toList.mergeSort (fun i j => decide (u i ≤ u j))
  have hL_perm : L.Perm T.toList := List.mergeSort_perm _ _
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr T.nodup_toList
  have hL_mem : ∀ i, i ∈ L ↔ i ∈ T := by
    intro i; rw [hL_perm.mem_iff, Finset.mem_toList]
  have hL_sorted : L.Pairwise (fun i j => u i < u j) := by
    have hpw : L.Pairwise (fun i j => decide (u i ≤ u j) = true) :=
      List.pairwise_mergeSort (le := fun i j => decide (u i ≤ u j))
        (by intro a b c hab hbc; simp only [decide_eq_true_eq] at *; exact le_trans hab hbc)
        (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) _
    have hpw_ne : L.Pairwise (fun i j => i ≠ j) := hL_nodup
    have hcomb := hpw.and hpw_ne
    refine hcomb.imp_of_mem ?_
    intro i j hi hj ⟨hle, hne⟩
    simp only [decide_eq_true_eq] at hle
    exact lt_of_le_of_ne hle (hu_inj i ((hL_mem i).mp hi) j ((hL_mem j).mp hj) hne)
  set K := L.length
  by_cases hK : K = 0
  · have hT0 : T = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hm := (hL_mem i).mpr hi
      have hpos : 0 < L.length := List.length_pos_of_mem hm
      omega
    subst hT0
    simp only [Finset.sum_empty]
    have hS0 : 0 ≤ S := le_trans (by simp) (hsum 0)
    exact div_nonneg hS0 (pow_nonneg hδ₀.le _)
  · -- Index elements of L by 1..K
    have hK_pos : 0 < K := Nat.pos_of_ne_zero hK
    let idx : ℕ → ι := fun n =>
      if h : 1 ≤ n ∧ n ≤ K then L[n - 1]'(by omega) else L[0]'hK_pos
    let val : ℕ → ℝ := fun n => if n = 0 then 0 else u (idx n)
    have hidx_mem : ∀ n, 1 ≤ n → n ≤ K → idx n ∈ T := by
      intro n hn1 hnK
      simp only [idx, dif_pos (show 1 ≤ n ∧ n ≤ K by omega)]
      exact (hL_mem _).mp (List.getElem_mem _)
    have hval_strict : ∀ m n, 1 ≤ m → m < n → n ≤ K → val m < val n := by
      intro m n hm1 hmn hnK
      simp only [val, if_neg (by omega : m ≠ 0), if_neg (by omega : n ≠ 0),
        idx, dif_pos (show 1 ≤ m ∧ m ≤ K by omega), dif_pos (show 1 ≤ n ∧ n ≤ K by omega)]
      exact List.pairwise_iff_getElem.mp hL_sorted (m - 1) (n - 1) (by omega) (by omega) (by omega)
    have hval_pos : ∀ n, 1 ≤ n → n ≤ K → δ₀ ≤ val n := by
      intro n hn1 hnK
      simp only [val, if_neg (by omega : n ≠ 0)]
      exact hu_ge _ (hidx_mem n hn1 hnK)
    -- Define normalized gaps a n for n >= 1
    let a : ℕ → ℝ := fun n =>
      if 1 ≤ n ∧ n ≤ K then (val n - val (n - 1)) / δ₀ else 1
    have ha_pos : ∀ n, 0 < a n := by
      intro n; simp only [a]; split_ifs with h
      · apply div_pos _ hδ₀
        by_cases h1 : n = 1
        · subst h1; simp only [Nat.sub_self, val, if_pos rfl, sub_zero]
          linarith [hval_pos 1 le_rfl h.2]
        · exact sub_pos.mpr (hval_strict (n - 1) n (by omega) (by omega) h.2)
      · exact zero_lt_one
    have ha1 : 1 ≤ a 1 := by
      have hv0 : val 0 = 0 := if_pos rfl
      simp only [a, if_pos (show 1 ≤ 1 ∧ 1 ≤ K by omega), Nat.sub_self, hv0, sub_zero]
      rw [one_le_div hδ₀]
      exact hval_pos 1 le_rfl hK_pos
    have hsum_a : ∀ n, 1 ≤ n → n ≤ K → ∑ m ∈ Finset.Icc 1 n, a m = val n / δ₀ := by
      intro n hn1 hnK
      induction n, hn1 using Nat.le_induction with
      | base =>
        have hv0 : val 0 = 0 := if_pos rfl
        rw [Finset.Icc_self, Finset.sum_singleton]
        simp only [a, if_pos (show 1 ≤ 1 ∧ 1 ≤ K by omega), Nat.sub_self, hv0, sub_zero]
      | succ m hm ih =>
        rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih (by omega)]
        simp only [a, if_pos (show 1 ≤ m + 1 ∧ m + 1 ≤ K by omega), Nat.add_sub_cancel]
        ring
    -- Modify a (K + 1) := a K so min (a K) (a (K + 1)) = a K >= δ(idx K) / δ₀
    let a' : ℕ → ℝ := fun n => if n = K + 1 then a K else a n
    have ha'_pos : ∀ n, 0 < a' n := by
      intro n; simp only [a']; split_ifs; exact ha_pos K; exact ha_pos n
    have ha'1 : 1 ≤ a' 1 := by
      simp only [a', if_neg (by omega : 1 ≠ K + 1)]; exact ha1
    have hsum_a' : ∀ n, 1 ≤ n → n ≤ K → ∑ m ∈ Finset.Icc 1 n, a' m = val n / δ₀ := by
      intro n hn1 hnK
      have heq : ∑ m ∈ Finset.Icc 1 n, a' m = ∑ m ∈ Finset.Icc 1 n, a m := by
        apply Finset.sum_congr rfl
        intro m hm; rw [Finset.mem_Icc] at hm; simp only [a', if_neg (by omega : m ≠ K + 1)]
      rw [heq, hsum_a n hn1 hnK]
    -- Show δ(idx n) / δ₀ <= min (a' n) (a' (n + 1)) for all 1 <= n <= K
    have hδ_le_min : ∀ n, 1 ≤ n → n ≤ K → δ (idx n) / δ₀ ≤ min (a' n) (a' (n + 1)) := by
      intro n hn1 hnK
      have hleft : δ (idx n) / δ₀ ≤ a n := by
        simp only [a, if_pos (show 1 ≤ n ∧ n ≤ K by omega)]
        apply div_le_div_of_nonneg_right _ hδ₀.le
        by_cases h1 : n = 1
        · subst h1
          simp only [Nat.sub_self, val, if_pos rfl, sub_zero, if_neg (by omega : (1 : ℕ) ≠ 0)]
          exact hgap0 _ (hidx_mem 1 le_rfl hK_pos)
        · have hne : idx n ≠ idx (n - 1) := by
            intro heq
            have hlt := hval_strict (n - 1) n (by omega) (by omega) hnK
            simp only [val, if_neg (by omega : n - 1 ≠ 0), if_neg (by omega : n ≠ 0), heq] at hlt
            exact lt_irrefl _ hlt
          have hg := hgap (idx n) (hidx_mem n hn1 hnK) (idx (n - 1)) (hidx_mem (n - 1) (by omega) (by omega)) hne
          have hlt := hval_strict (n - 1) n (by omega) (by omega) hnK
          simp only [val, if_neg (by omega : n - 1 ≠ 0), if_neg (by omega : n ≠ 0)] at hlt ⊢
          rw [abs_of_pos (sub_pos.mpr hlt)] at hg
          exact hg
      apply le_min
      · simp only [a', if_neg (by omega : n ≠ K + 1)]; exact hleft
      · by_cases hlast : n = K
        · subst hlast; simp only [a', if_pos rfl]; exact hleft
        · simp only [a', if_neg (by omega : n + 1 ≠ K + 1), a,
            if_pos (show 1 ≤ n + 1 ∧ n + 1 ≤ K by omega), Nat.add_sub_cancel]
          apply div_le_div_of_nonneg_right _ hδ₀.le
          have hne : idx n ≠ idx (n + 1) := by
            intro heq
            have hlt := hval_strict n (n + 1) hn1 (by omega) (by omega)
            simp only [val, if_neg (by omega : n ≠ 0), if_neg (by omega : n + 1 ≠ 0), heq] at hlt
            exact lt_irrefl _ hlt
          have hg := hgap (idx n) (hidx_mem n hn1 hnK) (idx (n + 1)) (hidx_mem (n + 1) (by omega) (by omega)) hne
          have hlt := hval_strict n (n + 1) hn1 (by omega) (by omega)
          simp only [val, if_neg (by omega : n ≠ 0), if_neg (by omega : n + 1 ≠ 0)] at hlt ⊢
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hg
          exact hg
    -- Rewrite ∑ i ∈ T as ∑ n ∈ Icc 1 K
    have hsum_T : ∑ i ∈ T, δ i / (u i) ^ k = ∑ n ∈ Finset.Icc 1 K, δ (idx n) / (val n) ^ k := by
      have h1 : ∑ i ∈ T, δ i / (u i) ^ k = (L.map (fun i => δ i / (u i) ^ k)).sum := by
        have ht : ∑ i ∈ T, δ i / (u i) ^ k = (T.toList.map (fun i => δ i / (u i) ^ k)).sum := by
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
        rw [ht, ← (hL_perm.map _).sum_eq]
      rw [h1, list_map_sum_eq_Icc L (fun i => δ i / (u i) ^ k) (L[0]'hK_pos)]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mem_Icc] at hn
      simp only [val, if_neg (by omega : n ≠ 0), idx, K]
    -- Apply shan_upper_bound to f(x) = 1 / x^k
    have hshan := shan_upper_bound (f := fun x : ℝ => 1 / x ^ k) (S := S)
      (inv_pow_convex (by omega)) inv_pow_anti (fun x hx => by positivity) hsum K a' ha'_pos ha'1
    have hscaled : δ₀ ^ (k - 1) * (∑ i ∈ T, δ i / (u i) ^ k) ≤ shanF (fun x : ℝ => 1 / x ^ k) K a' := by
      rw [hsum_T, Finset.mul_sum]
      unfold shanF
      apply Finset.sum_le_sum
      intro n hn
      rw [Finset.mem_Icc] at hn
      rw [hsum_a' n hn.1 hn.2]
      have hv_pos : 0 < val n := lt_of_lt_of_le hδ₀ (hval_pos n hn.1 hn.2)
      have hterm : δ₀ ^ (k - 1) * (δ (idx n) / (val n) ^ k) =
          (δ (idx n) / δ₀) * (1 / (val n / δ₀) ^ k) := by
        have hk1 : k = (k - 1) + 1 := by omega
        have h1 : val n ^ k = val n ^ (k - 1) * val n := by nth_rw 1 [hk1]; rw [pow_succ]
        have h2 : (val n / δ₀) ^ k = (val n / δ₀) ^ (k - 1) * (val n / δ₀) := by nth_rw 1 [hk1]; rw [pow_succ]
        rw [h1, h2, div_pow]
        field_simp [hδ₀.ne', hv_pos.ne']
      rw [hterm]
      exact mul_le_mul_of_nonneg_right (hδ_le_min n hn.1 hn.2) (by positivity)
    rw [le_div_iff₀ (pow_pos hδ₀ (k - 1))]
    rw [mul_comm]
    exact hscaled.trans hshan

/-- Two-sided Shan bound on `ℝ/ℤ` for `k = 2` and `k = 4`. -/
private lemma circ_spacing_pow_sum {R : ℕ} (x : Fin R → ℝ)
    (hx0 : ∀ r, 0 ≤ x r) (hx1 : ∀ r, x r < 1) (hinj : Function.Injective x)
    (δ : Fin R → ℝ) (hδ_pos : ∀ r, 0 < δ r)
    (hδ_le : ∀ r s, r ≠ s → δ r ≤ circDist (x r - x s))
    (ℓ : Fin R) {k : ℕ} (hk : 2 ≤ k) {S : ℝ}
    (hsum : ∀ M : ℕ, ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ^ k ≤ S) :
    ∑ r ∈ Finset.univ.erase ℓ, δ r / circDist (x r - x ℓ) ^ k ≤ 2 * S / δ ℓ ^ (k - 1) := by
  -- Lift each x r into (x ℓ - 1/2, x ℓ + 1/2] relative to x ℓ
  let d : Fin R → ℝ := fun r =>
    if 1 / 2 < x r - x ℓ then x r - x ℓ - 1
    else if x r - x ℓ ≤ -(1 / 2) then x r - x ℓ + 1
    else x r - x ℓ
  have hd_range : ∀ r, -(1 / 2) < d r ∧ d r ≤ 1 / 2 := by
    intro r
    have hr0 := hx0 r; have hr1 := hx1 r; have hl0 := hx0 ℓ; have hl1 := hx1 ℓ
    simp only [d]; split_ifs <;> constructor <;> linarith
  have hd_abs : ∀ r, |d r| = circDist (x r - x ℓ) := by
    intro r
    have hcd : circDist (d r) = circDist (x r - x ℓ) := by
      simp only [d]; split_ifs
      · apply le_antisymm
        · obtain ⟨n, hn⟩ := exists_int_circDist_eq (x r - x ℓ)
          rw [hn]
          calc circDist (x r - x ℓ - 1) ≤ |(x r - x ℓ - 1) - ((n - 1 : ℤ) : ℝ)| :=
                circDist_le_abs_sub_int _ _
            _ = |x r - x ℓ - (n : ℝ)| := by push_cast; ring_nf
        · obtain ⟨n, hn⟩ := exists_int_circDist_eq (x r - x ℓ - 1)
          rw [hn]
          calc circDist (x r - x ℓ) ≤ |(x r - x ℓ) - ((n + 1 : ℤ) : ℝ)| :=
                circDist_le_abs_sub_int _ _
            _ = |x r - x ℓ - 1 - (n : ℝ)| := by push_cast; ring_nf
      · apply le_antisymm
        · obtain ⟨n, hn⟩ := exists_int_circDist_eq (x r - x ℓ)
          rw [hn]
          calc circDist (x r - x ℓ + 1) ≤ |(x r - x ℓ + 1) - ((n + 1 : ℤ) : ℝ)| :=
                circDist_le_abs_sub_int _ _
            _ = |x r - x ℓ - (n : ℝ)| := by push_cast; ring_nf
        · obtain ⟨n, hn⟩ := exists_int_circDist_eq (x r - x ℓ + 1)
          rw [hn]
          calc circDist (x r - x ℓ) ≤ |(x r - x ℓ) - ((n - 1 : ℤ) : ℝ)| :=
                circDist_le_abs_sub_int _ _
            _ = |x r - x ℓ + 1 - (n : ℝ)| := by push_cast; ring_nf
      · rfl
    rw [← hcd, circDist_eq_abs_of_abs_le_half]
    have ⟨h1, h2⟩ := hd_range r
    rw [abs_le]; constructor <;> linarith
  have hd_ne0 : ∀ r, r ≠ ℓ → d r ≠ 0 := by
    intro r hne h0
    have hpos := circDist_pos_of_unit (hx0 r) (hx1 r) (hx0 ℓ) (hx1 ℓ) (fun h => hne (hinj h))
    rw [← hd_abs r, h0, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  have hd_diff_ge : ∀ r s, r ≠ s → δ r ≤ |d r - d s| := by
    intro r s hne
    have hcd : circDist (x r - x s) ≤ |d r - d s| := by
      -- d r - d s differs from x r - x s by an integer
      have hex : ∃ m : ℤ, d r - d s = (x r - x s) - (m : ℝ) := by
        have hex_d : ∀ i : Fin R, ∃ c : ℤ, d i = x i - x ℓ - (c : ℝ) := by
          intro i; simp only [d]; split_ifs
          · exact ⟨1, by push_cast; ring⟩
          · exact ⟨-1, by push_cast; ring⟩
          · exact ⟨0, by push_cast; ring⟩
        obtain ⟨cr, hcr⟩ := hex_d r
        obtain ⟨cs, hcs⟩ := hex_d s
        refine ⟨cr - cs, ?_⟩
        rw [hcr, hcs]; push_cast; ring
      obtain ⟨m, hm⟩ := hex
      rw [hm]
      exact circDist_le_abs_sub_int (x r - x s) m
    exact le_trans (hδ_le r s hne) hcd
  -- Split univ.erase ℓ into Tpos = {r | 0 < d r} and Tneg = {r | d r < 0}
  let Tpos := (Finset.univ.erase ℓ).filter (fun r => 0 < d r)
  let Tneg := (Finset.univ.erase ℓ).filter (fun r => ¬ (0 < d r))
  have hsplit : ∑ r ∈ Finset.univ.erase ℓ, δ r / circDist (x r - x ℓ) ^ k =
      (∑ r ∈ Tpos, δ r / (d r) ^ k) + (∑ r ∈ Tneg, δ r / (-d r) ^ k) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase ℓ) (fun r => 0 < d r)]
    congr 1
    · apply Finset.sum_congr rfl
      intro r hr; simp only [Finset.mem_filter] at hr
      rw [← hd_abs r, abs_of_pos hr.2]
    · apply Finset.sum_congr rfl
      intro r hr; simp only [Finset.mem_filter, Finset.mem_erase] at hr
      have hlt : d r < 0 := lt_of_le_of_ne (not_lt.mp hr.2) (hd_ne0 r hr.1.1)
      rw [← hd_abs r, abs_of_neg hlt]
  have hpos_bd : ∑ r ∈ Tpos, δ r / (d r) ^ k ≤ S / δ ℓ ^ (k - 1) := by
    apply shan_one_sided Tpos d δ (δ ℓ) (hδ_pos ℓ)
    · intro i hi j hj hne heq
      have h1 := hd_diff_ge i j hne; rw [heq, sub_self, abs_zero] at h1
      linarith [hδ_pos i]
    · intro i hi; simp only [Tpos, Finset.mem_filter, Finset.mem_erase] at hi
      have h1 := hδ_le ℓ i hi.1.1.symm
      rw [← circDist_neg, neg_sub, ← hd_abs i, abs_of_pos hi.2] at h1
      exact h1
    · intro i _; exact hδ_pos i
    · intro i _ j _ hne; exact hd_diff_ge i j hne
    · intro i hi; simp only [Tpos, Finset.mem_filter, Finset.mem_erase] at hi
      have h1 := hδ_le i ℓ hi.1.1
      rw [← hd_abs i, abs_of_pos hi.2] at h1
      exact h1
    · exact hk
    · exact hsum
  have hneg_bd : ∑ r ∈ Tneg, δ r / (-d r) ^ k ≤ S / δ ℓ ^ (k - 1) := by
    apply shan_one_sided Tneg (fun r => -d r) δ (δ ℓ) (hδ_pos ℓ)
    · intro i hi j hj hne heq
      have h1 := hd_diff_ge i j hne
      have h2 : d i = d j := by linarith
      rw [h2, sub_self, abs_zero] at h1
      linarith [hδ_pos i]
    · intro i hi; simp only [Tneg, Finset.mem_filter, Finset.mem_erase] at hi
      have hlt : d i < 0 := lt_of_le_of_ne (not_lt.mp hi.2) (hd_ne0 i hi.1.1)
      have h1 := hδ_le ℓ i hi.1.1.symm
      rw [← circDist_neg, neg_sub, ← hd_abs i, abs_of_neg hlt] at h1
      exact h1
    · intro i _; exact hδ_pos i
    · intro i _ j _ hne
      have h1 := hd_diff_ge i j hne
      rwa [show -d i - -d j = -(d i - d j) by ring, abs_neg]
    · intro i hi; simp only [Tneg, Finset.mem_filter, Finset.mem_erase] at hi
      have hlt : d i < 0 := lt_of_le_of_ne (not_lt.mp hi.2) (hd_ne0 i hi.1.1)
      have h1 := hδ_le i ℓ hi.1.1
      rw [← hd_abs i, abs_of_neg hlt] at h1
      exact h1
    · exact hk
    · exact hsum
  rw [hsplit]
  have : 2 * S / δ ℓ ^ (k - 1) = S / δ ℓ ^ (k - 1) + S / δ ℓ ^ (k - 1) := by ring
  linarith

/-- Elementary bound `∑_{r ≠ ℓ} δ_r / sin^2(π(x_r - x_ℓ)) ≤ (4 / π^2) / δ_ℓ` via
`1 / sin^2(a - t) + 1 / sin^2(a + t) ≥ 2 / sin^2(a)` and disjoint intervals. -/
private lemma inv_sin_sq_sym_ge {a t : ℝ} (ht0 : 0 ≤ t) (ha1 : t < a) (ha2 : a + t < Real.pi) :
    2 / Real.sin a ^ 2 ≤ 1 / Real.sin (a - t) ^ 2 + 1 / Real.sin (a + t) ^ 2 := by
  have h1 : 0 < Real.sin (a - t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h2 : 0 < Real.sin (a + t) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h3 : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hprod : Real.sin (a - t) * Real.sin (a + t) = Real.sin a ^ 2 - Real.sin t ^ 2 := by
    rw [Real.sin_sub, Real.sin_add]
    have hcs1 := Real.sin_sq_add_cos_sq a
    have hcs2 := Real.sin_sq_add_cos_sq t
    nlinarith
  have hle : Real.sin (a - t) * Real.sin (a + t) ≤ Real.sin a ^ 2 := by
    rw [hprod]; linarith [sq_nonneg (Real.sin t)]
  have hamgm : 2 / (Real.sin (a - t) * Real.sin (a + t)) ≤
      1 / Real.sin (a - t) ^ 2 + 1 / Real.sin (a + t) ^ 2 := by
    have hsq : 0 ≤ (Real.sin (a - t) - Real.sin (a + t)) ^ 2 := sq_nonneg _
    rw [div_add_div _ _ (pow_pos h1 2).ne' (pow_pos h2 2).ne',
      div_le_div_iff₀ (mul_pos h1 h2) (mul_pos (pow_pos h1 2) (pow_pos h2 2))]
    nlinarith [mul_pos h1 h2]
  have hstep : 2 / Real.sin a ^ 2 ≤ 2 / (Real.sin (a - t) * Real.sin (a + t)) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos h1 h2) hle
  linarith

/-- Elementary integral bound: for `0 < δ/2 < a` and `a + δ/2 < π`,
`δ / sin^2 a ≤ cot(a - δ/2) - cot(a + δ/2)`. -/
private lemma csc_sq_le_cot_diff {a h : ℝ} (hh : 0 < h) (ha1 : h < a) (ha2 : a + h < Real.pi) :
    2 * h / Real.sin a ^ 2 ≤ Real.cot (a - h) - Real.cot (a + h) := by
  have hderiv : ∀ x ∈ Set.uIcc (a - h) (a + h),
      HasDerivAt (fun u => -Real.cot u) (1 / Real.sin x ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hsin : Real.sin x ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne'
    have hd : HasDerivAt Real.cot (-1 / Real.sin x ^ 2) x := by
      have hdiv := (Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hsin
      have hfun : Real.cos / Real.sin = Real.cot :=
        funext (fun u => (Real.cot_eq_cos_div_sin u).symm)
      rw [hfun] at hdiv
      exact hdiv.congr_deriv (by
        have hcs := Real.sin_sq_add_cos_sq x
        field_simp [hsin]; linarith)
    exact hd.neg.congr_deriv (by ring)
  have hint_cont : ContinuousOn (fun u => 1 / Real.sin u ^ 2) (Set.Icc (a - h) (a + h)) := by
    apply ContinuousOn.div continuousOn_const (Real.continuous_sin.continuousOn.pow 2)
    intro x hx
    exact (pow_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])) 2).ne'
  have hftc : ∫ u in (a - h)..(a + h), (1 / Real.sin u ^ 2) = Real.cot (a - h) - Real.cot (a + h) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hint_cont.intervalIntegrable_of_Icc (by linarith))
    linarith
  rw [← hftc]
  -- Split integral into [a - h, a] and [a, a + h] and fold to [0, h]
  have hcont1 : ContinuousOn (fun t => 1 / Real.sin (a - t) ^ 2) (Set.Icc 0 h) := by
    apply ContinuousOn.div continuousOn_const
      ((Real.continuous_sin.comp (continuous_const.sub continuous_id)).continuousOn.pow 2)
    intro t ht
    change Real.sin (a - t) ^ 2 ≠ 0
    exact (pow_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1, hh])) 2).ne'
  have hcont2 : ContinuousOn (fun t => 1 / Real.sin (a + t) ^ 2) (Set.Icc 0 h) := by
    apply ContinuousOn.div continuousOn_const
      ((Real.continuous_sin.comp (continuous_const.add continuous_id)).continuousOn.pow 2)
    intro t ht
    change Real.sin (a + t) ^ 2 ≠ 0
    exact (pow_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1, hh]) (by linarith [ht.2])) 2).ne'
  have hsplit : ∫ u in (a - h)..(a + h), (1 / Real.sin u ^ 2) =
      (∫ u in (a - h)..a, (1 / Real.sin u ^ 2)) + (∫ u in a..(a + h), (1 / Real.sin u ^ 2)) := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hint_cont.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith))
      ((hint_cont.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith))
  have hsub1 : ∫ u in (a - h)..a, (1 / Real.sin u ^ 2) = ∫ t in (0 : ℝ)..h, (1 / Real.sin (a - t) ^ 2) := by
    have := intervalIntegral.integral_comp_sub_left (fun u => 1 / Real.sin u ^ 2) a (a := 0) (b := h)
    simpa [sub_zero] using this.symm
  have hsub2 : ∫ u in a..(a + h), (1 / Real.sin u ^ 2) = ∫ t in (0 : ℝ)..h, (1 / Real.sin (a + t) ^ 2) := by
    have := intervalIntegral.integral_comp_add_left (fun u => 1 / Real.sin u ^ 2) a (a := 0) (b := h)
    simpa [add_zero] using this.symm
  rw [hsplit, hsub1, hsub2, ← intervalIntegral.integral_add
    (hcont1.intervalIntegrable_of_Icc hh.le) (hcont2.intervalIntegrable_of_Icc hh.le)]
  have hconst : 2 * h / Real.sin a ^ 2 = ∫ _t in (0 : ℝ)..h, (2 / Real.sin a ^ 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hconst]
  apply intervalIntegral.integral_mono_on hh.le
    intervalIntegrable_const
    ((hcont1.add hcont2).intervalIntegrable_of_Icc hh.le)
  intro t ht
  exact inv_sin_sq_sym_ge ht.1 (by linarith [ht.2]) (by linarith [ht.2])

/-- Circle diagonal sum bound: `∑_{r ≠ ℓ} δ_r / sin^2(π(x_r - x_ℓ)) ≤ (4 / π^2) / δ_ℓ`. -/
private lemma circ_csc_sq_sum {R : ℕ} (x : Fin R → ℝ)
    (hx0 : ∀ r, 0 ≤ x r) (hx1 : ∀ r, x r < 1) (hinj : Function.Injective x)
    (δ : Fin R → ℝ) (hδ_pos : ∀ r, 0 < δ r)
    (hδ_le : ∀ r s, r ≠ s → δ r ≤ circDist (x r - x s))
    (ℓ : Fin R) :
    ∑ r ∈ Finset.univ.erase ℓ, δ r / Real.sin (Real.pi * (x r - x ℓ)) ^ 2 ≤
      4 / (Real.pi ^ 2 * δ ℓ) := by
  -- Map each r ≠ ℓ to u r ∈ (0, 1) representing (x r - x ℓ) mod 1
  let u : Fin R → ℝ := fun r => Int.fract (x r - x ℓ)
  have hu_pos : ∀ r, r ≠ ℓ → 0 < u r ∧ u r < 1 := by
    intro r hne
    have hlt := Int.fract_lt_one (x r - x ℓ)
    have hnn := Int.fract_nonneg (x r - x ℓ)
    refine ⟨lt_of_le_of_ne hnn ?_, hlt⟩
    intro h0
    have hcd : circDist (x r - x ℓ) = 0 := by
      simp only [u] at h0
      unfold circDist; rw [← h0]; norm_num
    have hp := circDist_pos_of_unit (hx0 r) (hx1 r) (hx0 ℓ) (hx1 ℓ) (fun h => hne (hinj h))
    linarith
  have hu_sin : ∀ r, Real.sin (Real.pi * (x r - x ℓ)) ^ 2 = Real.sin (Real.pi * u r) ^ 2 := by
    intro r
    have h1 : Real.pi * (x r - x ℓ) = Real.pi * u r + (⌊x r - x ℓ⌋ : ℤ) * Real.pi := by
      simp only [u, Int.fract]; ring
    rw [h1, Real.sin_add_int_mul_pi, mul_pow]
    have hpm : ((-1 : ℝ) ^ (⌊x r - x ℓ⌋ : ℤ)) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    rw [hpm, one_mul]
  -- Check spacing of u r: δ r <= u r, δ r <= 1 - u r, δ ℓ <= u r, δ ℓ <= 1 - u r, and
  -- for r ≠ s (both ≠ ℓ), (δ r + δ s)/2 <= |u r - u s|.
  have hu_ends : ∀ r, r ≠ ℓ →
      δ ℓ / 2 ≤ u r - δ r / 2 ∧ u r + δ r / 2 ≤ 1 - δ ℓ / 2 := by
    intro r hne
    have h1 : δ r ≤ circDist (x r - x ℓ) := hδ_le r ℓ hne
    have h2 : δ ℓ ≤ circDist (x r - x ℓ) := by
      rw [← circDist_neg, neg_sub]; exact hδ_le ℓ r hne.symm
    have h3 : circDist (x r - x ℓ) ≤ u r := min_le_left _ _
    have h4 : circDist (x r - x ℓ) ≤ 1 - u r := min_le_right _ _
    constructor <;> linarith
  have hu_sep : ∀ r s, r ≠ ℓ → s ≠ ℓ → r ≠ s → (δ r + δ s) / 2 ≤ |u r - u s| := by
    intro r s _ _ hne
    have h1 : δ r ≤ circDist (x r - x s) := hδ_le r s hne
    have h2 : δ s ≤ circDist (x r - x s) := by
      rw [← circDist_neg, neg_sub]; exact hδ_le s r hne.symm
    have h3 : circDist (x r - x s) ≤ |u r - u s| := by
      have hex : u r - u s = (x r - x s) - ((⌊x r - x ℓ⌋ - ⌊x s - x ℓ⌋ : ℤ) : ℝ) := by
        simp only [u, Int.fract]; push_cast; ring
      rw [hex]
      exact circDist_le_abs_sub_int (x r - x s) _
    linarith
  -- Sort univ.erase ℓ by u r
  set T := Finset.univ.erase ℓ
  set L : List (Fin R) := T.toList.mergeSort (fun r s => decide (u r ≤ u s))
  have hL_perm : L.Perm T.toList := List.mergeSort_perm _ _
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr T.nodup_toList
  have hL_mem : ∀ r, r ∈ L ↔ r ≠ ℓ := by
    intro r; rw [hL_perm.mem_iff, Finset.mem_toList, Finset.mem_erase]; simp
  have hL_sorted : L.Pairwise (fun r s => u r + δ r / 2 ≤ u s - δ s / 2) := by
    have hpw : L.Pairwise (fun r s => decide (u r ≤ u s) = true) :=
      List.pairwise_mergeSort (le := fun r s => decide (u r ≤ u s))
        (by intro a b c hab hbc; simp only [decide_eq_true_eq] at *; exact le_trans hab hbc)
        (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) _
    have hcomb := hpw.and hL_nodup
    refine hcomb.imp_of_mem ?_
    intro r s hr hs ⟨hle, hne⟩
    simp only [decide_eq_true_eq] at hle
    have hsep := hu_sep r s ((hL_mem r).mp hr) ((hL_mem s).mp hs) hne
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hsep
    linarith
  -- Bound each term by (1/π) * (cot(π*(u r - δ r/2)) - cot(π*(u r + δ r/2)))
  have hterm_le : ∀ r ∈ L,
      Real.pi * (δ r / Real.sin (Real.pi * u r) ^ 2) ≤
        Real.cot (Real.pi * (u r - δ r / 2)) - Real.cot (Real.pi * (u r + δ r / 2)) := by
    intro r hr
    have hne := (hL_mem r).mp hr
    have ⟨he1, he2⟩ := hu_ends r hne
    have hsub := csc_sq_le_cot_diff (a := Real.pi * u r) (h := Real.pi * (δ r / 2))
      (mul_pos Real.pi_pos (half_pos (hδ_pos r)))
      (by nlinarith [Real.pi_pos, hδ_pos ℓ])
      (by nlinarith [Real.pi_pos, hδ_pos ℓ])
    have heq1 : Real.pi * u r - Real.pi * (δ r / 2) = Real.pi * (u r - δ r / 2) := by ring
    have heq2 : Real.pi * u r + Real.pi * (δ r / 2) = Real.pi * (u r + δ r / 2) := by ring
    have heq3 : 2 * (Real.pi * (δ r / 2)) / Real.sin (Real.pi * u r) ^ 2 =
        Real.pi * (δ r / Real.sin (Real.pi * u r) ^ 2) := by ring
    rwa [heq1, heq2, heq3] at hsub
  -- Monotonicity of cot on (0, π): a <= b => cot b <= cot a
  have hcot_anti : ∀ a b : ℝ, 0 < a → a ≤ b → b < Real.pi → Real.cot b ≤ Real.cot a := by
    intro a b ha hab hb
    have hsin_a : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (lt_of_le_of_lt hab hb)
    have hsin_b : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le ha hab) hb
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_le_div_iff₀ hsin_b hsin_a]
    have hsin_sub : 0 ≤ Real.sin (b - a) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_sub] at hsin_sub
    linarith
  -- Handle empty T separately (sum = 0 <= RHS), so when T is nonempty we have δ ℓ <= 1/2
  by_cases hT : T = ∅
  · rw [hT, Finset.sum_empty]
    exact div_nonneg (by norm_num) (mul_nonneg (sq_nonneg Real.pi) (hδ_pos ℓ).le)
  · obtain ⟨r0, hr0⟩ := Finset.nonempty_iff_ne_empty.mpr hT
    have hr0_ne : r0 ≠ ℓ := (Finset.mem_erase.mp hr0).1
    have hδ_half : δ ℓ ≤ 1 / 2 :=
      le_trans (hδ_le ℓ r0 hr0_ne.symm) (circDist_le_half _)
    -- Telescoping bound on a sorted list of intervals in [lo, 1 - δ ℓ / 2]
    have hlist_bd : ∀ (M : List (Fin R)) (lo : ℝ),
        δ ℓ / 2 ≤ lo → lo ≤ 1 - δ ℓ / 2 →
        (∀ r ∈ M, lo ≤ u r - δ r / 2 ∧ u r + δ r / 2 ≤ 1 - δ ℓ / 2) →
        M.Pairwise (fun r s => u r + δ r / 2 ≤ u s - δ s / 2) →
        (M.map (fun r => Real.cot (Real.pi * (u r - δ r / 2)) -
          Real.cot (Real.pi * (u r + δ r / 2)))).sum ≤
        Real.cot (Real.pi * lo) - Real.cot (Real.pi * (1 - δ ℓ / 2)) := by
      intro M
      induction M with
      | nil =>
        intro lo hlo1 hlo2 _ _
        simp only [List.map_nil, List.sum_nil]
        have hle := hcot_anti (Real.pi * lo) (Real.pi * (1 - δ ℓ / 2))
          (mul_pos Real.pi_pos (by linarith [hδ_pos ℓ]))
          (mul_le_mul_of_nonneg_left hlo2 Real.pi_pos.le)
          (by nlinarith [Real.pi_pos, hδ_pos ℓ])
        linarith
      | cons r M' ih =>
        intro lo hlo1 hlo2 hmem hpw
        simp only [List.map_cons, List.sum_cons]
        rw [List.pairwise_cons] at hpw
        have hr_mem := hmem r List.mem_cons_self
        have hlo_r : Real.cot (Real.pi * (u r - δ r / 2)) ≤ Real.cot (Real.pi * lo) :=
          hcot_anti (Real.pi * lo) (Real.pi * (u r - δ r / 2))
            (mul_pos Real.pi_pos (by linarith [hδ_pos ℓ]))
            (mul_le_mul_of_nonneg_left hr_mem.1 Real.pi_pos.le)
            (by nlinarith [Real.pi_pos, hδ_pos ℓ, hδ_pos r, hr_mem.2])
        have htail := ih (u r + δ r / 2)
          (by linarith [hδ_pos r, hr_mem.1]) hr_mem.2
          (fun s hs => ⟨hpw.1 s hs, (hmem s (List.mem_cons_of_mem _ hs)).2⟩)
          hpw.2
        linarith
    have hL_bd := hlist_bd L (δ ℓ / 2) le_rfl (by linarith)
      (fun r hr => hu_ends r ((hL_mem r).mp hr)) hL_sorted
    have hsum_pi : Real.pi * ∑ r ∈ T, δ r / Real.sin (Real.pi * (x r - x ℓ)) ^ 2 ≤
        Real.cot (Real.pi * (δ ℓ / 2)) - Real.cot (Real.pi * (1 - δ ℓ / 2)) := by
      calc Real.pi * ∑ r ∈ T, δ r / Real.sin (Real.pi * (x r - x ℓ)) ^ 2
          = ∑ r ∈ T, Real.pi * (δ r / Real.sin (Real.pi * u r) ^ 2) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; rw [hu_sin]
        _ = (L.map (fun r => Real.pi * (δ r / Real.sin (Real.pi * u r) ^ 2))).sum := by
            have ht : ∑ r ∈ T, Real.pi * (δ r / Real.sin (Real.pi * u r) ^ 2) =
                (T.toList.map (fun r => Real.pi * (δ r / Real.sin (Real.pi * u r) ^ 2))).sum := by
              rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
            rw [ht, ← (hL_perm.map _).sum_eq]
        _ ≤ (L.map (fun r => Real.cot (Real.pi * (u r - δ r / 2)) -
              Real.cot (Real.pi * (u r + δ r / 2)))).sum := by
            clear hL_bd hlist_bd
            revert hterm_le
            induction L with
            | nil => intro _; simp
            | cons a tl ih =>
              intro hterm_le
              simp only [List.map_cons, List.sum_cons]
              exact add_le_add (hterm_le a List.mem_cons_self)
                (ih (fun r hr => hterm_le r (List.mem_cons_of_mem _ hr)))
        _ ≤ Real.cot (Real.pi * (δ ℓ / 2)) - Real.cot (Real.pi * (1 - δ ℓ / 2)) := hL_bd
    -- cot(π * (1 - δ ℓ / 2)) = -cot(π * δ ℓ / 2), and cot(y) <= 1/y for y ∈ (0, π/2]
    have hcot_sym : Real.cot (Real.pi * (1 - δ ℓ / 2)) = -Real.cot (Real.pi * (δ ℓ / 2)) := by
      rw [show Real.pi * (1 - δ ℓ / 2) = Real.pi - Real.pi * (δ ℓ / 2) by ring,
        Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub]
      ring
    have hcot_ub : Real.cot (Real.pi * (δ ℓ / 2)) ≤ 1 / (Real.pi * (δ ℓ / 2)) := by
      set y := Real.pi * (δ ℓ / 2)
      have hy0 : 0 < y := mul_pos Real.pi_pos (half_pos (hδ_pos ℓ))
      have hy1 : y ≤ Real.pi / 2 := by simp only [y]; nlinarith [Real.pi_pos, hδ_half]
      have hsin_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith [Real.pi_pos])
      rw [Real.cot_eq_cos_div_sin, div_le_div_iff₀ hsin_pos hy0, one_mul]
      -- y * cos y <= sin y on [0, π/2]
      have h4 : MonotoneOn (fun t => Real.sin t - t * Real.cos t) (Set.Icc 0 (Real.pi / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
        · fun_prop
        · intro t _; exact ((Real.hasDerivAt_sin t).sub
            ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hd4 : HasDerivAt (fun v => Real.sin v - v * Real.cos v) (t * Real.sin t) t := by
            exact ((Real.hasDerivAt_sin t).sub
              ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).congr_deriv (by simp only [id_eq]; ring)
          rw [hd4.deriv]
          exact mul_nonneg ht.1.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le
            (by linarith [Real.pi_pos, ht.2]))
      have := h4 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hy0.le, hy1⟩ hy0.le
      simp at this
      linarith
    have hfin : Real.pi * ∑ r ∈ T, δ r / Real.sin (Real.pi * (x r - x ℓ)) ^ 2 ≤
        4 / (Real.pi * δ ℓ) := by
      rw [hcot_sym] at hsum_pi
      have : 2 * (1 / (Real.pi * (δ ℓ / 2))) = 4 / (Real.pi * δ ℓ) := by
        field_simp [Real.pi_pos.ne', (hδ_pos ℓ).ne']; ring
      linarith
    have hpi_pos := Real.pi_pos
    rw [le_div_iff₀ (mul_pos (pow_pos hpi_pos 2) (hδ_pos ℓ))]
    have h2 := (le_div_iff₀ (mul_pos hpi_pos (hδ_pos ℓ))).mp hfin
    nlinarith

/- ### Part 2C: Preissmann quadratic bootstrap and Hermitian spectral bound -/

private lemma sum_erase_swap {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (f : α → α → M) :
    ∑ a : α, ∑ b ∈ Finset.univ.erase a, f a b =
    ∑ b : α, ∑ a ∈ Finset.univ.erase b, f a b := by
  have ha : ∀ a : α, ∑ b ∈ Finset.univ.erase a, f a b =
      ∑ b : α, if b ≠ a then f a b else 0 := by
    intro a
    rw [show Finset.univ.erase a = Finset.univ.filter (fun b => b ≠ a) by ext b; simp,
      Finset.sum_filter]
  have hb : ∀ b : α, ∑ a ∈ Finset.univ.erase b, f a b =
      ∑ a : α, if a ≠ b then f a b else 0 := by
    intro b
    rw [show Finset.univ.erase b = Finset.univ.filter (fun a => a ≠ b) by ext a; simp,
      Finset.sum_filter]
  simp_rw [ha, hb]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  by_cases h : a = b
  · subst h; simp
  · rw [if_pos (Ne.symm h), if_pos h]

private lemma sum_erase_erase_cycle {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (g : α → α → α → M) :
    ∑ a : α, ∑ b ∈ Finset.univ.erase a, ∑ c ∈ (Finset.univ.erase a).erase b, g a b c =
    ∑ b : α, ∑ c ∈ Finset.univ.erase b, ∑ a ∈ (Finset.univ.erase b).erase c, g a b c := by
  have hl : ∀ a : α,
      ∑ b ∈ Finset.univ.erase a, ∑ c ∈ (Finset.univ.erase a).erase b, g a b c =
      ∑ b : α, ∑ c : α, if b ≠ a ∧ c ≠ a ∧ c ≠ b then g a b c else 0 := by
    intro a
    have h2 : ∀ b : α, ∑ c ∈ (Finset.univ.erase a).erase b, g a b c =
        ∑ c : α, if c ≠ a ∧ c ≠ b then g a b c else 0 := by
      intro b
      rw [show (Finset.univ.erase a).erase b = Finset.univ.filter (fun c => c ≠ a ∧ c ≠ b) by
        ext c; simp [and_comm], Finset.sum_filter]
    simp_rw [h2]
    rw [show Finset.univ.erase a = Finset.univ.filter (fun b => b ≠ a) by ext b; simp,
      Finset.sum_filter]
    apply Finset.sum_congr rfl; intro b _
    by_cases hba : b ≠ a <;> simp [hba]
  have hr : ∀ b : α,
      ∑ c ∈ Finset.univ.erase b, ∑ a ∈ (Finset.univ.erase b).erase c, g a b c =
      ∑ c : α, ∑ a : α, if c ≠ b ∧ a ≠ b ∧ a ≠ c then g a b c else 0 := by
    intro b
    have h2 : ∀ c : α, ∑ a ∈ (Finset.univ.erase b).erase c, g a b c =
        ∑ a : α, if a ≠ b ∧ a ≠ c then g a b c else 0 := by
      intro c
      rw [show (Finset.univ.erase b).erase c = Finset.univ.filter (fun a => a ≠ b ∧ a ≠ c) by
        ext a; simp [and_comm], Finset.sum_filter]
    simp_rw [h2]
    rw [show Finset.univ.erase b = Finset.univ.filter (fun c => c ≠ b) by ext c; simp,
      Finset.sum_filter]
    apply Finset.sum_congr rfl; intro c _
    by_cases hcb : c ≠ b <;> simp [hcb]
  simp_rw [hl, hr]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro a _
  by_cases h : b ≠ a ∧ c ≠ a ∧ c ≠ b
  · rw [if_pos h, if_pos ⟨h.2.2, h.1.symm, h.2.1.symm⟩]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2.1.symm, h'.2.2.symm, h'.1⟩)]

/-- Preissmann's quadratic bootstrap on `ℝ/ℤ` using the 1-line triangle inequality
`d(m, n)^2 ≤ 2 d(k, m)^2 + 2 d(k, n)^2`, giving constant `135/100 * π^2`. -/
private lemma preissmann_circ_bootstrap {R : ℕ} (x : Fin R → ℝ)
    (hx0 : ∀ r, 0 ≤ x r) (hx1 : ∀ r, x r < 1) (hinj : Function.Injective x)
    (δ : Fin R → ℝ) (hδ_pos : ∀ r, 0 < δ r)
    (hδ_le : ∀ r s, r ≠ s → δ r ≤ circDist (x r - x s))
    (t : Fin R → ℝ) (ht : ∀ r, 0 ≤ t r) :
    ∑ m : Fin R, ∑ n ∈ Finset.univ.erase m,
      δ m ^ (3 / 2 : ℝ) * δ n ^ (1 / 2 : ℝ) * t m * t n / circDist (x m - x n) ^ 2 ≤
    (135 / 100 : ℝ) * Real.pi ^ 2 * ∑ n : Fin R, t n ^ 2 := by
  set U := ∑ m : Fin R, ∑ n ∈ Finset.univ.erase m,
      δ m ^ (3 / 2 : ℝ) * δ n ^ (1 / 2 : ℝ) * t m * t n / circDist (x m - x n) ^ 2
  set V := ∑ n : Fin R, t n ^ 2
  have hU_nn : 0 ≤ U := by
    apply Finset.sum_nonneg; intro m _; apply Finset.sum_nonneg; intro n _
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg (hδ_pos m).le _)
      (rpow_nonneg (hδ_pos n).le _)) (ht m)) (ht n)) (sq_nonneg _)
  have hV_nn : 0 ≤ V := Finset.sum_nonneg (fun n _ => sq_nonneg _)
  -- Rewrite U as ∑ n, t n * B n
  let B : Fin R → ℝ := fun n => ∑ m ∈ Finset.univ.erase n,
      δ m ^ (3 / 2 : ℝ) * δ n ^ (1 / 2 : ℝ) * t m / circDist (x m - x n) ^ 2
  have hU_eq : U = ∑ n : Fin R, t n * B n := by
    have hswap : U = ∑ n : Fin R, ∑ m ∈ Finset.univ.erase n,
        δ m ^ (3 / 2 : ℝ) * δ n ^ (1 / 2 : ℝ) * t m * t n / circDist (x m - x n) ^ 2 := by
      simp only [U]
      exact sum_erase_swap _
    rw [hswap]
    apply Finset.sum_congr rfl; intro n _
    simp only [B, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _; ring
  -- Cauchy-Schwarz: U^2 <= V * ∑ n, (B n)^2
  have hCS : U ^ 2 ≤ V * ∑ n : Fin R, (B n) ^ 2 := by
    rw [hU_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ t B
  -- Expand ∑ n, (B n)^2 = S_diag + T_off
  let fB : Fin R → Fin R → ℝ := fun n m =>
    δ m ^ (3 / 2 : ℝ) * δ n ^ (1 / 2 : ℝ) * t m / circDist (x m - x n) ^ 2
  have hB_sq : ∑ n : Fin R, (B n) ^ 2 =
      (∑ n : Fin R, ∑ m ∈ Finset.univ.erase n, (fB n m) ^ 2) +
      (∑ n : Fin R, ∑ ℓ ∈ Finset.univ.erase n, ∑ m ∈ (Finset.univ.erase n).erase ℓ, fB n ℓ * fB n m) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n _
    rw [sq, Finset.sum_mul]
    have hinner : ∀ ℓ ∈ Finset.univ.erase n,
        fB n ℓ * ∑ m ∈ Finset.univ.erase n, fB n m =
          (fB n ℓ) ^ 2 + ∑ m ∈ (Finset.univ.erase n).erase ℓ, fB n ℓ * fB n m := by
      intro ℓ hℓ
      rw [← Finset.add_sum_erase _ _ hℓ, mul_add, sq, Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  -- Bound diagonal S_diag <= (π^4 / 45) * V using Shan's lemma with k = 4
  have hS_diag : ∑ n : Fin R, ∑ m ∈ Finset.univ.erase n, (fB n m) ^ 2 ≤
      (Real.pi ^ 4 / 45) * V := by
    -- Swap n and m
    have hswap : ∑ n : Fin R, ∑ m ∈ Finset.univ.erase n, (fB n m) ^ 2 =
        ∑ m : Fin R, δ m ^ 3 * t m ^ 2 *
          ∑ n ∈ Finset.univ.erase m, δ n / circDist (x n - x m) ^ 4 := by
      rw [sum_erase_swap]
      apply Finset.sum_congr rfl; intro m _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _
      simp only [fB]
      have hpow1 : (δ m ^ (3 / 2 : ℝ)) ^ 2 = δ m ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hδ_pos m).le]; norm_num
      have hpow2 : (δ n ^ (1 / 2 : ℝ)) ^ 2 = δ n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hδ_pos n).le]; norm_num
      have hsym : circDist (x m - x n) = circDist (x n - x m) := by
        rw [← circDist_neg, neg_sub]
      rw [hsym, div_pow, mul_pow, mul_pow, hpow1, hpow2]
      ring
    rw [hswap, Finset.mul_sum]
    apply Finset.sum_le_sum; intro m _
    have h4 := circ_spacing_pow_sum x hx0 hx1 hinj δ hδ_pos hδ_le m (k := 4) (by omega)
      sum_inv_pow4_le_zeta_four
    have hcoef : 0 ≤ δ m ^ 3 * t m ^ 2 := mul_nonneg (pow_nonneg (hδ_pos m).le 3) (sq_nonneg _)
    calc δ m ^ 3 * t m ^ 2 * ∑ n ∈ Finset.univ.erase m, δ n / circDist (x n - x m) ^ 4
        ≤ δ m ^ 3 * t m ^ 2 * (2 * (Real.pi ^ 4 / 90) / δ m ^ (4 - 1)) :=
          mul_le_mul_of_nonneg_left h4 hcoef
      _ = Real.pi ^ 4 / 45 * t m ^ 2 := by
          simp only [Nat.reduceSub]
          field_simp [(hδ_pos m).ne']
          ring
  -- Bound off-diagonal T_off <= (4 * π^2 / 3) * U using triangle inequality + Shan k = 2
  have hT_off : ∑ n : Fin R, ∑ ℓ ∈ Finset.univ.erase n,
      ∑ m ∈ (Finset.univ.erase n).erase ℓ, fB n ℓ * fB n m ≤ (4 * Real.pi ^ 2 / 3) * U := by
    -- Rearrange triple sum over distinct (ℓ, m, n)
    have hrearr :
        ∑ n : Fin R, ∑ ℓ ∈ Finset.univ.erase n, ∑ m ∈ (Finset.univ.erase n).erase ℓ, fB n ℓ * fB n m =
        ∑ ℓ : Fin R, ∑ m ∈ Finset.univ.erase ℓ,
          δ ℓ ^ (3 / 2 : ℝ) * δ m ^ (3 / 2 : ℝ) * t ℓ * t m *
            ∑ n ∈ (Finset.univ.erase ℓ).erase m,
              δ n / (circDist (x ℓ - x n) ^ 2 * circDist (x m - x n) ^ 2) := by
      rw [sum_erase_erase_cycle]
      apply Finset.sum_congr rfl; intro ℓ _
      apply Finset.sum_congr rfl; intro m _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _
      simp only [fB]
      have hsq : δ n ^ (1 / 2 : ℝ) * δ n ^ (1 / 2 : ℝ) = δ n := by
        rw [← Real.rpow_add (hδ_pos n)]; norm_num
      have hmul : (δ ℓ ^ (3 / 2 : ℝ) * δ n ^ (1 / 2 : ℝ) * t ℓ / circDist (x ℓ - x n) ^ 2) *
          (δ m ^ (3 / 2 : ℝ) * δ n ^ (1 / 2 : ℝ) * t m / circDist (x m - x n) ^ 2) =
          δ ℓ ^ (3 / 2 : ℝ) * δ m ^ (3 / 2 : ℝ) * t ℓ * t m *
            ((δ n ^ (1 / 2 : ℝ) * δ n ^ (1 / 2 : ℝ)) /
              (circDist (x ℓ - x n) ^ 2 * circDist (x m - x n) ^ 2)) := by ring
      rw [hmul, hsq]
    rw [hrearr]
    -- Bound inner sum over n != ℓ, m by (2 * π^2 / 3) * (1/δ ℓ + 1/δ m) / d(ℓ, m)^2
    have hinner_bd : ∀ ℓ : Fin R, ∀ m ∈ Finset.univ.erase ℓ,
        ∑ n ∈ (Finset.univ.erase ℓ).erase m,
          δ n / (circDist (x ℓ - x n) ^ 2 * circDist (x m - x n) ^ 2) ≤
        (2 * Real.pi ^ 2 / 3) * (1 / δ ℓ + 1 / δ m) / circDist (x ℓ - x m) ^ 2 := by
      intro ℓ m hm
      have hml : m ≠ ℓ := (Finset.mem_erase.mp hm).1
      have hdlm_pos : 0 < circDist (x ℓ - x m) :=
        circDist_pos_of_unit (hx0 ℓ) (hx1 ℓ) (hx0 m) (hx1 m) (fun h => hml (hinj h).symm)
      have hpt : ∀ n ∈ (Finset.univ.erase ℓ).erase m,
          δ n / (circDist (x ℓ - x n) ^ 2 * circDist (x m - x n) ^ 2) ≤
          (2 / circDist (x ℓ - x m) ^ 2) *
            (δ n / circDist (x n - x ℓ) ^ 2 + δ n / circDist (x n - x m) ^ 2) := by
        intro n hn
        have hnm : n ≠ m := (Finset.mem_erase.mp hn).1
        have hnl : n ≠ ℓ := (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
        have ha_pos : 0 < circDist (x n - x ℓ) :=
          circDist_pos_of_unit (hx0 n) (hx1 n) (hx0 ℓ) (hx1 ℓ) (fun h => hnl (hinj h))
        have hb_pos : 0 < circDist (x n - x m) :=
          circDist_pos_of_unit (hx0 n) (hx1 n) (hx0 m) (hx1 m) (fun h => hnm (hinj h))
        have hsym1 : circDist (x ℓ - x n) = circDist (x n - x ℓ) := by rw [← circDist_neg, neg_sub]
        have hsym2 : circDist (x m - x n) = circDist (x n - x m) := by rw [← circDist_neg, neg_sub]
        rw [hsym1, hsym2]
        have htri : circDist (x ℓ - x m) ≤ circDist (x n - x ℓ) + circDist (x n - x m) := by
          have h1 := circDist_sub_triangle (x ℓ) (x n) (x m)
          rwa [hsym1, show circDist (x n - x m) = circDist (x n - x m) from rfl] at h1
        have hsq_tri : circDist (x ℓ - x m) ^ 2 ≤
            2 * circDist (x n - x ℓ) ^ 2 + 2 * circDist (x n - x m) ^ 2 := by
          nlinarith [sq_nonneg (circDist (x n - x ℓ) - circDist (x n - x m)),
            circDist_nonneg (x ℓ - x m)]
        have hden1 : 0 < circDist (x n - x ℓ) ^ 2 := pow_pos ha_pos 2
        have hden2 : 0 < circDist (x n - x m) ^ 2 := pow_pos hb_pos 2
        have hden3 : 0 < circDist (x ℓ - x m) ^ 2 := pow_pos hdlm_pos 2
        rw [mul_add, div_mul_div_comm, div_mul_div_comm,
          div_add_div _ _ (mul_pos hden3 hden1).ne' (mul_pos hden3 hden2).ne',
          div_le_div_iff₀ (mul_pos hden1 hden2) (mul_pos (mul_pos hden3 hden1) (mul_pos hden3 hden2))]
        have hmul := mul_le_mul_of_nonneg_right hsq_tri
          (mul_pos (mul_pos (hδ_pos n) (mul_pos hden1 hden2)) hden3).le
        linarith
      calc ∑ n ∈ (Finset.univ.erase ℓ).erase m,
            δ n / (circDist (x ℓ - x n) ^ 2 * circDist (x m - x n) ^ 2)
          ≤ ∑ n ∈ (Finset.univ.erase ℓ).erase m,
              (2 / circDist (x ℓ - x m) ^ 2) *
                (δ n / circDist (x n - x ℓ) ^ 2 + δ n / circDist (x n - x m) ^ 2) :=
            Finset.sum_le_sum hpt
        _ = (2 / circDist (x ℓ - x m) ^ 2) *
              ((∑ n ∈ (Finset.univ.erase ℓ).erase m, δ n / circDist (x n - x ℓ) ^ 2) +
               (∑ n ∈ (Finset.univ.erase ℓ).erase m, δ n / circDist (x n - x m) ^ 2)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ (2 / circDist (x ℓ - x m) ^ 2) *
              ((∑ n ∈ Finset.univ.erase ℓ, δ n / circDist (x n - x ℓ) ^ 2) +
               (∑ n ∈ Finset.univ.erase m, δ n / circDist (x n - x m) ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply add_le_add
            · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              intro n _ _; exact div_nonneg (hδ_pos n).le (sq_nonneg _)
            · apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro n hn; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hn).1, Finset.mem_univ n⟩
              · intro n _ _; exact div_nonneg (hδ_pos n).le (sq_nonneg _)
        _ ≤ (2 / circDist (x ℓ - x m) ^ 2) *
              (2 * (Real.pi ^ 2 / 6) / δ ℓ ^ (2 - 1) + 2 * (Real.pi ^ 2 / 6) / δ m ^ (2 - 1)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact add_le_add
              (circ_spacing_pow_sum x hx0 hx1 hinj δ hδ_pos hδ_le ℓ (k := 2) le_rfl sum_inv_sq_le_zeta_two)
              (circ_spacing_pow_sum x hx0 hx1 hinj δ hδ_pos hδ_le m (k := 2) le_rfl sum_inv_sq_le_zeta_two)
        _ = (2 * Real.pi ^ 2 / 3) * (1 / δ ℓ + 1 / δ m) / circDist (x ℓ - x m) ^ 2 := by
            simp only [Nat.reduceSub, pow_one]; ring
    have hstep1 :
        ∑ ℓ : Fin R, ∑ m ∈ Finset.univ.erase ℓ,
          δ ℓ ^ (3 / 2 : ℝ) * δ m ^ (3 / 2 : ℝ) * t ℓ * t m *
            ∑ n ∈ (Finset.univ.erase ℓ).erase m,
              δ n / (circDist (x ℓ - x n) ^ 2 * circDist (x m - x n) ^ 2) ≤
        (2 * Real.pi ^ 2 / 3) *
          ∑ ℓ : Fin R, ∑ m ∈ Finset.univ.erase ℓ,
            (δ ℓ ^ (3 / 2 : ℝ) * δ m ^ (1 / 2 : ℝ) + δ m ^ (3 / 2 : ℝ) * δ ℓ ^ (1 / 2 : ℝ)) *
              t ℓ * t m / circDist (x ℓ - x m) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro ℓ _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro m hm
      have hcoef : 0 ≤ δ ℓ ^ (3 / 2 : ℝ) * δ m ^ (3 / 2 : ℝ) * t ℓ * t m :=
        mul_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg (hδ_pos ℓ).le _)
          (rpow_nonneg (hδ_pos m).le _)) (ht ℓ)) (ht m)
      have h1 := mul_le_mul_of_nonneg_left (hinner_bd ℓ m hm) hcoef
      have hpow_l : δ ℓ ^ (3 / 2 : ℝ) * (1 / δ ℓ) = δ ℓ ^ (1 / 2 : ℝ) := by
        rw [mul_one_div, ← Real.rpow_sub_one (hδ_pos ℓ).ne']; norm_num
      have hpow_m : δ m ^ (3 / 2 : ℝ) * (1 / δ m) = δ m ^ (1 / 2 : ℝ) := by
        rw [mul_one_div, ← Real.rpow_sub_one (hδ_pos m).ne']; norm_num
      calc _ ≤ _ := h1
        _ = (2 * Real.pi ^ 2 / 3) *
              ((δ ℓ ^ (3 / 2 : ℝ) * (1 / δ ℓ) * δ m ^ (3 / 2 : ℝ) +
                δ ℓ ^ (3 / 2 : ℝ) * (δ m ^ (3 / 2 : ℝ) * (1 / δ m))) *
                t ℓ * t m / circDist (x ℓ - x m) ^ 2) := by ring
        _ = (2 * Real.pi ^ 2 / 3) *
              ((δ ℓ ^ (3 / 2 : ℝ) * δ m ^ (1 / 2 : ℝ) + δ m ^ (3 / 2 : ℝ) * δ ℓ ^ (1 / 2 : ℝ)) *
                t ℓ * t m / circDist (x ℓ - x m) ^ 2) := by rw [hpow_l, hpow_m]; ring
    have hsym_U :
        ∑ ℓ : Fin R, ∑ m ∈ Finset.univ.erase ℓ,
          (δ ℓ ^ (3 / 2 : ℝ) * δ m ^ (1 / 2 : ℝ) + δ m ^ (3 / 2 : ℝ) * δ ℓ ^ (1 / 2 : ℝ)) *
            t ℓ * t m / circDist (x ℓ - x m) ^ 2 = 2 * U := by
      have hsplit : ∀ ℓ m : Fin R,
          (δ ℓ ^ (3 / 2 : ℝ) * δ m ^ (1 / 2 : ℝ) + δ m ^ (3 / 2 : ℝ) * δ ℓ ^ (1 / 2 : ℝ)) *
            t ℓ * t m / circDist (x ℓ - x m) ^ 2 =
          δ ℓ ^ (3 / 2 : ℝ) * δ m ^ (1 / 2 : ℝ) * t ℓ * t m / circDist (x ℓ - x m) ^ 2 +
          δ m ^ (3 / 2 : ℝ) * δ ℓ ^ (1 / 2 : ℝ) * t m * t ℓ / circDist (x m - x ℓ) ^ 2 := by
        intro ℓ m
        have hsym : circDist (x ℓ - x m) = circDist (x m - x ℓ) := by rw [← circDist_neg, neg_sub]
        rw [hsym]; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hswap2 :
          ∑ ℓ : Fin R, ∑ m ∈ Finset.univ.erase ℓ,
            δ m ^ (3 / 2 : ℝ) * δ ℓ ^ (1 / 2 : ℝ) * t m * t ℓ / circDist (x m - x ℓ) ^ 2 = U := by
        exact sum_erase_swap (fun ℓ m =>
          δ m ^ (3 / 2 : ℝ) * δ ℓ ^ (1 / 2 : ℝ) * t m * t ℓ / circDist (x m - x ℓ) ^ 2)
      rw [hswap2]; ring
    calc _ ≤ _ := hstep1
      _ = (2 * Real.pi ^ 2 / 3) * (2 * U) := by rw [hsym_U]
      _ = (4 * Real.pi ^ 2 / 3) * U := by ring
  -- Solve U^2 <= V * ((π^4 / 45) * V + (4 * π^2 / 3) * U)
  have hquad : U ^ 2 ≤ V * ((Real.pi ^ 4 / 45) * V + (4 * Real.pi ^ 2 / 3) * U) := by
    calc U ^ 2 ≤ V * ∑ n : Fin R, (B n) ^ 2 := hCS
      _ = V * ((∑ n : Fin R, ∑ m ∈ Finset.univ.erase n, (fB n m) ^ 2) +
            (∑ n : Fin R, ∑ ℓ ∈ Finset.univ.erase n,
              ∑ m ∈ (Finset.univ.erase n).erase ℓ, fB n ℓ * fB n m)) := by rw [hB_sq]
      _ ≤ V * ((Real.pi ^ 4 / 45) * V + (4 * Real.pi ^ 2 / 3) * U) :=
          mul_le_mul_of_nonneg_left (add_le_add hS_diag hT_off) hV_nn
  -- Algebraic check: if u >= 0, v >= 0, u^2 <= (1/45)*p^2*v^2 + (4/3)*p*u*v, then u <= (135/100)*p*v
  -- Proof: (135/100)^2 - (4/3)*(135/100) - 1/45 = 1.8225 - 1.8 - 0.02222... = 0.000277... > 0!
  set p := Real.pi ^ 2
  have hp_pos : 0 < p := pow_pos Real.pi_pos 2
  by_contra hgt
  push Not at hgt
  -- hgt : 135/100 * p * V < U
  have hV_pos : 0 < V := by
    by_contra hV0
    have hVe : V = 0 := le_antisymm (not_lt.mp hV0) hV_nn
    rw [hVe] at hquad hgt
    have hU0 : U = 0 := by nlinarith
    linarith
  have h1 : (135 / 100 : ℝ) * p * V < U := hgt
  -- Rewrite hquad in terms of p = π^2:
  have hquad' : U ^ 2 ≤ (1 / 45 : ℝ) * p ^ 2 * V ^ 2 + (4 / 3 : ℝ) * p * V * U := by
    have hp2 : Real.pi ^ 4 = p ^ 2 := by simp only [p]; ring
    nlinarith [hp2, hquad]
  -- (U - (4/3)*p*V) * U <= (1/45)*p^2*V^2, yet U > (135/100)*p*V implies
  -- (U - (4/3)*p*V) * U > (1/60)*p*V * (135/100)*p*V = (9/400)*p^2*V^2 > (1/45)*p^2*V^2!
  have h2 : (1 / 60 : ℝ) * p * V < U - (4 / 3 : ℝ) * p * V := by linarith
  have h3 : (1 / 60 : ℝ) * p * V * ((135 / 100 : ℝ) * p * V) < (U - (4 / 3 : ℝ) * p * V) * U := by
    nlinarith [mul_pos hp_pos hV_pos]
  nlinarith [sq_pos_of_pos (mul_pos hp_pos hV_pos)]

/-- Montgomery-Vaughan weighted Hilbert inequality on `ℝ/ℤ` with constant `177 / 100`:
`|∑_{r ≠ s} z_r * conj(z_s) / sin(π(x_r - x_s))| ≤ (177 / 100) * ∑_r δ_r^{-1} * ‖z_r‖^2`. -/
theorem weighted_hilbert_circ {R : ℕ} (x : Fin R → ℝ)
    (hx0 : ∀ r, 0 ≤ x r) (hx1 : ∀ r, x r < 1) (hinj : Function.Injective x)
    (δ : Fin R → ℝ) (hδ_pos : ∀ r, 0 < δ r)
    (hδ_le : ∀ r s, r ≠ s → δ r ≤ circDist (x r - x s))
    (z : Fin R → ℂ) :
    ‖∑ r : Fin R, ∑ s ∈ Finset.univ.erase r,
        z r * star (z s) / (Real.sin (Real.pi * (x r - x s)) : ℂ)‖ ≤
      (177 / 100 : ℝ) * ∑ r : Fin R, ‖z r‖ ^ 2 / δ r := by
  -- Define Hermitian matrix H_{rs} = I * √(δ r * δ s) / sin(π(x r - x s)) for r ≠ s, 0 for r = s
  let H : Matrix (Fin R) (Fin R) ℂ := fun r s =>
    if r = s then 0
    else Complex.I * (((Real.sqrt (δ r) * Real.sqrt (δ s)) /
      Real.sin (Real.pi * (x r - x s)) : ℝ) : ℂ)
  have hH_herm : H.IsHermitian := by
    ext r s
    rw [Matrix.conjTranspose_apply]
    simp only [H]
    by_cases hrs : r = s
    · subst hrs; simp
    · have hsr : s ≠ r := Ne.symm hrs
      rw [if_neg hsr, if_neg hrs, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
      have hsin : Real.sin (Real.pi * (x s - x r)) = -Real.sin (Real.pi * (x r - x s)) := by
        rw [show Real.pi * (x s - x r) = -(Real.pi * (x r - x s)) by ring, Real.sin_neg]
      rw [hsin]
      push_cast
      ring
  -- Bound every eigenvalue |μ| <= 177/100
  have heig_bd : ∀ i : Fin R, |hH_herm.eigenvalues i| ≤ (177 / 100 : ℝ) := by
    intro i
    set μ : ℝ := hH_herm.eigenvalues i
    set a : Fin R → ℂ := ⇑(hH_herm.eigenvectorBasis i)
    have ha_norm : ∑ r : Fin R, ‖a r‖ ^ 2 = 1 := by
      have h1 := hH_herm.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h1
      have h2 := congrArg (fun t : ℝ => t ^ 2) h1
      rw [Real.sq_sqrt (Finset.sum_nonneg (fun r _ => sq_nonneg _)), one_pow] at h2
      exact h2
    have ha_eig : ∀ r : Fin R,
        (μ : ℂ) * a r = ∑ s ∈ Finset.univ.erase r,
          Complex.I * (((Real.sqrt (δ r) * Real.sqrt (δ s)) /
            Real.sin (Real.pi * (x r - x s)) : ℝ) : ℂ) * a s := by
      intro r
      have hmv := congrFun (hH_herm.mulVec_eigenvectorBasis i) r
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
        smul_eq_mul] at hmv
      have hmv' : (μ : ℂ) * a r = ∑ s : Fin R, H r s * a s := hmv.symm
      rw [hmv', ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      simp only [H, if_pos rfl, zero_mul, zero_add]
      apply Finset.sum_congr rfl; intro s hs
      rw [if_neg (Finset.mem_erase.mp hs).1.symm]
    -- Let u_r = √(δ r) * a_r; then (μ / √(δ r)) * a_r = I * ∑_{s ≠ r} u_s / sin(π(x r - x s))
    let u : Fin R → ℂ := fun r => ((Real.sqrt (δ r) : ℝ) : ℂ) * a r
    have hsin_ne : ∀ r s : Fin R, r ≠ s → Real.sin (Real.pi * (x r - x s)) ≠ 0 := by
      intro r s hne
      have hcd := circDist_pos_of_unit (hx0 r) (hx1 r) (hx0 s) (hx1 s) (fun h => hne (hinj h))
      have hle := circDist_le_half (x r - x s)
      have hpos : 0 < Real.sin (Real.pi * circDist (x r - x s)) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hcd) (by nlinarith [Real.pi_pos])
      intro h0
      have := abs_sin_pi_eq_sin_pi_circDist (x r - x s)
      rw [h0, abs_zero] at this
      linarith
    have hu_eig : ∀ r : Fin R,
        (μ : ℂ) * a r = ((Real.sqrt (δ r) : ℝ) : ℂ) * Complex.I *
          ∑ s ∈ Finset.univ.erase r, u s / (Real.sin (Real.pi * (x r - x s)) : ℂ) := by
      intro r
      rw [ha_eig r, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _
      simp only [u]; push_cast; ring
    -- Compute μ^2 = ∑ r, ‖(μ : ℂ) * a r‖^2 as a complex number (equal to its real part)
    have hmu_sq_C : ((μ ^ 2 : ℝ) : ℂ) =
        ∑ r : Fin R, ((δ r : ℝ) : ℂ) *
          (∑ s ∈ Finset.univ.erase r, u s / (Real.sin (Real.pi * (x r - x s)) : ℂ)) *
          (∑ t ∈ Finset.univ.erase r, star (u t) / (Real.sin (Real.pi * (x r - x t)) : ℂ)) := by
      have h1 : ((μ ^ 2 : ℝ) : ℂ) = ∑ r : Fin R, ((μ : ℂ) * a r) * star ((μ : ℂ) * a r) := by
        have h2 : ∑ r : Fin R, ((μ : ℂ) * a r) * star ((μ : ℂ) * a r) =
            ((μ ^ 2 * ∑ r : Fin R, ‖a r‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r _
          rw [Complex.star_def, map_mul, Complex.conj_ofReal]
          have hmul := Complex.mul_conj (a r)
          rw [Complex.normSq_eq_norm_sq] at hmul
          push_cast at hmul ⊢
          linear_combination (μ : ℂ) ^ 2 * hmul
        rw [h2, ha_norm, mul_one]
      rw [h1]
      apply Finset.sum_congr rfl; intro r _
      rw [hu_eig r, Complex.star_def, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, map_sum]
      have hstar_sum : ∑ t ∈ Finset.univ.erase r,
          (starRingEnd ℂ) (u t / (Real.sin (Real.pi * (x r - x t)) : ℂ)) =
          ∑ t ∈ Finset.univ.erase r, star (u t) / (Real.sin (Real.pi * (x r - x t)) : ℂ) := by
        apply Finset.sum_congr rfl; intro t _
        rw [map_div₀, Complex.conj_ofReal, ← Complex.star_def]
      rw [hstar_sum]
      have hsqd : ((Real.sqrt (δ r) : ℝ) : ℂ) * ((Real.sqrt (δ r) : ℝ) : ℂ) = ((δ r : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hδ_pos r).le]
      have hI : Complex.I * (-Complex.I) = (1 : ℂ) := by
        rw [mul_neg, Complex.I_mul_I, neg_neg]
      calc ((Real.sqrt (δ r) : ℝ) : ℂ) * Complex.I *
            (∑ s ∈ Finset.univ.erase r, u s / (Real.sin (Real.pi * (x r - x s)) : ℂ)) *
            (((Real.sqrt (δ r) : ℝ) : ℂ) * -Complex.I *
              ∑ t ∈ Finset.univ.erase r, star (u t) / (Real.sin (Real.pi * (x r - x t)) : ℂ))
          = (((Real.sqrt (δ r) : ℝ) : ℂ) * ((Real.sqrt (δ r) : ℝ) : ℂ)) * (Complex.I * (-Complex.I)) *
            (∑ s ∈ Finset.univ.erase r, u s / (Real.sin (Real.pi * (x r - x s)) : ℂ)) *
            (∑ t ∈ Finset.univ.erase r, star (u t) / (Real.sin (Real.pi * (x r - x t)) : ℂ)) := by ring
        _ = ((δ r : ℝ) : ℂ) *
            (∑ s ∈ Finset.univ.erase r, u s / (Real.sin (Real.pi * (x r - x s)) : ℂ)) *
            (∑ t ∈ Finset.univ.erase r, star (u t) / (Real.sin (Real.pi * (x r - x t)) : ℂ)) := by
            rw [hsqd, hI, mul_one]
    -- Expand product of sums into diagonal (s = t) and off-diagonal (s ≠ t)
    have hexpand : ((μ ^ 2 : ℝ) : ℂ) =
        (∑ s : Fin R, u s * star (u s) *
          ∑ r ∈ Finset.univ.erase s, ((δ r / Real.sin (Real.pi * (x r - x s)) ^ 2 : ℝ) : ℂ)) +
        (∑ s : Fin R, ∑ t ∈ Finset.univ.erase s,
          u s * star (u t) *
            ∑ r ∈ (Finset.univ.erase s).erase t,
              ((δ r / (Real.sin (Real.pi * (x r - x s)) * Real.sin (Real.pi * (x r - x t))) : ℝ) : ℂ)) := by
      rw [hmu_sq_C]
      -- First expand inside ∑ r
      have h1 : ∀ r : Fin R,
          ((δ r : ℝ) : ℂ) *
            (∑ s ∈ Finset.univ.erase r, u s / (Real.sin (Real.pi * (x r - x s)) : ℂ)) *
            (∑ t ∈ Finset.univ.erase r, star (u t) / (Real.sin (Real.pi * (x r - x t)) : ℂ)) =
          (∑ s ∈ Finset.univ.erase r, u s * star (u s) *
            ((δ r / Real.sin (Real.pi * (x r - x s)) ^ 2 : ℝ) : ℂ)) +
          (∑ s ∈ Finset.univ.erase r, ∑ t ∈ (Finset.univ.erase r).erase s,
            u s * star (u t) *
              ((δ r / (Real.sin (Real.pi * (x r - x s)) * Real.sin (Real.pi * (x r - x t))) : ℝ) : ℂ)) := by
        intro r
        rw [Finset.mul_sum (a := ((δ r : ℝ) : ℂ)), Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro s hs
        rw [← Finset.add_sum_erase _ _ hs, mul_add, Finset.mul_sum]
        congr 1
        · push_cast; ring
        · apply Finset.sum_congr rfl; intro t _; push_cast; ring
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      · -- Swap r and s in diagonal sum
        rw [sum_erase_swap]
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.mul_sum]
      · -- Swap (r, s, t) to (s, t, r) in off-diagonal triple sum
        rw [sum_erase_erase_cycle]
        apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro t _
        rw [Finset.mul_sum]
    -- Use trig identity 1/(sin a * sin b) = (cot a - cot b) / sin(b - a) to simplify off-diagonal sum!
    -- With a = π(x r - x s), b = π(x r - x t), b - a = π(x s - x t).
    have htrig_id : ∀ r s t : Fin R, r ≠ s → r ≠ t → s ≠ t →
        1 / (Real.sin (Real.pi * (x r - x s)) * Real.sin (Real.pi * (x r - x t))) =
        (Real.cot (Real.pi * (x r - x s)) - Real.cot (Real.pi * (x r - x t))) /
          Real.sin (Real.pi * (x s - x t)) := by
      intro r s t hrs hrt hst
      have h1 := hsin_ne r s hrs
      have h2 := hsin_ne r t hrt
      have h3 := hsin_ne s t hst
      rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
      have hsub : Real.sin (Real.pi * (x s - x t)) =
          Real.sin (Real.pi * (x r - x t)) * Real.cos (Real.pi * (x r - x s)) -
          Real.cos (Real.pi * (x r - x t)) * Real.sin (Real.pi * (x r - x s)) := by
        rw [show Real.pi * (x s - x t) = Real.pi * (x r - x t) - Real.pi * (x r - x s) by ring,
          Real.sin_sub]
      field_simp [h1, h2, h3]
      linarith
    -- Define A_s = ∑_{r ≠ s} δ_r * cot(π(x r - x s))
    let A : Fin R → ℝ := fun s => ∑ r ∈ Finset.univ.erase s, δ r * Real.cot (Real.pi * (x r - x s))
    have hoff_eq :
        (∑ s : Fin R, ∑ t ∈ Finset.univ.erase s,
          u s * star (u t) *
            ∑ r ∈ (Finset.univ.erase s).erase t,
              ((δ r / (Real.sin (Real.pi * (x r - x s)) * Real.sin (Real.pi * (x r - x t))) : ℝ) : ℂ)) =
        ∑ s : Fin R, ∑ t ∈ Finset.univ.erase s,
          u s * star (u t) *
            (((δ s + δ t) * Real.cos (Real.pi * (x s - x t)) /
              Real.sin (Real.pi * (x s - x t)) ^ 2 : ℝ) : ℂ) := by
      -- Step 1: rewrite inner sum using htrig_id and A_s, A_t
      have hinner : ∀ s : Fin R, ∀ t ∈ Finset.univ.erase s,
          ∑ r ∈ (Finset.univ.erase s).erase t,
            ((δ r / (Real.sin (Real.pi * (x r - x s)) * Real.sin (Real.pi * (x r - x t))) : ℝ) : ℂ) =
          (((A s - A t) / Real.sin (Real.pi * (x s - x t)) : ℝ) : ℂ) +
          ((((δ s + δ t) * Real.cos (Real.pi * (x s - x t)) /
              Real.sin (Real.pi * (x s - x t)) ^ 2 : ℝ) : ℂ)) := by
        intro s t ht
        have hts : t ≠ s := (Finset.mem_erase.mp ht).1
        have hst : s ≠ t := hts.symm
        rw [← Complex.ofReal_add, ← Complex.ofReal_sum]
        congr 1
        have hsum_eq :
            ∑ r ∈ (Finset.univ.erase s).erase t,
              δ r / (Real.sin (Real.pi * (x r - x s)) * Real.sin (Real.pi * (x r - x t))) =
            ((∑ r ∈ (Finset.univ.erase s).erase t, δ r * Real.cot (Real.pi * (x r - x s))) -
             (∑ r ∈ (Finset.univ.erase s).erase t, δ r * Real.cot (Real.pi * (x r - x t)))) /
              Real.sin (Real.pi * (x s - x t)) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_div]
          apply Finset.sum_congr rfl; intro r hr
          have hrt : r ≠ t := (Finset.mem_erase.mp hr).1
          have hrs : r ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          have hid := htrig_id r s t hrs hrt hst
          calc δ r / (Real.sin (Real.pi * (x r - x s)) * Real.sin (Real.pi * (x r - x t)))
              = δ r * (1 / (Real.sin (Real.pi * (x r - x s)) * Real.sin (Real.pi * (x r - x t)))) := by ring
            _ = δ r * ((Real.cot (Real.pi * (x r - x s)) - Real.cot (Real.pi * (x r - x t))) /
                  Real.sin (Real.pi * (x s - x t))) := by rw [hid]
            _ = _ := by ring
        rw [hsum_eq]
        have hAs : ∑ r ∈ (Finset.univ.erase s).erase t, δ r * Real.cot (Real.pi * (x r - x s)) =
            A s - δ t * Real.cot (Real.pi * (x t - x s)) := by
          simp only [A]
          have hmem : t ∈ Finset.univ.erase s := ht
          linarith [Finset.add_sum_erase (Finset.univ.erase s) (fun r => δ r * Real.cot (Real.pi * (x r - x s))) hmem]
        have hAt : ∑ r ∈ (Finset.univ.erase s).erase t, δ r * Real.cot (Real.pi * (x r - x t)) =
            A t - δ s * Real.cot (Real.pi * (x s - x t)) := by
          simp only [A]
          have hset : (Finset.univ.erase s).erase t = (Finset.univ.erase t).erase s := by
            ext r; simp [and_comm]
          rw [hset]
          have hmem : s ∈ Finset.univ.erase t := Finset.mem_erase.mpr ⟨hst, Finset.mem_univ s⟩
          linarith [Finset.add_sum_erase (Finset.univ.erase t) (fun r => δ r * Real.cot (Real.pi * (x r - x t))) hmem]
        rw [hAs, hAt]
        have hcot_neg : Real.cot (Real.pi * (x t - x s)) = -Real.cot (Real.pi * (x s - x t)) := by
          rw [show Real.pi * (x t - x s) = -(Real.pi * (x s - x t)) by ring,
            Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg]; ring
        rw [hcot_neg, Real.cot_eq_cos_div_sin]
        have hsin_st := hsin_ne s t hst
        field_simp [hsin_st]
        ring
      have hsplit2 :
          ∑ s : Fin R, ∑ t ∈ Finset.univ.erase s,
            u s * star (u t) *
              ∑ r ∈ (Finset.univ.erase s).erase t,
                ((δ r / (Real.sin (Real.pi * (x r - x s)) * Real.sin (Real.pi * (x r - x t))) : ℝ) : ℂ) =
          (∑ s : Fin R, ∑ t ∈ Finset.univ.erase s,
            u s * star (u t) * (((A s - A t) / Real.sin (Real.pi * (x s - x t)) : ℝ) : ℂ)) +
          (∑ s : Fin R, ∑ t ∈ Finset.univ.erase s,
            u s * star (u t) *
              (((δ s + δ t) * Real.cos (Real.pi * (x s - x t)) /
                Real.sin (Real.pi * (x s - x t)) ^ 2 : ℝ) : ℂ)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro s _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro t ht
        rw [hinner s t ht, mul_add]
      rw [hsplit2]
      -- Step 2: show the A_s - A_t sum is 0 using the eigenvector equation!
      have hA_zero :
          ∑ s : Fin R, ∑ t ∈ Finset.univ.erase s,
            u s * star (u t) * (((A s - A t) / Real.sin (Real.pi * (x s - x t)) : ℝ) : ℂ) = 0 := by
        have h1 : ∀ s t : Fin R,
            u s * star (u t) * (((A s - A t) / Real.sin (Real.pi * (x s - x t)) : ℝ) : ℂ) =
            ((A s : ℝ) : ℂ) * u s * (star (u t) / (Real.sin (Real.pi * (x s - x t)) : ℂ)) -
            ((A t : ℝ) : ℂ) * star (u t) * (u s / (Real.sin (Real.pi * (x s - x t)) : ℂ)) := by
          intro s t; push_cast; ring
        simp_rw [h1, Finset.sum_sub_distrib]
        -- First sum: ∑ s, A s * u s * (∑_{t ≠ s} star(u t) / sin(π(x s - x t)))
        have hfirst : ∀ s : Fin R,
            ∑ t ∈ Finset.univ.erase s,
              ((A s : ℝ) : ℂ) * u s * (star (u t) / (Real.sin (Real.pi * (x s - x t)) : ℂ)) =
            Complex.I * ((μ * A s * ‖a s‖ ^ 2 : ℝ) : ℂ) := by
          intro s
          rw [← Finset.mul_sum]
          have hconj := congrArg (starRingEnd ℂ) (hu_eig s)
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_sum, map_div₀, ← Complex.star_def] at hconj
          have hsum_star : ∑ t ∈ Finset.univ.erase s,
              star (u t) / (Real.sin (Real.pi * (x s - x t)) : ℂ) =
              Complex.I * ((μ : ℂ) * star (a s)) / ((Real.sqrt (δ s) : ℝ) : ℂ) := by
            have hsd : ((Real.sqrt (δ s) : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hδ_pos s)).ne'
            rw [eq_div_iff hsd]
            calc (∑ t ∈ Finset.univ.erase s, star (u t) / (Real.sin (Real.pi * (x s - x t)) : ℂ)) *
                  ((Real.sqrt (δ s) : ℝ) : ℂ)
                = Complex.I * (((Real.sqrt (δ s) : ℝ) : ℂ) * -Complex.I *
                    ∑ t ∈ Finset.univ.erase s, star (u t) / (Real.sin (Real.pi * (x s - x t)) : ℂ)) := by
                  have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
                  linear_combination -(∑ t ∈ Finset.univ.erase s,
                    star (u t) / (Real.sin (Real.pi * (x s - x t)) : ℂ)) *
                    ((Real.sqrt (δ s) : ℝ) : ℂ) * hI
              _ = Complex.I * ((μ : ℂ) * star (a s)) := by rw [← hconj]
          rw [hsum_star]
          simp only [u]
          have hsd : ((Real.sqrt (δ s) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hδ_pos s)).ne'
          have hnorm : a s * star (a s) = ((‖a s‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hcalc : ((A s : ℝ) : ℂ) * (((Real.sqrt (δ s) : ℝ) : ℂ) * a s) *
              (Complex.I * ((μ : ℂ) * star (a s)) / ((Real.sqrt (δ s) : ℝ) : ℂ)) =
              Complex.I * ((μ : ℂ) * ((A s : ℝ) : ℂ) * (a s * star (a s))) := by
            field_simp [hsd]
          rw [hcalc, hnorm]; push_cast; ring
        -- Second sum: swap s and t, then sin(π(x s - x t)) = -sin(π(x t - x s)) gives the exact same value!
        have hswap :
            ∑ s : Fin R, ∑ t ∈ Finset.univ.erase s,
              ((A t : ℝ) : ℂ) * star (u t) * (u s / (Real.sin (Real.pi * (x s - x t)) : ℂ)) =
            ∑ t : Fin R, ∑ s ∈ Finset.univ.erase t,
              ((A t : ℝ) : ℂ) * star (u t) * (u s / (Real.sin (Real.pi * (x s - x t)) : ℂ)) :=
          sum_erase_swap _
        have hsecond : ∀ t : Fin R,
            ∑ s ∈ Finset.univ.erase t,
              ((A t : ℝ) : ℂ) * star (u t) * (u s / (Real.sin (Real.pi * (x s - x t)) : ℂ)) =
            Complex.I * ((μ * A t * ‖a t‖ ^ 2 : ℝ) : ℂ) := by
          intro t
          rw [← Finset.mul_sum]
          have hneg : ∑ s ∈ Finset.univ.erase t, u s / (Real.sin (Real.pi * (x s - x t)) : ℂ) =
              -(∑ s ∈ Finset.univ.erase t, u s / (Real.sin (Real.pi * (x t - x s)) : ℂ)) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro s _
            have hsin : Real.sin (Real.pi * (x s - x t)) = -Real.sin (Real.pi * (x t - x s)) := by
              rw [show Real.pi * (x s - x t) = -(Real.pi * (x t - x s)) by ring, Real.sin_neg]
            rw [hsin]; push_cast; ring
          rw [hneg]
          have hsum_u : -(∑ s ∈ Finset.univ.erase t, u s / (Real.sin (Real.pi * (x t - x s)) : ℂ)) =
              Complex.I * ((μ : ℂ) * a t) / ((Real.sqrt (δ t) : ℝ) : ℂ) := by
            have hsd : ((Real.sqrt (δ t) : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hδ_pos t)).ne'
            rw [eq_div_iff hsd]
            have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
            calc -(∑ s ∈ Finset.univ.erase t, u s / (Real.sin (Real.pi * (x t - x s)) : ℂ)) *
                  ((Real.sqrt (δ t) : ℝ) : ℂ)
                = Complex.I * (((Real.sqrt (δ t) : ℝ) : ℂ) * Complex.I *
                    ∑ s ∈ Finset.univ.erase t, u s / (Real.sin (Real.pi * (x t - x s)) : ℂ)) := by
                  linear_combination -(∑ s ∈ Finset.univ.erase t,
                    u s / (Real.sin (Real.pi * (x t - x s)) : ℂ)) *
                    ((Real.sqrt (δ t) : ℝ) : ℂ) * hI
              _ = Complex.I * ((μ : ℂ) * a t) := by rw [← hu_eig t]
          rw [hsum_u]
          simp only [u]
          rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.star_def]
          have hsd : ((Real.sqrt (δ t) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hδ_pos t)).ne'
          have hnorm : star (a t) * a t = ((‖a t‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hcalc : ((A t : ℝ) : ℂ) * (((Real.sqrt (δ t) : ℝ) : ℂ) * star (a t)) *
              (Complex.I * ((μ : ℂ) * a t) / ((Real.sqrt (δ t) : ℝ) : ℂ)) =
              Complex.I * ((μ : ℂ) * ((A t : ℝ) : ℂ) * (star (a t) * a t)) := by
            field_simp [hsd]
          rw [hcalc, hnorm]; push_cast; ring
        rw [hswap]
        simp_rw [hfirst, hsecond]
        rw [sub_self]
      rw [hA_zero, zero_add]
    -- Take real parts / norms of hexpand + hoff_eq
    rw [hoff_eq] at hexpand
    have hmu_sq_le : μ ^ 2 ≤ (4 / Real.pi ^ 2) + 2 * (135 / 100 : ℝ) := by
      have hre := congrArg Complex.re hexpand
      simp only [Complex.ofReal_re, Complex.add_re, Complex.re_sum] at hre
      rw [hre]
      -- Bound Part 1 (diagonal) <= 4 / π^2
      have hD : ∑ s : Fin R, (u s * star (u s) *
          ∑ r ∈ Finset.univ.erase s, ((δ r / Real.sin (Real.pi * (x r - x s)) ^ 2 : ℝ) : ℂ)).re ≤
          4 / Real.pi ^ 2 := by
        have hterm : ∀ s : Fin R,
            (u s * star (u s) *
              ∑ r ∈ Finset.univ.erase s, ((δ r / Real.sin (Real.pi * (x r - x s)) ^ 2 : ℝ) : ℂ)).re =
            δ s * ‖a s‖ ^ 2 * ∑ r ∈ Finset.univ.erase s, δ r / Real.sin (Real.pi * (x r - x s)) ^ 2 := by
          intro s
          rw [← Complex.ofReal_sum]
          have hus : u s * star (u s) = ((δ s * ‖a s‖ ^ 2 : ℝ) : ℂ) := by
            simp only [u]
            rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.star_def]
            have h1 : ((Real.sqrt (δ s) : ℝ) : ℂ) * ((Real.sqrt (δ s) : ℝ) : ℂ) = ((δ s : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hδ_pos s).le]
            have h2 : a s * star (a s) = ((‖a s‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            calc ((Real.sqrt (δ s) : ℝ) : ℂ) * a s * (((Real.sqrt (δ s) : ℝ) : ℂ) * star (a s))
                = (((Real.sqrt (δ s) : ℝ) : ℂ) * ((Real.sqrt (δ s) : ℝ) : ℂ)) * (a s * star (a s)) := by ring
              _ = ((δ s : ℝ) : ℂ) * ((‖a s‖ ^ 2 : ℝ) : ℂ) := by rw [h1, h2]
              _ = ((δ s * ‖a s‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
          rw [hus, ← Complex.ofReal_mul, Complex.ofReal_re]
        simp_rw [hterm]
        calc ∑ s : Fin R, δ s * ‖a s‖ ^ 2 *
              ∑ r ∈ Finset.univ.erase s, δ r / Real.sin (Real.pi * (x r - x s)) ^ 2
            ≤ ∑ s : Fin R, δ s * ‖a s‖ ^ 2 * (4 / (Real.pi ^ 2 * δ s)) := by
              apply Finset.sum_le_sum; intro s _
              exact mul_le_mul_of_nonneg_left (circ_csc_sq_sum x hx0 hx1 hinj δ hδ_pos hδ_le s)
                (mul_nonneg (hδ_pos s).le (sq_nonneg _))
          _ = (4 / Real.pi ^ 2) * ∑ s : Fin R, ‖a s‖ ^ 2 := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
              field_simp [(hδ_pos s).ne', Real.pi_pos.ne']
          _ = 4 / Real.pi ^ 2 := by rw [ha_norm, mul_one]
      -- Bound Part 2 (off-diagonal) <= 2 * (135 / 100) using abs_csc_mul_cot_le + preissmann_circ_bootstrap
      have hT : ∑ s : Fin R, ∑ t ∈ Finset.univ.erase s,
          (u s * star (u t) * (((δ s + δ t) * Real.cos (Real.pi * (x s - x t)) /
            Real.sin (Real.pi * (x s - x t)) ^ 2 : ℝ) : ℂ)).re ≤ 2 * (135 / 100 : ℝ) := by
        have hterm : ∀ s : Fin R, ∀ t ∈ Finset.univ.erase s,
            (u s * star (u t) * (((δ s + δ t) * Real.cos (Real.pi * (x s - x t)) /
              Real.sin (Real.pi * (x s - x t)) ^ 2 : ℝ) : ℂ)).re ≤
            (δ s ^ (3 / 2 : ℝ) * δ t ^ (1 / 2 : ℝ) + δ t ^ (3 / 2 : ℝ) * δ s ^ (1 / 2 : ℝ)) *
              ‖a s‖ * ‖a t‖ / (Real.pi ^ 2 * circDist (x s - x t) ^ 2) := by
          intro s t ht
          have hts : t ≠ s := (Finset.mem_erase.mp ht).1
          have hcd_pos : 0 < circDist (x s - x t) :=
            circDist_pos_of_unit (hx0 s) (hx1 s) (hx0 t) (hx1 t) (fun h => hts (hinj h).symm)
          have hre_le : ∀ z : ℂ, z.re ≤ ‖z‖ := fun z => Complex.re_le_norm z
          calc (u s * star (u t) * (((δ s + δ t) * Real.cos (Real.pi * (x s - x t)) /
                Real.sin (Real.pi * (x s - x t)) ^ 2 : ℝ) : ℂ)).re
              ≤ ‖u s * star (u t) * (((δ s + δ t) * Real.cos (Real.pi * (x s - x t)) /
                  Real.sin (Real.pi * (x s - x t)) ^ 2 : ℝ) : ℂ)‖ := hre_le _
            _ = ‖u s‖ * ‖u t‖ * ((δ s + δ t) *
                  |Real.cos (Real.pi * (x s - x t)) / Real.sin (Real.pi * (x s - x t)) ^ 2|) := by
                rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
                  mul_div_assoc, abs_mul, abs_of_pos (add_pos (hδ_pos s) (hδ_pos t))]
            _ ≤ ‖u s‖ * ‖u t‖ * ((δ s + δ t) * (1 / (Real.pi * circDist (x s - x t)) ^ 2)) := by
                apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                apply mul_le_mul_of_nonneg_left (abs_csc_mul_cot_le (x s - x t) hcd_pos)
                  (add_pos (hδ_pos s) (hδ_pos t)).le
            _ = (δ s ^ (3 / 2 : ℝ) * δ t ^ (1 / 2 : ℝ) + δ t ^ (3 / 2 : ℝ) * δ s ^ (1 / 2 : ℝ)) *
                  ‖a s‖ * ‖a t‖ / (Real.pi ^ 2 * circDist (x s - x t) ^ 2) := by
                have hus : ‖u s‖ = δ s ^ (1 / 2 : ℝ) * ‖a s‖ := by
                  simp only [u, norm_mul, Complex.norm_real, Real.norm_eq_abs]
                  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]
                have hut : ‖u t‖ = δ t ^ (1 / 2 : ℝ) * ‖a t‖ := by
                  simp only [u, norm_mul, Complex.norm_real, Real.norm_eq_abs]
                  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]
                have h32s : δ s * δ s ^ (1 / 2 : ℝ) = δ s ^ (3 / 2 : ℝ) := by
                  nth_rw 1 [← Real.rpow_one (δ s)]
                  rw [← Real.rpow_add (hδ_pos s)]; norm_num
                have h32t : δ t * δ t ^ (1 / 2 : ℝ) = δ t ^ (3 / 2 : ℝ) := by
                  nth_rw 1 [← Real.rpow_one (δ t)]
                  rw [← Real.rpow_add (hδ_pos t)]; norm_num
                rw [hus, hut, mul_pow]
                have hring : δ s ^ (1 / 2 : ℝ) * ‖a s‖ * (δ t ^ (1 / 2 : ℝ) * ‖a t‖) *
                    ((δ s + δ t) * (1 / (Real.pi ^ 2 * circDist (x s - x t) ^ 2))) =
                    ((δ s * δ s ^ (1 / 2 : ℝ)) * δ t ^ (1 / 2 : ℝ) +
                     (δ t * δ t ^ (1 / 2 : ℝ)) * δ s ^ (1 / 2 : ℝ)) *
                      ‖a s‖ * ‖a t‖ / (Real.pi ^ 2 * circDist (x s - x t) ^ 2) := by ring
                rw [hring, h32s, h32t]
        have hsum_le : ∑ s : Fin R, ∑ t ∈ Finset.univ.erase s,
            (u s * star (u t) * (((δ s + δ t) * Real.cos (Real.pi * (x s - x t)) /
              Real.sin (Real.pi * (x s - x t)) ^ 2 : ℝ) : ℂ)).re ≤
            (2 / Real.pi ^ 2) * ∑ s : Fin R, ∑ t ∈ Finset.univ.erase s,
              δ s ^ (3 / 2 : ℝ) * δ t ^ (1 / 2 : ℝ) * ‖a s‖ * ‖a t‖ / circDist (x s - x t) ^ 2 := by
          calc _ ≤ ∑ s : Fin R, ∑ t ∈ Finset.univ.erase s,
                (δ s ^ (3 / 2 : ℝ) * δ t ^ (1 / 2 : ℝ) + δ t ^ (3 / 2 : ℝ) * δ s ^ (1 / 2 : ℝ)) *
                  ‖a s‖ * ‖a t‖ / (Real.pi ^ 2 * circDist (x s - x t) ^ 2) :=
                Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (hterm s))
            _ = (1 / Real.pi ^ 2) *
                  ((∑ s : Fin R, ∑ t ∈ Finset.univ.erase s,
                      δ s ^ (3 / 2 : ℝ) * δ t ^ (1 / 2 : ℝ) * ‖a s‖ * ‖a t‖ / circDist (x s - x t) ^ 2) +
                   (∑ s : Fin R, ∑ t ∈ Finset.univ.erase s,
                      δ t ^ (3 / 2 : ℝ) * δ s ^ (1 / 2 : ℝ) * ‖a t‖ * ‖a s‖ / circDist (x t - x s) ^ 2)) := by
                rw [← Finset.sum_add_distrib, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro s _
                rw [← Finset.sum_add_distrib, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro t _
                have hsym : circDist (x t - x s) = circDist (x s - x t) := by rw [← circDist_neg, neg_sub]
                rw [hsym]; ring
            _ = (2 / Real.pi ^ 2) * ∑ s : Fin R, ∑ t ∈ Finset.univ.erase s,
                  δ s ^ (3 / 2 : ℝ) * δ t ^ (1 / 2 : ℝ) * ‖a s‖ * ‖a t‖ / circDist (x s - x t) ^ 2 := by
                rw [sum_erase_swap (fun s t =>
                  δ t ^ (3 / 2 : ℝ) * δ s ^ (1 / 2 : ℝ) * ‖a t‖ * ‖a s‖ / circDist (x t - x s) ^ 2)]
                ring
        have hboot := preissmann_circ_bootstrap x hx0 hx1 hinj δ hδ_pos hδ_le
          (fun s => ‖a s‖) (fun s => norm_nonneg _)
        rw [ha_norm, mul_one] at hboot
        calc _ ≤ _ := hsum_le
          _ ≤ (2 / Real.pi ^ 2) * ((135 / 100 : ℝ) * Real.pi ^ 2) :=
              mul_le_mul_of_nonneg_left hboot (by positivity)
          _ = 2 * (135 / 100 : ℝ) := by field_simp [Real.pi_pos.ne']
      linarith
    -- 4 / π^2 + 2.7 < 4 / 3.14^2 + 2.7 = 0.4057 + 2.7 = 3.1057 < 1.77^2 = 3.1329
    have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have h4pi : 4 / Real.pi ^ 2 < 41 / 100 := by
      rw [div_lt_div_iff₀ (pow_pos Real.pi_pos 2) (by norm_num)]
      nlinarith
    have hsq_lt : μ ^ 2 ≤ (177 / 100 : ℝ) ^ 2 := by nlinarith
    rw [← sq_abs] at hsq_lt
    nlinarith [abs_nonneg μ]
  -- Deduce bilinear bound for H via spectral_theorem:
  -- Set v r = z r / √(δ r), then dotProduct (star v) (H *ᵥ v) = -I * ∑_{r ≠ s} z r * conj(z s) / sin(π(x r - x s))?
  -- Wait: H_{rs} * star(v r) * v s = I * (z s * star(z r)) / sin(π(x r - x s))
  -- Taking norm gives ‖∑_{r ≠ s} z r * star(z s) / sin(π(x r - x s))‖ = ‖dotProduct (star v) (H *ᵥ v)‖!
  let v : Fin R → ℂ := fun r => z r / ((Real.sqrt (δ r) : ℝ) : ℂ)
  have hquad_eq : ‖∑ r : Fin R, ∑ s ∈ Finset.univ.erase r,
        z r * star (z s) / (Real.sin (Real.pi * (x r - x s)) : ℂ)‖ =
      ‖dotProduct (star v) (H *ᵥ v)‖ := by
    have h1 : dotProduct (star v) (H *ᵥ v) =
        -Complex.I * ∑ r : Fin R, ∑ s ∈ Finset.univ.erase r,
          z r * star (z s) / (Real.sin (Real.pi * (x r - x s)) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      have hexp : ∀ r : Fin R, star (v r) * ∑ s : Fin R, H r s * v s =
          ∑ s ∈ Finset.univ.erase r,
            Complex.I * (star (z r) * z s / (Real.sin (Real.pi * (x r - x s)) : ℂ)) := by
        intro r
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        simp only [H, if_pos rfl, zero_mul, zero_add, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro s hs
        rw [if_neg (Finset.mem_erase.mp hs).1.symm]
        simp only [v]
        rw [Complex.star_def, map_div₀, Complex.conj_ofReal, ← Complex.star_def]
        have hr_ne : ((Real.sqrt (δ r) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hδ_pos r)).ne'
        have hs_ne : ((Real.sqrt (δ s) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hδ_pos s)).ne'
        push_cast; field_simp [hr_ne, hs_ne]
      simp_rw [hexp]
      -- Swap r and s and use sin(π(x s - x r)) = -sin(π(x r - x s))
      rw [sum_erase_swap, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _
      have hsin : Real.sin (Real.pi * (x r - x s)) = -Real.sin (Real.pi * (x s - x r)) := by
        rw [show Real.pi * (x r - x s) = -(Real.pi * (x s - x r)) by ring, Real.sin_neg]
      rw [hsin]; push_cast; ring
    rw [h1, norm_mul, norm_neg, Complex.norm_I, one_mul]
  -- Bound ‖dotProduct (star v) (H *ᵥ v)‖ <= (177/100) * ∑ r, ‖v r‖^2 via spectral_theorem
  rw [hquad_eq]
  let U : Matrix (Fin R) (Fin R) ℂ := (hH_herm.eigenvectorUnitary : Matrix (Fin R) (Fin R) ℂ)
  let w : Fin R → ℂ := (star U) *ᵥ v
  have hdiag : dotProduct (star v) (H *ᵥ v) =
      ∑ i : Fin R, (hH_herm.eigenvalues i : ℂ) * (star (w i) * w i) := by
    have hspec := hH_herm.spectral_theorem
    conv_lhs => rw [hspec]
    simp only [Unitary.conjStarAlgAut_apply]
    -- U * diagonal(eigs) * star U
    have h1 : (U * Matrix.diagonal (RCLike.ofReal ∘ hH_herm.eigenvalues) * star U) *ᵥ v =
        U *ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hH_herm.eigenvalues) *ᵥ w) := by
      simp only [w, ← Matrix.mulVec_mulVec]
    rw [h1, Matrix.dotProduct_mulVec]
    have h2 : star v ᵥ* U = star w := by
      simp only [w, Matrix.star_mulVec]
      exact congrArg (star v ᵥ* ·) (Matrix.conjTranspose_conjTranspose U).symm
    rw [h2]
    simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Pi.star_apply]
    apply Finset.sum_congr rfl; intro i _; ring
  have hw_norm : ∑ i : Fin R, ‖w i‖ ^ 2 = ∑ r : Fin R, ‖v r‖ ^ 2 := by
    have h1 : dotProduct (star w) w = dotProduct (star v) v := by
      have h2 : star w = star v ᵥ* U := by
        simp only [w, Matrix.star_mulVec]
        exact congrArg (star v ᵥ* ·) (Matrix.conjTranspose_conjTranspose U)
      rw [h2, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH_herm.eigenvectorUnitary
      rw [hUU, Matrix.one_mulVec]
    have hre := congrArg Complex.re h1
    simp only [dotProduct, Complex.re_sum, Pi.star_apply] at hre
    have hterm : ∀ (f : Fin R → ℂ) (r : Fin R), (star (f r) * f r).re = ‖f r‖ ^ 2 := by
      intro f r
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp_rw [hterm] at hre
    exact hre
  have hv_norm : ∑ r : Fin R, ‖v r‖ ^ 2 = ∑ r : Fin R, ‖z r‖ ^ 2 / δ r := by
    apply Finset.sum_congr rfl; intro r _
    simp only [v, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (hδ_pos r).le]
  rw [hdiag, ← hv_norm, ← hw_norm]
  calc ‖∑ i : Fin R, (hH_herm.eigenvalues i : ℂ) * (star (w i) * w i)‖
      ≤ ∑ i : Fin R, ‖(hH_herm.eigenvalues i : ℂ) * (star (w i) * w i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin R, |hH_herm.eigenvalues i| * ‖w i‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro i _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_star, sq]
    _ ≤ ∑ i : Fin R, (177 / 100 : ℝ) * ‖w i‖ ^ 2 := by
        apply Finset.sum_le_sum; intro i _
        exact mul_le_mul_of_nonneg_right (heig_bd i) (sq_nonneg _)
    _ = (177 / 100 : ℝ) * ∑ i : Fin R, ‖w i‖ ^ 2 := by rw [← Finset.mul_sum]

/- ### Part 3: Weighted Large Sieve, Farey Spacing, and CRT Sieve Bound -/

/-- Additive character `e(t) = exp(2πit)`. -/
noncomputable def addCharE (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private lemma addCharE_zero : addCharE 0 = 1 := by
  simp [addCharE]

private lemma addCharE_add (a b : ℝ) : addCharE (a + b) = addCharE a * addCharE b := by
  simp only [addCharE, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma addCharE_neg (a : ℝ) : addCharE (-a) = star (addCharE a) := by
  simp only [addCharE, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  congr 1; push_cast; ring

private lemma norm_addCharE (a : ℝ) : ‖addCharE a‖ = 1 := by
  simpa only [addCharE] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * a)

private lemma addCharE_int (m : ℤ) : addCharE (m : ℝ) = 1 := by
  simp only [addCharE]
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma addCharE_sub_int (a : ℝ) (m : ℤ) : addCharE (a - (m : ℝ)) = addCharE a := by
  rw [sub_eq_add_neg, ← Int.cast_neg, addCharE_add, addCharE_int, mul_one]

/-- Exact closed form of the geometric sum of `e(n θ)` for `sin(π θ) ≠ 0`. -/
private lemma sum_addCharE_range (N : ℕ) (θ : ℝ) (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    ∑ n ∈ Finset.range N, addCharE ((n : ℝ) * θ) =
      (Complex.exp (((Real.pi * ((2 * (N : ℝ) - 1) * θ) : ℝ) : ℂ) * Complex.I) -
       Complex.exp (((Real.pi * (-θ) : ℝ) : ℂ) * Complex.I)) /
      (2 * Complex.I * (Real.sin (Real.pi * θ) : ℂ)) := by
  have hden : 2 * Complex.I * (Real.sin (Real.pi * θ) : ℂ) ≠ 0 := by
    apply mul_ne_zero
    · exact mul_ne_zero (by norm_num) Complex.I_ne_zero
    · exact Complex.ofReal_ne_zero.mpr hsin
  have hsin_exp : 2 * Complex.I * (Real.sin (Real.pi * θ) : ℂ) =
      Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((Real.pi * (-θ) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : (((Real.pi * θ : ℝ) : ℂ) * Complex.I) = ((Real.pi * θ : ℝ) : ℂ) * Complex.I := rfl
    have h2 : (((Real.pi * (-θ) : ℝ) : ℂ) * Complex.I) = -(((Real.pi * θ : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h2]
    have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    field_simp [h2i]
    rw [Complex.I_sq]; ring
  rw [eq_div_iff hden, hsin_exp]
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_mul, Nat.cast_zero]
    have h0 : Real.pi * ((2 * (0 : ℝ) - 1) * θ) = Real.pi * (-θ) := by ring
    rw [h0, sub_self]
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hstep : addCharE ((k : ℝ) * θ) *
        (Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) -
         Complex.exp (((Real.pi * (-θ) : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((Real.pi * ((2 * ((k + 1 : ℕ) : ℝ) - 1) * θ) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((Real.pi * ((2 * (k : ℝ) - 1) * θ) : ℝ) : ℂ) * Complex.I) := by
      rw [mul_sub]
      simp only [addCharE, ← Complex.exp_add]
      congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    rw [hstep]
    ring

/-- Dual form of the Montgomery-Vaughan Weighted Large Sieve with constant `177 / 100`. -/
theorem weighted_large_sieve_dual {R : ℕ} (N : ℕ) (x : Fin R → ℝ)
    (hx0 : ∀ r, 0 ≤ x r) (hx1 : ∀ r, x r < 1) (hinj : Function.Injective x)
    (δ : Fin R → ℝ) (hδ_pos : ∀ r, 0 < δ r)
    (hδ_le : ∀ r s, r ≠ s → δ r ≤ circDist (x r - x s))
    (c : Fin R → ℂ) :
    ∑ n ∈ Finset.range N, ‖∑ r : Fin R, c r * addCharE ((n : ℝ) * x r)‖ ^ 2 ≤
      ∑ r : Fin R, ((N : ℝ) + (177 / 100 : ℝ) / δ r) * ‖c r‖ ^ 2 := by
  -- Expand LHS in ℂ and take real part
  have hexp_C :
      ((∑ n ∈ Finset.range N, ‖∑ r : Fin R, c r * addCharE ((n : ℝ) * x r)‖ ^ 2 : ℝ) : ℂ) =
      ((N : ℝ) * ∑ r : Fin R, ‖c r‖ ^ 2 : ℝ) +
      ∑ r : Fin R, ∑ s ∈ Finset.univ.erase r,
        c r * star (c s) * ∑ n ∈ Finset.range N, addCharE ((n : ℝ) * (x r - x s)) := by
    have h1 : ∀ n : ℕ, ((‖∑ r : Fin R, c r * addCharE ((n : ℝ) * x r)‖ ^ 2 : ℝ) : ℂ) =
        ∑ r : Fin R, ∑ s : Fin R, c r * star (c s) * addCharE ((n : ℝ) * (x r - x s)) := by
      intro n
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def,
        Complex.star_def, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _
      rw [map_mul, ← Complex.star_def, ← addCharE_neg]
      have he : addCharE ((n : ℝ) * x r) * addCharE (-((n : ℝ) * x s)) =
          addCharE ((n : ℝ) * (x r - x s)) := by
        rw [← addCharE_add]; congr 1; ring
      calc c r * addCharE ((n : ℝ) * x r) * (star (c s) * addCharE (-((n : ℝ) * x s)))
          = c r * star (c s) * (addCharE ((n : ℝ) * x r) * addCharE (-((n : ℝ) * x s))) := by ring
        _ = c r * star (c s) * addCharE ((n : ℝ) * (x r - x s)) := by rw [he]
    rw [Complex.ofReal_sum]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ r : Fin R,
        ∑ n ∈ Finset.range N, ∑ s : Fin R, c r * star (c s) * addCharE ((n : ℝ) * (x r - x s)) =
        ((N : ℝ) * ‖c r‖ ^ 2 : ℝ) +
        ∑ s ∈ Finset.univ.erase r, c r * star (c s) * ∑ n ∈ Finset.range N, addCharE ((n : ℝ) * (x r - x s)) := by
      intro r
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      congr 1
      · simp only [sub_self, mul_zero, addCharE_zero, mul_one, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      · apply Finset.sum_congr rfl; intro s _
        rw [Finset.mul_sum]
    simp_rw [h2, Finset.sum_add_distrib]
    congr 1
    push_cast; rw [Finset.mul_sum]
  -- Rewrite off-diagonal sum as (1 / (2*I)) * (S(u1) - S(u2))
  let u1 : Fin R → ℂ := fun r =>
    c r * Complex.exp (((Real.pi * ((2 * (N : ℝ) - 1) * x r) : ℝ) : ℂ) * Complex.I)
  let u2 : Fin R → ℂ := fun r =>
    c r * Complex.exp (((Real.pi * (-x r) : ℝ) : ℂ) * Complex.I)
  have hu1_norm : ∀ r, ‖u1 r‖ = ‖c r‖ := by
    intro r
    simp only [u1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hu2_norm : ∀ r, ‖u2 r‖ = ‖c r‖ := by
    intro r
    simp only [u2, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsin_ne : ∀ r s : Fin R, r ≠ s → Real.sin (Real.pi * (x r - x s)) ≠ 0 := by
    intro r s hne h0
    have hcd := circDist_pos_of_unit (hx0 r) (hx1 r) (hx0 s) (hx1 s) (fun h => hne (hinj h))
    have hle := circDist_le_half (x r - x s)
    have hpos := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hcd) (by nlinarith [Real.pi_pos])
    have habs := abs_sin_pi_eq_sin_pi_circDist (x r - x s)
    rw [h0, abs_zero] at habs
    linarith
  have hoff_eq :
      ∑ r : Fin R, ∑ s ∈ Finset.univ.erase r,
        c r * star (c s) * ∑ n ∈ Finset.range N, addCharE ((n : ℝ) * (x r - x s)) =
      (1 / (2 * Complex.I)) *
        ((∑ r : Fin R, ∑ s ∈ Finset.univ.erase r,
            u1 r * star (u1 s) / (Real.sin (Real.pi * (x r - x s)) : ℂ)) -
         (∑ r : Fin R, ∑ s ∈ Finset.univ.erase r,
            u2 r * star (u2 s) / (Real.sin (Real.pi * (x r - x s)) : ℂ))) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s hs
    have hrs : r ≠ s := (Finset.mem_erase.mp hs).1.symm
    rw [sum_addCharE_range N (x r - x s) (hsin_ne r s hrs)]
    have hu1_prod : u1 r * star (u1 s) =
        c r * star (c s) * Complex.exp (((Real.pi * ((2 * (N : ℝ) - 1) * (x r - x s)) : ℝ) : ℂ) * Complex.I) := by
      simp only [u1]
      rw [Complex.star_def, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        ← Complex.star_def]
      have hexp : Complex.exp (((Real.pi * ((2 * (N : ℝ) - 1) * x r) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((Real.pi * ((2 * (N : ℝ) - 1) * x s) : ℝ) : ℂ) * -Complex.I) =
          Complex.exp (((Real.pi * ((2 * (N : ℝ) - 1) * (x r - x s)) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc c r * Complex.exp (((Real.pi * ((2 * (N : ℝ) - 1) * x r) : ℝ) : ℂ) * Complex.I) *
            (star (c s) * Complex.exp (((Real.pi * ((2 * (N : ℝ) - 1) * x s) : ℝ) : ℂ) * -Complex.I))
          = c r * star (c s) *
            (Complex.exp (((Real.pi * ((2 * (N : ℝ) - 1) * x r) : ℝ) : ℂ) * Complex.I) *
             Complex.exp (((Real.pi * ((2 * (N : ℝ) - 1) * x s) : ℝ) : ℂ) * -Complex.I)) := by ring
        _ = _ := by rw [hexp]
    have hu2_prod : u2 r * star (u2 s) =
        c r * star (c s) * Complex.exp (((Real.pi * (-(x r - x s)) : ℝ) : ℂ) * Complex.I) := by
      simp only [u2]
      rw [Complex.star_def, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        ← Complex.star_def]
      have hexp : Complex.exp (((Real.pi * (-x r) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((Real.pi * (-x s) : ℝ) : ℂ) * -Complex.I) =
          Complex.exp (((Real.pi * (-(x r - x s)) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc c r * Complex.exp (((Real.pi * (-x r) : ℝ) : ℂ) * Complex.I) *
            (star (c s) * Complex.exp (((Real.pi * (-x s) : ℝ) : ℂ) * -Complex.I))
          = c r * star (c s) *
            (Complex.exp (((Real.pi * (-x r) : ℝ) : ℂ) * Complex.I) *
             Complex.exp (((Real.pi * (-x s) : ℝ) : ℂ) * -Complex.I)) := by ring
        _ = _ := by rw [hexp]
    rw [hu1_prod, hu2_prod]
    ring
  -- Bound the real part of the off-diagonal sum via norm and weighted_hilbert_circ
  have hoff_bd :
      (∑ r : Fin R, ∑ s ∈ Finset.univ.erase r,
        c r * star (c s) * ∑ n ∈ Finset.range N, addCharE ((n : ℝ) * (x r - x s))).re ≤
      (177 / 100 : ℝ) * ∑ r : Fin R, ‖c r‖ ^ 2 / δ r := by
    have hre := Complex.re_le_norm (∑ r : Fin R, ∑ s ∈ Finset.univ.erase r,
      c r * star (c s) * ∑ n ∈ Finset.range N, addCharE ((n : ℝ) * (x r - x s)))
    rw [hoff_eq, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_I, mul_one,
      show ‖(2 : ℂ)‖ = 2 by norm_num] at hre
    have htri := norm_sub_le
      (∑ r : Fin R, ∑ s ∈ Finset.univ.erase r, u1 r * star (u1 s) / (Real.sin (Real.pi * (x r - x s)) : ℂ))
      (∑ r : Fin R, ∑ s ∈ Finset.univ.erase r, u2 r * star (u2 s) / (Real.sin (Real.pi * (x r - x s)) : ℂ))
    have hb1 := weighted_hilbert_circ x hx0 hx1 hinj δ hδ_pos hδ_le u1
    have hb2 := weighted_hilbert_circ x hx0 hx1 hinj δ hδ_pos hδ_le u2
    simp_rw [hu1_norm] at hb1
    simp_rw [hu2_norm] at hb2
    rw [hoff_eq]
    linarith
  have hre := congrArg Complex.re hexp_C
  simp only [Complex.ofReal_re, Complex.add_re] at hre
  rw [hre]
  have hrhs : ∑ r : Fin R, ((N : ℝ) + (177 / 100 : ℝ) / δ r) * ‖c r‖ ^ 2 =
      (N : ℝ) * ∑ r : Fin R, ‖c r‖ ^ 2 + (177 / 100 : ℝ) * ∑ r : Fin R, ‖c r‖ ^ 2 / δ r := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  rw [hrhs]
  linarith

/-- Primal form of the Montgomery-Vaughan Weighted Large Sieve (by finite duality). -/
theorem weighted_large_sieve {R : ℕ} (N : ℕ) (x : Fin R → ℝ)
    (hx0 : ∀ r, 0 ≤ x r) (hx1 : ∀ r, x r < 1) (hinj : Function.Injective x)
    (δ : Fin R → ℝ) (hδ_pos : ∀ r, 0 < δ r)
    (hδ_le : ∀ r s, r ≠ s → δ r ≤ circDist (x r - x s))
    (a : ℕ → ℂ) :
    ∑ r : Fin R, (1 / ((N : ℝ) + (177 / 100 : ℝ) / δ r)) *
        ‖∑ n ∈ Finset.range N, a n * addCharE ((n : ℝ) * x r)‖ ^ 2 ≤
      ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 := by
  let w : Fin R → ℝ := fun r => (N : ℝ) + (177 / 100 : ℝ) / δ r
  have hw_pos : ∀ r, 0 < w r := fun r => by
    simp only [w]
    have h1 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    have h2 : 0 < (177 / 100 : ℝ) / δ r := div_pos (by norm_num) (hδ_pos r)
    linarith
  let S : Fin R → ℂ := fun r => ∑ n ∈ Finset.range N, a n * addCharE ((n : ℝ) * x r)
  set L : ℝ := ∑ r : Fin R, (1 / w r) * ‖S r‖ ^ 2
  have hL_nn : 0 ≤ L := Finset.sum_nonneg (fun r _ => mul_nonneg (div_nonneg zero_le_one (hw_pos r).le) (sq_nonneg _))
  by_cases hL0 : L = 0
  · change L ≤ _
    rw [hL0]
    exact Finset.sum_nonneg (fun n _ => sq_nonneg _)
  · have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
    let c : Fin R → ℂ := fun r => star (S r) / (w r : ℂ)
    have hL_eq : (L : ℂ) = ∑ n ∈ Finset.range N, a n * ∑ r : Fin R, c r * addCharE ((n : ℝ) * x r) := by
      have h1 : (L : ℂ) = ∑ r : Fin R, c r * S r := by
        simp only [L, Complex.ofReal_sum]
        apply Finset.sum_congr rfl; intro r _
        simp only [c]
        have hnorm : star (S r) * S r = ((‖S r‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hrew : star (S r) / (w r : ℂ) * S r = (star (S r) * S r) / (w r : ℂ) := by ring
        rw [hrew, hnorm]
        push_cast; ring
      rw [h1]
      simp_rw [S, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro n _
      apply Finset.sum_congr rfl; intro r _; ring
    have hL_le : L ≤ ∑ n ∈ Finset.range N, ‖a n‖ * ‖∑ r : Fin R, c r * addCharE ((n : ℝ) * x r)‖ := by
      calc L = ‖(L : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hL_nn]
        _ = ‖∑ n ∈ Finset.range N, a n * ∑ r : Fin R, c r * addCharE ((n : ℝ) * x r)‖ := by rw [hL_eq]
        _ ≤ ∑ n ∈ Finset.range N, ‖a n * ∑ r : Fin R, c r * addCharE ((n : ℝ) * x r)‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.range N, ‖a n‖ * ‖∑ r : Fin R, c r * addCharE ((n : ℝ) * x r)‖ := by
            apply Finset.sum_congr rfl; intro n _; exact norm_mul _ _
    have hCS : L ^ 2 ≤ (∑ n ∈ Finset.range N, ‖a n‖ ^ 2) *
        (∑ n ∈ Finset.range N, ‖∑ r : Fin R, c r * addCharE ((n : ℝ) * x r)‖ ^ 2) := by
      calc L ^ 2 ≤ (∑ n ∈ Finset.range N, ‖a n‖ * ‖∑ r : Fin R, c r * addCharE ((n : ℝ) * x r)‖) ^ 2 :=
            pow_le_pow_left₀ hL_nn hL_le 2
        _ ≤ (∑ n ∈ Finset.range N, ‖a n‖ ^ 2) *
            (∑ n ∈ Finset.range N, ‖∑ r : Fin R, c r * addCharE ((n : ℝ) * x r)‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hdual := weighted_large_sieve_dual N x hx0 hx1 hinj δ hδ_pos hδ_le c
    have hc_sum : ∑ r : Fin R, w r * ‖c r‖ ^ 2 = L := by
      simp only [L]
      apply Finset.sum_congr rfl; intro r _
      simp only [c, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (hw_pos r).le]
      field_simp [(hw_pos r).ne']
    have hLsq : L ^ 2 ≤ (∑ n ∈ Finset.range N, ‖a n‖ ^ 2) * L := by
      calc L ^ 2 ≤ (∑ n ∈ Finset.range N, ‖a n‖ ^ 2) *
            (∑ n ∈ Finset.range N, ‖∑ r : Fin R, c r * addCharE ((n : ℝ) * x r)‖ ^ 2) := hCS
        _ ≤ (∑ n ∈ Finset.range N, ‖a n‖ ^ 2) * (∑ r : Fin R, w r * ‖c r‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hdual (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        _ = (∑ n ∈ Finset.range N, ‖a n‖ ^ 2) * L := by rw [hc_sum]
    change L ≤ _
    nlinarith

/-- Orthogonality of `e(b * d / p)` summed over `b ∈ range p`. -/
private lemma sum_addCharE_div_nat (p : ℕ) (hp : 0 < p) (d : ℤ) :
    ∑ b ∈ Finset.range p, addCharE ((b : ℝ) * (d : ℝ) / (p : ℝ)) =
      if (p : ℤ) ∣ d then (p : ℂ) else 0 := by
  split_ifs with hd
  · obtain ⟨k, hk⟩ := hd
    have hterm : ∀ b ∈ Finset.range p, addCharE ((b : ℝ) * (d : ℝ) / (p : ℝ)) = 1 := by
      intro b _
      have heq : (b : ℝ) * (d : ℝ) / (p : ℝ) = ((b * k : ℤ) : ℝ) := by
        rw [hk]; push_cast
        have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
        field_simp [hpR]
      rw [heq, addCharE_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · -- Multiply by (1 - e(d / p)) ≠ 0 and telescope!
    have hne : addCharE ((d : ℝ) / (p : ℝ)) ≠ 1 := by
      intro h1
      simp only [addCharE] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2 : (2 * Real.pi * ((d : ℝ) / (p : ℝ)) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        simpa [Complex.ofReal_mul, Complex.ofReal_div] using hk
      have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
      have h3 : ((d : ℝ) / (p : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_right_cancel₀ hpiI
        linear_combination h2
      have h4 : (d : ℝ) / (p : ℝ) = (k : ℝ) := by exact_mod_cast h3
      have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have h5 : (d : ℝ) = (p : ℝ) * (k : ℝ) := by rwa [div_eq_iff hpR, mul_comm] at h4
      have h6 : d = (p : ℤ) * k := by exact_mod_cast h5
      exact hd ⟨k, h6⟩
    have hmul : (addCharE ((d : ℝ) / (p : ℝ)) - 1) *
        ∑ b ∈ Finset.range p, addCharE ((b : ℝ) * (d : ℝ) / (p : ℝ)) = 0 := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      have hshift : ∑ b ∈ Finset.range p, addCharE ((d : ℝ) / (p : ℝ)) * addCharE ((b : ℝ) * (d : ℝ) / (p : ℝ)) =
          ∑ b ∈ Finset.range p, addCharE (((b + 1 : ℕ) : ℝ) * (d : ℝ) / (p : ℝ)) := by
        apply Finset.sum_congr rfl; intro b _
        rw [← addCharE_add]; congr 1; push_cast; ring
      rw [hshift]
      have htele : ∀ M : ℕ,
          (∑ b ∈ Finset.range M, addCharE (((b + 1 : ℕ) : ℝ) * (d : ℝ) / (p : ℝ))) -
          (∑ b ∈ Finset.range M, addCharE ((b : ℝ) * (d : ℝ) / (p : ℝ))) =
          addCharE ((M : ℝ) * (d : ℝ) / (p : ℝ)) - 1 := by
        intro M
        induction M with
        | zero => simp [addCharE_zero]
        | succ m ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          linear_combination ih
      rw [htele p]
      have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have heq : (p : ℝ) * (d : ℝ) / (p : ℝ) = (d : ℝ) := by field_simp [hpR]
      rw [heq, addCharE_int, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

/-- Single-prime weighted sieve lower bound: if `𝒜` avoids a residue class `r_p mod p`, then for any
complex weights `w : ℕ → ℂ`,
`∑_{b ∈ Ico 1 p} ‖∑_{m ∈ 𝒜} w m * e(m * b / p)‖^2 ≥ (1 / (p - 1)) * ‖∑_{m ∈ 𝒜} w m‖^2`. -/
private lemma prime_sieve_lower_bound (p : ℕ) (hp : p.Prime) (𝒜 : Finset ℕ) (w : ℕ → ℂ)
    (rp : ℕ) (havoid : ∀ m ∈ 𝒜, m % p ≠ rp % p) :
    (1 / ((p - 1 : ℕ) : ℝ)) * ‖∑ m ∈ 𝒜, w m‖ ^ 2 ≤
      ∑ b ∈ Finset.Ico 1 p, ‖∑ m ∈ 𝒜, w m * addCharE ((m : ℝ) * (b : ℝ) / (p : ℝ))‖ ^ 2 := by
  have hp_pos : 0 < p := hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  -- Group by residue class c mod p
  let W : ℕ → ℂ := fun c => ∑ m ∈ 𝒜.filter (fun m => m % p = c), w m
  have hW_zero : W (rp % p) = 0 := by
    simp only [W]
    have hemp : 𝒜.filter (fun m => m % p = rp % p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; exact havoid
    rw [hemp, Finset.sum_empty]
  have hW_sum : ∑ c ∈ Finset.range p, W c = ∑ m ∈ 𝒜, w m :=
    Finset.sum_fiberwise_of_maps_to (g := fun m => m % p)
      (fun m _ => Finset.mem_range.mpr (Nat.mod_lt m hp_pos)) w
  have hS_eq : ∀ b : ℕ,
      ∑ m ∈ 𝒜, w m * addCharE ((m : ℝ) * (b : ℝ) / (p : ℝ)) =
      ∑ c ∈ Finset.range p, W c * addCharE ((c : ℝ) * (b : ℝ) / (p : ℝ)) := by
    intro b
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun m => m % p)
      (fun m _ => Finset.mem_range.mpr (Nat.mod_lt m hp_pos))]
    apply Finset.sum_congr rfl; intro c _
    simp only [W, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro m hm
    rw [Finset.mem_filter] at hm
    congr 1
    have hmod : (m : ℝ) * (b : ℝ) / (p : ℝ) - (c : ℝ) * (b : ℝ) / (p : ℝ) = (((m / p * b : ℕ) : ℤ) : ℝ) := by
      have hdiv_nat : p * (m / p) + c = m := by
        have := Nat.div_add_mod m p
        rw [hm.2] at this
        exact this
      have hdiv : (m : ℝ) = (p : ℝ) * ((m / p : ℕ) : ℝ) + (c : ℝ) := by
        exact_mod_cast hdiv_nat.symm
      rw [Int.cast_natCast, Nat.cast_mul]
      nth_rw 1 [hdiv]
      have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
      field_simp [hpR]; ring
    have heq : (m : ℝ) * (b : ℝ) / (p : ℝ) = (c : ℝ) * (b : ℝ) / (p : ℝ) + (((m / p * b : ℕ) : ℤ) : ℝ) := by
      linarith
    rw [heq, addCharE_add, addCharE_int, mul_one]
  -- Parseval on Z/pZ
  have hparseval : ∑ b ∈ Finset.range p, ‖∑ m ∈ 𝒜, w m * addCharE ((m : ℝ) * (b : ℝ) / (p : ℝ))‖ ^ 2 =
      (p : ℝ) * ∑ c ∈ Finset.range p, ‖W c‖ ^ 2 := by
    have hC : ((∑ b ∈ Finset.range p, ‖∑ m ∈ 𝒜, w m * addCharE ((m : ℝ) * (b : ℝ) / (p : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        (((p : ℝ) * ∑ c ∈ Finset.range p, ‖W c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      simp_rw [hS_eq]
      have h1 : ∀ b : ℕ, ((‖∑ c ∈ Finset.range p, W c * addCharE ((c : ℝ) * (b : ℝ) / (p : ℝ))‖ ^ 2 : ℝ) : ℂ) =
          ∑ c1 ∈ Finset.range p, ∑ c2 ∈ Finset.range p,
            W c1 * star (W c2) * addCharE ((b : ℝ) * (((c1 : ℤ) - (c2 : ℤ) : ℤ) : ℝ) / (p : ℝ)) := by
        intro b
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def,
          Complex.star_def, map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro c1 _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro c2 _
        rw [map_mul, ← Complex.star_def, ← addCharE_neg]
        have he : addCharE ((c1 : ℝ) * (b : ℝ) / (p : ℝ)) * addCharE (-((c2 : ℝ) * (b : ℝ) / (p : ℝ))) =
            addCharE ((b : ℝ) * (((c1 : ℤ) - (c2 : ℤ) : ℤ) : ℝ) / (p : ℝ)) := by
          rw [← addCharE_add]; congr 1; push_cast; ring
        calc W c1 * addCharE ((c1 : ℝ) * (b : ℝ) / (p : ℝ)) *
              (star (W c2) * addCharE (-((c2 : ℝ) * (b : ℝ) / (p : ℝ))))
            = W c1 * star (W c2) *
              (addCharE ((c1 : ℝ) * (b : ℝ) / (p : ℝ)) * addCharE (-((c2 : ℝ) * (b : ℝ) / (p : ℝ)))) := by ring
          _ = _ := by rw [he]
      simp_rw [h1]
      rw [Finset.sum_comm]
      have hinner : ∀ c1 ∈ Finset.range p,
          ∑ b ∈ Finset.range p, ∑ c2 ∈ Finset.range p,
            W c1 * star (W c2) * addCharE ((b : ℝ) * (((c1 : ℤ) - (c2 : ℤ) : ℤ) : ℝ) / (p : ℝ)) =
          (p : ℂ) * ((‖W c1‖ ^ 2 : ℝ) : ℂ) := by
        intro c1 hc1
        rw [Finset.mem_range] at hc1
        rw [Finset.sum_comm]
        have hterm : ∀ c2 ∈ Finset.range p,
            ∑ b ∈ Finset.range p,
              W c1 * star (W c2) * addCharE ((b : ℝ) * (((c1 : ℤ) - (c2 : ℤ) : ℤ) : ℝ) / (p : ℝ)) =
            if c2 = c1 then (p : ℂ) * ((‖W c1‖ ^ 2 : ℝ) : ℂ) else 0 := by
          intro c2 hc2
          rw [Finset.mem_range] at hc2
          rw [← Finset.mul_sum, sum_addCharE_div_nat p hp_pos ((c1 : ℤ) - (c2 : ℤ))]
          have hiff : (p : ℤ) ∣ ((c1 : ℤ) - (c2 : ℤ)) ↔ c2 = c1 := by
            constructor
            · rintro ⟨k, hk⟩
              have hk0 : k = 0 := by nlinarith
              subst hk0; omega
            · rintro rfl; simp
          by_cases heq : c2 = c1
          · rw [if_pos (hiff.mpr heq), if_pos heq, heq]
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
          · rw [if_neg (mt hiff.mp heq), if_neg heq, mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range p) c1,
          if_pos (Finset.mem_range.mpr hc1)]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      push_cast; rfl
    exact_mod_cast hC
  -- Cauchy-Schwarz on (range p).erase (rp % p)
  have hmem_rp : rp % p ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt rp hp_pos)
  have hcard_er : ((Finset.range p).erase (rp % p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem hmem_rp, Finset.card_range]
  have hCS : ‖∑ m ∈ 𝒜, w m‖ ^ 2 ≤ ((p - 1 : ℕ) : ℝ) * ∑ c ∈ Finset.range p, ‖W c‖ ^ 2 := by
    have hsum_er : ∑ c ∈ (Finset.range p).erase (rp % p), W c = ∑ m ∈ 𝒜, w m := by
      have h1 := Finset.add_sum_erase (Finset.range p) W hmem_rp
      rw [hW_zero, zero_add] at h1
      rw [h1, hW_sum]
    have hnorm_le : ‖∑ m ∈ 𝒜, w m‖ ≤ ∑ c ∈ (Finset.range p).erase (rp % p), 1 * ‖W c‖ := by
      rw [← hsum_er]
      simpa only [one_mul] using norm_sum_le ((Finset.range p).erase (rp % p)) W
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq ((Finset.range p).erase (rp % p)) (fun _ => (1 : ℝ)) (fun c => ‖W c‖)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_er] at hsq
    have hsum_sq : ∑ c ∈ (Finset.range p).erase (rp % p), ‖W c‖ ^ 2 = ∑ c ∈ Finset.range p, ‖W c‖ ^ 2 := by
      have h1 := Finset.add_sum_erase (Finset.range p) (fun c => ‖W c‖ ^ 2) hmem_rp
      rw [hW_zero, norm_zero, zero_pow (by norm_num), zero_add] at h1
      exact h1
    rw [hsum_sq] at hsq
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hsq
  -- Split range p into {0} ∪ Ico 1 p
  have hsplit : ∑ b ∈ Finset.range p, ‖∑ m ∈ 𝒜, w m * addCharE ((m : ℝ) * (b : ℝ) / (p : ℝ))‖ ^ 2 =
      ‖∑ m ∈ 𝒜, w m‖ ^ 2 +
      ∑ b ∈ Finset.Ico 1 p, ‖∑ m ∈ 𝒜, w m * addCharE ((m : ℝ) * (b : ℝ) / (p : ℝ))‖ ^ 2 := by
    have hset : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext b; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hset, Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, mul_zero, zero_div, addCharE_zero, mul_one]
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hge : (p : ℝ) / ((p - 1 : ℕ) : ℝ) * ‖∑ m ∈ 𝒜, w m‖ ^ 2 ≤
      ‖∑ m ∈ 𝒜, w m‖ ^ 2 +
      ∑ b ∈ Finset.Ico 1 p, ‖∑ m ∈ 𝒜, w m * addCharE ((m : ℝ) * (b : ℝ) / (p : ℝ))‖ ^ 2 := by
    rw [← hsplit, hparseval, div_mul_eq_mul_div, div_le_iff₀ hp1_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) p]
  have hfrac : (p : ℝ) / ((p - 1 : ℕ) : ℝ) - 1 = 1 / ((p - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have hp1 : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      linarith
    field_simp [hp1]; ring
  nlinarith

/-- Squarefree CRT sieve lower bound: for any squarefree `q ≥ 1` whose prime factors all have
an avoided residue class for `𝒜`,
`∑_{b < q, (b, q) = 1} ‖∑_{m ∈ 𝒜} e(m * b / q)‖^2 ≥ |𝒜|^2 / φ(q)`. -/
private lemma sqfree_sieve_lower_bound (𝒜 : Finset ℕ) (q : ℕ) (hq : 1 ≤ q) (hsq : Squarefree q)
    (havoid : ∀ p : ℕ, p.Prime → p ∣ q → ∃ rp : ℕ, ∀ m ∈ 𝒜, m % p ≠ rp % p) :
    (𝒜.card : ℝ) ^ 2 / (q.totient : ℝ) ≤
      ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        ‖∑ m ∈ 𝒜, addCharE ((m : ℝ) * (b : ℝ) / (q : ℝ))‖ ^ 2 := by
  -- Stronger statement with arbitrary weights `w : ℕ → ℂ` for clean induction on `q`
  suffices hgen : ∀ q : ℕ, 1 ≤ q → Squarefree q →
      (∀ p : ℕ, p.Prime → p ∣ q → ∃ rp : ℕ, ∀ m ∈ 𝒜, m % p ≠ rp % p) →
      ∀ w : ℕ → ℂ,
      ‖∑ m ∈ 𝒜, w m‖ ^ 2 / (q.totient : ℝ) ≤
        ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
          ‖∑ m ∈ 𝒜, w m * addCharE ((m : ℝ) * (b : ℝ) / (q : ℝ))‖ ^ 2 by
    have h1 := hgen q hq hsq havoid (fun _ => 1)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast, one_mul] at h1
    exact h1
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq1 hq_sq hq_av w
    by_cases hq_eq1 : q = 1
    · subst hq_eq1
      have hset : (Finset.range 1).filter (fun b => Nat.Coprime b 1) = {0} := by
        ext b; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro h; omega
        · intro h; subst h; exact ⟨by omega, Nat.coprime_one_right 0⟩
      rw [hset, Finset.sum_singleton, Nat.totient_one]
      simp [addCharE_zero]
    · -- Split off minimal prime factor p of q: q = p * q'
      set p := q.minFac
      have hp : p.Prime := Nat.minFac_prime hq_eq1
      have hp_dvd : p ∣ q := Nat.minFac_dvd q
      set q' := q / p
      have hq_mul : q = p * q' := (Nat.mul_div_cancel' hp_dvd).symm
      have hq'_pos : 1 ≤ q' :=
        Nat.pos_of_ne_zero (n := q') (fun h0 => by rw [h0, mul_zero] at hq_mul; omega)
      have hp_ndvd : ¬ p ∣ q' := by
        intro hd
        have hpp : p * p ∣ q := by
          obtain ⟨k, hk⟩ := hd
          exact ⟨k, by rw [hq_mul, hk]; ring⟩
        exact hp.not_isUnit (hq_sq p hpp)
      have hcop : Nat.Coprime p q' := (hp.coprime_iff_not_dvd).mpr hp_ndvd
      have hq'_sq : Squarefree q' := by
        intro d hd
        exact hq_sq d (dvd_trans hd (dvd_of_mul_left_eq p hq_mul.symm))
      have hq'_lt : q' < q := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hq'_av : ∀ r : ℕ, r.Prime → r ∣ q' → ∃ rr : ℕ, ∀ m ∈ 𝒜, m % r ≠ rr % r :=
        fun r hr hd => hq_av r hr (dvd_trans hd (dvd_of_mul_left_eq p hq_mul.symm))
      obtain ⟨rp, hrp⟩ := hq_av p hp hp_dvd
      -- CRT bijection: (Ico 1 p) ×ˢ red(q') -> red(p * q'), (b1, b2) ↦ (b1 * q' + b2 * p) % (p * q')
      let redQ := (Finset.range q).filter (fun b => Nat.Coprime b q)
      let redQ' := (Finset.range q').filter (fun b => Nat.Coprime b q')
      let dom := (Finset.Ico 1 p) ×ˢ redQ'
      let phi : ℕ × ℕ → ℕ := fun ab => (ab.1 * q' + ab.2 * p) % q
      have hphi_mem : ∀ ab ∈ dom, phi ab ∈ redQ := by
        intro ⟨b1, b2⟩ hab
        simp only [dom, Finset.mem_product, Finset.mem_Ico, redQ', Finset.mem_filter,
          Finset.mem_range] at hab
        simp only [redQ, Finset.mem_filter, Finset.mem_range, phi]
        refine ⟨Nat.mod_lt _ (by omega), ?_⟩
        rw [hq_mul, Nat.coprime_mul_iff_right]
        constructor
        · have hmod : (b1 * q' + b2 * p) % (p * q') % p = (b1 * q') % p := by
            have h1 : (b1 * q' + b2 * p) % (p * q') ≡ b1 * q' + b2 * p [MOD p] :=
              (Nat.mod_modEq (b1 * q' + b2 * p) (p * q')).of_dvd (dvd_mul_right p q')
            have h2 : (b1 * q' + b2 * p) % p = (b1 * q') % p := Nat.add_mul_mod_self_right _ _ _
            exact h1.trans h2
          have hcop1 : Nat.Coprime (b1 * q') p :=
            ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hab.1.1 hab.1.2)).symm.mul_left hcop.symm
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
          exact hcop1.gcd_eq_one
        · have hmod : (b1 * q' + b2 * p) % (p * q') % q' = (b2 * p) % q' := by
            have h1 : (b1 * q' + b2 * p) % (p * q') ≡ b1 * q' + b2 * p [MOD q'] :=
              (Nat.mod_modEq (b1 * q' + b2 * p) (p * q')).of_dvd (dvd_mul_left q' p)
            have h2 : (b1 * q' + b2 * p) % q' = (b2 * p) % q' := Nat.mul_add_mod_self_right _ _ _
            exact h1.trans h2
          have hcop2 : Nat.Coprime (b2 * p) q' := hab.2.2.mul_left hcop
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
          exact hcop2.gcd_eq_one
      have hphi_inj : Set.InjOn phi (dom : Set (ℕ × ℕ)) := by
        intro ⟨b1, b2⟩ h1 ⟨b1', b2'⟩ h2 heq
        simp only [Finset.mem_coe, dom, Finset.mem_product, Finset.mem_Ico, redQ', Finset.mem_filter,
          Finset.mem_range] at h1 h2
        simp only [phi] at heq
        have hmod_pq : b1 * q' + b2 * p ≡ b1' * q' + b2' * p [MOD p * q'] := by
          change (b1 * q' + b2 * p) % (p * q') = (b1' * q' + b2' * p) % (p * q')
          rwa [← hq_mul]
        have hmod_p : b1 * q' ≡ b1' * q' [MOD p] := by
          have h0 := hmod_pq.of_dvd (dvd_mul_right p q')
          change (b1 * q' + b2 * p) % p = (b1' * q' + b2' * p) % p at h0
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at h0
          exact h0
        have hb1 : b1 = b1' := by
          have hc := Nat.ModEq.cancel_right_of_coprime hcop hmod_p
          change b1 % p = b1' % p at hc
          rwa [Nat.mod_eq_of_lt h1.1.2, Nat.mod_eq_of_lt h2.1.2] at hc
        have hmod_q' : b2 * p ≡ b2' * p [MOD q'] := by
          have h0 := hmod_pq.of_dvd (dvd_mul_left q' p)
          change (b1 * q' + b2 * p) % q' = (b1' * q' + b2' * p) % q' at h0
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right] at h0
          exact h0
        have hb2 : b2 = b2' := by
          have hc := Nat.ModEq.cancel_right_of_coprime hcop.symm hmod_q'
          change b2 % q' = b2' % q' at hc
          rwa [Nat.mod_eq_of_lt h1.2.1, Nat.mod_eq_of_lt h2.2.1] at hc
        exact Prod.ext hb1 hb2
      have hcard_red : ∀ n : ℕ, ((Finset.range n).filter (fun b => Nat.Coprime b n)).card = n.totient := by
        intro n
        rw [Nat.totient]
        congr 1; ext b; simp [Nat.coprime_comm]
      have hcard_eq : dom.card = redQ.card := by
        simp only [dom, redQ, redQ', Finset.card_product, Nat.card_Ico, hcard_red]
        rw [hq_mul, Nat.totient_mul hcop, Nat.totient_prime hp]
      have himg : dom.image phi = redQ :=
        Finset.eq_of_subset_of_card_le
          (Finset.image_subset_iff.mpr hphi_mem)
          (by rw [Finset.card_image_of_injOn hphi_inj, hcard_eq])
      have hsum_crt :
          ∑ b ∈ redQ, ‖∑ m ∈ 𝒜, w m * addCharE ((m : ℝ) * (b : ℝ) / (q : ℝ))‖ ^ 2 =
          ∑ b2 ∈ redQ', ∑ b1 ∈ Finset.Ico 1 p,
            ‖∑ m ∈ 𝒜, (w m * addCharE ((m : ℝ) * (b2 : ℝ) / (q' : ℝ))) *
              addCharE ((m : ℝ) * (b1 : ℝ) / (p : ℝ))‖ ^ 2 := by
        rw [← himg, Finset.sum_image (fun x hx y hy h => hphi_inj hx hy h)]
        rw [show dom = (Finset.Ico 1 p) ×ˢ redQ' from rfl, Finset.sum_product_right]
        apply Finset.sum_congr rfl; intro b2 _
        apply Finset.sum_congr rfl; intro b1 _
        congr 1; congr 1
        apply Finset.sum_congr rfl; intro m _
        rw [mul_assoc, ← addCharE_add]
        congr 1
        -- Show m * phi(b1, b2) / q differs from m * b2 / q' + m * b1 / p by an integer
        set k_int : ℕ := (b1 * q' + b2 * p) / q
        have hdiv : b1 * q' + b2 * p = k_int * q + phi (b1, b2) := by
          simp only [phi, k_int]
          have := Nat.div_add_mod (b1 * q' + b2 * p) q
          linarith
        have hdiff : (m : ℝ) * (phi (b1, b2) : ℝ) / (q : ℝ) =
            ((m : ℝ) * (b2 : ℝ) / (q' : ℝ) + (m : ℝ) * (b1 : ℝ) / (p : ℝ)) - (((m * k_int : ℕ) : ℤ) : ℝ) := by
          have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
          have hq'R : (q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hq_eq : (q : ℝ) = (p : ℝ) * (q' : ℝ) := by exact_mod_cast hq_mul
          have hdivR : (b1 : ℝ) * (q' : ℝ) + (b2 : ℝ) * (p : ℝ) = (k_int : ℝ) * (q : ℝ) + (phi (b1, b2) : ℝ) := by
            exact_mod_cast hdiv
          field_simp [hqR, hpR, hq'R]
          push_cast
          rw [hq_eq] at hdivR ⊢
          linear_combination -(m : ℝ) * (p : ℝ) * (q' : ℝ) * hdivR
        rw [hdiff, addCharE_sub_int]
      -- Apply prime_sieve_lower_bound inside and IH outside!
      have hinner : ∀ b2 ∈ redQ',
          (1 / ((p - 1 : ℕ) : ℝ)) * ‖∑ m ∈ 𝒜, w m * addCharE ((m : ℝ) * (b2 : ℝ) / (q' : ℝ))‖ ^ 2 ≤
          ∑ b1 ∈ Finset.Ico 1 p,
            ‖∑ m ∈ 𝒜, (w m * addCharE ((m : ℝ) * (b2 : ℝ) / (q' : ℝ))) *
              addCharE ((m : ℝ) * (b1 : ℝ) / (p : ℝ))‖ ^ 2 :=
        fun b2 _ => prime_sieve_lower_bound p hp 𝒜 (fun m => w m * addCharE ((m : ℝ) * (b2 : ℝ) / (q' : ℝ))) rp hrp
      have hstep1 :
          (1 / ((p - 1 : ℕ) : ℝ)) *
            ∑ b2 ∈ redQ', ‖∑ m ∈ 𝒜, w m * addCharE ((m : ℝ) * (b2 : ℝ) / (q' : ℝ))‖ ^ 2 ≤
          ∑ b ∈ redQ, ‖∑ m ∈ 𝒜, w m * addCharE ((m : ℝ) * (b : ℝ) / (q : ℝ))‖ ^ 2 := by
        rw [hsum_crt, Finset.mul_sum]
        exact Finset.sum_le_sum hinner
      have hstep2 := ih q' hq'_lt hq'_pos hq'_sq hq'_av w
      have htot : (q.totient : ℝ) = ((p - 1 : ℕ) : ℝ) * (q'.totient : ℝ) := by
        rw [hq_mul, Nat.totient_mul hcop, Nat.totient_prime hp]; push_cast; rfl
      calc ‖∑ m ∈ 𝒜, w m‖ ^ 2 / (q.totient : ℝ)
          = (1 / ((p - 1 : ℕ) : ℝ)) * (‖∑ m ∈ 𝒜, w m‖ ^ 2 / (q'.totient : ℝ)) := by
            rw [htot]; ring
        _ ≤ (1 / ((p - 1 : ℕ) : ℝ)) *
            ∑ b2 ∈ redQ', ‖∑ m ∈ 𝒜, w m * addCharE ((m : ℝ) * (b2 : ℝ) / (q' : ℝ))‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hstep2 (by positivity)
        _ ≤ ∑ b ∈ redQ, ‖∑ m ∈ 𝒜, w m * addCharE ((m : ℝ) * (b : ℝ) / (q : ℝ))‖ ^ 2 := hstep1

/-- Weighted Large Sieve arithmetic bound for a sifted subset `𝒜 ⊆ Finset.range N`. -/
theorem farey_weighted_sieve_bound (N Q k : ℕ) (hQ : 1 ≤ Q) (𝒜 : Finset ℕ)
    (h𝒜_sub : 𝒜 ⊆ Finset.range N)
    (havoid : ∀ p : ℕ, p.Prime → p ≤ Q → ¬ p ∣ k → ∃ rp : ℕ, ∀ m ∈ 𝒜, m % p ≠ rp % p) :
    (𝒜.card : ℝ) *
      (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q k ∧ Squarefree q),
        (1 / (q.totient : ℝ)) / ((N : ℝ) + (177 / 100 : ℝ) * (q : ℝ) * (Q : ℝ))) ≤ 1 := by
  by_cases hA0 : 𝒜.card = 0
  · simp [hA0]
  · have hA_pos : (0 : ℝ) < (𝒜.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0)
    -- Construct the finite set P of Farey pairs (q, b) with q ∈ F and b < q, (b, q) = 1
    let F := (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q k ∧ Squarefree q)
    let red : ℕ → Finset ℕ := fun q => (Finset.range q).filter (fun b => Nat.Coprime b q)
    let P : Finset (Σ _ : ℕ, ℕ) := F.sigma red
    let eP := P.equivFin.symm
    let R := P.card
    let x : Fin R → ℝ := fun r => ((eP r).val.2 : ℝ) / ((eP r).val.1 : ℝ)
    let δ : Fin R → ℝ := fun r => 1 / (((eP r).val.1 : ℝ) * (Q : ℝ))
    have hP_prop : ∀ r : Fin R,
        1 ≤ (eP r).val.1 ∧ (eP r).val.1 ≤ Q ∧ (eP r).val.2 < (eP r).val.1 ∧
        Nat.Coprime (eP r).val.2 (eP r).val.1 := by
      intro r
      have hm := (eP r).property
      simp only [P, Finset.mem_sigma, F, Finset.mem_filter, Finset.mem_Icc, red, Finset.mem_range] at hm
      exact ⟨hm.1.1.1, hm.1.1.2, hm.2.1, hm.2.2⟩
    have hx0 : ∀ r, 0 ≤ x r := fun r => by
      simp only [x]; positivity
    have hx1 : ∀ r, x r < 1 := fun r => by
      have hp := hP_prop r
      simp only [x]
      rw [div_lt_one (by exact_mod_cast (by omega : 0 < (eP r).val.1))]
      exact_mod_cast hp.2.2.1
    have hinj : Function.Injective x := by
      intro r s hxy
      have hpr := hP_prop r
      have hps := hP_prop s
      simp only [x] at hxy
      have hqr : ((eP r).val.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hqs : ((eP s).val.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcrossR : ((eP r).val.2 : ℝ) * ((eP s).val.1 : ℝ) = ((eP s).val.2 : ℝ) * ((eP r).val.1 : ℝ) := by
        rwa [div_eq_div_iff hqr hqs] at hxy
      have hcross : (eP r).val.2 * (eP s).val.1 = (eP s).val.2 * (eP r).val.1 := by exact_mod_cast hcrossR
      have hd1 : (eP r).val.1 ∣ (eP s).val.1 := by
        have : (eP r).val.1 ∣ (eP r).val.2 * (eP s).val.1 := ⟨(eP s).val.2, by linarith⟩
        exact (hpr.2.2.2.symm).dvd_of_dvd_mul_left this
      have hd2 : (eP s).val.1 ∣ (eP r).val.1 := by
        have : (eP s).val.1 ∣ (eP s).val.2 * (eP r).val.1 := ⟨(eP r).val.2, by linarith⟩
        exact (hps.2.2.2.symm).dvd_of_dvd_mul_left this
      have hq_eq : (eP r).val.1 = (eP s).val.1 := Nat.dvd_antisymm hd1 hd2
      have hb_eq : (eP r).val.2 = (eP s).val.2 := by
        rw [hq_eq] at hcross
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < (eP s).val.1) hcross
      have hval : (eP r).val = (eP s).val := Sigma.ext hq_eq (heq_of_eq hb_eq)
      exact eP.injective (Subtype.ext hval)
    have hδ_pos : ∀ r, 0 < δ r := fun r => by
      have hp := hP_prop r
      simp only [δ]
      exact div_pos zero_lt_one (mul_pos (by exact_mod_cast (by omega : 0 < (eP r).val.1))
        (by exact_mod_cast (by omega : 0 < Q)))
    have hδ_le : ∀ r s, r ≠ s → δ r ≤ circDist (x r - x s) := by
      intro r s hne
      have hpr := hP_prop r
      have hps := hP_prop s
      obtain ⟨m, hm⟩ := exists_int_circDist_eq (x r - x s)
      rw [hm]
      have hnum_ne : ((eP r).val.2 : ℤ) * ((eP s).val.1 : ℤ) -
          ((eP s).val.2 : ℤ) * ((eP r).val.1 : ℤ) - m * ((eP r).val.1 : ℤ) * ((eP s).val.1 : ℤ) ≠ 0 := by
        intro h0
        have hdiff0 : x r - x s - (m : ℝ) = 0 := by
          simp only [x]
          have hqr : ((eP r).val.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hqs : ((eP s).val.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have h0R : ((eP r).val.2 : ℝ) * ((eP s).val.1 : ℝ) -
              ((eP s).val.2 : ℝ) * ((eP r).val.1 : ℝ) - (m : ℝ) * ((eP r).val.1 : ℝ) * ((eP s).val.1 : ℝ) = 0 := by
            exact_mod_cast h0
          field_simp [hqr, hqs]
          linarith
        have hpos := circDist_pos_of_unit (hx0 r) (hx1 r) (hx0 s) (hx1 s) (fun h => hne (hinj h))
        rw [hm, hdiff0, abs_zero] at hpos
        exact lt_irrefl 0 hpos
      have hnum_ge : (1 : ℝ) ≤ |(((eP r).val.2 : ℤ) * ((eP s).val.1 : ℤ) -
          ((eP s).val.2 : ℤ) * ((eP r).val.1 : ℤ) - m * ((eP r).val.1 : ℤ) * ((eP s).val.1 : ℤ) : ℝ)| := by
        have : (1 : ℤ) ≤ |((eP r).val.2 : ℤ) * ((eP s).val.1 : ℤ) -
            ((eP s).val.2 : ℤ) * ((eP r).val.1 : ℤ) - m * ((eP r).val.1 : ℤ) * ((eP s).val.1 : ℤ)| :=
          Int.one_le_abs hnum_ne
        exact_mod_cast this
      have hqr_pos : (0 : ℝ) < ((eP r).val.1 : ℝ) := by exact_mod_cast (by omega : 0 < (eP r).val.1)
      have hqs_pos : (0 : ℝ) < ((eP s).val.1 : ℝ) := by exact_mod_cast (by omega : 0 < (eP s).val.1)
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
      have hqs_le_Q : ((eP s).val.1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hps.2.1
      have hrew : x r - x s - (m : ℝ) =
          (((eP r).val.2 : ℤ) * ((eP s).val.1 : ℤ) -
           ((eP s).val.2 : ℤ) * ((eP r).val.1 : ℤ) - m * ((eP r).val.1 : ℤ) * ((eP s).val.1 : ℤ) : ℝ) /
          (((eP r).val.1 : ℝ) * ((eP s).val.1 : ℝ)) := by
        simp only [x]; push_cast; field_simp [hqr_pos.ne', hqs_pos.ne']
      rw [hrew, abs_div, abs_of_pos (mul_pos hqr_pos hqs_pos)]
      calc δ r = 1 / (((eP r).val.1 : ℝ) * (Q : ℝ)) := rfl
        _ ≤ 1 / (((eP r).val.1 : ℝ) * ((eP s).val.1 : ℝ)) :=
            one_div_le_one_div_of_le (mul_pos hqr_pos hqs_pos) (mul_le_mul_of_nonneg_left hqs_le_Q hqr_pos.le)
        _ ≤ _ := div_le_div_of_nonneg_right hnum_ge (mul_pos hqr_pos hqs_pos).le
    -- Apply weighted_large_sieve to a m = if m ∈ 𝒜 then 1 else 0
    let a : ℕ → ℂ := fun m => if m ∈ 𝒜 then 1 else 0
    have hLS := weighted_large_sieve N x hx0 hx1 hinj δ hδ_pos hδ_le a
    have hrhs_eq : ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 = (𝒜.card : ℝ) := by
      have h1 : ∀ n : ℕ, ‖a n‖ ^ 2 = if n ∈ 𝒜 then (1 : ℝ) else 0 := by
        intro n; simp only [a]; split_ifs <;> simp
      simp_rw [h1]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr h𝒜_sub,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum_a : ∀ t : ℝ, ∑ n ∈ Finset.range N, a n * addCharE ((n : ℝ) * t) =
        ∑ m ∈ 𝒜, addCharE ((m : ℝ) * t) := by
      intro t
      have h1 : ∀ n : ℕ, a n * addCharE ((n : ℝ) * t) = if n ∈ 𝒜 then addCharE ((n : ℝ) * t) else 0 := by
        intro n; simp only [a]; split_ifs <;> simp
      simp_rw [h1]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr h𝒜_sub]
    rw [hrhs_eq] at hLS
    simp_rw [hsum_a] at hLS
    -- Reindex Fin R back to F.sigma red
    have hlhs_eq :
        ∑ r : Fin R, (1 / ((N : ℝ) + (177 / 100 : ℝ) / δ r)) *
            ‖∑ m ∈ 𝒜, addCharE ((m : ℝ) * x r)‖ ^ 2 =
        ∑ q ∈ F, (1 / ((N : ℝ) + (177 / 100 : ℝ) * (q : ℝ) * (Q : ℝ))) *
            ∑ b ∈ red q, ‖∑ m ∈ 𝒜, addCharE ((m : ℝ) * ((b : ℝ) / (q : ℝ)))‖ ^ 2 := by
      have h1 : ∑ r : Fin R, (1 / ((N : ℝ) + (177 / 100 : ℝ) / δ r)) *
            ‖∑ m ∈ 𝒜, addCharE ((m : ℝ) * x r)‖ ^ 2 =
          ∑ p ∈ P, (1 / ((N : ℝ) + (177 / 100 : ℝ) * (p.1 : ℝ) * (Q : ℝ))) *
            ‖∑ m ∈ 𝒜, addCharE ((m : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ)))‖ ^ 2 := by
        rw [← Finset.sum_coe_sort P]
        refine Fintype.sum_equiv eP _ _ ?_
        intro r
        congr 1
        simp only [δ]
        have hqr : ((eP r).val.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (hP_prop r).1; omega)
        have hQr : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hqr, hQr]
      rw [h1]
      simp only [P, Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro q _
      rw [Finset.mul_sum]
    rw [hlhs_eq] at hLS
    -- Apply sqfree_sieve_lower_bound to each q ∈ F
    have hlow :
        (𝒜.card : ℝ) ^ 2 *
          ∑ q ∈ F, (1 / (q.totient : ℝ)) / ((N : ℝ) + (177 / 100 : ℝ) * (q : ℝ) * (Q : ℝ)) ≤
        ∑ q ∈ F, (1 / ((N : ℝ) + (177 / 100 : ℝ) * (q : ℝ) * (Q : ℝ))) *
          ∑ b ∈ red q, ‖∑ m ∈ 𝒜, addCharE ((m : ℝ) * ((b : ℝ) / (q : ℝ)))‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro q hq
      simp only [F, Finset.mem_filter, Finset.mem_Icc] at hq
      have hq_av : ∀ p : ℕ, p.Prime → p ∣ q → ∃ rp : ℕ, ∀ m ∈ 𝒜, m % p ≠ rp % p := by
        intro p hp hpd
        have hpQ : p ≤ Q := le_trans (Nat.le_of_dvd (by omega) hpd) hq.1.2
        have hpk : ¬ p ∣ k := fun hpk => hp.not_dvd_one (hq.2.1.gcd_eq_one ▸ Nat.dvd_gcd hpd hpk)
        exact havoid p hp hpQ hpk
      have hsb := sqfree_sieve_lower_bound 𝒜 q hq.1.1 hq.2.2 hq_av
      have hrew : ∑ b ∈ red q, ‖∑ m ∈ 𝒜, addCharE ((m : ℝ) * ((b : ℝ) / (q : ℝ)))‖ ^ 2 =
          ∑ b ∈ red q, ‖∑ m ∈ 𝒜, addCharE ((m : ℝ) * (b : ℝ) / (q : ℝ))‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro b _
        congr 1; congr 1; apply Finset.sum_congr rfl; intro m _; rw [mul_div_assoc]
      rw [hrew]
      have hden_nn : 0 ≤ (1 / ((N : ℝ) + (177 / 100 : ℝ) * (q : ℝ) * (Q : ℝ))) := by positivity
      calc (𝒜.card : ℝ) ^ 2 * ((1 / (q.totient : ℝ)) / ((N : ℝ) + (177 / 100 : ℝ) * (q : ℝ) * (Q : ℝ)))
          = (1 / ((N : ℝ) + (177 / 100 : ℝ) * (q : ℝ) * (Q : ℝ))) * ((𝒜.card : ℝ) ^ 2 / (q.totient : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsb hden_nn
    have hcomb : (𝒜.card : ℝ) ^ 2 *
        ∑ q ∈ F, (1 / (q.totient : ℝ)) / ((N : ℝ) + (177 / 100 : ℝ) * (q : ℝ) * (Q : ℝ)) ≤ (𝒜.card : ℝ) :=
      hlow.trans hLS
    nlinarith

/- ### Part 1: Padé Logarithm Bounds and Elementary Fixed-Modulus Sifting (`4 ≤ Y / k ≤ 3500`) -/

/-- Elementary Padé lower bound: `2u / (2 + u) ≤ log(1 + u)` for all `u ≥ 0`. -/
private lemma log_ge_pade {u : ℝ} (hu : 0 ≤ u) :
    2 * u / (2 + u) ≤ Real.log (1 + u) := by
  have hd_all : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s : ℝ => Real.log (1 + s) - 2 * s / (2 + s))
        (t ^ 2 / ((1 + t) * (2 + t) ^ 2)) t := by
    intro t ht
    have hpos1 : 0 < 1 + t := by linarith
    have hpos2 : 0 < 2 + t := by linarith
    have h1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_id' t).const_add (1 : ℝ)).log hpos1.ne'
      exact this.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => 2 * s / (2 + s))
        ((2 * (2 + t) - 2 * t * 1) / (2 + t) ^ 2) t := by
      have ha : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
      have hb : HasDerivAt (fun s : ℝ => 2 + s) 1 t := (hasDerivAt_id' t).const_add (2 : ℝ)
      exact ha.div hb hpos2.ne'
    exact (h1.sub h2).congr_deriv (by field_simp [hpos1.ne', hpos2.ne']; ring)
  have hmono : MonotoneOn (fun t : ℝ => Real.log (1 + t) - 2 * t / (2 + t)) (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun t ht => (hd_all t ht.1).continuousAt.continuousWithinAt
    · exact fun t ht => (hd_all t (interior_subset ht).1).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd_all t ht.1.le).deriv]
      have h1 : 0 < 1 + t := by linarith [ht.1]
      have h2 : 0 < (2 + t) ^ 2 := pow_pos (by linarith [ht.1]) 2
      positivity
  have h0 := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  simp only [add_zero, Real.log_one, mul_zero, zero_div, sub_self] at h0
  linarith

/-- Elementary Padé upper bound: for all `r ≥ 1`,
`log r ≤ (r - 1) * (r ^ 2 + 10 * r + 1) / (6 * r * (r + 1))`. -/
private lemma log_le_pade {r : ℝ} (hr : 1 ≤ r) :
    Real.log r ≤ (r - 1) * (r ^ 2 + 10 * r + 1) / (6 * r * (r + 1)) := by
  let F : ℝ → ℝ := fun t => (1 / 6 : ℝ) * (t + 8 - 1 / t - 16 / (t + 1))
  have hF_eq : ∀ t : ℝ, 0 < t → F t = (t - 1) * (t ^ 2 + 10 * t + 1) / (6 * t * (t + 1)) := by
    intro t ht
    have ht1 : t + 1 ≠ 0 := by linarith
    simp only [F]
    field_simp [ht.ne', ht1]
    ring
  rw [← hF_eq r (by linarith)]
  have hd_all : ∀ t : ℝ, 1 ≤ t →
      HasDerivAt (fun s : ℝ => F s - Real.log s)
        ((t - 1) ^ 4 / (6 * t ^ 2 * (t + 1) ^ 2)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith
    have ht1 : t + 1 ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun s : ℝ => s + 8) 1 t := (hasDerivAt_id' t).add_const (8 : ℝ)
    have hd2 : HasDerivAt (fun s : ℝ => 1 / s) (-1 / t ^ 2) t := by
      have := (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id' t) ht0
      exact this.congr_deriv (by ring)
    have hd3 : HasDerivAt (fun s : ℝ => 16 / (s + 1)) (-16 / (t + 1) ^ 2) t := by
      have := (hasDerivAt_const t (16 : ℝ)).div ((hasDerivAt_id' t).add_const (1 : ℝ)) ht1
      exact this.congr_deriv (by ring)
    have hdF : HasDerivAt F ((1 / 6 : ℝ) * (1 - (-1 / t ^ 2) - (-16 / (t + 1) ^ 2))) t :=
      ((hd1.sub hd2).sub hd3).const_mul (1 / 6 : ℝ)
    exact (hdF.sub (Real.hasDerivAt_log ht0)).congr_deriv (by field_simp [ht0, ht1]; ring)
  have hmono : MonotoneOn (fun t : ℝ => F t - Real.log t) (Set.Icc 1 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 1 r)
    · exact fun t ht => (hd_all t ht.1).continuousAt.continuousWithinAt
    · exact fun t ht => (hd_all t (interior_subset ht).1).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd_all t ht.1.le).deriv]
      positivity
  have h0 := hmono ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
  have hF1 : F 1 = 0 := by simp only [F]; norm_num
  have h1 : F 1 - Real.log 1 = 0 := by rw [hF1, Real.log_one, sub_self]
  linarith

private lemma log_le_of_pow_two {x r : ℝ} (k : ℕ) (hx : x = 2 ^ k * r) (hr : 1 ≤ r) :
    Real.log x ≤ (k : ℝ) * (693147181 / 1000000000 : ℝ) +
      (r - 1) * (r ^ 2 + 10 * r + 1) / (6 * r * (r + 1)) := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hr0 : (0 : ℝ) < r := by linarith
  rw [hx, Real.log_mul h2.ne' hr0.ne', Real.log_pow]
  have hlog2 : Real.log 2 ≤ (693147181 / 1000000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have h1 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (693147181 / 1000000000 : ℝ) :=
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)
  linarith [log_le_pade hr]

private lemma log_ge_of_pow_two_sub {x r : ℝ} (k : ℕ) (hx : x = 2 ^ k / r) (hr : 1 ≤ r) :
    (k : ℝ) * (693147180 / 1000000000 : ℝ) -
      (r - 1) * (r ^ 2 + 10 * r + 1) / (6 * r * (r + 1)) ≤ Real.log x := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hr0 : (0 : ℝ) < r := by linarith
  rw [hx, Real.log_div h2.ne' hr0.ne', Real.log_pow]
  have hlog2 : (693147180 / 1000000000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : (k : ℝ) * (693147180 / 1000000000 : ℝ) ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)
  linarith [log_le_pade hr]

private lemma log_ge_of_pow_two_add {x r : ℝ} (k : ℕ) (hx : x = 2 ^ k * r) (hr : 1 ≤ r) :
    (k : ℝ) * (693147180 / 1000000000 : ℝ) + 2 * (r - 1) / (r + 1) ≤ Real.log x := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hr0 : (0 : ℝ) < r := by linarith
  rw [hx, Real.log_mul h2.ne' hr0.ne', Real.log_pow]
  have hlog2 : (693147180 / 1000000000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : (k : ℝ) * (693147180 / 1000000000 : ℝ) ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)
  have h2' := log_ge_pade (u := r - 1) (by linarith)
  have hrew1 : 1 + (r - 1) = r := by ring
  have hrew2 : 2 + (r - 1) = r + 1 := by ring
  rw [hrew1, hrew2] at h2'
  linarith

/-- Any subset of `Finset.Ioc B (B + Y)` whose elements are pairwise congruent mod `D > 0`
has cardinality at most `Y / D + 1`. -/
private lemma card_congr_in_Ioc_le (B Y D : ℕ) (hD : 0 < D) (A : Finset ℕ)
    (hA_sub : A ⊆ Finset.Ioc B (B + Y))
    (hA_mod : ∀ x ∈ A, ∀ y ∈ A, x ≡ y [MOD D]) :
    (A.card : ℝ) ≤ (Y : ℝ) / (D : ℝ) + 1 := by
  by_cases hA : A = ∅
  · subst hA; simp; positivity
  · have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
    set m₀ := A.min' hne
    have hm₀_mem : m₀ ∈ A := Finset.min'_mem A hne
    have hm₀_ioc := Finset.mem_Ioc.mp (hA_sub hm₀_mem)
    have hinj : Set.InjOn (fun x => (x - m₀) / D) (A : Set ℕ) := by
      intro x hx y hy heq
      have hx_ge : m₀ ≤ x := Finset.min'_le A x hx
      have hy_ge : m₀ ≤ y := Finset.min'_le A y hy
      have hdx : D ∣ (x - m₀) := by
        have hm := hA_mod x hx m₀ hm₀_mem
        exact (Nat.modEq_iff_dvd' hx_ge).mp hm.symm
      have hdy : D ∣ (y - m₀) := by
        have hm := hA_mod y hy m₀ hm₀_mem
        exact (Nat.modEq_iff_dvd' hy_ge).mp hm.symm
      have hx_eq : D * ((x - m₀) / D) = x - m₀ := Nat.mul_div_cancel' hdx
      have hy_eq : D * ((y - m₀) / D) = y - m₀ := Nat.mul_div_cancel' hdy
      dsimp only at heq
      rw [heq] at hx_eq
      omega
    have hmaps : ∀ x ∈ A, (x - m₀) / D ∈ Finset.range (Y / D + 1) := by
      intro x hx
      have hx_ioc := Finset.mem_Ioc.mp (hA_sub hx)
      rw [Finset.mem_range]
      have hle : x - m₀ ≤ Y := by omega
      have hdiv_le : (x - m₀) / D ≤ Y / D := Nat.div_le_div_right hle
      omega
    have hcard : A.card ≤ Y / D + 1 := by
      calc A.card = (A.image (fun x => (x - m₀) / D)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (Y / D + 1)).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
        _ = Y / D + 1 := Finset.card_range _
    have hdivR : ((Y / D : ℕ) : ℝ) ≤ (Y : ℝ) / (D : ℝ) := Nat.cast_div_le
    have hcardR : (A.card : ℝ) ≤ ((Y / D : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    linarith

/-- Totient product of a finite set of distinct primes. -/
private lemma totient_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, p).totient = ∏ p ∈ P, (p - 1) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hqp : q.Prime := hs q hq
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact (Nat.coprime_primes hp hqp).mpr hne
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
      Nat.totient_prime hp, ih hs]

/-- Elementary fixed-modulus sifting bound uniform over ALL `k ≥ 1`:
`(φ(k) / k) * |S| ≤ (∏_{p ∈ P} (1 - 1/p)) * (Y / k) + (∏_{p ∈ P} (p - 1)) + |P|`. -/
private lemma card_primes_sift_fixed (B Y k a : ℕ) (hk : 0 < k) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    ((k.totient : ℝ) / (k : ℝ)) *
      (((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card : ℝ) ≤
      (∏ p ∈ P, (1 - 1 / (p : ℝ))) * ((Y : ℝ) / (k : ℝ)) +
      (∏ p ∈ P, ((p : ℝ) - 1)) + (P.card : ℝ) := by
  classical
  set S := (Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])
  set P_div := P.filter (fun p => p ∣ k)
  set P_cop := P.filter (fun p => ¬ p ∣ k)
  set M := ∏ p ∈ P_cop, p
  have hP_cop_pr : ∀ p ∈ P_cop, p.Prime := fun p hp => hP p (Finset.mem_filter.mp hp).1
  have hM_pos : 0 < M := Finset.prod_pos (fun p hp => (hP_cop_pr p hp).pos)
  have hM_cop : Nat.Coprime M k := by
    apply Nat.Coprime.prod_left
    intro p hp
    have hp_pr := hP_cop_pr p hp
    have hp_ndvd : ¬ p ∣ k := (Finset.mem_filter.mp hp).2
    exact (hp_pr.coprime_iff_not_dvd).mpr hp_ndvd
  -- Split S into S ∩ P_cop and S \ P_cop
  have hS_split : S.card ≤ P_cop.card + (S \ P_cop).card := by
    have h1 : S ⊆ P_cop ∪ (S \ P_cop) := by
      intro x hx; by_cases h : x ∈ P_cop <;> simp [hx, h]
    exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  -- Bound (S \ P_cop).card by M.totient * (Y / (k * M) + 1)
  let redM := (Finset.range M).filter (fun r => Nat.Coprime r M)
  have hS_sdiff_maps : ∀ p ∈ S \ P_cop, p % M ∈ redM := by
    intro p hp
    simp only [Finset.mem_sdiff, S, Finset.mem_filter, redM, Finset.mem_range] at hp ⊢
    refine ⟨Nat.mod_lt p hM_pos, ?_⟩
    have hcop_pM : Nat.Coprime p M := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hq_pr := hP_cop_pr q hq
      have hne : p ≠ q := fun h => hp.2 (h ▸ hq)
      exact (Nat.coprime_primes hp.1.2.1 hq_pr).mpr hne
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop_pM.gcd_eq_one
  have hcard_sdiff : ((S \ P_cop).card : ℝ) ≤ (M.totient : ℝ) * ((Y : ℝ) / ((k : ℝ) * (M : ℝ)) + 1) := by
    have hfib : (S \ P_cop).card = ∑ r ∈ redM, ((S \ P_cop).filter (fun p => p % M = r)).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := fun p => p % M) (s := S \ P_cop) (t := redM) hS_sdiff_maps
      exact h1
    rw [hfib, Nat.cast_sum]
    have hterm : ∀ r ∈ redM,
        (((S \ P_cop).filter (fun p => p % M = r)).card : ℝ) ≤ (Y : ℝ) / ((k : ℝ) * (M : ℝ)) + 1 := by
      intro r _
      have hle := card_congr_in_Ioc_le B Y (k * M) (mul_pos hk hM_pos)
        ((S \ P_cop).filter (fun p => p % M = r))
        (by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_sdiff, S] at hp
          exact hp.1.1.1)
        (by
          intro x hx y hy
          simp only [Finset.mem_filter, Finset.mem_sdiff, S] at hx hy
          have hmod_k : x ≡ y [MOD k] := hx.1.1.2.2.trans hy.1.1.2.2.symm
          have hmod_M : x ≡ y [MOD M] := hx.2.trans hy.2.symm
          exact (Nat.modEq_and_modEq_iff_modEq_mul hM_cop.symm).mp ⟨hmod_k, hmod_M⟩)
      simpa only [Nat.cast_mul] using hle
    calc ∑ r ∈ redM, (((S \ P_cop).filter (fun p => p % M = r)).card : ℝ)
        ≤ ∑ _r ∈ redM, ((Y : ℝ) / ((k : ℝ) * (M : ℝ)) + 1) := Finset.sum_le_sum hterm
      _ = (redM.card : ℝ) * ((Y : ℝ) / ((k : ℝ) * (M : ℝ)) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (M.totient : ℝ) * ((Y : ℝ) / ((k : ℝ) * (M : ℝ)) + 1) := by
          congr 1; exact_mod_cast (by
            rw [Nat.totient]; congr 1; ext b; simp [redM, Nat.coprime_comm] : redM.card = M.totient)
  have hS_le : (S.card : ℝ) ≤ ((M.totient : ℝ) / (M : ℝ)) * ((Y : ℝ) / (k : ℝ)) +
      (M.totient : ℝ) + (P_cop.card : ℝ) := by
    have h1 : (S.card : ℝ) ≤ (P_cop.card : ℝ) + ((S \ P_cop).card : ℝ) := by exact_mod_cast hS_split
    have hrew : (M.totient : ℝ) * ((Y : ℝ) / ((k : ℝ) * (M : ℝ)) + 1) =
        ((M.totient : ℝ) / (M : ℝ)) * ((Y : ℝ) / (k : ℝ)) + (M.totient : ℝ) := by
      have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
      field_simp [hkR, hMR]
    linarith
  -- Bound φ(k) / k <= ∏_{p ∈ P_div} (1 - 1/p)
  have hphi_k_le : (k.totient : ℝ) / (k : ℝ) ≤ ∏ p ∈ P_div, (1 - 1 / (p : ℝ)) := by
    have htot_eq : (k.totient : ℝ) / (k : ℝ) = ∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ)) := by
      have h1 := Nat.totient_eq_mul_prod_factors k
      have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have h2 : (k.totient : ℝ) = (k : ℝ) * ∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ)) := by
        have hq := congrArg (fun q : ℚ => (q : ℝ)) h1
        simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
          Rat.cast_inv, one_div] using hq
      rw [h2, mul_div_cancel_left₀ _ hkR]
    rw [htot_eq]
    have hsub : P_div ⊆ k.primeFactors := by
      intro p hp
      simp only [P_div, Finset.mem_filter] at hp
      exact Nat.mem_primeFactors.mpr ⟨hP p hp.1, hp.2, hk.ne'⟩
    have hprod_split : ∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ)) =
        (∏ p ∈ P_div, (1 - 1 / (p : ℝ))) * (∏ p ∈ k.primeFactors \ P_div, (1 - 1 / (p : ℝ))) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    rw [hprod_split]
    have hle1 : ∏ p ∈ k.primeFactors \ P_div, (1 - 1 / (p : ℝ)) ≤ 1 := by
      apply Finset.prod_le_one
      · intro p hp
        have hpr := (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).1
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
        linarith
      · intro p hp
        have hpr := (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).1
        have : 0 ≤ 1 / (p : ℝ) := by positivity
        linarith
    have hnn : 0 ≤ ∏ p ∈ P_div, (1 - 1 / (p : ℝ)) := by
      apply Finset.prod_nonneg; intro p hp
      have hpr := hP p (Finset.mem_filter.mp hp).1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      linarith
    nlinarith
  have hphi_M_eq : (M.totient : ℝ) / (M : ℝ) = ∏ p ∈ P_cop, (1 - 1 / (p : ℝ)) := by
    have h1 : (M.totient : ℝ) = ∏ p ∈ P_cop, ((p : ℝ) - 1) := by
      rw [totient_prod_primes P_cop hP_cop_pr, Nat.cast_prod]
      apply Finset.prod_congr rfl; intro p hp
      rw [Nat.cast_sub (hP_cop_pr p hp).pos, Nat.cast_one]
    have h2 : (M : ℝ) = ∏ p ∈ P_cop, (p : ℝ) := Nat.cast_prod _ _
    rw [h1, h2, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl; intro p hp
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hP_cop_pr p hp).pos.ne'
    field_simp [hp0]
  have hprod_P : (∏ p ∈ P_div, (1 - 1 / (p : ℝ))) * (∏ p ∈ P_cop, (1 - 1 / (p : ℝ))) =
      ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
    rw [← Finset.prod_union]
    · congr 1; ext p; simp only [Finset.mem_union, P_div, P_cop, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [P_div, P_cop, Finset.mem_filter] at hp1 hp2; exact hp2.2 hp1.2
  have hphi_k_le1 : (k.totient : ℝ) / (k : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hk)]
    exact_mod_cast Nat.totient_le k
  have hphi_k_nn : 0 ≤ (k.totient : ℝ) / (k : ℝ) := by positivity
  have hM_tot_le : (M.totient : ℝ) ≤ ∏ p ∈ P, ((p : ℝ) - 1) := by
    rw [totient_prod_primes P_cop hP_cop_pr, Nat.cast_prod]
    have hrew : (∏ p ∈ P_cop, ((p - 1 : ℕ) : ℝ)) = ∏ p ∈ P_cop, ((p : ℝ) - 1) := by
      apply Finset.prod_congr rfl; intro p hp
      rw [Nat.cast_sub (hP_cop_pr p hp).pos, Nat.cast_one]
    rw [hrew]
    have hsub : P_cop ⊆ P := Finset.filter_subset _ _
    have hsplit : ∏ p ∈ P, ((p : ℝ) - 1) =
        (∏ p ∈ P_cop, ((p : ℝ) - 1)) * (∏ p ∈ P \ P_cop, ((p : ℝ) - 1)) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    rw [hsplit]
    have hge1 : 1 ≤ ∏ p ∈ P \ P_cop, ((p : ℝ) - 1) := by
      apply Finset.one_le_prod; intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p (Finset.mem_sdiff.mp hp).1).two_le
      linarith
    have hnn : 0 ≤ ∏ p ∈ P_cop, ((p : ℝ) - 1) := by
      apply Finset.prod_nonneg; intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP_cop_pr p hp).two_le
      linarith
    nlinarith
  have hPcop_card : (P_cop.card : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hterm1 : ((k.totient : ℝ) / (k : ℝ)) * (((M.totient : ℝ) / (M : ℝ)) * ((Y : ℝ) / (k : ℝ))) ≤
      (∏ p ∈ P, (1 - 1 / (p : ℝ))) * ((Y : ℝ) / (k : ℝ)) := by
    have hprod_le : ((k.totient : ℝ) / (k : ℝ)) * ((M.totient : ℝ) / (M : ℝ)) ≤
        ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
      rw [hphi_M_eq, ← hprod_P]
      exact mul_le_mul_of_nonneg_right hphi_k_le (by rw [← hphi_M_eq]; positivity)
    calc ((k.totient : ℝ) / (k : ℝ)) * (((M.totient : ℝ) / (M : ℝ)) * ((Y : ℝ) / (k : ℝ)))
        = (((k.totient : ℝ) / (k : ℝ)) * ((M.totient : ℝ) / (M : ℝ))) * ((Y : ℝ) / (k : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hprod_le (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hS_le hphi_k_nn
  have hterm2 : ((k.totient : ℝ) / (k : ℝ)) * (M.totient : ℝ) ≤ ∏ p ∈ P, ((p : ℝ) - 1) := by
    have : ((k.totient : ℝ) / (k : ℝ)) * (M.totient : ℝ) ≤ 1 * (M.totient : ℝ) :=
      mul_le_mul_of_nonneg_right hphi_k_le1 (Nat.cast_nonneg _)
    linarith
  have hterm3 : ((k.totient : ℝ) / (k : ℝ)) * (P_cop.card : ℝ) ≤ (P.card : ℝ) := by
    have : ((k.totient : ℝ) / (k : ℝ)) * (P_cop.card : ℝ) ≤ 1 * (P_cop.card : ℝ) :=
      mul_le_mul_of_nonneg_right hphi_k_le1 (Nat.cast_nonneg _)
    linarith
  linarith

/-- Concavity endpoint lemma: for `0 < c`, `0 < d`, `d / c ≤ a ≤ x ≤ b`, if
`(c * a + d) * log a ≤ 2 * a` and `(c * b + d) * log b ≤ 2 * b`, then
`(c * x + d) * log x ≤ 2 * x`. -/
private lemma sift_interval_bound {c d a b x : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hdc : d / c ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    (ha : (c * a + d) * Real.log a ≤ 2 * a)
    (hb : (c * b + d) * Real.log b ≤ 2 * b) :
    (c * x + d) * Real.log x ≤ 2 * x := by
  have ha0 : 0 < a := lt_of_lt_of_le (div_pos hd hc) hdc
  let g : ℝ → ℝ := fun t => 2 * t - (c * t + d) * Real.log t
  let g' : ℝ → ℝ := fun t => 2 - c * Real.log t - c - d / t
  have hderiv_g : ∀ t : ℝ, 0 < t → HasDerivAt g (g' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => c * s + d) c t := by
      simpa using ((hasDerivAt_id' t).const_mul c).add_const d
    have h3 := h2.mul (Real.hasDerivAt_log ht.ne')
    exact (h1.sub h3).congr_deriv (by simp only [g']; field_simp [ht.ne']; ring)
  have hderiv_g' : ∀ t : ℝ, 0 < t → HasDerivAt g' ((d - c * t) / t ^ 2) t := by
    intro t ht
    have hd1 : HasDerivAt (fun s : ℝ => 2 - c * Real.log s - c) (-c / t) t := by
      have := ((hasDerivAt_const t (2 : ℝ)).sub ((Real.hasDerivAt_log ht.ne').const_mul c)).sub
        (hasDerivAt_const t c)
      exact this.congr_deriv (by field_simp [ht.ne']; ring)
    have hd2 : HasDerivAt (fun s : ℝ => d / s) (-d / t ^ 2) t := by
      have := (hasDerivAt_const t d).div (hasDerivAt_id' t) ht.ne'
      exact this.congr_deriv (by ring)
    exact (hd1.sub hd2).congr_deriv (by field_simp [ht.ne']; ring)
  have hg'_anti : AntitoneOn g' (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun t ht => (hderiv_g' t (by linarith [ht.1])).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv_g' t (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv_g' t (by linarith [ht.1])).deriv]
      have hct : d ≤ c * t := by
        have h1 : d ≤ c * a := (div_le_iff₀ hc).mp hdc |>.trans (by linarith)
        nlinarith [ht.1]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t)
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    fun t ht => (hderiv_g t (by linarith [ht.1])).continuousAt.continuousWithinAt
  suffices hgx : 0 ≤ g x by simp only [g] at hgx; linarith
  rcases le_total 0 (g' x) with hpos | hneg
  · have hmono : MonotoneOn g (Set.Icc a x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a x)
        (hg_cont.mono (Set.Icc_subset_Icc_right hxb))
        (fun t ht => (hderiv_g t (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt)
      intro t ht; rw [interior_Icc] at ht
      rw [(hderiv_g t (by linarith [ht.1])).deriv]
      have hge := hg'_anti ⟨ht.1.le, le_trans ht.2.le hxb⟩ ⟨hax, hxb⟩ ht.2.le
      linarith
    have hga : 0 ≤ g a := by simp only [g]; linarith
    exact hga.trans (hmono ⟨le_rfl, hax⟩ ⟨hax, le_rfl⟩ hax)
  · have hanti : AntitoneOn g (Set.Icc x b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x b)
        (hg_cont.mono (Set.Icc_subset_Icc_left hax))
        (fun t ht => (hderiv_g t (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt)
      intro t ht; rw [interior_Icc] at ht
      rw [(hderiv_g t (by linarith [ht.1])).deriv]
      have hle := hg'_anti ⟨hax, hxb⟩ ⟨le_trans hax ht.1.le, ht.2.le⟩ ht.1.le
      linarith
    have hgb : 0 ≤ g b := by simp only [g]; linarith
    exact hgb.trans (hanti ⟨le_rfl, hxb⟩ ⟨hxb, le_rfl⟩ hxb)

/-- Elementary regime `4 ≤ Y / k ≤ 3500` of short-interval Brun-Titchmarsh. -/
theorem brun_titchmarsh_small (B Y k a : ℕ) (hk : 0 < k)
    (hlo : 4 * k ≤ Y) (hhi : (Y : ℝ) / (k : ℝ) ≤ 3500) :
    (((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card : ℝ) ≤
      2 * (Y : ℝ) / ((k.totient : ℝ) * Real.log ((Y : ℝ) / (k : ℝ))) := by
  set x : ℝ := (Y : ℝ) / (k : ℝ)
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hx4 : 4 ≤ x := by
    simp only [x]; rw [le_div_iff₀ hkR]; exact_mod_cast hlo
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hphi_pos : (0 : ℝ) < (k.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hk)
  -- It suffices to show ((φ(k)/k) * S.card) * log x <= 2 * x
  suffices hmain : ((k.totient : ℝ) / (k : ℝ)) *
      (((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card : ℝ) * Real.log x ≤
      2 * x by
    rw [le_div_iff₀ (mul_pos hphi_pos hlog_pos)]
    have h1 : (k.totient : ℝ) * (((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card : ℝ) *
        Real.log x = (k : ℝ) * (((k.totient : ℝ) / (k : ℝ)) *
          (((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card : ℝ) * Real.log x) := by
      field_simp [hkR.ne']
    have h2 : (k : ℝ) * (2 * x) = 2 * (Y : ℝ) := by simp only [x]; field_simp [hkR.ne']
    have h3 := mul_le_mul_of_nonneg_left hmain hkR.le
    linarith
  -- Endpoint log upper bounds via Padé helper
  have hlog4 : Real.log 4 ≤ 139 / 100 := by
    have := log_le_of_pow_two (x := (4 : ℝ)) (r := 1) 2 (by norm_num) le_rfl
    linarith
  have hlog25 : Real.log 25 ≤ 322 / 100 := by
    have := log_le_of_pow_two (x := (25 : ℝ)) (r := 25 / 16) 4 (by norm_num) (by norm_num)
    linarith
  have hlog280 : Real.log 280 ≤ 564 / 100 := by
    have := log_le_of_pow_two (x := (280 : ℝ)) (r := 35 / 32) 8 (by norm_num) (by norm_num)
    linarith
  have hlog1100 : Real.log 1100 ≤ 701 / 100 := by
    have := log_le_of_pow_two (x := (1100 : ℝ)) (r := 275 / 256) 10 (by norm_num) (by norm_num)
    linarith
  have hlog3500 : Real.log 3500 ≤ 8161 / 1000 := by
    have := log_le_of_pow_two (x := (3500 : ℝ)) (r := 875 / 512) 11 (by norm_num) (by norm_num)
    linarith
  by_cases hx25 : x ≤ 25
  · have hs := card_primes_sift_fixed B Y k a hk {2} (by intro p hp; simp at hp; subst hp; decide)
    have hP1 : ∏ p ∈ ({2} : Finset ℕ), (1 - 1 / (p : ℝ)) = 1 / 2 := by norm_num
    have hP2 : ∏ p ∈ ({2} : Finset ℕ), ((p : ℝ) - 1) = 1 := by norm_num
    have hP3 : (({2} : Finset ℕ).card : ℝ) = 1 := by norm_num
    rw [hP1, hP2, hP3] at hs
    have hbd := sift_interval_bound (c := 1 / 2) (d := 2) (a := 4) (b := 25) (x := x)
      (by norm_num) (by norm_num) (by norm_num) hx4 hx25 (by nlinarith) (by nlinarith)
    nlinarith
  · by_cases hx280 : x ≤ 280
    · have hs := card_primes_sift_fixed B Y k a hk {2, 3}
        (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> decide)
      have hP1 : ∏ p ∈ ({2, 3} : Finset ℕ), (1 - 1 / (p : ℝ)) = 1 / 3 := by norm_num
      have hP2 : ∏ p ∈ ({2, 3} : Finset ℕ), ((p : ℝ) - 1) = 2 := by norm_num
      have hP3 : (({2, 3} : Finset ℕ).card : ℝ) = 2 := by norm_num
      rw [hP1, hP2, hP3] at hs
      have hbd := sift_interval_bound (c := 1 / 3) (d := 4) (a := 25) (b := 280) (x := x)
        (by norm_num) (by norm_num) (by norm_num) (by linarith) hx280 (by nlinarith) (by nlinarith)
      nlinarith
    · by_cases hx1100 : x ≤ 1100
      · have hs := card_primes_sift_fixed B Y k a hk {2, 3, 5}
          (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> decide)
        have hP1 : ∏ p ∈ ({2, 3, 5} : Finset ℕ), (1 - 1 / (p : ℝ)) = 4 / 15 := by norm_num
        have hP2 : ∏ p ∈ ({2, 3, 5} : Finset ℕ), ((p : ℝ) - 1) = 8 := by norm_num
        have hP3 : (({2, 3, 5} : Finset ℕ).card : ℝ) = 3 := by norm_num
        rw [hP1, hP2, hP3] at hs
        have hbd := sift_interval_bound (c := 4 / 15) (d := 11) (a := 280) (b := 1100) (x := x)
          (by norm_num) (by norm_num) (by norm_num) (by linarith) hx1100 (by nlinarith) (by nlinarith)
        nlinarith
      · have hs := card_primes_sift_fixed B Y k a hk {2, 3, 5, 7}
          (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> decide)
        have hP1 : ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), (1 - 1 / (p : ℝ)) = 8 / 35 := by norm_num
        have hP2 : ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), ((p : ℝ) - 1) = 48 := by norm_num
        have hP3 : (({2, 3, 5, 7} : Finset ℕ).card : ℝ) = 4 := by norm_num
        rw [hP1, hP2, hP3] at hs
        have hbd := sift_interval_bound (c := 8 / 35) (d := 52) (a := 1100) (b := 3500) (x := x)
          (by norm_num) (by norm_num) (by norm_num) (by linarith) hhi (by nlinarith) (by nlinarith)
        nlinarith

/- ### Part 4A: Explicit Lower Bounds on `G_k(t)` and `G_1(t)` -/

/-- The Montgomery-Vaughan sieve sum `G_k(t) = ∑_{q ≤ t, (q, k) = 1, sqfree} 1 / φ(q)`. -/
noncomputable def G_sum (k t : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 t).filter (fun q => Nat.Coprime q k ∧ Squarefree q), 1 / (q.totient : ℝ)

private lemma G_sum_mono_t (k : ℕ) {t1 t2 : ℕ} (h : t1 ≤ t2) : G_sum k t1 ≤ G_sum k t2 := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨hq.1.1, hq.1.2.trans h⟩, hq.2⟩
  · intro q _ _; positivity

/-- Single-prime step: `((p - 1) / p) * G_k(t) ≤ G_{p * k}(t)` for every prime `p`. -/
private lemma G_sum_prime_step (p k t : ℕ) (hp : p.Prime) :
    (((p : ℝ) - 1) / (p : ℝ)) * G_sum k t ≤ G_sum (p * k) t := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  set S := (Finset.Icc 1 t).filter (fun q => Nat.Coprime q k ∧ Squarefree q)
  set S_ndvd := S.filter (fun q => ¬ p ∣ q)
  set S_dvd := S.filter (fun q => p ∣ q)
  have hS_ndvd_eq : S_ndvd = (Finset.Icc 1 t).filter (fun q => Nat.Coprime q (p * k) ∧ Squarefree q) := by
    ext q
    simp only [S_ndvd, S, Finset.mem_filter, Nat.coprime_mul_iff_right]
    constructor
    · rintro ⟨⟨hI, hck, hsq⟩, hnd⟩
      exact ⟨hI, ⟨((hp.coprime_iff_not_dvd).mpr hnd).symm, hck⟩, hsq⟩
    · rintro ⟨hI, ⟨hcp, hck⟩, hsq⟩
      exact ⟨⟨hI, hck, hsq⟩, (hp.coprime_iff_not_dvd).mp hcp.symm⟩
  have hsplit : G_sum k t = G_sum (p * k) t + ∑ q ∈ S_dvd, 1 / (q.totient : ℝ) := by
    unfold G_sum
    rw [← hS_ndvd_eq, ← Finset.sum_filter_not_add_sum_filter S (fun q => p ∣ q)]
  -- Map q ∈ S_dvd to q / p ∈ S_ndvd
  have hdvd_le : ∑ q ∈ S_dvd, 1 / (q.totient : ℝ) ≤ (1 / ((p : ℝ) - 1)) * G_sum (p * k) t := by
    have hinj : Set.InjOn (fun q => q / p) (S_dvd : Set ℕ) := by
      intro q1 hq1 q2 hq2 heq
      have hd1 : p ∣ q1 := (Finset.mem_filter.mp hq1).2
      have hd2 : p ∣ q2 := (Finset.mem_filter.mp hq2).2
      dsimp only at heq
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
    have hmaps : ∀ q ∈ S_dvd, q / p ∈ S_ndvd := by
      intro q hq
      simp only [S_dvd, S, Finset.mem_filter, Finset.mem_Icc] at hq
      simp only [S_ndvd, S, Finset.mem_filter, Finset.mem_Icc]
      have hmul : p * (q / p) = q := Nat.mul_div_cancel' hq.2
      have hqp_pos : 1 ≤ q / p := Nat.pos_of_ne_zero (n := q / p) (fun h0 => by rw [h0, mul_zero] at hmul; omega)
      have hqp_le : q / p ≤ t := le_trans (Nat.div_le_self q p) hq.1.1.2
      have hqp_cop : Nat.Coprime (q / p) k :=
        (Nat.coprime_mul_iff_left.mp (hmul.symm ▸ hq.1.2.1)).2
      have hqp_sq : Squarefree (q / p) := fun d hd => hq.1.2.2 d (dvd_trans hd (dvd_of_mul_left_eq p hmul))
      have hqp_ndvd : ¬ p ∣ (q / p) := by
        intro hd
        obtain ⟨m, hm⟩ := hd
        exact hp.not_isUnit (hq.1.2.2 p ⟨m, by rw [← hmul, hm]; ring⟩)
      exact ⟨⟨⟨hqp_pos, hqp_le⟩, hqp_cop, hqp_sq⟩, hqp_ndvd⟩
    have hterm : ∀ q ∈ S_dvd,
        1 / (q.totient : ℝ) = (1 / ((p : ℝ) - 1)) * (1 / ((q / p).totient : ℝ)) := by
      intro q hq
      have hq_mem := hmaps q hq
      have hd : p ∣ q := (Finset.mem_filter.mp hq).2
      have hnd : ¬ p ∣ (q / p) := (Finset.mem_filter.mp hq_mem).2
      have hcop : Nat.Coprime p (q / p) := (hp.coprime_iff_not_dvd).mpr hnd
      have hmul : q = p * (q / p) := (Nat.mul_div_cancel' hd).symm
      conv_lhs => rw [hmul]
      rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_one,
        one_div_mul_one_div]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [G_sum, ← hS_ndvd_eq]
    have hrew : ∑ q ∈ S_dvd, (1 : ℝ) / ((q / p).totient : ℝ) =
        ∑ q' ∈ S_dvd.image (fun q => q / p), (1 : ℝ) / (q'.totient : ℝ) :=
      (Finset.sum_image (f := fun q' : ℕ => (1 : ℝ) / (q'.totient : ℝ))
        (fun x hx y hy h => hinj hx hy h)).symm
    rw [hrew]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
      (fun _ _ _ => by positivity)
  have hG_le : G_sum k t ≤ ((p : ℝ) / ((p : ℝ) - 1)) * G_sum (p * k) t := by
    have hrew : G_sum (p * k) t + 1 / ((p : ℝ) - 1) * G_sum (p * k) t =
        ((p : ℝ) / ((p : ℝ) - 1)) * G_sum (p * k) t := by
      field_simp [hp1_pos.ne']; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hG_le (div_nonneg hp1_pos.le hp_pos.le)
  have hcancel : (((p : ℝ) - 1) / (p : ℝ)) * (((p : ℝ) / ((p : ℝ) - 1)) * G_sum (p * k) t) =
      G_sum (p * k) t := by
    field_simp [hp_pos.ne', hp1_pos.ne']
  linarith

/-- Key multiplicative comparison: `G_k(t) ≥ (φ(k) / k) * G_1(t)` for all `k ≥ 1`, `t`. -/
theorem G_sum_ge_totient_mul (k t : ℕ) (hk : 0 < k) :
    ((k.totient : ℝ) / (k : ℝ)) * G_sum 1 t ≤ G_sum k t := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk1 : k = 1
    · subst hk1; simp
    · set p := k.minFac
      have hp : p.Prime := Nat.minFac_prime hk1
      have hp_dvd : p ∣ k := Nat.minFac_dvd k
      set v := k.factorization p
      have hv_pos : 0 < v := Nat.Prime.factorization_pos_of_dvd hp hk.ne' hp_dvd
      have hpow_dvd : p ^ v ∣ k := Nat.ordProj_dvd k p
      set k' := k / p ^ v
      have hk_mul : k = p ^ v * k' := (Nat.mul_div_cancel' hpow_dvd).symm
      have hk'_pos : 0 < k' :=
        Nat.pos_of_ne_zero (n := k') (fun h0 => by rw [h0, mul_zero] at hk_mul; omega)
      have hp_ndvd_k' : ¬ p ∣ k' := by
        intro hd
        have h1 : p ^ (v + 1) ∣ k := by
          obtain ⟨m, hm⟩ := hd
          exact ⟨m, by rw [hk_mul, hm, pow_succ]; ring⟩
        have h2 : v + 1 ≤ k.factorization p :=
          (hp.pow_dvd_iff_le_factorization hk.ne').mp h1
        omega
      have hcop_pk' : Nat.Coprime (p ^ v) k' :=
        ((hp.coprime_iff_not_dvd).mpr hp_ndvd_k').pow_left v
      have hk'_lt : k' < k := by
        have h2 : 2 ≤ p ^ v := le_trans hp.two_le (Nat.le_self_pow hv_pos.ne' p)
        nlinarith
      -- G_sum (p^v * k') t = G_sum (p * k') t because Coprime q (p^v) <-> Coprime q p
      have hG_eq : G_sum k t = G_sum (p * k') t := by
        unfold G_sum
        congr 1; ext q
        simp only [Finset.mem_filter, hk_mul, Nat.coprime_mul_iff_right]
        have hiff : Nat.Coprime q (p ^ v) ↔ Nat.Coprime q p := by
          constructor
          · intro h; exact h.coprime_dvd_right (dvd_pow_self p hv_pos.ne')
          · intro h; exact h.pow_right v
        tauto
      have htot_eq : (k.totient : ℝ) / (k : ℝ) =
          (((p : ℝ) - 1) / (p : ℝ)) * ((k'.totient : ℝ) / (k' : ℝ)) := by
        rw [hk_mul, Nat.totient_mul hcop_pk', Nat.totient_prime_pow hp hv_pos]
        push_cast
        have hpow_ne : ((p : ℝ) ^ (v - 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.pos.ne')
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
        have hk'_ne : (k' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk'_pos.ne'
        have hpow_split : (p : ℝ) ^ v = (p : ℝ) ^ (v - 1) * (p : ℝ) := by
          nth_rw 1 [show v = (v - 1) + 1 by omega]; rw [pow_succ]
        rw [hpow_split, Nat.cast_sub hp.pos, Nat.cast_one]
        field_simp [hpow_ne, hp_ne, hk'_ne]
      have hstep := G_sum_prime_step p k' t hp
      have hih := ih k' hk'_lt hk'_pos
      have hp_frac_nn : 0 ≤ ((p : ℝ) - 1) / (p : ℝ) := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        exact div_nonneg (by linarith) (by linarith)
      rw [hG_eq, htot_eq, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hih hp_frac_nn).trans hstep

/-- Every finite set `T` of positive integers whose squarefree radical is `≤ t` satisfies
`∑_{m ∈ T} 1 / m ≤ G_1(t)`. -/
private lemma sum_inv_le_G1 (t : ℕ) (T : Finset ℕ)
    (hT : ∀ m ∈ T, 1 ≤ m ∧ (∏ p ∈ m.primeFactors, p) ≤ t) :
    ∑ m ∈ T, (1 : ℝ) / (m : ℝ) ≤ G_sum 1 t := by
  classical
  let rad : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors, p
  let Qset := (Finset.Icc 1 t).filter (fun q => Nat.Coprime q 1 ∧ Squarefree q)
  have hrad_mem : ∀ m ∈ T, rad m ∈ Qset := by
    intro m hm
    have ⟨hm1, hrad_le⟩ := hT m hm
    simp only [Qset, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos), hrad_le⟩, ?_⟩
    -- Product of distinct primes is squarefree
    have hsq_prod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → Squarefree (∏ p ∈ s, p) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert p s' hps ih =>
        intro hs
        rw [Finset.prod_insert hps]
        have hp : p.Prime := hs p (Finset.mem_insert_self p s')
        have hs' : ∀ q ∈ s', q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime p (∏ q ∈ s', q) :=
          Nat.Coprime.prod_right (fun q hq => (Nat.coprime_primes hp (hs' q hq)).mpr (fun h => hps (h ▸ hq)))
        exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs'⟩
    exact ⟨Nat.coprime_one_right _, hsq_prod m.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)⟩
  -- Group T by rad m
  rw [← Finset.sum_fiberwise_of_maps_to (g := rad) hrad_mem]
  unfold G_sum
  apply Finset.sum_le_sum
  intro q hq
  simp only [Qset, Finset.mem_filter, Finset.mem_Icc] at hq
  set Tq := T.filter (fun m => rad m = q)
  -- Bound ∑ m ∈ Tq, 1 / m ≤ 1 / φ(q)
  set E : ℕ := Tq.sup id + 1
  -- Show for any m ∈ Tq: m.primeFactors = q.primeFactors and 1 ≤ m.factorization p ≤ E
  have hpf_eq : ∀ m ∈ Tq, m.primeFactors = q.primeFactors := by
    intro m hm
    have hm_T := (Finset.mem_filter.mp hm).1
    have hrm : rad m = q := (Finset.mem_filter.mp hm).2
    ext p
    rw [← hrm]
    simp only [rad, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hdm, hm0⟩
      refine ⟨hp, Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hdm, hm0⟩),
        (Finset.prod_pos (fun r hr => (Nat.prime_of_mem_primeFactors hr).pos)).ne'⟩
    · rintro ⟨hp, hdp, _⟩
      obtain ⟨r, hr, hpr⟩ := hp.prime.dvd_finsetProd_iff id |>.mp hdp
      have hr_pr := Nat.prime_of_mem_primeFactors hr
      have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr_pr).mp hpr
      subst heq
      exact Nat.mem_primeFactors.mp hr
  -- Geometric series bound: ∑ e ∈ Icc 1 E, 1 / p^e ≤ 1 / (p - 1)
  have hgeom : ∀ p : ℕ, p.Prime →
      ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / (p : ℝ) ^ e ≤ 1 / ((p : ℝ) - 1) := by
    intro p hp
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [le_div_iff₀ hp1, mul_comm, Finset.mul_sum]
    have htele : ∀ K : ℕ, ∑ e ∈ Finset.Icc 1 K, ((p : ℝ) - 1) * (1 / (p : ℝ) ^ e) =
        1 - 1 / (p : ℝ) ^ K := by
      intro K
      induction K with
      | zero => simp
      | succ n ih =>
        rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
          ext e; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, pow_succ]
        have hpn : (p : ℝ) ^ n ≠ 0 := pow_ne_zero n (by linarith)
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        field_simp [hpn, hp0]; ring
    rw [htele E]
    have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ E := by positivity
    linarith
  -- Product of geometric sums over q.primeFactors
  have hprod_le : ∏ p ∈ q.primeFactors, ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / (p : ℝ) ^ e ≤
      1 / (q.totient : ℝ) := by
    have hq_tot : (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
      have hq_eq : q = ∏ p ∈ q.primeFactors, p := by
        have h1 := Nat.prod_factorization_pow_eq_self (by omega : q ≠ 0)
        rw [Finsupp.prod] at h1
        rw [Nat.support_factorization] at h1
        have h2 : ∏ p ∈ q.primeFactors, p ^ q.factorization p = ∏ p ∈ q.primeFactors, p := by
          apply Finset.prod_congr rfl; intro p hp
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hfp1 : q.factorization p = 1 := by
            have hge1 : 1 ≤ q.factorization p :=
              Nat.Prime.factorization_pos_of_dvd hp_pr (by omega) (Nat.dvd_of_mem_primeFactors hp)
            have hle1 : q.factorization p ≤ 1 := by
              by_contra hgt
              push Not at hgt
              have hpp : p * p ∣ q := by
                have := (hp_pr.pow_dvd_iff_le_factorization (by omega)).mpr (show 2 ≤ q.factorization p by omega)
                simpa [sq] using this
              exact hp_pr.not_isUnit (hq.2.2 p hpp)
            omega
          rw [hfp1, pow_one]
        rw [← h2, h1]
      conv_lhs => rw [hq_eq]
      rw [totient_prod_primes q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp), Nat.cast_prod]
      apply Finset.prod_congr rfl; intro p hp
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).pos, Nat.cast_one]
    rw [hq_tot, one_div, ← Finset.prod_inv_distrib]
    simp_rw [← one_div]
    apply Finset.prod_le_prod
    · intro p _; exact Finset.sum_nonneg (fun _ _ => by positivity)
    · intro p hp; exact hgeom p (Nat.prime_of_mem_primeFactors hp)
  -- Expand ∏ p ∈ q.primeFactors, ∑ e ∈ Icc 1 E, 1 / p^e and inject Tq into Fintype.piFinset
  have hsum_le_prod : ∑ m ∈ Tq, (1 : ℝ) / (m : ℝ) ≤
      ∏ p ∈ q.primeFactors, ∑ e ∈ Finset.Icc 1 E, (1 : ℝ) / (p : ℝ) ^ e := by
    rw [Finset.prod_sum]
    let f : ℕ → (∀ p ∈ q.primeFactors, ℕ) := fun m p _ => m.factorization p
    have hf_mem : ∀ m ∈ Tq, f m ∈ q.primeFactors.pi (fun _ => Finset.Icc 1 E) := by
      intro m hm
      rw [Finset.mem_pi]
      intro p hp
      have hm_T := (Finset.mem_filter.mp hm).1
      have hm1 := (hT m hm_T).1
      have hp_m : p ∈ m.primeFactors := (hpf_eq m hm).symm ▸ hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp_m
      have hge1 : 1 ≤ m.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp_pr (by omega) (Nat.dvd_of_mem_primeFactors hp_m)
      have hleE : m.factorization p ≤ E := by
        have h1 : m.factorization p ≤ m := by
          have hpow := Nat.ordProj_dvd m p
          have h2 : 2 ^ m.factorization p ≤ p ^ m.factorization p := Nat.pow_le_pow_left hp_pr.two_le _
          have h3 : p ^ m.factorization p ≤ m := Nat.le_of_dvd (by omega) hpow
          have h4 : m.factorization p < 2 ^ m.factorization p := Nat.lt_two_pow_self
          omega
        have h2 : m ≤ Tq.sup id := Finset.le_sup (f := id) hm
        omega
      exact Finset.mem_Icc.mpr ⟨hge1, hleE⟩
    have hf_inj : Set.InjOn f (Tq : Set ℕ) := by
      intro m1 hm1 m2 hm2 heq
      have h1_pos := (hT m1 (Finset.mem_filter.mp hm1).1).1
      have h2_pos := (hT m2 (Finset.mem_filter.mp hm2).1).1
      have hfac1 := Nat.prod_factorization_pow_eq_self (by omega : m1 ≠ 0)
      have hfac2 := Nat.prod_factorization_pow_eq_self (by omega : m2 ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization, hpf_eq m1 hm1] at hfac1
      rw [Finsupp.prod, Nat.support_factorization, hpf_eq m2 hm2] at hfac2
      rw [← hfac1, ← hfac2]
      apply Finset.prod_congr rfl
      intro p hp
      have hpeq := congrFun (congrFun heq p) hp
      simp only [f] at hpeq
      rw [hpeq]
    have hf_val : ∀ m ∈ Tq, (1 : ℝ) / (m : ℝ) =
        ∏ p ∈ q.primeFactors.attach, (1 : ℝ) / (p.1 : ℝ) ^ (f m p.1 p.2) := by
      intro m hm
      have hm1 := (hT m (Finset.mem_filter.mp hm).1).1
      have hfac := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization, hpf_eq m hm] at hfac
      have hmR : (m : ℝ) = ∏ p ∈ q.primeFactors.attach, (p.1 : ℝ) ^ (f m p.1 p.2) := by
        conv_lhs => rw [← hfac]
        rw [Nat.cast_prod, ← Finset.prod_attach]
        apply Finset.prod_congr rfl; intro p _; simp [f]
      rw [hmR, one_div, ← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl; intro p _; rw [one_div]
    rw [Finset.sum_congr rfl hf_val]
    have himg : ∑ m ∈ Tq, ∏ p ∈ q.primeFactors.attach, (1 : ℝ) / (p.1 : ℝ) ^ (f m p.1 p.2) =
        ∑ g ∈ Tq.image f, ∏ p ∈ q.primeFactors.attach, (1 : ℝ) / (p.1 : ℝ) ^ (g p.1 p.2) :=
      (Finset.sum_image (f := fun g : (∀ p ∈ q.primeFactors, ℕ) =>
        ∏ p ∈ q.primeFactors.attach, (1 : ℝ) / (p.1 : ℝ) ^ (g p.1 p.2))
        (fun x hx y hy h => hf_inj hx hy h)).symm
    rw [himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hf_mem)
      (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
  exact hsum_le_prod.trans hprod_le

/-- Harmonic sum `H(n) = ∑_{k=1}^n 1 / k`. -/
private noncomputable def harmSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)

private lemma harmSum_sub_ge_log (a b : ℕ) (hab : a ≤ b) :
    Real.log (((b : ℝ) + 1) / ((a : ℝ) + 1)) ≤ harmSum b - harmSum a := by
  have h1 : harmSum b - harmSum a = ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / (k : ℝ) := by
    unfold harmSum
    have hset : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [hset, Finset.sum_union]
    · ring
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2; omega
  rw [h1]
  -- Each term 1/k >= log((k+1)/k) = log(k+1) - log k
  have hterm : ∀ k ∈ Finset.Ioc a b,
      Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ ((k : ℝ) + 1) / (k : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by linarith) hk_pos.ne'] at h2
    have hrew : ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) := by field_simp [hk_pos.ne']; ring
    linarith
  have htele : ∑ k ∈ Finset.Ioc a b, (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) =
      Real.log ((b : ℝ) + 1) - Real.log ((a : ℝ) + 1) := by
    clear h1 hterm
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [show Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih]
      push_cast; ring
  rw [Real.log_div (by positivity) (by positivity), ← htele]
  exact Finset.sum_le_sum hterm

private lemma harmSum_sub_le_log (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    harmSum b - harmSum a ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
  have h1 : harmSum b - harmSum a = ∑ k ∈ Finset.Ioc a b, (1 : ℝ) / (k : ℝ) := by
    unfold harmSum
    have hset : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [hset, Finset.sum_union]
    · ring
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2; omega
  rw [h1]
  -- Each term 1/k <= log(k / (k - 1)) = log k - log (k - 1)
  have hterm : ∀ k ∈ Finset.Ioc a b,
      (1 : ℝ) / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k : ℝ) - 1) := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    have h2 : Real.log (((k : ℝ) - 1) / (k : ℝ)) ≤ ((k : ℝ) - 1) / (k : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
    rw [Real.log_div (by linarith) (by linarith)] at h2
    have hrew : ((k : ℝ) - 1) / (k : ℝ) - 1 = -(1 / (k : ℝ)) := by
      field_simp [(by linarith : (k : ℝ) ≠ 0)]; ring
    linarith
  have htele : ∑ k ∈ Finset.Ioc a b, (Real.log (k : ℝ) - Real.log ((k : ℝ) - 1)) =
      Real.log (b : ℝ) - Real.log (a : ℝ) := by
    clear h1 hterm
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [show Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), ih]
      push_cast; ring
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  rw [Real.log_div hb0.ne' ha0.ne', ← htele]
  exact Finset.sum_le_sum hterm

/-- Structural-recursion trial division for fast kernel verification on `n ≤ 600`. -/
private def minDivAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel + 1, d => if d * d > n then n else if d ∣ n then d else minDivAux n fuel (d + 1)

private lemma minDivAux_dvd_and_prime (n fuel d : ℕ) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (hnd : ∀ k, 2 ≤ k → k < d → ¬ k ∣ n)
    (hfuel : n < (d + fuel) * (d + fuel)) :
    (minDivAux n fuel d).Prime ∧ (minDivAux n fuel d) ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [minDivAux]
    refine ⟨?_, dvd_refl n⟩
    rw [Nat.prime_def_lt']
    refine ⟨hn, fun m hm2 hmn hmd => ?_⟩
    have hlt : m < d ∨ n / m < d := by
      by_contra h
      push Not at h
      have h1 : d * d ≤ m * (n / m) := Nat.mul_le_mul h.1 h.2
      rw [Nat.mul_div_cancel' hmd] at h1
      simp only [Nat.add_zero] at hfuel
      nlinarith
    rcases hlt with hm_lt | hq_lt
    · exact hnd m hm2 hm_lt hmd
    · have hq2 : 2 ≤ n / m := by
        have hmul := Nat.mul_div_cancel' hmd
        have hq0 : n / m ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; omega
        have hq1 : n / m ≠ 1 := fun h1 => by rw [h1, mul_one] at hmul; omega
        match hq : n / m with
        | 0 => exact absurd hq hq0
        | 1 => exact absurd hq hq1
        | _ + 2 => omega
      exact hnd (n / m) hq2 hq_lt (Nat.div_dvd_of_dvd hmd)
  | succ f ih =>
    simp only [minDivAux]
    split_ifs with hgt hdvd
    · refine ⟨?_, dvd_refl n⟩
      rw [Nat.prime_def_lt']
      refine ⟨hn, fun m hm2 hmn hmd => ?_⟩
      have hlt : m < d ∨ n / m < d := by
        by_contra h
        push Not at h
        have h1 : d * d ≤ m * (n / m) := Nat.mul_le_mul h.1 h.2
        rw [Nat.mul_div_cancel' hmd] at h1
        nlinarith
      rcases hlt with hm_lt | hq_lt
      · exact hnd m hm2 hm_lt hmd
      · have hq2 : 2 ≤ n / m := by
          have hmul := Nat.mul_div_cancel' hmd
          have hq0 : n / m ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; omega
          have hq1 : n / m ≠ 1 := fun h1 => by rw [h1, mul_one] at hmul; omega
          match hq : n / m with
          | 0 => exact absurd hq hq0
          | 1 => exact absurd hq hq1
          | _ + 2 => omega
        exact hnd (n / m) hq2 hq_lt (Nat.div_dvd_of_dvd hmd)
    · refine ⟨?_, hdvd⟩
      rw [Nat.prime_def_lt']
      exact ⟨hd, fun m hm2 hmd hmdvd => hnd m hm2 hmd (dvd_trans hmdvd hdvd)⟩
    · apply ih (d + 1) (by omega)
      · intro k hk2 hkd
        by_cases hkeq : k = d
        · subst hkeq; exact hdvd
        · exact hnd k hk2 (by omega)
      · have : d + 1 + f = d + (f + 1) := by omega
        rw [this]; exact hfuel

/-- Fast structural-recursion squarefree totient: returns `φ(n)` if squarefree, `0` otherwise. -/
private def sqfreePhiFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | fuel + 1, n + 2 =>
    let p := minDivAux (n + 2) 26 2
    let q := (n + 2) / p
    if p ∣ q then 0 else (p - 1) * sqfreePhiFuel fuel q

private lemma sqfreePhiFuel_sound (fuel n : ℕ) (hn : n ≤ 600) (h : 0 < sqfreePhiFuel fuel n) :
    Squarefree n ∧ n.totient = sqfreePhiFuel fuel n := by
  induction fuel generalizing n with
  | zero => simp [sqfreePhiFuel] at h
  | succ f ih =>
    match n with
    | 0 => simp [sqfreePhiFuel] at h
    | 1 => simp [sqfreePhiFuel]
    | m + 2 =>
      simp only [sqfreePhiFuel] at h ⊢
      set p := minDivAux (m + 2) 26 2
      set q := (m + 2) / p
      split_ifs at h ⊢ with hdvd
      · omega
      · have ⟨hp, hpdvd⟩ := minDivAux_dvd_and_prime (m + 2) 26 2 (by omega) le_rfl
          (fun k hk2 hlt => by omega) (by omega)
        have hmul : m + 2 = p * q := (Nat.mul_div_cancel' hpdvd).symm
        have hq_le : q ≤ 600 := le_trans (Nat.div_le_self _ _) hn
        have hq_pos : 0 < sqfreePhiFuel f q := by
          by_contra h0; push Not at h0
          have heq0 : sqfreePhiFuel f q = 0 := by omega
          rw [heq0, mul_zero] at h; omega
        have ⟨hq_sq, hq_tot⟩ := ih q hq_le hq_pos
        have hcop : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr hdvd
        refine ⟨?_, ?_⟩
        · rw [hmul]; exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hq_sq⟩
        · rw [hmul, Nat.totient_mul hcop, Nat.totient_prime hp, hq_tot]

/-- Binary-split recursive accumulator for `G1_int` (depth `≤ 11`, instant kernel reduction). -/
private def G1_int_range : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _, _, 0 => 0
  | _ + 1, lo, 1 => let φ := sqfreePhiFuel 10 lo; if φ = 0 then 0 else 10000 / φ
  | fuel + 1, lo, len =>
    let half := len / 2
    G1_int_range fuel lo half + G1_int_range fuel (lo + half) (len - half)

private def G1_int (a : ℕ) : ℕ := G1_int_range 11 1 a

private lemma G1_int_range_le_sum (fuel lo len : ℕ) (hhi : lo + len ≤ 601) :
    (G1_int_range fuel lo len : ℝ) / 10000 ≤
      ∑ q ∈ (Finset.Ico lo (lo + len)).filter (fun q => Nat.Coprime q 1 ∧ Squarefree q),
        1 / (q.totient : ℝ) := by
  induction fuel generalizing lo len with
  | zero =>
    simp only [G1_int_range, Nat.cast_zero, zero_div]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  | succ f ih =>
    match len with
    | 0 =>
      simp only [G1_int_range, Nat.cast_zero, zero_div, add_zero, Finset.Ico_self,
        Finset.filter_empty, Finset.sum_empty, le_refl]
    | 1 =>
      simp only [G1_int_range]
      set φ := sqfreePhiFuel 10 lo
      by_cases hφ0 : φ = 0
      · rw [if_pos hφ0, Nat.cast_zero, zero_div]
        exact Finset.sum_nonneg (fun _ _ => by positivity)
      · rw [if_neg hφ0]
        have ⟨hsq, htot⟩ := sqfreePhiFuel_sound 10 lo (by omega) (Nat.pos_of_ne_zero hφ0)
        have hset : (Finset.Ico lo (lo + 1)).filter (fun q => Nat.Coprime q 1 ∧ Squarefree q) = {lo} := by
          ext q; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
          constructor
          · intro h; omega
          · rintro rfl; exact ⟨⟨le_rfl, by omega⟩, Nat.coprime_one_right _, hsq⟩
        rw [hset, Finset.sum_singleton, htot]
        have hφ_pos : (0 : ℝ) < (φ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hφ0)
        have hdiv : ((10000 / φ : ℕ) : ℝ) ≤ 10000 / (φ : ℝ) := Nat.cast_div_le
        rw [div_le_div_iff₀ (by norm_num) hφ_pos]
        rw [le_div_iff₀ hφ_pos] at hdiv
        linarith
    | m + 2 =>
      simp only [G1_int_range]
      set half := (m + 2) / 2
      have h1 := ih lo half (by omega)
      have h2 := ih (lo + half) (m + 2 - half) (by omega)
      have hrew : lo + half + (m + 2 - half) = lo + (m + 2) := by omega
      rw [hrew] at h2
      have hhalf : half ≤ m + 2 := Nat.div_le_self _ _
      have hico : Finset.Ico lo (lo + (m + 2)) = Finset.Ico lo (lo + half) ∪ Finset.Ico (lo + half) (lo + (m + 2)) := by
        ext q; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hsplit : (Finset.Ico lo (lo + (m + 2))).filter (fun q => Nat.Coprime q 1 ∧ Squarefree q) =
          (Finset.Ico lo (lo + half)).filter (fun q => Nat.Coprime q 1 ∧ Squarefree q) ∪
          (Finset.Ico (lo + half) (lo + (m + 2))).filter (fun q => Nat.Coprime q 1 ∧ Squarefree q) := by
        rw [hico, Finset.filter_union]
      have hdisj : Disjoint
          ((Finset.Ico lo (lo + half)).filter (fun q => Nat.Coprime q 1 ∧ Squarefree q))
          ((Finset.Ico (lo + half) (lo + (m + 2))).filter (fun q => Nat.Coprime q 1 ∧ Squarefree q)) := by
        rw [Finset.disjoint_left]; intro q hq1 hq2
        simp only [Finset.mem_filter, Finset.mem_Ico] at hq1 hq2; omega
      rw [hsplit, Finset.sum_union hdisj, Nat.cast_add, add_div]
      linarith

private lemma G1_int_le_G1 (a t : ℕ) (ha : a ≤ 600) (hat : a ≤ t) :
    (G1_int a : ℝ) / 10000 ≤ G_sum 1 t := by
  have h1 := G1_int_range_le_sum 11 1 a (by omega)
  have hset : Finset.Ico 1 (1 + a) = Finset.Icc 1 a := by
    ext q; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hset] at h1
  exact h1.trans (G_sum_mono_t 1 hat)

private lemma G1_int_143 : G1_int 143 = 63043 := by decide
private lemma G1_int_186 : G1_int 186 = 65540 := by decide
private lemma G1_int_239 : G1_int 239 = 68211 := by decide
private lemma G1_int_312 : G1_int 312 = 70648 := by decide
private lemma G1_int_399 : G1_int 399 = 73069 := by decide
private lemma G1_int_508 : G1_int 508 = 75524 := by decide

/-- Uniform explicit lower bound `G_1(t) ≥ log(t + 1) + 107 / 100` for all `t ≥ 6`. -/
theorem G1_ge_log_add_107 (t : ℕ) (ht : 6 ≤ t) :
    Real.log ((t : ℝ) + 1) + 107 / 100 ≤ G_sum 1 t := by
  by_cases ht600 : 600 ≤ t
  · -- Disjoint 3-prime {2, 3, 5} interval lower bound for all t >= 600!
    classical
    let T0 : Finset ℕ := Finset.Icc 1 t
    let I2 : Finset ℕ := Finset.Ioc (t / 4) (t / 2)
    let T2 : ℕ → Finset ℕ := fun j => I2.image (fun r => 2 ^ (j + 1) * r)
    let I3 : Finset ℕ := (Finset.Ioc (t / 9) (t / 3)).filter (fun r => ¬ 4 ∣ r)
    let T3 : ℕ → Finset ℕ := fun j => I3.image (fun r => 3 ^ (j + 1) * r)
    let I5 : Finset ℕ := (Finset.Ioc (t / 25) (t / 5)).filter (fun r => ¬ 4 ∣ r ∧ ¬ 9 ∣ r)
    let T5 : ℕ → Finset ℕ := fun j => I5.image (fun r => 5 ^ (j + 1) * r)
    -- Every element m of T2 j, T3 j, T5 j lies in (p^(j-1)*t, p^j*t] and has rad m <= t
    have hrad_mul_pow : ∀ p j r : ℕ, p.Prime → 1 ≤ j → 1 ≤ r → p * r ≤ t →
        (∏ q ∈ (p ^ (j + 1) * r).primeFactors, q) ≤ t := by
      intro p j r hp _ hr hpr
      have hsub : (p ^ (j + 1) * r).primeFactors ⊆ (p * r).primeFactors := by
        intro q hq
        rw [Nat.mem_primeFactors] at hq ⊢
        refine ⟨hq.1, ?_, (mul_pos hp.pos hr).ne'⟩
        rcases hq.1.dvd_mul.mp hq.2.1 with h1 | h2
        · exact dvd_mul_of_dvd_left (hq.1.dvd_of_dvd_pow h1) r
        · exact dvd_mul_of_dvd_right h2 p
      have hle : ∏ q ∈ (p ^ (j + 1) * r).primeFactors, q ≤ ∏ q ∈ (p * r).primeFactors, q :=
        Finset.prod_le_prod_of_subset_of_one_le' hsub (fun q hq _ => (Nat.prime_of_mem_primeFactors hq).pos)
      have hrad_le_self : ∏ q ∈ (p * r).primeFactors, q ≤ p * r := by
        have hfac := Nat.prod_factorization_pow_eq_self (mul_pos hp.pos hr).ne'
        rw [Finsupp.prod, Nat.support_factorization] at hfac
        conv_rhs => rw [← hfac]
        apply Finset.prod_le_prod'
        intro q hq
        have hq_pr := Nat.prime_of_mem_primeFactors hq
        have hge1 : 1 ≤ (p * r).factorization q :=
          Nat.Prime.factorization_pos_of_dvd hq_pr (mul_pos hp.pos hr).ne' (Nat.dvd_of_mem_primeFactors hq)
        exact Nat.le_self_pow (by omega) q
      exact (hle.trans hrad_le_self).trans hpr
    -- Helper: sum of 1/m over image (c * ·) S is (1/c) * ∑ r ∈ S, 1/r
    have hsum_img : ∀ (c : ℕ) (S : Finset ℕ), 0 < c →
        ∑ m ∈ S.image (fun r => c * r), (1 : ℝ) / (m : ℝ) =
        (1 / (c : ℝ)) * ∑ r ∈ S, (1 : ℝ) / (r : ℝ) := by
      intro c S hc
      have hinj : Set.InjOn (fun r => c * r) (S : Set ℕ) :=
        fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hc h
      rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h), Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _
      push_cast; ring
    -- Collect the 11 disjoint Finsets: T0, T2 1..5, T3 1..3, T5 1..2
    let U2 := (T2 1 ∪ T2 2) ∪ (T2 3 ∪ (T2 4 ∪ T2 5))
    let U3 := T3 1 ∪ (T3 2 ∪ T3 3)
    let U5 := T5 1 ∪ T5 2
    let U := T0 ∪ (U2 ∪ (U3 ∪ U5))
    have hT2_rng : ∀ j, 1 ≤ j → ∀ m ∈ T2 j, 2 ^ (j - 1) * t < m ∧ m ≤ 2 ^ j * t ∧ 4 ∣ m := by
      intro j hj m hm
      simp only [T2, I2, Finset.mem_image, Finset.mem_Ioc] at hm
      obtain ⟨r, ⟨hr1, hr2⟩, rfl⟩ := hm
      have h4r : t < 4 * r := by omega
      have h2r : 2 * r ≤ t := by omega
      refine ⟨?_, ?_, ?_⟩
      · have heq : 2 ^ (j + 1) * r = 2 ^ (j - 1) * (4 * r) := by
          have : j + 1 = (j - 1) + 2 := by omega
          rw [this, pow_add]; ring
        rw [heq]; exact Nat.mul_lt_mul_of_pos_left h4r (by positivity)
      · have heq : 2 ^ (j + 1) * r = 2 ^ j * (2 * r) := by rw [pow_succ]; ring
        rw [heq]; exact Nat.mul_le_mul_left _ h2r
      · have heq : 2 ^ (j + 1) * r = 4 * (2 ^ (j - 1) * r) := by
          have : j + 1 = (j - 1) + 2 := by omega
          rw [this, pow_add]; ring
        exact ⟨2 ^ (j - 1) * r, heq⟩
    have hT3_rng : ∀ j, 1 ≤ j → ∀ m ∈ T3 j, 3 ^ (j - 1) * t < m ∧ m ≤ 3 ^ j * t ∧ ¬ 4 ∣ m ∧ 9 ∣ m := by
      intro j hj m hm
      simp only [T3, I3, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc] at hm
      obtain ⟨r, ⟨⟨hr1, hr2⟩, hnd4⟩, rfl⟩ := hm
      have h9r : t < 9 * r := by omega
      have h3r : 3 * r ≤ t := by omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · have heq : 3 ^ (j + 1) * r = 3 ^ (j - 1) * (9 * r) := by
          have : j + 1 = (j - 1) + 2 := by omega
          rw [this, pow_add]; ring
        rw [heq]; exact Nat.mul_lt_mul_of_pos_left h9r (by positivity)
      · have heq : 3 ^ (j + 1) * r = 3 ^ j * (3 * r) := by rw [pow_succ]; ring
        rw [heq]; exact Nat.mul_le_mul_left _ h3r
      · intro hd
        have hcop : Nat.Coprime 4 (3 ^ (j + 1)) := (show Nat.Coprime 4 3 by decide).pow_right _
        exact hnd4 (hcop.dvd_of_dvd_mul_left hd)
      · have heq : 3 ^ (j + 1) * r = 9 * (3 ^ (j - 1) * r) := by
          have : j + 1 = (j - 1) + 2 := by omega
          rw [this, pow_add]; ring
        exact ⟨3 ^ (j - 1) * r, heq⟩
    have hT5_rng : ∀ j, 1 ≤ j → ∀ m ∈ T5 j, 5 ^ (j - 1) * t < m ∧ m ≤ 5 ^ j * t ∧ ¬ 4 ∣ m ∧ ¬ 9 ∣ m := by
      intro j hj m hm
      simp only [T5, I5, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc] at hm
      obtain ⟨r, ⟨⟨hr1, hr2⟩, hnd4, hnd9⟩, rfl⟩ := hm
      have h25r : t < 25 * r := by omega
      have h5r : 5 * r ≤ t := by omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · have heq : 5 ^ (j + 1) * r = 5 ^ (j - 1) * (25 * r) := by
          have : j + 1 = (j - 1) + 2 := by omega
          rw [this, pow_add]; ring
        rw [heq]; exact Nat.mul_lt_mul_of_pos_left h25r (by positivity)
      · have heq : 5 ^ (j + 1) * r = 5 ^ j * (5 * r) := by rw [pow_succ]; ring
        rw [heq]; exact Nat.mul_le_mul_left _ h5r
      · intro hd
        have hcop : Nat.Coprime 4 (5 ^ (j + 1)) := (show Nat.Coprime 4 5 by decide).pow_right _
        exact hnd4 (hcop.dvd_of_dvd_mul_left hd)
      · intro hd
        have hcop : Nat.Coprime 9 (5 ^ (j + 1)) := (show Nat.Coprime 9 5 by decide).pow_right _
        exact hnd9 (hcop.dvd_of_dvd_mul_left hd)
    -- Verify every m ∈ U has 1 <= m and rad m <= t
    have hU_valid : ∀ m ∈ U, 1 ≤ m ∧ (∏ q ∈ m.primeFactors, q) ≤ t := by
      intro m hm
      simp only [U, U2, U3, U5, Finset.mem_union] at hm
      rcases hm with h0 | (((h21 | h22) | (h23 | (h24 | h25))) | ((h31 | (h32 | h33)) | (h51 | h52)))
      · simp only [T0, Finset.mem_Icc] at h0
        refine ⟨h0.1, ?_⟩
        have hfac := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
        rw [Finsupp.prod, Nat.support_factorization] at hfac
        calc ∏ q ∈ m.primeFactors, q ≤ ∏ q ∈ m.primeFactors, q ^ m.factorization q := by
              apply Finset.prod_le_prod'; intro q hq
              have hq_pr := Nat.prime_of_mem_primeFactors hq
              have hge1 := Nat.Prime.factorization_pos_of_dvd hq_pr (by omega) (Nat.dvd_of_mem_primeFactors hq)
              exact Nat.le_self_pow (by omega) q
          _ = m := hfac
          _ ≤ t := h0.2
      · simp only [T2, I2, Finset.mem_image, Finset.mem_Ioc] at h21; obtain ⟨r, ⟨hr1, hr2⟩, rfl⟩ := h21
        exact ⟨by omega, hrad_mul_pow 2 1 r Nat.prime_two le_rfl (by omega) (by omega)⟩
      · simp only [T2, I2, Finset.mem_image, Finset.mem_Ioc] at h22; obtain ⟨r, ⟨hr1, hr2⟩, rfl⟩ := h22
        exact ⟨by omega, hrad_mul_pow 2 2 r Nat.prime_two (by omega) (by omega) (by omega)⟩
      · simp only [T2, I2, Finset.mem_image, Finset.mem_Ioc] at h23; obtain ⟨r, ⟨hr1, hr2⟩, rfl⟩ := h23
        exact ⟨by omega, hrad_mul_pow 2 3 r Nat.prime_two (by omega) (by omega) (by omega)⟩
      · simp only [T2, I2, Finset.mem_image, Finset.mem_Ioc] at h24; obtain ⟨r, ⟨hr1, hr2⟩, rfl⟩ := h24
        exact ⟨by omega, hrad_mul_pow 2 4 r Nat.prime_two (by omega) (by omega) (by omega)⟩
      · simp only [T2, I2, Finset.mem_image, Finset.mem_Ioc] at h25; obtain ⟨r, ⟨hr1, hr2⟩, rfl⟩ := h25
        exact ⟨by omega, hrad_mul_pow 2 5 r Nat.prime_two (by omega) (by omega) (by omega)⟩
      · simp only [T3, I3, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc] at h31; obtain ⟨r, ⟨⟨hr1, hr2⟩, _⟩, rfl⟩ := h31
        exact ⟨by omega, hrad_mul_pow 3 1 r Nat.prime_three le_rfl (by omega) (by omega)⟩
      · simp only [T3, I3, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc] at h32; obtain ⟨r, ⟨⟨hr1, hr2⟩, _⟩, rfl⟩ := h32
        exact ⟨by omega, hrad_mul_pow 3 2 r Nat.prime_three (by omega) (by omega) (by omega)⟩
      · simp only [T3, I3, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc] at h33; obtain ⟨r, ⟨⟨hr1, hr2⟩, _⟩, rfl⟩ := h33
        exact ⟨by omega, hrad_mul_pow 3 3 r Nat.prime_three (by omega) (by omega) (by omega)⟩
      · simp only [T5, I5, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc] at h51; obtain ⟨r, ⟨⟨hr1, hr2⟩, _⟩, rfl⟩ := h51
        exact ⟨by omega, hrad_mul_pow 5 1 r (by decide) le_rfl (by omega) (by omega)⟩
      · simp only [T5, I5, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc] at h52; obtain ⟨r, ⟨⟨hr1, hr2⟩, _⟩, rfl⟩ := h52
        exact ⟨by omega, hrad_mul_pow 5 2 r (by decide) (by omega) (by omega) (by omega)⟩
    -- Sum over U splits cleanly into T0 + U2 + U3 + U5
    have hsum_U : ∑ m ∈ U, (1 : ℝ) / (m : ℝ) =
        harmSum t + (31 / 64 : ℝ) * (∑ r ∈ I2, (1 : ℝ) / (r : ℝ)) +
        (13 / 81 : ℝ) * (∑ r ∈ I3, (1 : ℝ) / (r : ℝ)) +
        (6 / 125 : ℝ) * (∑ r ∈ I5, (1 : ℝ) / (r : ℝ)) := by
      have hd_U2 : ∀ m ∈ U2, t < m ∧ 4 ∣ m := by
        intro m hm; simp only [U2, Finset.mem_union] at hm
        rcases hm with (h | h) | (h | (h | h))
        · have := hT2_rng 1 le_rfl m h; exact ⟨by omega, this.2.2⟩
        · have := hT2_rng 2 (by omega) m h; exact ⟨by omega, this.2.2⟩
        · have := hT2_rng 3 (by omega) m h; exact ⟨by omega, this.2.2⟩
        · have := hT2_rng 4 (by omega) m h; exact ⟨by omega, this.2.2⟩
        · have := hT2_rng 5 (by omega) m h; exact ⟨by omega, this.2.2⟩
      have hd_U3 : ∀ m ∈ U3, t < m ∧ ¬ 4 ∣ m ∧ 9 ∣ m := by
        intro m hm; simp only [U3, Finset.mem_union] at hm
        rcases hm with h | (h | h)
        · have := hT3_rng 1 le_rfl m h; exact ⟨by omega, this.2.2.1, this.2.2.2⟩
        · have := hT3_rng 2 (by omega) m h; exact ⟨by omega, this.2.2.1, this.2.2.2⟩
        · have := hT3_rng 3 (by omega) m h; exact ⟨by omega, this.2.2.1, this.2.2.2⟩
      have hd_U5 : ∀ m ∈ U5, t < m ∧ ¬ 4 ∣ m ∧ ¬ 9 ∣ m := by
        intro m hm; simp only [U5, Finset.mem_union] at hm
        rcases hm with h | h
        · have := hT5_rng 1 le_rfl m h; exact ⟨by omega, this.2.2.1, this.2.2.2⟩
        · have := hT5_rng 2 (by omega) m h; exact ⟨by omega, this.2.2.1, this.2.2.2⟩
      have hdisj_T0 : Disjoint T0 (U2 ∪ (U3 ∪ U5)) := by
        rw [Finset.disjoint_left]; intro m h0 hrest
        have hm_le : m ≤ t := (Finset.mem_Icc.mp h0).2
        simp only [Finset.mem_union] at hrest
        rcases hrest with h2 | h3 | h5
        · have := (hd_U2 m h2).1; omega
        · have := (hd_U3 m h3).1; omega
        · have := (hd_U5 m h5).1; omega
      have hdisj_U2 : Disjoint U2 (U3 ∪ U5) := by
        rw [Finset.disjoint_left]; intro m h2 hrest
        have h4 := (hd_U2 m h2).2
        simp only [Finset.mem_union] at hrest
        rcases hrest with h3 | h5
        · exact (hd_U3 m h3).2.1 h4
        · exact (hd_U5 m h5).2.1 h4
      have hdisj_U3 : Disjoint U3 U5 := by
        rw [Finset.disjoint_left]; intro m h3 h5
        exact (hd_U5 m h5).2.2 (hd_U3 m h3).2.2
      have hsum_U2 : ∑ m ∈ U2, (1 : ℝ) / (m : ℝ) = (31 / 64 : ℝ) * ∑ r ∈ I2, (1 : ℝ) / (r : ℝ) := by
        have hd12 : Disjoint (T2 1) (T2 2) := Finset.disjoint_left.mpr (fun m h1 h2 => by
          have a := hT2_rng 1 le_rfl m h1; have b := hT2_rng 2 (by omega) m h2; omega)
        have hd45 : Disjoint (T2 4) (T2 5) := Finset.disjoint_left.mpr (fun m h1 h2 => by
          have a := hT2_rng 4 (by omega) m h1; have b := hT2_rng 5 (by omega) m h2; omega)
        have hd345 : Disjoint (T2 3) (T2 4 ∪ T2 5) := Finset.disjoint_left.mpr (fun m h1 h2 => by
          have a := hT2_rng 3 (by omega) m h1
          rcases Finset.mem_union.mp h2 with h | h
          · have b := hT2_rng 4 (by omega) m h; omega
          · have b := hT2_rng 5 (by omega) m h; omega)
        have hd12_345 : Disjoint (T2 1 ∪ T2 2) (T2 3 ∪ (T2 4 ∪ T2 5)) := Finset.disjoint_left.mpr (fun m h1 h2 => by
          have hle : m ≤ 4 * t := by
            rcases Finset.mem_union.mp h1 with h | h
            · have := hT2_rng 1 le_rfl m h; omega
            · have := hT2_rng 2 (by omega) m h; omega
          rcases Finset.mem_union.mp h2 with h | h
          · have := hT2_rng 3 (by omega) m h; omega
          · rcases Finset.mem_union.mp h with h | h
            · have := hT2_rng 4 (by omega) m h; omega
            · have := hT2_rng 5 (by omega) m h; omega)
        simp only [U2]
        rw [Finset.sum_union hd12_345, Finset.sum_union hd12, Finset.sum_union hd345, Finset.sum_union hd45]
        simp only [T2]
        rw [hsum_img _ _ (by positivity), hsum_img _ _ (by positivity), hsum_img _ _ (by positivity),
          hsum_img _ _ (by positivity), hsum_img _ _ (by positivity)]
        norm_num; ring
      have hsum_U3 : ∑ m ∈ U3, (1 : ℝ) / (m : ℝ) = (13 / 81 : ℝ) * ∑ r ∈ I3, (1 : ℝ) / (r : ℝ) := by
        have hd23 : Disjoint (T3 2) (T3 3) := Finset.disjoint_left.mpr (fun m h1 h2 => by
          have a := hT3_rng 2 (by omega) m h1; have b := hT3_rng 3 (by omega) m h2; omega)
        have hd123 : Disjoint (T3 1) (T3 2 ∪ T3 3) := Finset.disjoint_left.mpr (fun m h1 h2 => by
          have a := hT3_rng 1 le_rfl m h1
          rcases Finset.mem_union.mp h2 with h | h
          · have b := hT3_rng 2 (by omega) m h; omega
          · have b := hT3_rng 3 (by omega) m h; omega)
        simp only [U3]
        rw [Finset.sum_union hd123, Finset.sum_union hd23]
        simp only [T3]
        rw [hsum_img _ _ (by positivity), hsum_img _ _ (by positivity), hsum_img _ _ (by positivity)]
        norm_num; ring
      have hsum_U5 : ∑ m ∈ U5, (1 : ℝ) / (m : ℝ) = (6 / 125 : ℝ) * ∑ r ∈ I5, (1 : ℝ) / (r : ℝ) := by
        have hd12 : Disjoint (T5 1) (T5 2) := Finset.disjoint_left.mpr (fun m h1 h2 => by
          have a := hT5_rng 1 le_rfl m h1; have b := hT5_rng 2 (by omega) m h2; omega)
        simp only [U5]
        rw [Finset.sum_union hd12]
        simp only [T5]
        rw [hsum_img _ _ (by positivity), hsum_img _ _ (by positivity)]
        norm_num; ring
      simp only [U]
      rw [Finset.sum_union hdisj_T0, Finset.sum_union hdisj_U2, Finset.sum_union hdisj_U3,
        hsum_U2, hsum_U3, hsum_U5]
      change harmSum t + _ = _
      ring
    -- Lower bound each of the 4 pieces!
    -- Piece 0: harmSum t >= log(t + 1) + 5716/10000
    have hP0 : Real.log ((t : ℝ) + 1) + 5716 / 10000 ≤ harmSum t := by
      have h100_le := harmSum_sub_ge_log 100 t (by omega)
      rw [Real.log_div (by positivity) (by norm_num)] at h100_le
      have hH100 : (518692 / 100000 : ℝ) ≤ harmSum 100 := by
        have hnat : ∑ k ∈ Finset.Icc 1 100, 100000 / k = 518692 := by decide
        have hR : ((∑ k ∈ Finset.Icc 1 100, 100000 / k : ℕ) : ℝ) / 100000 ≤ harmSum 100 := by
          unfold harmSum
          rw [Nat.cast_sum, Finset.sum_div]
          apply Finset.sum_le_sum; intro k hk
          rw [Finset.mem_Icc] at hk
          have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          have hdiv : ((100000 / k : ℕ) : ℝ) ≤ 100000 / (k : ℝ) := Nat.cast_div_le
          rw [div_le_div_iff₀ (by norm_num) hk0]
          rw [le_div_iff₀ hk0] at hdiv
          linarith
        rw [hnat] at hR; exact_mod_cast hR
      have hlog101 : Real.log 101 ≤ 46153 / 10000 := by
        have := log_le_of_pow_two (x := (101 : ℝ)) (r := 101 / 64) 6 (by norm_num) (by norm_num)
        linarith
      have h101 : ((100 : ℕ) : ℝ) + 1 = 101 := by norm_num
      rw [h101] at h100_le
      linarith
    -- Helper: ∑ r ∈ Ioc a b, 1/r = harmSum b - harmSum a
    have hsum_Ioc : ∀ a b : ℕ, a ≤ b → ∑ r ∈ Finset.Ioc a b, (1 : ℝ) / (r : ℝ) = harmSum b - harmSum a := by
      intro a b hab
      unfold harmSum
      have hset : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      rw [hset, Finset.sum_union]
      · ring
      · rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2; omega
    -- Helper: ∑_{r ∈ Ioc a b, d ∣ r} 1/r = (1/d) * (harmSum (b/d) - harmSum (a/d))
    have hsum_Ioc_dvd : ∀ a b d : ℕ, 0 < d → a ≤ b →
        ∑ r ∈ (Finset.Ioc a b).filter (fun r => d ∣ r), (1 : ℝ) / (r : ℝ) =
        (1 / (d : ℝ)) * (harmSum (b / d) - harmSum (a / d)) := by
      intro a b d hd hab
      have hset : (Finset.Ioc a b).filter (fun r => d ∣ r) =
          (Finset.Ioc (a / d) (b / d)).image (fun s => d * s) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hr1, hr2⟩, ⟨s, rfl⟩⟩
          refine ⟨s, ⟨?_, ?_⟩, rfl⟩
          · exact Nat.div_lt_of_lt_mul (by linarith)
          · exact Nat.le_div_iff_mul_le hd |>.mpr (by linarith)
        · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
          refine ⟨⟨?_, ?_⟩, ⟨s, rfl⟩⟩
          · have hlt := (Nat.div_lt_iff_lt_mul hd).mp hs1; nlinarith
          · have hle := (Nat.le_div_iff_mul_le hd).mp hs2; nlinarith
      rw [hset, hsum_img d _ hd, hsum_Ioc (a / d) (b / d) (Nat.div_le_div_right hab)]
    -- Piece 2: ∑ r ∈ I2, 1/r >= log(1200/604) >= 6864/10000
    have hP2 : (6864 / 10000 : ℝ) ≤ ∑ r ∈ I2, (1 : ℝ) / (r : ℝ) := by
      rw [show I2 = Finset.Ioc (t / 4) (t / 2) from rfl, hsum_Ioc (t / 4) (t / 2) (by omega)]
      have h1 := harmSum_sub_ge_log (t / 4) (t / 2) (by omega)
      have hfrac : (1200 / 604 : ℝ) ≤ (((t / 2 : ℕ) : ℝ) + 1) / (((t / 4 : ℕ) : ℝ) + 1) := by
        have ht2 : (t : ℝ) / 2 ≤ ((t / 2 : ℕ) : ℝ) + 1 := by
          have : t ≤ 2 * (t / 2) + 2 := by omega
          have hR : (t : ℝ) ≤ 2 * ((t / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast this
          linarith
        have ht4 : ((t / 4 : ℕ) : ℝ) ≤ (t : ℝ) / 4 := Nat.cast_div_le
        have htR : (600 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht600
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      have hlog_ge : (6864 / 10000 : ℝ) ≤ Real.log (1200 / 604) := by
        have := log_ge_of_pow_two_sub (x := (1200 / 604 : ℝ)) (r := 1208 / 1200) 1 (by norm_num) (by norm_num)
        linarith
      exact hlog_ge.trans ((Real.log_le_log (by norm_num) hfrac).trans h1)
    -- Piece 3: ∑ r ∈ I3, 1/r >= log(1800/609) - (1/4)*log(1800/564) >= 7934/10000
    have hP3 : (7934 / 10000 : ℝ) ≤ ∑ r ∈ I3, (1 : ℝ) / (r : ℝ) := by
      have hsub_eq : ∑ r ∈ I3, (1 : ℝ) / (r : ℝ) =
          (harmSum (t / 3) - harmSum (t / 9)) - (1 / 4 : ℝ) * (harmSum (t / 12) - harmSum (t / 36)) := by
        have h1 := Finset.sum_filter_add_sum_filter_not (Finset.Ioc (t / 9) (t / 3))
          (fun r => 4 ∣ r) (fun r => (1 : ℝ) / (r : ℝ))
        have h2 := hsum_Ioc_dvd (t / 9) (t / 3) 4 (by norm_num) (by omega)
        have h3 := hsum_Ioc (t / 9) (t / 3) (by omega)
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
          show (3 * 4 : ℕ) = 12 by rfl, show (9 * 4 : ℕ) = 36 by rfl,
          show ((4 : ℕ) : ℝ) = 4 by norm_num] at h2
        change ∑ r ∈ (Finset.Ioc (t / 9) (t / 3)).filter (fun r => ¬ 4 ∣ r), _ = _
        linarith
      rw [hsub_eq]
      have hlow : (10836 / 10000 : ℝ) ≤ harmSum (t / 3) - harmSum (t / 9) := by
        have h1 := harmSum_sub_ge_log (t / 9) (t / 3) (by omega)
        have hfrac : (1800 / 609 : ℝ) ≤ (((t / 3 : ℕ) : ℝ) + 1) / (((t / 9 : ℕ) : ℝ) + 1) := by
          have ht3 : (t : ℝ) / 3 ≤ ((t / 3 : ℕ) : ℝ) + 1 := by
            have : t ≤ 3 * (t / 3) + 3 := by omega
            have hR : (t : ℝ) ≤ 3 * ((t / 3 : ℕ) : ℝ) + 3 := by exact_mod_cast this
            linarith
          have ht9 : ((t / 9 : ℕ) : ℝ) ≤ (t : ℝ) / 9 := Nat.cast_div_le
          have htR : (600 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht600
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith
        have hlog_ge : (10836 / 10000 : ℝ) ≤ Real.log (1800 / 609) := by
          have := log_ge_of_pow_two_sub (x := (1800 / 609 : ℝ)) (r := 2436 / 1800) 2 (by norm_num) (by norm_num)
          linarith
        exact hlog_ge.trans ((Real.log_le_log (by norm_num) hfrac).trans h1)
      have hup : harmSum (t / 12) - harmSum (t / 36) ≤ 11607 / 10000 := by
        have h1 := harmSum_sub_le_log (t / 36) (t / 12) (by omega) (by omega)
        have hfrac : ((t / 12 : ℕ) : ℝ) / ((t / 36 : ℕ) : ℝ) ≤ 1800 / 564 := by
          have ht12 : ((t / 12 : ℕ) : ℝ) ≤ (t : ℝ) / 12 := Nat.cast_div_le
          have ht36 : (t : ℝ) / 36 - 1 ≤ ((t / 36 : ℕ) : ℝ) := by
            have : t ≤ 36 * (t / 36) + 36 := by omega
            have hR : (t : ℝ) ≤ 36 * ((t / 36 : ℕ) : ℝ) + 36 := by exact_mod_cast this
            linarith
          have htR : (600 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht600
          rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < t / 36)) (by norm_num)]
          nlinarith
        have hlog_le : Real.log (1800 / 564) ≤ 11607 / 10000 := by
          have := log_le_of_pow_two (x := (1800 / 564 : ℝ)) (r := 1800 / 1128) 1 (by norm_num) (by norm_num)
          linarith
        exact h1.trans ((Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < t / 12))
          (by exact_mod_cast (by omega : 0 < t / 36))) hfrac).trans hlog_le)
      linarith
    -- Piece 5: ∑ r ∈ I5, 1/r >= log(3000/625) - (1/4)*log 6 - (1/9)*log 8 >= 8890/10000
    have hP5 : (8890 / 10000 : ℝ) ≤ ∑ r ∈ I5, (1 : ℝ) / (r : ℝ) := by
      have hsub_ge : (harmSum (t / 5) - harmSum (t / 25)) -
          (1 / 4 : ℝ) * (harmSum (t / 20) - harmSum (t / 100)) -
          (1 / 9 : ℝ) * (harmSum (t / 45) - harmSum (t / 225)) ≤
          ∑ r ∈ I5, (1 : ℝ) / (r : ℝ) := by
        have hcov : Finset.Ioc (t / 25) (t / 5) ⊆
            I5 ∪ ((Finset.Ioc (t / 25) (t / 5)).filter (fun r => 4 ∣ r) ∪
                  (Finset.Ioc (t / 25) (t / 5)).filter (fun r => 9 ∣ r)) := by
          intro r hr
          simp only [Finset.mem_union, I5, Finset.mem_filter]
          by_cases h4 : 4 ∣ r
          · exact Or.inr (Or.inl ⟨hr, h4⟩)
          · by_cases h9 : 9 ∣ r
            · exact Or.inr (Or.inr ⟨hr, h9⟩)
            · exact Or.inl ⟨hr, h4, h9⟩
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r : ℕ => (1 : ℝ) / (r : ℝ))
          hcov (fun _ _ _ => by positivity)
        have hsum_union_le : ∀ A B : Finset ℕ,
            ∑ r ∈ A ∪ B, (1 : ℝ) / (r : ℝ) ≤ (∑ r ∈ A, (1 : ℝ) / (r : ℝ)) + (∑ r ∈ B, (1 : ℝ) / (r : ℝ)) := by
          intro A B
          have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun r : ℕ => (1 : ℝ) / (r : ℝ))
          have hnn : 0 ≤ ∑ r ∈ A ∩ B, (1 : ℝ) / (r : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
          linarith
        have hu1 := hsum_union_le I5 ((Finset.Ioc (t / 25) (t / 5)).filter (fun r => 4 ∣ r) ∪
            (Finset.Ioc (t / 25) (t / 5)).filter (fun r => 9 ∣ r))
        have hu2 := hsum_union_le ((Finset.Ioc (t / 25) (t / 5)).filter (fun r => 4 ∣ r))
          ((Finset.Ioc (t / 25) (t / 5)).filter (fun r => 9 ∣ r))
        have h0 := hsum_Ioc (t / 25) (t / 5) (by omega)
        have h4 := hsum_Ioc_dvd (t / 25) (t / 5) 4 (by norm_num) (by omega)
        have h9 := hsum_Ioc_dvd (t / 25) (t / 5) 9 (by norm_num) (by omega)
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
          show (5 * 4 : ℕ) = 20 by rfl, show (25 * 4 : ℕ) = 100 by rfl,
          show ((4 : ℕ) : ℝ) = 4 by norm_num] at h4
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
          show (5 * 9 : ℕ) = 45 by rfl, show (25 * 9 : ℕ) = 225 by rfl,
          show ((9 : ℕ) : ℝ) = 9 by norm_num] at h9
        linarith
      have hlow : (15681 / 10000 : ℝ) ≤ harmSum (t / 5) - harmSum (t / 25) := by
        have h1 := harmSum_sub_ge_log (t / 25) (t / 5) (by omega)
        have hfrac : (3000 / 625 : ℝ) ≤ (((t / 5 : ℕ) : ℝ) + 1) / (((t / 25 : ℕ) : ℝ) + 1) := by
          have ht5 : (t : ℝ) / 5 ≤ ((t / 5 : ℕ) : ℝ) + 1 := by
            have : t ≤ 5 * (t / 5) + 5 := by omega
            have hR : (t : ℝ) ≤ 5 * ((t / 5 : ℕ) : ℝ) + 5 := by exact_mod_cast this
            linarith
          have ht25 : ((t / 25 : ℕ) : ℝ) ≤ (t : ℝ) / 25 := Nat.cast_div_le
          have htR : (600 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht600
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith
        have hlog_ge : (15681 / 10000 : ℝ) ≤ Real.log (3000 / 625) := by
          have := log_ge_of_pow_two_add (x := (3000 / 625 : ℝ)) (r := 6 / 5) 2 (by norm_num) (by norm_num)
          linarith
        exact hlog_ge.trans ((Real.log_le_log (by norm_num) hfrac).trans h1)
      have hup4 : harmSum (t / 20) - harmSum (t / 100) ≤ 17919 / 10000 := by
        have h1 := harmSum_sub_le_log (t / 100) (t / 20) (by omega) (by omega)
        have hfrac : ((t / 20 : ℕ) : ℝ) / ((t / 100 : ℕ) : ℝ) ≤ 6 := by
          have ht20 : ((t / 20 : ℕ) : ℝ) ≤ (t : ℝ) / 20 := Nat.cast_div_le
          have ht100 : (t : ℝ) / 100 - 1 ≤ ((t / 100 : ℕ) : ℝ) := by
            have : t ≤ 100 * (t / 100) + 100 := by omega
            have hR : (t : ℝ) ≤ 100 * ((t / 100 : ℕ) : ℝ) + 100 := by exact_mod_cast this
            linarith
          have htR : (600 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht600
          rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < t / 100))]
          nlinarith
        have hlog_le : Real.log 6 ≤ 17919 / 10000 := by
          have := log_le_of_pow_two (x := (6 : ℝ)) (r := 3 / 2) 2 (by norm_num) (by norm_num)
          linarith
        exact h1.trans ((Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < t / 20))
          (by exact_mod_cast (by omega : 0 < t / 100))) hfrac).trans hlog_le)
      have hup9 : harmSum (t / 45) - harmSum (t / 225) ≤ 20795 / 10000 := by
        have h1 := harmSum_sub_le_log (t / 225) (t / 45) (by omega) (by omega)
        have hfrac : ((t / 45 : ℕ) : ℝ) / ((t / 225 : ℕ) : ℝ) ≤ 8 := by
          have ht45 : ((t / 45 : ℕ) : ℝ) ≤ (t : ℝ) / 45 := Nat.cast_div_le
          have ht225 : (t : ℝ) / 225 - 1 ≤ ((t / 225 : ℕ) : ℝ) := by
            have : t ≤ 225 * (t / 225) + 225 := by omega
            have hR : (t : ℝ) ≤ 225 * ((t / 225 : ℕ) : ℝ) + 225 := by exact_mod_cast this
            linarith
          have htR : (600 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht600
          rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < t / 225))]
          nlinarith
        have hlog_le : Real.log 8 ≤ 20795 / 10000 := by
          have := log_le_of_pow_two (x := (8 : ℝ)) (r := 1) 3 (by norm_num) le_rfl
          linarith
        exact h1.trans ((Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < t / 45))
          (by exact_mod_cast (by omega : 0 < t / 225))) hfrac).trans hlog_le)
      linarith
    have hmain := sum_inv_le_G1 t U hU_valid
    rw [hsum_U] at hmain
    linarith
  · -- Finite checkpoint cover for 6 <= t < 600 via 19 exact integer-scaled checkpoints!
    have hchk : ∀ (a b k : ℕ) (r : ℝ) (val : ℕ),
        a ≤ t → t ≤ b → G1_int a = val → ((b : ℝ) + 1) = 2 ^ k * r → 1 ≤ r →
        (k : ℝ) * (693147181 / 1000000000 : ℝ) +
          (r - 1) * (r ^ 2 + 10 * r + 1) / (6 * r * (r + 1)) + 107 / 100 ≤ (val : ℝ) / 10000 →
        Real.log ((t : ℝ) + 1) + 107 / 100 ≤ G_sum 1 t := by
      intro a b k r val hat htb hG heq hr hnum
      have hlog1 : Real.log ((t : ℝ) + 1) ≤ Real.log ((b : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : t + 1 ≤ b + 1))
      have hlog2 := log_le_of_pow_two k heq hr
      have hG1 := G1_int_le_G1 a t (by omega) hat
      rw [hG] at hG1
      linarith
    by_cases h7 : t ≤ 7
    · exact hchk 6 7 3 1 32500 (by omega) h7 (by decide) (by norm_num) le_rfl (by norm_num)
    by_cases h9 : t ≤ 9
    · exact hchk 8 9 3 (5 / 4) 34166 (by omega) h9 (by decide) (by norm_num) (by norm_num) (by norm_num)
    by_cases h12 : t ≤ 12
    · exact hchk 10 12 3 (13 / 8) 36666 (by omega) h12 (by decide) (by norm_num) (by norm_num) (by norm_num)
    by_cases h15 : t ≤ 15
    · exact hchk 13 15 4 1 38499 (by omega) h15 (by decide) (by norm_num) le_rfl (by norm_num)
    by_cases h20 : t ≤ 20
    · exact hchk 16 20 4 (21 / 16) 41415 (by omega) h20 (by decide) (by norm_num) (by norm_num) (by norm_num)
    by_cases h25 : t ≤ 25
    · exact hchk 21 25 4 (13 / 8) 43428 (by omega) h25 (by decide) (by norm_num) (by norm_num) (by norm_num)
    by_cases h31 : t ≤ 31
    · exact hchk 26 31 5 1 45715 (by omega) h31 (by decide) (by norm_num) le_rfl (by norm_num)
    by_cases h39 : t ≤ 39
    · exact hchk 32 39 5 (5 / 4) 47655 (by omega) h39 (by decide) (by norm_num) (by norm_num) (by norm_num)
    by_cases h51 : t ≤ 51
    · exact hchk 40 51 5 (13 / 8) 50444 (by omega) h51 (by decide) (by norm_num) (by norm_num) (by norm_num)
    by_cases h65 : t ≤ 65
    · exact hchk 52 65 6 (33 / 32) 52748 (by omega) h65 (by decide) (by norm_num) (by norm_num) (by norm_num)
    by_cases h84 : t ≤ 84
    · exact hchk 66 84 6 (85 / 64) 55203 (by omega) h84 (by decide) (by norm_num) (by norm_num) (by norm_num)
    by_cases h109 : t ≤ 109
    · exact hchk 85 109 6 (55 / 32) 57791 (by omega) h109 (by decide) (by norm_num) (by norm_num) (by norm_num)
    by_cases h142 : t ≤ 142
    · exact hchk 110 142 7 (143 / 128) 60429 (by omega) h142 (by decide) (by norm_num) (by norm_num) (by norm_num)
    by_cases h185 : t ≤ 185
    · exact hchk 143 185 7 (93 / 64) 63043 (by omega) h185 G1_int_143 (by norm_num) (by norm_num) (by norm_num)
    by_cases h238 : t ≤ 238
    · exact hchk 186 238 7 (239 / 128) 65540 (by omega) h238 G1_int_186 (by norm_num) (by norm_num) (by norm_num)
    by_cases h311 : t ≤ 311
    · exact hchk 239 311 8 (39 / 32) 68211 (by omega) h311 G1_int_239 (by norm_num) (by norm_num) (by norm_num)
    by_cases h398 : t ≤ 398
    · exact hchk 312 398 8 (399 / 256) 70648 (by omega) h398 G1_int_312 (by norm_num) (by norm_num) (by norm_num)
    by_cases h507 : t ≤ 507
    · exact hchk 399 507 8 (127 / 64) 73069 (by omega) h507 G1_int_399 (by norm_num) (by norm_num) (by norm_num)
    · exact hchk 508 599 9 (75 / 64) 75524 (by omega) (by omega) G1_int_508 (by norm_num) (by norm_num) (by norm_num)

/- ### Part 4B: Zero-Shift Abel Summation, Weighted Large Sieve Regime (`Y / k ≥ 3500`), and Main Theorem -/

/-- Exact discrete Abel summation identity on `Finset.Icc 1 Q`. -/
private lemma abel_sum_Icc (Q : ℕ) (hQ : 1 ≤ Q) (a f : ℕ → ℝ) :
    ∑ q ∈ Finset.Icc 1 Q, a q * f q =
      (∑ t ∈ Finset.Icc 1 (Q - 1), (∑ q ∈ Finset.Icc 1 t, a q) * (f t - f (t + 1))) +
      (∑ q ∈ Finset.Icc 1 Q, a q) * f Q := by
  induction Q, hQ using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hstep_a : ∑ q ∈ Finset.Icc 1 (m + 1), a q = (∑ q ∈ Finset.Icc 1 m, a q) + a (m + 1) := by
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
    have hstep_t : ∑ t ∈ Finset.Icc 1 m, (∑ q ∈ Finset.Icc 1 t, a q) * (f t - f (t + 1)) =
        (∑ t ∈ Finset.Icc 1 (m - 1), (∑ q ∈ Finset.Icc 1 t, a q) * (f t - f (t + 1))) +
        (∑ q ∈ Finset.Icc 1 m, a q) * (f m - f (m + 1)) := by
      nth_rw 1 [show Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
    have hstep_lhs : ∑ q ∈ Finset.Icc 1 (m + 1), a q * f q =
        (∑ q ∈ Finset.Icc 1 m, a q * f q) + a (m + 1) * f (m + 1) := by
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
    rw [hstep_lhs, ih, Nat.add_sub_cancel, hstep_a, hstep_t]
    ring

/-- Weighted sieve denominator sum `L_w(Q; k) = ∑_{q ≤ Q, (q, k) = 1, sqfree} (1 / φ(q)) / (A + B * q)`. -/
private noncomputable def Lw_sum (k Q : ℕ) (A B : ℝ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q k ∧ Squarefree q),
    (1 / (q.totient : ℝ)) / (A + B * (q : ℝ))

private lemma Lw_sum_ge_totient_mul (k Q : ℕ) (hk : 0 < k) (hQ : 1 ≤ Q)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ((k.totient : ℝ) / (k : ℝ)) * Lw_sum 1 Q A B ≤ Lw_sum k Q A B := by
  let a1 : ℕ → ℝ := fun q => if Nat.Coprime q 1 ∧ Squarefree q then 1 / (q.totient : ℝ) else 0
  let ak : ℕ → ℝ := fun q => if Nat.Coprime q k ∧ Squarefree q then 1 / (q.totient : ℝ) else 0
  let f : ℕ → ℝ := fun q => 1 / (A + B * (q : ℝ))
  have hLw1 : Lw_sum 1 Q A B = ∑ q ∈ Finset.Icc 1 Q, a1 q * f q := by
    unfold Lw_sum; rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro q _
    simp only [a1, f]; split_ifs <;> ring
  have hLwk : Lw_sum k Q A B = ∑ q ∈ Finset.Icc 1 Q, ak q * f q := by
    unfold Lw_sum; rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro q _
    simp only [ak, f]; split_ifs <;> ring
  have hG1 : ∀ t, ∑ q ∈ Finset.Icc 1 t, a1 q = G_sum 1 t := fun t => by
    unfold G_sum; rw [Finset.sum_filter]
  have hGk : ∀ t, ∑ q ∈ Finset.Icc 1 t, ak q = G_sum k t := fun t => by
    unfold G_sum; rw [Finset.sum_filter]
  rw [hLw1, hLwk, abel_sum_Icc Q hQ a1 f, abel_sum_Icc Q hQ ak f]
  simp_rw [hG1, hGk]
  rw [mul_add, Finset.mul_sum]
  have hf_anti : ∀ t : ℕ, 0 ≤ f t - f (t + 1) := by
    intro t
    simp only [f]
    have h1 : 0 < A + B * (t : ℝ) := by positivity
    have h2 : A + B * (t : ℝ) ≤ A + B * ((t + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := one_div_le_one_div_of_le h1 h2
    linarith
  have hf_nn : 0 ≤ f Q := by simp only [f]; positivity
  apply add_le_add
  · apply Finset.sum_le_sum; intro t _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (G_sum_ge_totient_mul k t hk) (hf_anti t)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (G_sum_ge_totient_mul k Q hk) hf_nn

/-- Exact values of `G_sum 1 t` for `t = 1, 2, 3, 4, 5`. -/
private lemma G_sum_one_small :
    G_sum 1 1 = 1 ∧ G_sum 1 2 = 2 ∧ G_sum 1 3 = 5 / 2 ∧ G_sum 1 4 = 5 / 2 ∧ G_sum 1 5 = 11 / 4 := by
  have hstep : ∀ m : ℕ, G_sum 1 (m + 1) = G_sum 1 m +
      (if Squarefree (m + 1) then 1 / ((m + 1).totient : ℝ) else 0) := by
    intro m; unfold G_sum
    have hset : (Finset.Icc 1 (m + 1)).filter (fun q => Nat.Coprime q 1 ∧ Squarefree q) =
        if Squarefree (m + 1) then
          insert (m + 1) ((Finset.Icc 1 m).filter (fun q => Nat.Coprime q 1 ∧ Squarefree q))
        else (Finset.Icc 1 m).filter (fun q => Nat.Coprime q 1 ∧ Squarefree q) := by
      split_ifs with hsq
      · ext q; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨⟨h1, h2⟩, _, hsqq⟩
          by_cases heq : q = m + 1
          · exact Or.inl heq
          · exact Or.inr ⟨⟨h1, by omega⟩, Nat.coprime_one_right _, hsqq⟩
        · rintro (rfl | ⟨⟨h1, h2⟩, _, hsqq⟩)
          · exact ⟨⟨by omega, le_rfl⟩, Nat.coprime_one_right _, hsq⟩
          · exact ⟨⟨h1, by omega⟩, Nat.coprime_one_right _, hsqq⟩
      · ext q; simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, _, hsqq⟩
          have hne : q ≠ m + 1 := fun h => hsq (h ▸ hsqq)
          exact ⟨⟨h1, by omega⟩, Nat.coprime_one_right _, hsqq⟩
        · rintro ⟨⟨h1, h2⟩, _, hsqq⟩
          exact ⟨⟨h1, by omega⟩, Nat.coprime_one_right _, hsqq⟩
    rw [hset]
    split_ifs with hsq
    · rw [Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega)]; ring
    · ring
  have h0 : G_sum 1 0 = 0 := by simp [G_sum]
  have hsq1 : Squarefree (1 : ℕ) := squarefree_one
  have hsq2 : Squarefree (2 : ℕ) := Nat.prime_two.squarefree
  have hsq3 : Squarefree (3 : ℕ) := Nat.prime_three.squarefree
  have hnsq4 : ¬ Squarefree (4 : ℕ) := fun h => Nat.prime_two.not_isUnit (h 2 (by decide))
  have hsq5 : Squarefree (5 : ℕ) := (show Nat.Prime 5 by decide).squarefree
  have h1 : G_sum 1 1 = 1 := by rw [hstep 0, h0, if_pos hsq1]; norm_num
  have h2 : G_sum 1 2 = 2 := by
    rw [hstep 1, h1, if_pos hsq2, Nat.totient_prime Nat.prime_two]; norm_num
  have h3 : G_sum 1 3 = 5 / 2 := by
    rw [hstep 2, h2, if_pos hsq3, Nat.totient_prime Nat.prime_three]; norm_num
  have h4 : G_sum 1 4 = 5 / 2 := by rw [hstep 3, h3, if_neg hnsq4]; norm_num
  have h5 : G_sum 1 5 = 11 / 4 := by
    rw [hstep 4, h4, if_pos hsq5, Nat.totient_prime (show Nat.Prime 5 by decide)]; norm_num
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Explicit lower bound on `A * L_w(Q; 1)` via zero-shift Abel summation + FTC integral. -/
private lemma mul_Lw_one_ge (Q : ℕ) (hQ : 7 ≤ Q) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    A / (A + B) + A / (A + 2 * B) + (1 / 2 : ℝ) * (A / (A + 3 * B)) +
      (1 / 4 : ℝ) * (A / (A + 5 * B)) +
      (Real.log 7 + 107 / 100 - 11 / 4) * (A / (A + 6 * B)) +
      Real.log ((((Q : ℝ) + 1) * (A + 7 * B)) / (7 * (A + B * ((Q : ℝ) + 1)))) ≤
    A * Lw_sum 1 Q A B := by
  let a1 : ℕ → ℝ := fun q => if Nat.Coprime q 1 ∧ Squarefree q then 1 / (q.totient : ℝ) else 0
  let f : ℕ → ℝ := fun q => 1 / (A + B * (q : ℝ))
  have hLw1 : Lw_sum 1 Q A B = ∑ q ∈ Finset.Icc 1 Q, a1 q * f q := by
    unfold Lw_sum; rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro q _
    simp only [a1, f]; split_ifs <;> ring
  have hG1 : ∀ t, ∑ q ∈ Finset.Icc 1 t, a1 q = G_sum 1 t := fun t => by
    unfold G_sum; rw [Finset.sum_filter]
  have hf_anti : ∀ t : ℕ, 0 ≤ f t - f (t + 1) := by
    intro t; simp only [f]
    have h1 : 0 < A + B * (t : ℝ) := by positivity
    have h2 : A + B * (t : ℝ) ≤ A + B * ((t + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith [one_div_le_one_div_of_le h1 h2]
  have hf_nn : 0 ≤ f Q := by simp only [f]; positivity
  -- Split Abel sum into t = 1..5 and t = 6..Q
  have habel : Lw_sum 1 Q A B =
      (∑ t ∈ Finset.Icc 1 5, G_sum 1 t * (f t - f (t + 1))) +
      (∑ t ∈ Finset.Icc 6 (Q - 1), G_sum 1 t * (f t - f (t + 1))) +
      G_sum 1 Q * f Q := by
    rw [hLw1, abel_sum_Icc Q (by omega) a1 f]
    simp_rw [hG1]
    have hset : Finset.Icc 1 (Q - 1) = Finset.Icc 1 5 ∪ Finset.Icc 6 (Q - 1) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hset, Finset.sum_union (Finset.disjoint_left.mpr (fun t ht1 ht2 => by
      simp only [Finset.mem_Icc] at ht1 ht2; omega))]
  -- Evaluate the t = 1..5 piece explicitly
  have h15 : ∑ t ∈ Finset.Icc 1 5, G_sum 1 t * (f t - f (t + 1)) =
      f 1 + f 2 + (1 / 2 : ℝ) * f 3 + (1 / 4 : ℝ) * f 5 - (11 / 4 : ℝ) * f 6 := by
    have ⟨hg1, hg2, hg3, hg4, hg5⟩ := G_sum_one_small
    have hset : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
    rw [hset]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    rw [hg1, hg2, hg3, hg4, hg5]
    ring
  -- Bound the t = 6..Q piece using G1_ge_log_add_107 and Abel summation back!
  let h : ℕ → ℝ := fun t => Real.log ((t : ℝ) + 1) + 107 / 100
  have htail_ge : h 6 * f 6 + ∑ q ∈ Finset.Icc 7 Q, (Real.log ((q : ℝ) + 1) - Real.log (q : ℝ)) * f q ≤
      (∑ t ∈ Finset.Icc 6 (Q - 1), G_sum 1 t * (f t - f (t + 1))) + G_sum 1 Q * f Q := by
    have hstep1 :
        (∑ t ∈ Finset.Icc 6 (Q - 1), h t * (f t - f (t + 1))) + h Q * f Q ≤
        (∑ t ∈ Finset.Icc 6 (Q - 1), G_sum 1 t * (f t - f (t + 1))) + G_sum 1 Q * f Q := by
      apply add_le_add
      · apply Finset.sum_le_sum; intro t ht
        rw [Finset.mem_Icc] at ht
        exact mul_le_mul_of_nonneg_right (G1_ge_log_add_107 t ht.1) (hf_anti t)
      · exact mul_le_mul_of_nonneg_right (G1_ge_log_add_107 Q (by omega)) hf_nn
    have hback : (∑ t ∈ Finset.Icc 6 (Q - 1), h t * (f t - f (t + 1))) + h Q * f Q =
        h 6 * f 6 + ∑ q ∈ Finset.Icc 7 Q, (Real.log ((q : ℝ) + 1) - Real.log (q : ℝ)) * f q := by
      clear hstep1 habel h15 hLw1 hf_nn
      induction Q, hQ using Nat.le_induction with
      | base =>
        simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton, h]
        norm_num; ring
      | succ m hm ih =>
        rw [Nat.add_sub_cancel]
        have hIcc1 : Finset.Icc 6 m = insert m (Finset.Icc 6 (m - 1)) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIcc2 : Finset.Icc 7 (m + 1) = insert (m + 1) (Finset.Icc 7 m) := by
          ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        rw [hIcc2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have hdiff : h (m + 1) - h m = Real.log (((m + 1 : ℕ) : ℝ) + 1) - Real.log ((m + 1 : ℕ) : ℝ) := by
          simp only [h]; push_cast; ring
        rw [← hdiff]
        linear_combination ih
    linarith
  -- Bound ∑ q ∈ Icc 7 Q, (log(q+1) - log q) * f q >= ∫_7^{Q+1} du / (u * (A + B * u))
  have hint_le : (1 / A) * Real.log ((((Q : ℝ) + 1) * (A + 7 * B)) / (7 * (A + B * ((Q : ℝ) + 1)))) ≤
      ∑ q ∈ Finset.Icc 7 Q, (Real.log ((q : ℝ) + 1) - Real.log (q : ℝ)) * f q := by
    have hcont : ContinuousOn (fun u : ℝ => 1 / (u * (A + B * u))) (Set.Icc 7 ((Q : ℝ) + 1)) := by
      apply ContinuousOn.div continuousOn_const
        (continuousOn_id.mul (continuousOn_const.add (continuousOn_const.mul continuousOn_id)))
      intro u hu
      have hu0 : 0 < u := by linarith [hu.1]
      have hden : 0 < A + B * u := by nlinarith
      exact (mul_pos hu0 hden).ne'
    have hftc : ∀ a b : ℝ, 7 ≤ a → a ≤ b → b ≤ (Q : ℝ) + 1 →
        ∫ u in a..b, (1 / (u * (A + B * u))) =
        (1 / A) * Real.log ((b * (A + B * a)) / (a * (A + B * b))) := by
      intro a b ha hab hb
      have hderiv : ∀ u ∈ Set.uIcc a b,
          HasDerivAt (fun v : ℝ => (1 / A) * Real.log (v / (A + B * v))) (1 / (u * (A + B * u))) u := by
        intro u hu
        rw [Set.uIcc_of_le hab] at hu
        have hu0 : 0 < u := by linarith [hu.1]
        have hden : 0 < A + B * u := by nlinarith
        have hdiv : HasDerivAt (fun v : ℝ => v / (A + B * v))
            ((1 * (A + B * u) - u * B) / (A + B * u) ^ 2) u := by
          have hd2 : HasDerivAt (fun v : ℝ => A + B * v) B u := by
            have := ((hasDerivAt_id' u).const_mul B).const_add A
            simpa only [mul_one] using this
          exact (hasDerivAt_id' u).div hd2 hden.ne'
        have hlog := hdiv.log (div_pos hu0 hden).ne'
        exact (hlog.const_mul (1 / A)).congr_deriv (by field_simp [hA.ne', hu0.ne', hden.ne']; ring)
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((hcont.mono (Set.Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab)
      rw [h1, ← mul_sub]
      congr 1
      have ha0 : 0 < a := by linarith
      have hb0 : 0 < b := by linarith
      have hda : 0 < A + B * a := by nlinarith
      have hdb : 0 < A + B * b := by nlinarith
      rw [← Real.log_div (div_pos hb0 hdb).ne' (div_pos ha0 hda).ne']
      congr 1
      field_simp [ha0.ne', hb0.ne', hda.ne', hdb.ne']
    -- Compare each unit interval [q, q+1]
    have hstep_int : ∀ q ∈ Finset.Icc 7 Q,
        ∫ u in (q : ℝ)..((q : ℝ) + 1), (1 / (u * (A + B * u))) ≤
        (Real.log ((q : ℝ) + 1) - Real.log (q : ℝ)) * f q := by
      intro q hq
      rw [Finset.mem_Icc] at hq
      have hq7 : (7 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1
      have hqQ : (q : ℝ) + 1 ≤ (Q : ℝ) + 1 := by exact_mod_cast (by omega : q + 1 ≤ Q + 1)
      have hcont_rhs : ContinuousOn (fun u : ℝ => (1 / u) * f q) (Set.Icc (q : ℝ) ((q : ℝ) + 1)) := by
        exact (continuousOn_const.div continuousOn_id (fun u hu => by simp only [id_eq]; linarith [hu.1, hq7])).mul continuousOn_const
      have hmono : ∫ u in (q : ℝ)..((q : ℝ) + 1), (1 / (u * (A + B * u))) ≤
          ∫ u in (q : ℝ)..((q : ℝ) + 1), (1 / u) * f q :=
        intervalIntegral.integral_mono_on (by linarith : (q : ℝ) ≤ (q : ℝ) + 1)
          ((hcont.mono (Set.Icc_subset_Icc hq7 hqQ)).intervalIntegrable_of_Icc (by linarith))
          (hcont_rhs.intervalIntegrable_of_Icc (by linarith))
          (fun u hu => by
            have hu0 : 0 < u := by linarith [hu.1]
            have hden1 : 0 < A + B * (q : ℝ) := by nlinarith
            have hden2 : A + B * (q : ℝ) ≤ A + B * u := by nlinarith [hu.1]
            exact (one_div_le_one_div_of_le (mul_pos hu0 hden1)
              (mul_le_mul_of_nonneg_left hden2 hu0.le)).trans_eq (by simp only [f]; field_simp [hu0.ne', hden1.ne']))
      have hrhs_eval : ∫ u in (q : ℝ)..((q : ℝ) + 1), (1 / u) * f q =
          (Real.log ((q : ℝ) + 1) - Real.log (q : ℝ)) * f q := by
        rw [intervalIntegral.integral_mul_const]
        congr 1
        have hderiv : ∀ u ∈ Set.uIcc (q : ℝ) ((q : ℝ) + 1), HasDerivAt Real.log (1 / u) u := by
          intro u hu; rw [Set.uIcc_of_le (by linarith)] at hu
          exact (Real.hasDerivAt_log (by linarith [hu.1, hq7])).congr_deriv (by rw [one_div])
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((continuousOn_const.div continuousOn_id (fun u hu => by simp only [id_eq]; linarith [hu.1, hq7])).intervalIntegrable_of_Icc (by linarith))
        exact h1
      rwa [hrhs_eval] at hmono
    -- Sum integrals over q = 7..Q
    have hsum_int : ∫ u in (7 : ℝ)..((Q : ℝ) + 1), (1 / (u * (A + B * u))) =
        ∑ q ∈ Finset.Icc 7 Q, ∫ u in (q : ℝ)..((q : ℝ) + 1), (1 / (u * (A + B * u))) := by
      have hgen : ∀ M : ℕ, 7 ≤ M → M ≤ Q →
          ∫ u in (7 : ℝ)..((M : ℝ) + 1), (1 / (u * (A + B * u))) =
          ∑ q ∈ Finset.Icc 7 M, ∫ u in (q : ℝ)..((q : ℝ) + 1), (1 / (u * (A + B * u))) := by
        intro M hM7 hMQ
        induction M, hM7 using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [show Finset.Icc 7 (m + 1) = insert (m + 1) (Finset.Icc 7 m) by
            ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
          rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ← ih (by omega)]
          have hm7 : (7 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : 7 ≤ m + 1)
          have hmQ : ((m + 1 : ℕ) : ℝ) + 1 ≤ (Q : ℝ) + 1 := by exact_mod_cast (by omega : m + 2 ≤ Q + 1)
          push_cast at hmQ
          have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
            ((hcont.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hm7)
            ((hcont.mono (Set.Icc_subset_Icc hm7 hmQ)).intervalIntegrable_of_Icc (by linarith))
          push_cast
          linarith
      exact hgen Q hQ le_rfl
    have hftc_full := hftc 7 ((Q : ℝ) + 1) le_rfl (by exact_mod_cast (by omega : 7 ≤ Q + 1)) le_rfl
    have hrew_arg : (((Q : ℝ) + 1) * (A + B * 7)) / (7 * (A + B * ((Q : ℝ) + 1))) =
        (((Q : ℝ) + 1) * (A + 7 * B)) / (7 * (A + B * ((Q : ℝ) + 1))) := by ring
    rw [hrew_arg] at hftc_full
    rw [← hftc_full, hsum_int]
    exact Finset.sum_le_sum hstep_int
  -- Combine and multiply by A > 0
  have hLw_ge : f 1 + f 2 + (1 / 2 : ℝ) * f 3 + (1 / 4 : ℝ) * f 5 +
      (Real.log 7 + 107 / 100 - 11 / 4) * f 6 +
      (1 / A) * Real.log ((((Q : ℝ) + 1) * (A + 7 * B)) / (7 * (A + B * ((Q : ℝ) + 1)))) ≤
      Lw_sum 1 Q A B := by
    have h6 : h 6 = Real.log 7 + 107 / 100 := by simp only [h]; norm_num
    rw [h6] at htail_ge
    linarith
  have hmul := mul_le_mul_of_nonneg_left hLw_ge hA.le
  have hrew : A * (f 1 + f 2 + (1 / 2 : ℝ) * f 3 + (1 / 4 : ℝ) * f 5 +
      (Real.log 7 + 107 / 100 - 11 / 4) * f 6 +
      (1 / A) * Real.log ((((Q : ℝ) + 1) * (A + 7 * B)) / (7 * (A + B * ((Q : ℝ) + 1))))) =
      A / (A + B) + A / (A + 2 * B) + (1 / 2 : ℝ) * (A / (A + 3 * B)) +
      (1 / 4 : ℝ) * (A / (A + 5 * B)) +
      (Real.log 7 + 107 / 100 - 11 / 4) * (A / (A + 6 * B)) +
      Real.log ((((Q : ℝ) + 1) * (A + 7 * B)) / (7 * (A + B * ((Q : ℝ) + 1)))) := by
    simp only [f]; field_simp [hA.ne']; ring
  linarith

/-- Uniform analytic lower bound: for `x ≥ 3500`, `Q = ⌊√(x / (177/100))⌋`,
`(x + 1) * L_w(Q; 1) ≥ (1 / 2) * log x + 85 / 1000`. -/
private lemma mul_Lw_one_ge_asymp (x : ℝ) (hx : 3500 ≤ x) (Q : ℕ)
    (hQ : Q = Nat.floor (Real.sqrt (x / (177 / 100 : ℝ)))) :
    (1 / 2 : ℝ) * Real.log x + 85 / 1000 ≤
      (x + 1) * Lw_sum 1 Q (x + 1) ((177 / 100 : ℝ) * (Q : ℝ)) := by
  have hC : (0 : ℝ) < (177 / 100 : ℝ) := by norm_num
  have hx0 : 0 < x := by linarith
  have hA : 0 < x + 1 := by linarith
  have hsqrt_ge : 44 ≤ Real.sqrt (x / (177 / 100 : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hQ_ge : 44 ≤ Q := by rw [hQ]; exact Nat.le_floor hsqrt_ge
  have hQR_ge : (44 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge
  have hQ_le : (Q : ℝ) ≤ Real.sqrt (x / (177 / 100 : ℝ)) := by
    rw [hQ]; exact Nat.floor_le (Real.sqrt_nonneg _)
  have hQ_lt : Real.sqrt (x / (177 / 100 : ℝ)) < (Q : ℝ) + 1 := by
    rw [hQ]; exact Nat.lt_floor_add_one _
  let A : ℝ := x + 1
  let B : ℝ := (177 / 100 : ℝ) * (Q : ℝ)
  have hB : 0 < B := by positivity
  -- Miracle 2-line identity: A + B * (Q + 1) <= (2 * sqrt(C * x) - 17/10) * (Q + 1)
  have hmiracle : A + B * ((Q : ℝ) + 1) ≤ (2 * Real.sqrt ((177 / 100 : ℝ) * x) - 17 / 10) * ((Q : ℝ) + 1) := by
    have h1 : Real.sqrt x = Real.sqrt (177 / 100 : ℝ) * Real.sqrt (x / (177 / 100 : ℝ)) := by
      rw [← Real.sqrt_mul hC.le, mul_div_cancel₀ x hC.ne']
    have hdiff_le : Real.sqrt (177 / 100 : ℝ) * ((Q : ℝ) + 1) - Real.sqrt x ≤ Real.sqrt (177 / 100 : ℝ) := by
      rw [h1]
      have hsub : (Q : ℝ) + 1 - Real.sqrt (x / (177 / 100 : ℝ)) ≤ 1 := by linarith only [hQ_le]
      have hnn := Real.sqrt_nonneg (177 / 100 : ℝ)
      nlinarith only [hsub, hnn]
    have hdiff_nn : 0 ≤ Real.sqrt (177 / 100 : ℝ) * ((Q : ℝ) + 1) - Real.sqrt x := by
      rw [h1]
      have hnn := Real.sqrt_nonneg (177 / 100 : ℝ)
      nlinarith only [hQ_lt, hnn]
    have hsq_le : (Real.sqrt (177 / 100 : ℝ) * ((Q : ℝ) + 1) - Real.sqrt x) ^ 2 ≤ 177 / 100 := by
      calc _ ≤ (Real.sqrt (177 / 100 : ℝ)) ^ 2 := pow_le_pow_left₀ hdiff_nn hdiff_le 2
        _ = 177 / 100 := Real.sq_sqrt hC.le
    have hid : A + B * ((Q : ℝ) + 1) - (2 * Real.sqrt ((177 / 100 : ℝ) * x) - 17 / 10) * ((Q : ℝ) + 1) =
        (Real.sqrt (177 / 100 : ℝ) * ((Q : ℝ) + 1) - Real.sqrt x) ^ 2 + 1 - (7 / 100 : ℝ) * ((Q : ℝ) + 1) := by
      have hsqC : (Real.sqrt (177 / 100 : ℝ)) ^ 2 = 177 / 100 := Real.sq_sqrt hC.le
      have hsqx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx0.le
      have hmul_sq : Real.sqrt (177 / 100 : ℝ) * Real.sqrt x = Real.sqrt ((177 / 100 : ℝ) * x) :=
        (Real.sqrt_mul hC.le x).symm
      dsimp only [A, B]
      linear_combination -((Q : ℝ) + 1) ^ 2 * hsqC - hsqx + 2 * ((Q : ℝ) + 1) * hmul_sq
    linarith only [hid, hsq_le, hQR_ge]
  have hsqrtCx_ge : 78 ≤ Real.sqrt ((177 / 100 : ℝ) * x) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith only [hx]
  have h2sqrt_pos : 0 < 2 * Real.sqrt ((177 / 100 : ℝ) * x) - 17 / 10 := by linarith only [hsqrtCx_ge]
  -- Lower bound the log term in mul_Lw_one_ge
  have hlog_bd : (1 / 2 : ℝ) * Real.log x - (1 / 2 : ℝ) * Real.log (177 / 100) - Real.log 7 - Real.log 2 +
      2 * (7 * B / A) / (2 + 7 * B / A) + (17 / 10 : ℝ) / (2 * Real.sqrt ((177 / 100 : ℝ) * x)) ≤
      Real.log ((((Q : ℝ) + 1) * (A + 7 * B)) / (7 * (A + B * ((Q : ℝ) + 1)))) := by
    let u : ℝ := 7 * B / A
    let t : ℝ := (17 / 10 : ℝ) / (2 * Real.sqrt ((177 / 100 : ℝ) * x))
    have ht_lt1 : t < 1 := by
      dsimp only [t]; rw [div_lt_one (by linarith only [hsqrtCx_ge])]; linarith only [hsqrtCx_ge]
    have h1mt_pos : 0 < 1 - t := by linarith only [ht_lt1]
    have harg_ge : (Real.sqrt (x / (177 / 100 : ℝ)) / 14) * (1 + u) / (1 - t) ≤
        (((Q : ℝ) + 1) * (A + 7 * B)) / (7 * (A + B * ((Q : ℝ) + 1))) := by
      have h1 : (A + 7 * B) / (7 * (2 * Real.sqrt ((177 / 100 : ℝ) * x) - 17 / 10)) ≤
          (((Q : ℝ) + 1) * (A + 7 * B)) / (7 * (A + B * ((Q : ℝ) + 1))) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1' := mul_le_mul_of_nonneg_left hmiracle (by positivity : 0 ≤ 7 * (A + 7 * B))
        linarith only [h1']
      have h2 : (A + 7 * B) / (7 * (2 * Real.sqrt ((177 / 100 : ℝ) * x) - 17 / 10)) =
          (A / (14 * Real.sqrt ((177 / 100 : ℝ) * x))) * (1 + u) / (1 - t) := by
        have hscx : Real.sqrt ((177 / 100 : ℝ) * x) ≠ 0 := by linarith only [hsqrtCx_ge]
        have hA_ne : A ≠ 0 := hA.ne'
        rw [div_eq_div_iff (mul_ne_zero (by norm_num) h2sqrt_pos.ne') h1mt_pos.ne']
        dsimp only [u, t]
        field_simp [hA_ne, hscx]; ring
      have h3 : Real.sqrt (x / (177 / 100 : ℝ)) / 14 ≤ A / (14 * Real.sqrt ((177 / 100 : ℝ) * x)) := by
        have hrew : Real.sqrt (x / (177 / 100 : ℝ)) * Real.sqrt ((177 / 100 : ℝ) * x) = x := by
          rw [← Real.sqrt_mul (by positivity),
            show x / (177 / 100 : ℝ) * ((177 / 100 : ℝ) * x) = x ^ 2 by ring, Real.sqrt_sq hx0.le]
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hA_ge : x ≤ A := by dsimp only [A]; linarith
        linarith only [hrew, hA_ge]
      have h4 : (Real.sqrt (x / (177 / 100 : ℝ)) / 14) * (1 + u) / (1 - t) ≤
          (A / (14 * Real.sqrt ((177 / 100 : ℝ) * x))) * (1 + u) / (1 - t) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (by positivity)) h1mt_pos.le
      linarith only [h1, h2, h4]
    have hlog_mono := Real.log_le_log (by positivity) harg_ge
    have hlog_exp : Real.log ((Real.sqrt (x / (177 / 100 : ℝ)) / 14) * (1 + u) / (1 - t)) =
        (1 / 2 : ℝ) * Real.log x - (1 / 2 : ℝ) * Real.log (177 / 100) - Real.log 7 - Real.log 2 +
        Real.log (1 + u) - Real.log (1 - t) := by
      have h14 : (14 : ℝ) = 7 * 2 := by norm_num
      rw [Real.log_div (by positivity) h1mt_pos.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_div (Real.sqrt_pos.mpr (by positivity)).ne' (by norm_num),
        Real.log_sqrt (by positivity), Real.log_div hx0.ne' hC.ne', h14,
        Real.log_mul (by norm_num) (by norm_num)]
      ring
    have hpade := log_ge_pade (u := u) (by positivity)
    have hneg_log : t ≤ -Real.log (1 - t) := by linarith only [Real.log_le_sub_one_of_pos h1mt_pos]
    linarith only [hlog_mono, hlog_exp, hpade, hneg_log]
  -- Bound the rational terms A / (A + k * B) = 1 - k * B / (A + k * B) >= 1 - k * B / (A + B)
  have hlog7_le : Real.log 7 ≤ 19464 / 10000 := by
    have := log_le_of_pow_two (x := (7 : ℝ)) (r := 7 / 4) 2 (by norm_num) (by norm_num)
    linarith only [this]
  have hlog7_ge : (194 / 100 : ℝ) ≤ Real.log 7 := by
    have := log_ge_of_pow_two_sub (x := (7 : ℝ)) (r := 8 / 7) 3 (by norm_num) (by norm_num)
    linarith only [this]
  have hc6_pos : 0 < Real.log 7 + 107 / 100 - 11 / 4 := by linarith only [hlog7_ge]
  have hfrac_ge : ∀ m : ℝ, 1 ≤ m → 1 - m * (B / (A + B)) ≤ A / (A + m * B) := by
    intro m hm
    have hden1 : 0 < A + B := by linarith only [hA, hB]
    have hden2 : 0 < A + m * B := by nlinarith only [hA, hB, hm]
    have h1 : A / (A + m * B) = 1 - m * B / (A + m * B) := by field_simp [hden2.ne']; ring
    have h2 : m * B / (A + m * B) ≤ m * B / (A + B) :=
      div_le_div_of_nonneg_left (by nlinarith only [hB, hm]) hden1 (by nlinarith only [hB, hm])
    have h3 : m * B / (A + B) = m * (B / (A + B)) := by ring
    linarith only [h1, h2, h3]
  have hrat_sum : (Real.log 7 + 107 / 100) - (7349 / 1000 : ℝ) * (B / (A + B)) ≤
      A / (A + B) + A / (A + 2 * B) + (1 / 2 : ℝ) * (A / (A + 3 * B)) +
      (1 / 4 : ℝ) * (A / (A + 5 * B)) +
      (Real.log 7 + 107 / 100 - 11 / 4) * (A / (A + 6 * B)) := by
    have h1 := hfrac_ge 1 le_rfl
    rw [one_mul, one_mul] at h1
    have h2 := hfrac_ge 2 (by norm_num)
    have h3 := hfrac_ge 3 (by norm_num)
    have h5 := hfrac_ge 5 (by norm_num)
    have h6m := mul_le_mul_of_nonneg_left (hfrac_ge 6 (by norm_num)) hc6_pos.le
    have hB_nn : 0 ≤ B / (A + B) := by positivity
    have hcoef : (1 + 2 + (1 / 2 : ℝ) * 3 + (1 / 4 : ℝ) * 5 +
        6 * (Real.log 7 + 107 / 100 - 11 / 4)) * (B / (A + B)) ≤ (7349 / 1000 : ℝ) * (B / (A + B)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hlog7_le]) hB_nn
    have hcoef_exp : (1 + 2 + (1 / 2 : ℝ) * 3 + (1 / 4 : ℝ) * 5 +
        6 * (Real.log 7 + 107 / 100 - 11 / 4)) * (B / (A + B)) =
        B / (A + B) + 2 * (B / (A + B)) + (1 / 2 : ℝ) * (3 * (B / (A + B))) +
        (1 / 4 : ℝ) * (5 * (B / (A + B))) +
        6 * (Real.log 7 + 107 / 100 - 11 / 4) * (B / (A + B)) := by ring
    have hdist : (Real.log 7 + 107 / 100 - 11 / 4) * (1 - 6 * (B / (A + B))) =
        (Real.log 7 + 107 / 100 - 11 / 4) - 6 * (Real.log 7 + 107 / 100 - 11 / 4) * (B / (A + B)) := by ring
    linarith only [h1, h2, h3, h5, h6m, hcoef, hcoef_exp, hdist]
  -- Combine constants: 1.07 - log 2 - (1/2) log C >= 911 / 10000, and B/A <= 225/10000 gives >= 85/1000
  have hlog2_le : Real.log 2 ≤ 69315 / 100000 := by linarith only [Real.log_two_lt_d9]
  have hlogC_le : Real.log (177 / 100 : ℝ) ≤ 57148 / 100000 := by
    have := log_le_of_pow_two (x := (177 / 100 : ℝ)) (r := 177 / 100) 0 (by norm_num) (by norm_num)
    linarith only [this]
  have hB_le : B ≤ Real.sqrt ((177 / 100 : ℝ) * x) := by
    calc B = (177 / 100 : ℝ) * (Q : ℝ) := rfl
      _ ≤ (177 / 100 : ℝ) * Real.sqrt (x / (177 / 100 : ℝ)) := mul_le_mul_of_nonneg_left hQ_le hC.le
      _ = Real.sqrt ((177 / 100 : ℝ) ^ 2 * (x / (177 / 100 : ℝ))) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC.le]
      _ = Real.sqrt ((177 / 100 : ℝ) * x) := by congr 1; ring
  have hr_nn : 0 ≤ B / A := by positivity
  have hr_le : B / A ≤ 225 / 10000 := by
    rw [div_le_iff₀ hA]
    have hsq_bd : Real.sqrt ((177 / 100 : ℝ) * x) ≤ (225 / 10000 : ℝ) * (x + 1) := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith only [hx]
    linarith only [hB_le, hsq_bd]
  have ht_ge : (48 / 100 : ℝ) * (B / A) ≤ (17 / 10 : ℝ) / (2 * Real.sqrt ((177 / 100 : ℝ) * x)) := by
    rw [mul_div_assoc', div_le_div_iff₀ hA (by positivity)]
    have hsq : Real.sqrt ((177 / 100 : ℝ) * x) * Real.sqrt ((177 / 100 : ℝ) * x) = (177 / 100 : ℝ) * x :=
      Real.mul_self_sqrt (by positivity)
    have h1 : B * (2 * Real.sqrt ((177 / 100 : ℝ) * x)) ≤ 2 * ((177 / 100 : ℝ) * x) := by
      have hsnn := Real.sqrt_nonneg ((177 / 100 : ℝ) * x)
      nlinarith only [hB_le, hsq, hsnn]
    have h2 : (48 / 100 : ℝ) * (2 * ((177 / 100 : ℝ) * x)) ≤ (17 / 10 : ℝ) * A := by
      dsimp only [A]; linarith only [hx]
    linarith only [h1, h2]
  have h14r : (648 / 100 : ℝ) * (B / A) ≤ 2 * (7 * B / A) / (2 + 7 * B / A) := by
    have hrew : 7 * B / A = 7 * (B / A) := by ring
    rw [hrew, le_div_iff₀ (by linarith only [hr_nn])]
    nlinarith only [hr_nn, hr_le]
  have hB_AB_eq : B / (A + B) = (B / A) / (1 + B / A) := by
    have hA_ne : A ≠ 0 := hA.ne'
    have hAB : A + B ≠ 0 := by linarith only [hA, hB]
    have h1pr : 1 + B / A ≠ 0 := by linarith only [hr_nn]
    field_simp [hA_ne, hAB, h1pr]
  have hquad_r : -(6 / 1000 : ℝ) ≤ (696 / 100 : ℝ) * (B / A) - (7349 / 1000 : ℝ) * (B / (A + B)) := by
    rw [hB_AB_eq]
    have h1pr : 0 < 1 + B / A := by linarith only [hr_nn]
    have hmain : -(6 / 1000 : ℝ) * (1 + B / A) ≤
        ((696 / 100 : ℝ) * (B / A)) * (1 + B / A) - (7349 / 1000 : ℝ) * (B / A) := by
      nlinarith only [sq_nonneg (B / A - 383 / 13920)]
    have hmul : ((696 / 100 : ℝ) * (B / A) - (7349 / 1000 : ℝ) * ((B / A) / (1 + B / A))) * (1 + B / A) =
        ((696 / 100 : ℝ) * (B / A)) * (1 + B / A) - (7349 / 1000 : ℝ) * (B / A) := by
      field_simp [h1pr.ne']
    nlinarith only [h1pr, hmain, hmul]
  have hnet : -(6 / 1000 : ℝ) ≤ 2 * (7 * B / A) / (2 + 7 * B / A) +
      (17 / 10 : ℝ) / (2 * Real.sqrt ((177 / 100 : ℝ) * x)) - (7349 / 1000 : ℝ) * (B / (A + B)) := by
    linarith only [ht_ge, h14r, hquad_r]
  have hbase := mul_Lw_one_ge Q (by omega) A B hA hB
  linarith only [hbase, hlog_bd, hrat_sum, hlog2_le, hlogC_le, hnet]

/-- Elementary mod-6 upper bound on the number of primes `≤ Q`: `π(Q) ≤ Q / 3 + 2`. -/
private lemma card_primes_le_Q (Q : ℕ) :
    (((Finset.Icc 1 Q).filter Nat.Prime).card : ℝ) ≤ (Q : ℝ) / 3 + 2 := by
  let S := (Finset.Icc 1 Q).filter Nat.Prime
  let S1 := S.filter (fun p => p % 6 = 1)
  let S5 := S.filter (fun p => p % 6 = 5)
  have hcov : S ⊆ {2, 3} ∪ (S1 ∪ S5) := by
    intro p hp
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, S1, S5, Finset.mem_filter]
    by_cases h2 : p = 2
    · exact Or.inl (Or.inl h2)
    by_cases h3 : p = 3
    · exact Or.inl (Or.inr h3)
    have hnd2 : ¬ 2 ∣ p := fun hd => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp hd).symm
    have hnd3 : ¬ 3 ∣ p := fun hd => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_pr).mp hd).symm
    have hm6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
    rcases hm6 with h | h
    · exact Or.inr (Or.inl ⟨hp, h⟩)
    · exact Or.inr (Or.inr ⟨hp, h⟩)
  have hcard1 : S1.card ≤ Q / 6 := by
    have hinj : Set.InjOn (fun p => p / 6) (S1 : Set ℕ) := by
      intro p1 h1 p2 h2 heq
      have hm1 : p1 % 6 = 1 := (Finset.mem_filter.mp h1).2
      have hm2 : p2 % 6 = 1 := (Finset.mem_filter.mp h2).2
      dsimp only at heq
      omega
    have hmaps : ∀ p ∈ S1, p / 6 ∈ Finset.Icc 1 (Q / 6) := by
      intro p hp
      simp only [S1, S, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp2 : 2 ≤ p := hp.1.2.two_le
      rw [Finset.mem_Icc]; omega
    calc S1.card = (S1.image (fun p => p / 6)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 (Q / 6)).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = Q / 6 := by rw [Nat.card_Icc]; omega
  have hcard5 : S5.card ≤ (Q + 1) / 6 := by
    have hinj : Set.InjOn (fun p => p / 6) (S5 : Set ℕ) := by
      intro p1 h1 p2 h2 heq
      have hm1 : p1 % 6 = 5 := (Finset.mem_filter.mp h1).2
      have hm2 : p2 % 6 = 5 := (Finset.mem_filter.mp h2).2
      dsimp only at heq
      omega
    have hmaps : ∀ p ∈ S5, p / 6 ∈ Finset.range ((Q + 1) / 6) := by
      intro p hp
      simp only [S5, S, Finset.mem_filter, Finset.mem_Icc] at hp
      rw [Finset.mem_range]; omega
    calc S5.card = (S5.image (fun p => p / 6)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range ((Q + 1) / 6)).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = (Q + 1) / 6 := Finset.card_range _
  have hcard : S.card ≤ 2 + Q / 6 + (Q + 1) / 6 := by
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le ({2, 3} : Finset ℕ) (S1 ∪ S5)
    have h3 := Finset.card_union_le S1 S5
    have h23 : ({2, 3} : Finset ℕ).card = 2 := by decide
    omega
  have hnat : 3 * (Q / 6 + (Q + 1) / 6) ≤ Q := by omega
  have hR1 : (S.card : ℝ) ≤ 2 + ((Q / 6 + (Q + 1) / 6 : ℕ) : ℝ) := by exact_mod_cast (by omega : S.card ≤ 2 + (Q / 6 + (Q + 1) / 6))
  have hR2 : 3 * ((Q / 6 + (Q + 1) / 6 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hnat
  linarith

/-- Standalone polynomial positivity for `u ≥ 0` used in `brun_titchmarsh_large`. -/
private lemma poly_u_large_bound (u : ℝ) (hu : 0 ≤ u) :
    let E0 : ℝ := 1 + u + u ^ 2 / 2
    let L : ℝ := 8161 / 1000 + 2 * u
    let Au : ℝ := (1483 / 100 : ℝ) * L * (L / 2 + 85 / 1000)
    let Bu : ℝ := L + 2 * L * (L / 2 + 85 / 1000)
    Au ≤ 595 * E0 ∧ Bu ≤ 595 * E0 ^ 2 - Au * E0 := by
  intro E0 L Au Bu
  constructor
  · simp only [E0, L, Au]; nlinarith [sq_nonneg u]
  · have hexp : 595 * E0 ^ 2 - Au * E0 - Bu =
        (3348 / 25 : ℝ) * u ^ 4 +
        (22152591 / 50000 : ℝ) * u ^ 3 +
        (263877337447 / 400000000 : ℝ) * u ^ 2 +
        (81259809447 / 200000000 : ℝ) * u +
        (2941823247 / 200000000 : ℝ) := by
      simp only [E0, Au, Bu, L]; ring
    have h4 : 0 ≤ u ^ 4 := by positivity
    have h3 : 0 ≤ u ^ 3 := by positivity
    have h2 : 0 ≤ u ^ 2 := by positivity
    linarith

/-- Large regime `Y / k ≥ 3500` of short-interval Brun-Titchmarsh via Montgomery-Vaughan Weighted Large Sieve. -/
theorem brun_titchmarsh_large (B Y k a : ℕ) (_hB : 0 < B) (hk : 0 < k)
    (hhi : 3500 ≤ (Y : ℝ) / (k : ℝ)) :
    (((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card : ℝ) ≤
      2 * (Y : ℝ) / ((k.totient : ℝ) * Real.log ((Y : ℝ) / (k : ℝ))) := by
  set x : ℝ := (Y : ℝ) / (k : ℝ)
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hx0 : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hphi_pos : (0 : ℝ) < (k.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hk)
  set C : ℝ := 177 / 100
  set Q : ℕ := Nat.floor (Real.sqrt (x / C))
  have hsqrt_ge : 44 ≤ Real.sqrt (x / C) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    simp only [C]; linarith
  have hQ_ge : 44 ≤ Q := Nat.le_floor hsqrt_ge
  have hQ_le : (Q : ℝ) ≤ Real.sqrt (x / C) := Nat.floor_le (Real.sqrt_nonneg _)
  set S := (Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])
  set S_small := S.filter (fun p => p ≤ Q)
  set S_large := S.filter (fun p => ¬ (p ≤ Q))
  have hS_card : (S.card : ℝ) = (S_small.card : ℝ) + (S_large.card : ℝ) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p ≤ Q)
    exact_mod_cast h1.symm
  have hsmall_bd : (S_small.card : ℝ) ≤ (Q : ℝ) / 3 + 2 := by
    have hsub : S_small ⊆ (Finset.Icc 1 Q).filter Nat.Prime := by
      intro p hp
      simp only [S_small, S, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.2.1.pos, hp.2⟩, hp.1.2.1⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (card_primes_le_Q Q)
  -- Bound S_large.card via farey_weighted_sieve_bound + Lw_sum_ge_totient_mul + mul_Lw_one_ge_asymp
  have hlarge_bd : (S_large.card : ℝ) ≤
      ((k : ℝ) / (k.totient : ℝ)) * ((x + 1) / ((1 / 2 : ℝ) * Real.log x + 85 / 1000)) := by
    by_cases hE : S_large = ∅
    · rw [hE, Finset.card_empty, Nat.cast_zero]; positivity
    · have hne : S_large.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
      set n₀ := S_large.min' hne
      have hn₀_mem : n₀ ∈ S_large := Finset.min'_mem S_large hne
      have hn₀_S : n₀ ∈ S := (Finset.mem_filter.mp hn₀_mem).1
      have hn₀_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn₀_S).1
      set N : ℕ := (Y - 1) / k + 1
      have hN_le : (N : ℝ) ≤ x + 1 := by
        have hY1 : 1 ≤ Y := by
          have : 3500 * (k : ℝ) ≤ (Y : ℝ) := (le_div_iff₀ hkR).mp hhi
          have : 1 ≤ Y := by
            by_contra h0; push Not at h0
            have hY0 : Y = 0 := by omega
            subst hY0; simp at this; linarith
          exact this
        have hdiv : (((Y - 1) / k : ℕ) : ℝ) ≤ ((Y - 1 : ℕ) : ℝ) / (k : ℝ) := Nat.cast_div_le
        have hle : ((Y - 1 : ℕ) : ℝ) / (k : ℝ) ≤ x := by
          simp only [x]
          apply div_le_div_of_nonneg_right _ hkR.le
          exact_mod_cast (by omega : Y - 1 ≤ Y)
        simp only [N]; push_cast; linarith
      let 𝒜 : Finset ℕ := S_large.image (fun p => (p - n₀) / k)
      have h𝒜_inj : Set.InjOn (fun p => (p - n₀) / k) (S_large : Set ℕ) := by
        intro p1 h1 p2 h2 heq
        have h1_ge : n₀ ≤ p1 := Finset.min'_le S_large p1 h1
        have h2_ge : n₀ ≤ p2 := Finset.min'_le S_large p2 h2
        have hmod1 : p1 ≡ n₀ [MOD k] :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2.trans
            (Finset.mem_filter.mp hn₀_S).2.2.symm
        have hmod2 : p2 ≡ n₀ [MOD k] :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2.trans
            (Finset.mem_filter.mp hn₀_S).2.2.symm
        have hd1 : k ∣ (p1 - n₀) := (Nat.modEq_iff_dvd' h1_ge).mp hmod1.symm
        have hd2 : k ∣ (p2 - n₀) := (Nat.modEq_iff_dvd' h2_ge).mp hmod2.symm
        have eq1 := Nat.mul_div_cancel' hd1
        have eq2 := Nat.mul_div_cancel' hd2
        dsimp only at heq
        rw [heq] at eq1
        omega
      have h𝒜_card : 𝒜.card = S_large.card := Finset.card_image_of_injOn h𝒜_inj
      have h𝒜_sub : 𝒜 ⊆ Finset.range N := by
        intro m hm
        simp only [𝒜, Finset.mem_image] at hm
        obtain ⟨p, hp, rfl⟩ := hm
        have hp_ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        rw [Finset.mem_range]
        have hle : p - n₀ ≤ Y - 1 := by omega
        have := Nat.div_le_div_right (c := k) hle
        omega
      -- Every prime p <= Q with ¬ p ∣ k has an avoided residue rp for 𝒜
      have havoid : ∀ p : ℕ, p.Prime → p ≤ Q → ¬ p ∣ k → ∃ rp : ℕ, ∀ m ∈ 𝒜, m % p ≠ rp % p := by
        intro p hp hpQ hpk
        have hcop : Nat.Coprime k p := ((hp.coprime_iff_not_dvd).mpr hpk).symm
        -- By Fermat / Euler, k^(p-1) ≡ 1 [MOD p], so rp := (p - n₀ % p) * k^(p - 2) satisfies n₀ + rp * k ≡ 0 [MOD p]
        let rp : ℕ := (p - n₀ % p) * k ^ (p - 2)
        refine ⟨rp, fun m hm hmod => ?_⟩
        simp only [𝒜, Finset.mem_image] at hm
        obtain ⟨q, hq, rfl⟩ := hm
        have hq_ge : n₀ ≤ q := Finset.min'_le S_large q hq
        have hq_pr : q.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
        have hq_gt : Q < q := by
          have := (Finset.mem_filter.mp hq).2; omega
        have hq_mod : q ≡ n₀ [MOD k] :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.2.trans
            (Finset.mem_filter.mp hn₀_S).2.2.symm
        have hq_eq : n₀ + ((q - n₀) / k) * k = q := by
          have hd : k ∣ (q - n₀) := (Nat.modEq_iff_dvd' hq_ge).mp hq_mod.symm
          have h1 := Nat.mul_div_cancel' hd
          rw [Nat.mul_comm] at h1
          omega
        -- Show p ∣ q, contradicting q prime > Q >= p!
        have hp_dvd_q : p ∣ q := by
          have h1 : (q - n₀) / k ≡ rp [MOD p] := hmod
          have h2 : n₀ + ((q - n₀) / k) * k ≡ n₀ + rp * k [MOD p] :=
            Nat.ModEq.add_left n₀ (h1.mul_right k)
          have h3 : n₀ + rp * k ≡ 0 [MOD p] := by
            have hpow : k ^ (p - 1) ≡ 1 [MOD p] := by
              have := Nat.ModEq.pow_totient hcop
              rwa [Nat.totient_prime hp] at this
            have hpow_mul : k ^ (p - 2) * k = k ^ (p - 1) := by
              have hp2 : 2 ≤ p := hp.two_le
              rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
            have h4 : rp * k = (p - n₀ % p) * k ^ (p - 1) := by
              simp only [rp]; rw [mul_assoc, hpow_mul]
            have h5 : rp * k ≡ p - n₀ % p [MOD p] := by
              rw [h4]; simpa using hpow.mul_left (p - n₀ % p)
            have h6 : n₀ + rp * k ≡ n₀ % p + (p - n₀ % p) [MOD p] :=
              (Nat.mod_modEq n₀ p).symm.add h5
            have h7 : n₀ % p + (p - n₀ % p) = p := Nat.add_sub_of_le (Nat.mod_lt n₀ hp.pos).le
            rw [h7] at h6
            exact h6.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p))
          rw [hq_eq] at h2
          exact Nat.modEq_zero_iff_dvd.mp (h2.trans h3)
        have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hp_dvd_q
        omega
      have hFS := farey_weighted_sieve_bound N Q k (by omega) 𝒜 h𝒜_sub havoid
      rw [h𝒜_card] at hFS
      -- Replace N by x + 1 >= N inside the denominator sum
      have hLw_le : Lw_sum k Q (x + 1) (C * (Q : ℝ)) ≤
          ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q k ∧ Squarefree q),
            (1 / (q.totient : ℝ)) / ((N : ℝ) + (177 / 100 : ℝ) * (q : ℝ) * (Q : ℝ)) := by
        unfold Lw_sum
        apply Finset.sum_le_sum; intro q hq
        simp only [Finset.mem_filter, Finset.mem_Icc] at hq
        have hden_pos : 0 < (N : ℝ) + (177 / 100 : ℝ) * (q : ℝ) * (Q : ℝ) := by positivity
        have hden_le : (N : ℝ) + (177 / 100 : ℝ) * (q : ℝ) * (Q : ℝ) ≤ (x + 1) + C * (Q : ℝ) * (q : ℝ) := by
          simp only [C]; linarith
        exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      have hLw_asymp : (1 / 2 : ℝ) * Real.log x + 85 / 1000 ≤ (x + 1) * Lw_sum 1 Q (x + 1) (C * (Q : ℝ)) :=
        mul_Lw_one_ge_asymp x hhi Q rfl
      have hLw_k := Lw_sum_ge_totient_mul k Q hk (by omega) (x + 1) (C * (Q : ℝ)) (by linarith) (by positivity)
      have hden_pos : 0 < (1 / 2 : ℝ) * Real.log x + 85 / 1000 := by linarith
      have hLw1_ge : ((1 / 2 : ℝ) * Real.log x + 85 / 1000) / (x + 1) ≤ Lw_sum 1 Q (x + 1) (C * (Q : ℝ)) := by
        rw [div_le_iff₀ (by linarith : 0 < x + 1)]
        linarith only [hLw_asymp]
      have hLwk_ge : ((k.totient : ℝ) / (k : ℝ)) * (((1 / 2 : ℝ) * Real.log x + 85 / 1000) / (x + 1)) ≤
          Lw_sum k Q (x + 1) (C * (Q : ℝ)) :=
        (mul_le_mul_of_nonneg_left hLw1_ge (by positivity)).trans hLw_k
      have hprod_le : (S_large.card : ℝ) *
          (((k.totient : ℝ) / (k : ℝ)) * (((1 / 2 : ℝ) * Real.log x + 85 / 1000) / (x + 1))) ≤ 1 := by
        calc _ ≤ (S_large.card : ℝ) * Lw_sum k Q (x + 1) (C * (Q : ℝ)) :=
              mul_le_mul_of_nonneg_left hLwk_ge (Nat.cast_nonneg _)
          _ ≤ _ := (mul_le_mul_of_nonneg_left hLw_le (Nat.cast_nonneg _)).trans hFS
      rw [← mul_div_mul_comm, le_div_iff₀ (mul_pos hphi_pos hden_pos)]
      have hrew : ((k.totient : ℝ) / (k : ℝ)) * (((1 / 2 : ℝ) * Real.log x + 85 / 1000) / (x + 1)) =
          ((k.totient : ℝ) * ((1 / 2 : ℝ) * Real.log x + 85 / 1000)) / ((k : ℝ) * (x + 1)) := by
        field_simp [hkR.ne', (by linarith : x + 1 ≠ 0)]
      rw [hrew, mul_div_assoc', div_le_one (mul_pos hkR (by linarith))] at hprod_le
      linarith
  -- Combine S_small and S_large: since k / φ(k) >= 1, it suffices to show
  -- (x + 1) / ((1/2) log x + 85/1000) + (Q/3 + 2) <= 2 * x / log x!
  have hk_phi_ge1 : (1 : ℝ) ≤ (k : ℝ) / (k.totient : ℝ) := by
    rw [one_le_div hphi_pos]; exact_mod_cast Nat.totient_le k
  have hmain_scalar : (x + 1) / ((1 / 2 : ℝ) * Real.log x + 85 / 1000) + ((Q : ℝ) / 3 + 2) ≤
      2 * x / Real.log x := by
    have hden_pos : 0 < (1 / 2 : ℝ) * Real.log x + 85 / 1000 := by linarith
    suffices hpoly : Real.log x + ((Q : ℝ) / 3 + 2) * Real.log x * ((1 / 2 : ℝ) * Real.log x + 85 / 1000) ≤
        (17 / 100 : ℝ) * x by
      rw [div_add' _ _ _ hden_pos.ne', div_le_div_iff₀ hden_pos hlog_pos]
      linarith
    -- Substitute u = log(x / 3500) / 2 >= 0, E = exp u = sqrt(x / 3500) >= 1 + u + u^2 / 2!
    set u : ℝ := Real.log (x / 3500) / 2
    have hu_nn : 0 ≤ u := div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
    set E : ℝ := Real.exp u
    have hE_sq : E ^ 2 = x / 3500 := by
      simp only [E, u]
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (Real.log (x / 3500) / 2) = Real.log (x / 3500) by push_cast; ring,
        Real.exp_log (by linarith)]
    have hx_eq : x = 3500 * E ^ 2 := by linarith
    have hE_pos : 0 < E := Real.exp_pos u
    have hE_ge : 1 + u + u ^ 2 / 2 ≤ E := by
      have h3 := Real.sum_le_exp_of_nonneg hu_nn 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at h3
      linarith
    have hlog3500 : Real.log 3500 ≤ 8161 / 1000 := by
      have := log_le_of_pow_two (x := (3500 : ℝ)) (r := 875 / 512) 11 (by norm_num) (by norm_num)
      linarith
    have hlogx_le : Real.log x ≤ 8161 / 1000 + 2 * u := by
      have h1 : Real.log x = Real.log 3500 + 2 * u := by
        simp only [u]
        rw [Real.log_div hx0.ne' (by norm_num)]; ring
      linarith
    have hQ3_le : (Q : ℝ) / 3 ≤ (1483 / 100 : ℝ) * E := by
      have h1 : Real.sqrt (x / C) / 3 ≤ (1483 / 100 : ℝ) * E := by
        rw [div_le_iff₀ (by norm_num), Real.sqrt_le_left (by positivity)]
        rw [hx_eq]
        simp only [C]
        nlinarith [sq_nonneg E]
      linarith
    set E0 : ℝ := 1 + u + u ^ 2 / 2
    set L : ℝ := 8161 / 1000 + 2 * u
    have hL_nn : 0 ≤ L := by simp only [L]; linarith
    have hhalf_nn : 0 ≤ L / 2 + 85 / 1000 := by linarith
    have hstep1 : Real.log x + ((Q : ℝ) / 3 + 2) * Real.log x * ((1 / 2 : ℝ) * Real.log x + 85 / 1000) ≤
        L + ((1483 / 100 : ℝ) * E + 2) * L * (L / 2 + 85 / 1000) := by
      have hm1 : ((Q : ℝ) / 3 + 2) * Real.log x ≤ ((1483 / 100 : ℝ) * E + 2) * L :=
        mul_le_mul (by linarith) hlogx_le hlog_pos.le (by positivity)
      have hm2 : ((Q : ℝ) / 3 + 2) * Real.log x * ((1 / 2 : ℝ) * Real.log x + 85 / 1000) ≤
          ((1483 / 100 : ℝ) * E + 2) * L * (L / 2 + 85 / 1000) :=
        mul_le_mul hm1 (by linarith) hden_pos.le (by positivity)
      linarith
    have hrhs_eq : (17 / 100 : ℝ) * x = 595 * E ^ 2 := by rw [hx_eq]; ring
    -- Since 595 * E - A_u >= 595 * E0 - A_u >= 0 and E >= E0 > 0, we have
    -- 595 * E^2 - A_u * E >= 595 * E0^2 - A_u * E0 >= B_u!
    set Au : ℝ := (1483 / 100 : ℝ) * L * (L / 2 + 85 / 1000)
    set Bu : ℝ := L + 2 * L * (L / 2 + 85 / 1000)
    have ⟨hAu_le_raw, hBu_le_raw⟩ := poly_u_large_bound u hu_nn
    have hAu_le : Au ≤ 595 * E0 := hAu_le_raw
    have hBu_le : Bu ≤ 595 * E0 ^ 2 - Au * E0 := hBu_le_raw
    have hquad_E : 595 * E0 ^ 2 - Au * E0 ≤ 595 * E ^ 2 - Au * E := by
      have hfac : (595 * E ^ 2 - Au * E) - (595 * E0 ^ 2 - Au * E0) =
          (E - E0) * (595 * E + (595 * E0 - Au)) := by ring
      have hnn : 0 ≤ (E - E0) * (595 * E + (595 * E0 - Au)) :=
        mul_nonneg (by linarith only [hE_ge]) (by linarith only [hE_pos, hAu_le])
      linarith only [hfac, hnn]
    have hfin : L + ((1483 / 100 : ℝ) * E + 2) * L * (L / 2 + 85 / 1000) ≤ 595 * E ^ 2 := by
      have hrew : L + ((1483 / 100 : ℝ) * E + 2) * L * (L / 2 + 85 / 1000) = Au * E + Bu := by
        simp only [Au, Bu]; ring
      linarith only [hrew, hBu_le, hquad_E]
    linarith only [hstep1, hrhs_eq, hfin]
  have hS_total : (S.card : ℝ) ≤ ((k : ℝ) / (k.totient : ℝ)) * (2 * x / Real.log x) := by
    have h1 : (S_small.card : ℝ) ≤ ((k : ℝ) / (k.totient : ℝ)) * ((Q : ℝ) / 3 + 2) := by
      have hnn : 0 ≤ (Q : ℝ) / 3 + 2 := by positivity
      have := mul_le_mul_of_nonneg_right hk_phi_ge1 hnn
      linarith
    have h2 : (S.card : ℝ) ≤ ((k : ℝ) / (k.totient : ℝ)) *
        ((x + 1) / ((1 / 2 : ℝ) * Real.log x + 85 / 1000) + ((Q : ℝ) / 3 + 2)) := by
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_left hmain_scalar (by positivity))
  have hrhs_eq : ((k : ℝ) / (k.totient : ℝ)) * (2 * x / Real.log x) =
      2 * (Y : ℝ) / ((k.totient : ℝ) * Real.log ((Y : ℝ) / (k : ℝ))) := by
    simp only [x]; field_simp [hkR.ne', hphi_pos.ne', hlog_pos.ne']
  rwa [hrhs_eq] at hS_total

end Erdos402BT

theorem m_Erdos402_erdos_402_variants_equality_H1 : OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2_H1_R1.H1 := by
  intro B Y k a hB hk h4k _ha
  by_cases hle : (Y : ℝ) / (k : ℝ) ≤ 3500
  · exact Erdos402BT.brun_titchmarsh_small B Y k a hk h4k hle
  · push Not at hle
    exact Erdos402BT.brun_titchmarsh_large B Y k a hB hk hle.le

/-! #### Child H2, top-level body with final renamed to m_Erdos402_erdos_402_variants_equality_H2 -/

-- Step Erdos402.erdos_402.variants.equality.R1.H2.R1.H3.R2.H1.R1.H2: hypothesis H2 of reduction Erdos402.erdos_402.variants.equality.R1.H2.R1.H3.R2.H1.R1
-- Credit: @ddanila
-- H2 := ∀ B Y k a : ℕ, 0 < B → 0 < k → 2 * k ≤ Y → Y < 4 * k → a.Coprime k →   (((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card : ℝ) ≤     2 * Y / ((k.totient : ℝ) * Real.log ((Y : ℝ) / k))

theorem m_Erdos402_erdos_402_variants_equality_H2 : OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2_H1_R1.H2 := by

  intro B Y k a _ hk hlo hhi _
  let S := (Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])
  have blocks (n b : ℕ) (T : Finset ℕ)
      (ht : ∀ p ∈ T, b < p ∧ p ≤ b + n * k ∧ p ≡ a [MOD k]) : T.card ≤ n := by
    induction n generalizing b T with
    | zero =>
      rw [Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr (by
        intro p hp
        have h := ht p hp
        simp at h
        omega))]
    | succ n ih =>
      have one : (T.filter (fun p => p ≤ b+k)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro p hp q hq
        obtain ⟨hp,up⟩ := Finset.mem_filter.mp hp
        obtain ⟨hq,uq⟩ := Finset.mem_filter.mp hq
        obtain ⟨lp,_,mp⟩ := ht p hp
        obtain ⟨lq,_,mq⟩ := ht q hq
        have eq := mp.trans mq.symm
        rcases le_total p q with l|l
        · have := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' l).mp eq) (by omega)
          omega
        · have := Nat.eq_zero_of_dvd_of_lt ((Nat.modEq_iff_dvd' l).mp eq.symm) (by omega)
          omega
      have rest := ih (b+k) (T.filter (fun p => ¬ p ≤ b+k)) (by
        intro p hp
        obtain ⟨h,hp⟩ := Finset.mem_filter.mp hp
        obtain ⟨_,u,r⟩ := ht p h
        rw [Nat.succ_mul] at u
        exact ⟨by omega,by omega,r⟩)
      have := Finset.card_filter_add_card_filter_not (s := T) (p := fun p => p ≤ b+k)
      omega
  have count : S.card ≤ 4 := blocks 4 B S (by
    intro p hp
    obtain ⟨hi,_,r⟩ := Finset.mem_filter.mp hp
    obtain ⟨lo,up⟩ := Finset.mem_Ioc.mp hi
    exact ⟨lo,by omega,r⟩)
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have tp : 0 < (k.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk
  have tk : (k.totient : ℝ) ≤ k := by exact_mod_cast Nat.totient_le k
  have ratio : (2 : ℝ) ≤ Y / (k : ℝ) := (le_div_iff₀ kp).mpr (by exact_mod_cast hlo)
  have lp := Real.log_pos (show 1 < Y / (k : ℝ) by linarith)
  have bound : Real.log (Y / (k : ℝ)) ≤ Y / (k : ℝ) / 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < Y / (k : ℝ) / 2 by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at h
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine le_trans (show (S.card : ℝ) ≤ 4 by exact_mod_cast count) ?_
  apply (le_div_iff₀ (mul_pos tp lp)).mpr
  have t := mul_le_mul tk bound lp.le kp.le
  calc
    _ ≤ 4 * (k * (Y / (k : ℝ) / 2)) := by linarith
    _ = _ := by field_simp; ring

/-! #### Glue -/

theorem OMA.solution : OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2.H1 :=
  OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2_H1_R1.main m_Erdos402_erdos_402_variants_equality_H1 m_Erdos402_erdos_402_variants_equality_H2
