import OMAStatements.S_oeis_a262350

/-!
# Binary prime prefixes and a sufficient condition for infinitely many omissions

Source: https://oeis.org/A262350
Credit: @winsid96
The greedy construction adapts a desk argument by @Bazzuri-oss.

We prove existence and uniqueness on positive indices. To supply primes
we need only density of logarithms modulo a period. We prove this from
Mathlib's regularized von Mangoldt L-series, using residue class 1 mod 1.
Multiplying the series at s + it by s - 1 and sending s down to 1
gives 1 for t = 0 and 0 for every other t. Thus the normalized weighted
mean of |1 + z + ... + z^(m-1)|² tends to m for z = exp(i(b - t log n)),
t nonzero. Outside a fixed arc at 1 the square is bounded independently
of m. Contributions from proper prime powers and finitely many small
primes tend to zero, so arbitrarily large primes hit the arc. A period
of log a gives primes in every prefix in every base a ≥ 2.

For the second conjunct, 17 is the smallest prime still available after
step 6. Its only odd binary prefixes are 1 and 17. H1 is equivalent to its
permanent omission. If a prime p is omitted, every prime with binary tail
p is omitted too, since otherwise the next term would be p. H2 is
equivalent to infinitude of the tree of prime extensions of 17. The two
remaining hypotheses are sufficient and both are open here.
-/

namespace OMA.R_oeis_a262350_R2

open Filter Topology Complex ArithmeticFunction.vonMangoldt
open scoped Classical ComplexConjugate

section

/-- The pole at 1 survives normalization. Every nonzero vertical shift vanishes. -/
lemma vertical (t : ℝ) :
    Tendsto (fun s : ℝ => ((s : ℂ) - 1) *
      LSeries (fun n => (residueClass (1 : ZMod 1) n : ℂ)) (s + t * I))
      (𝓝[>] 1) (𝓝 (if t = 0 then (1 : ℂ) else 0)) := by
  let g (s : ℝ) := (s : ℂ) + t * I
  let A := LFunctionResidueClassAux (1 : ZMod 1)
  have re (s : ℝ) : (g s).re = s := by simp [g]
  have ts : Tendsto (fun s : ℝ => (s : ℂ) - 1) (𝓝[>] 1) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (s := Set.Ioi (1 : ℝ)) (x := 1)).tendsto.sub_const 1
  have tg : Tendsto g (𝓝[>] 1) (𝓝 (g 1)) := by
    apply ContinuousWithinAt.tendsto
    unfold g
    fun_prop
  have tg' : Tendsto g (𝓝[>] 1) (𝓝[{z : ℂ | 1 ≤ z.re}] g 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tg, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact show 1 ≤ (g s).re by rw [re]; exact le_of_lt hs
  have a : Tendsto (fun s : ℝ => ((s : ℂ)-1) * A (g s)) (𝓝[>] 1) (𝓝 0) := by
    have b := (continuousOn_LFunctionResidueClassAux (1 : ZMod 1) (g 1)
      (show 1 ≤ (g 1).re by rw [re])).tendsto.comp tg'
    simpa only [zero_mul,Function.comp_def] using ts.mul b
  have b : Tendsto (fun s : ℝ => ((s : ℂ)-1) * (1 / (g s - 1))) (𝓝[>] 1)
      (𝓝 (if t = 0 then (1 : ℂ) else 0)) := by
    split_ifs with h
    · subst t
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      have ne : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show 1 < s from hs).ne')
      simp [g, ne]
    · have ne : g 1 - 1 ≠ 0 := by simp [g,h]
      simpa only [zero_mul, Pi.div_apply] using ts.mul
        ((tendsto_const_nhds (x := (1 : ℂ))).div (tg.sub_const 1) ne)
  have h := a.add b
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have eq := eqOn_LFunctionResidueClassAux (a := (1 : ZMod 1)) isUnit_one
    (show 1 < (g s).re by rw [re]; exact hs)
  simp only [Nat.totient_one, Nat.cast_one, inv_one] at eq
  change ((s : ℂ) - 1) * A (g s) + ((s : ℂ) - 1) * (1 / (g s - 1)) = _
  rw [show A (g s) = _ from eq, ← mul_add, sub_add_cancel]

end

section

lemma phaseProduct (j k n : ℕ) (b t : ℝ) (hn : n ≠ 0) :
    (Complex.exp (((b - t * Real.log n : ℝ) : ℂ) * I)) ^ j *
      conj ((Complex.exp (((b - t * Real.log n : ℝ) : ℂ) * I)) ^ k) =
      Complex.exp (((j : ℂ) - k) * b * I) /
        (n : ℂ) ^ ((((j : ℝ) - k) * t : ℝ) * I) := by
  rw [map_pow, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, ← exp_nat_mul,
      ← exp_nat_mul, ← Complex.exp_add, cpow_def_of_ne_zero (by exact_mod_cast hn : (n : ℂ) ≠ 0),
      ← Complex.exp_sub]
  congr 1
  push_cast
  ring

lemma pairSum (b t s : ℝ) (hs : 1 < s) (j k : ℕ) :
    HasSum (fun n : ℕ => (((residueClass (1 : ZMod 1) n / (n : ℝ) ^ s) : ℝ) : ℂ) *
      ((Complex.exp (((b - t * Real.log n : ℝ) : ℂ) * I)) ^ j * conj ((Complex.exp (((b - t * Real.log n : ℝ) : ℂ) * I)) ^ k)))
      (Complex.exp (((j : ℂ) - k) * b * I) *
      LSeries (fun n => (residueClass (1 : ZMod 1) n : ℂ))
        (s + (((j : ℝ) - k) * t : ℝ) * I)) := by
  let f := fun n => (residueClass (1 : ZMod 1) n : ℂ)
  let a : ℂ := (((j : ℝ) - k) * t : ℝ) * I
  have hre : (s + a).re = s := by simp [a]
  have ha : LSeriesSummable f (s+a) := by
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    rw [hre]
    exact (abscissaOfAbsConv_residueClass_le_one (1 : ZMod 1)).trans_lt (by exact_mod_cast hs)
  have h : HasSum (LSeries.term f (s+a)) (LSeries f (s+a)) := ha.hasSum
  refine (h.mul_left (Complex.exp (((j : ℂ) - k) * b * I))).congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [hn]
  rw [phaseProduct j k n b t hn, LSeries.term_of_ne_zero hn, Complex.ofReal_div,
    Complex.ofReal_cpow n.cast_nonneg, Complex.ofReal_natCast, cpow_add _ _ (by exact_mod_cast hn)]
  dsimp only [f, a]
  rw [div_mul_eq_div_div]
  ring

lemma pairLimit (b t : ℝ) (ht : t ≠ 0) (j k : ℕ) :
    Tendsto (fun s : ℝ => ((s : ℂ) - 1) * (Complex.exp (((j : ℂ) - k) * b * I) *
      LSeries (fun n => (residueClass (1 : ZMod 1) n : ℂ))
        (s + (((j : ℝ) - k) * t : ℝ) * I)))
      (𝓝[>] 1) (𝓝 (if j = k then (1 : ℂ) else 0)) := by
  have h := (vertical (((j : ℝ) - k) * t)).const_mul
    (Complex.exp (((j : ℂ) - k) * b * I))
  have v : Complex.exp (((j : ℂ) - k) * b * I) *
      (if ((j : ℝ) - k) * t = 0 then (1 : ℂ) else 0) = if j = k then 1 else 0 := by
    by_cases eq : j = k
    · simp [eq]
    · simp [mul_eq_zero, sub_eq_zero, ht, eq]
  rw [v] at h
  exact h.congr' (Eventually.of_forall fun _ => mul_left_comm ..)

lemma squareExpansion (z : ℂ) (m : ℕ) :
    (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, z ^ j * conj (z ^ k)) =
      ((‖∑ j ∈ Finset.range m, z ^ j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum]
  rw [Complex.mul_conj', Complex.ofReal_pow]

lemma squareSum (m : ℕ) (b t s : ℝ) (hs : 1 < s) :
    HasSum (fun n : ℕ => (residueClass (1 : ZMod 1) n / (n : ℝ) ^ s) *
        ‖∑ j ∈ Finset.range m, (Complex.exp (((b - t * Real.log n : ℝ) : ℂ) * I)) ^ j‖ ^ 2)
      (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, (Complex.exp (((j : ℂ) - k) * b * I) *
      LSeries (fun n => (residueClass (1 : ZMod 1) n : ℂ))
        (s + (((j : ℝ) - k) * t : ℝ) * I))).re := by
  have h := hasSum_sum (s := Finset.range m) fun j _ =>
    hasSum_sum (s := Finset.range m) fun k _ => pairSum b t s hs j k
  refine (Complex.hasSum_re h).congr_fun ?_
  intro n
  simp only [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum]
  rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Averaged against normalized Mangoldt weights, the squared length of
the geometric sum tends to the number of its terms. -/
lemma squareLimit (m : ℕ) (b t : ℝ) (ht : t ≠ 0) :
    Tendsto (fun s : ℝ => (s - 1) * ∑' n : ℕ, (residueClass (1 : ZMod 1) n / (n : ℝ) ^ s) *
      ‖∑ j ∈ Finset.range m, (Complex.exp (((b - t * Real.log n : ℝ) : ℂ) * I)) ^ j‖ ^ 2) (𝓝[>] 1) (𝓝 (m : ℝ)) := by
  have h := tendsto_finsetSum (Finset.range m) fun j _ =>
    tendsto_finsetSum (Finset.range m) fun k _ => pairLimit b t ht j k
  have d : (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m,
      if j = k then (1 : ℂ) else 0) = m := by
    rw [Finset.sum_congr (s₂ := Finset.range m) (g := fun _ => (1 : ℂ)) rfl
      (fun j hj => by simp [hj])]
    simp
  rw [d] at h
  have l := Complex.continuous_re.continuousAt.tendsto.comp h
  rw [Complex.natCast_re] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [(squareSum m b t s hs).tsum_eq]
  simp only [Function.comp_apply, ← Finset.mul_sum, Complex.mul_re, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    Complex.one_im, sub_zero, zero_mul]

lemma geomSmall (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1) {δ : ℝ} (hd : 0 < δ)
    (far : δ ≤ ‖z - 1‖) :
    ‖∑ j ∈ Finset.range m, z ^ j‖ ^ 2 ≤ (2 / δ) ^ 2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (le_div_iff₀ hd).mpr
  calc
    _ ≤ ‖∑ j ∈ Finset.range m, z ^ j‖ * ‖z-1‖ :=
      mul_le_mul_of_nonneg_left far (norm_nonneg _)
    _ = ‖z ^ m - 1‖ := by rw [← norm_mul, geom_sum_mul]
    _ ≤ ‖z ^ m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num

lemma geomLarge (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∑ j ∈ Finset.range m, z ^ j‖ ^ 2 ≤ (m : ℝ) ^ 2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa [norm_pow, hz] using norm_sum_le (Finset.range m) (fun j => z ^ j)

lemma finiteExceptions (B : ℕ) :
    Summable fun n : ℕ => (if n.Prime ∧ B < n then 0 else residueClass (1 : ZMod 1) n) / (n : ℝ) := by
  apply (summable_residueClass_non_primes_div (1 : ZMod 1)).congr_cofinite
  filter_upwards [(Set.finite_le_nat B).compl_mem_cofinite] with n hn
  have big : B < n := lt_of_not_ge hn
  simp [big]

lemma pointwise (m B n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) {δ : ℝ} (hd : 0 < δ)
    (far : n.Prime → B < n → δ ≤ ‖z-1‖) (s : ℝ) (hs : 1 < s) :
    (residueClass (1 : ZMod 1) n / (n : ℝ) ^ s) * ‖∑ j ∈ Finset.range m, z ^ j‖ ^ 2 ≤
    (2 / δ) ^ 2 * (residueClass (1 : ZMod 1) n / (n : ℝ) ^ s) + (m : ℝ) ^ 2 * ((if n.Prime ∧ B < n then 0 else residueClass (1 : ZMod 1) n) / (n : ℝ)) := by
  have hn := residueClass_nonneg (1 : ZMod 1) n
  have hw : 0 ≤ (residueClass (1 : ZMod 1) n / (n : ℝ) ^ s) := div_nonneg hn (by positivity)
  by_cases h : n.Prime ∧ B < n
  · rw [if_pos h, zero_div, mul_zero, add_zero, mul_comm]
    exact mul_le_mul_of_nonneg_right (geomSmall m hz hd (far h.1 h.2)) hw
  rw [if_neg h]
  have up : (residueClass (1 : ZMod 1) n / (n : ℝ) ^ s) ≤ residueClass (1 : ZMod 1) n / n := by
    rcases n.eq_zero_or_pos with rfl | pos
    · simp
    apply div_le_div_of_nonneg_left hn (by exact_mod_cast pos)
    conv_lhs => rw [← Real.rpow_one n]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast pos) hs.le
  apply le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) hw)
  rw [mul_comm]
  exact mul_le_mul (geomLarge m hz) up hw (sq_nonneg _)

end

section

/-- Every open arc is hit by arbitrarily large primes. The contribution
from proper prime powers is summable at the boundary. -/
theorem primeHits (b t : ℝ) (ht : t ≠ 0) {δ : ℝ} (hd : 0 < δ) (B : ℕ) :
    ∃ n : ℕ, n.Prime ∧ B < n ∧ ‖(Complex.exp (((b - t * Real.log n : ℝ) : ℂ) * I)) - 1‖ < δ := by
  by_contra! far
  obtain ⟨m,hm⟩ := exists_nat_gt ((2 / δ) ^ 2)
  let c := (2 / δ) ^ 2
  let D := fun n : ℕ => (if n.Prime ∧ B < n then 0 else residueClass (1 : ZMod 1) n) / (n : ℝ)
  have ex : Summable D := finiteExceptions B
  have lin : Tendsto (fun s : ℝ => (s - 1) * ∑' n : ℕ, (residueClass (1 : ZMod 1) n / (n : ℝ) ^ s))
      (𝓝[>] 1) (𝓝 1) := by
    simpa using squareLimit 1 b t ht
  have van : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (1 : ℝ))
      (s := Set.Ioi 1))).sub_const 1
  have rhs := (lin.const_mul c).add (van.mul_const ((m : ℝ)^2 * ∑' n, D n))
  rw [mul_one, zero_mul, add_zero] at rhs
  apply hm.not_ge
  apply le_of_tendsto_of_tendsto (squareLimit m b t ht) rhs
  filter_upwards [self_mem_nhdsWithin] with s hs
  have pos : 1 < s := hs
  have hw : Summable fun n : ℕ => (residueClass (1 : ZMod 1) n / (n : ℝ) ^ s) :=
    LSeries.summable_real_of_abscissaOfAbsConv_lt <|
      (abscissaOfAbsConv_residueClass_le_one (1 : ZMod 1)).trans_lt (by exact_mod_cast pos)
  have h := (squareSum m b t s pos).summable.tsum_le_tsum
      (fun n => pointwise m B n (Complex.exp (((b - t * Real.log n : ℝ) : ℂ) * I))
        (Complex.norm_exp_ofReal_mul_I _) hd (far n) s pos)
      ((hw.mul_left c).add (ex.mul_left ((m : ℝ) ^ 2)))
  rw [Summable.tsum_add (hw.mul_left c) (ex.mul_left _), tsum_mul_left, tsum_mul_left] at h
  convert mul_le_mul_of_nonneg_left h (sub_nonneg.mpr pos.le) using 1
  ring

end

section

/-- A phase strictly between minus one turn and zero cannot give 1. -/
lemma oneTurn (r : ℝ) (h₁ : -(2 * Real.pi) < r) (h₂ : r < 0) :
    Complex.exp (r * I) ≠ 1 := by
  intro e
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp e
  have eq := congrArg Complex.im hk
  simp only [Complex.mul_I_im, ← mul_assoc, Complex.ofReal_re, Complex.mul_re,
    Complex.intCast_re, Complex.re_ofNat, Complex.intCast_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero] at eq
  have pi := Real.pi_pos
  rcases le_or_gt 0 k with h|h
  · have hk0 : 0 ≤ (k : ℝ) := by exact_mod_cast h
    nlinarith [mul_nonneg hk0 pi.le]
  · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith [mul_le_mul_of_nonneg_right hk1 pi.le]

/-- Fix a subinterval of a logarithmic period. Avoiding it places the phase
a uniformly positive distance from the middle of the subinterval. -/
lemma avoidArc (a d P t b : ℝ) (had : a < d) (hd : d ≤ a + P) (ht : 0 < t)
    (htP : t * P = 2 * Real.pi) (hb : b = t * ((a+d)/2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, d ≤ u → u ≤ a + P →
      δ ≤ ‖Complex.exp (((b - t*u : ℝ) : ℂ) * I) - 1‖ := by
  let f := fun u : ℝ => ‖Complex.exp (((b - t*u : ℝ) : ℂ) * I) - 1‖
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hd) hf.continuousOn
  refine ⟨f x, norm_pos_iff.mpr (sub_ne_zero.mpr (oneTurn _ ?_ ?_)),
    fun u h₁ h₂ => hmin (show u ∈ Set.Icc d (a+P) from ⟨h₁,h₂⟩)⟩
  · rw [← htP,hb]
    nlinarith [mul_lt_mul_of_pos_left had ht, mul_le_mul_of_nonneg_left hx.2 ht.le]
  · rw [hb]
    nlinarith [mul_lt_mul_of_pos_left had ht, mul_le_mul_of_nonneg_left hx.1 ht.le]

lemma phasePeriod (b t P x : ℝ) (htP : t * P = 2 * Real.pi) (k : ℕ) :
    Complex.exp (((b - t * (x - k*P) : ℝ) : ℂ) * I) =
      Complex.exp (((b - t*x : ℝ) : ℂ) * I) := by
  rw [show b - t*(x-k*P) = b - t*x + k*(2 * Real.pi) by rw [← htP]; ring]
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  push_cast
  rw [mul_assoc (k : ℂ), Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- The argument works in every base. The exponent is allowed to vary. -/
theorem prefixPrimes (a h B : ℕ) (ha : 1 < a) (hh : 0 < h) :
    ∃ n : ℕ, n.Prime ∧ B < n ∧ ∃ k : ℕ, h * a ^ k ≤ n ∧ n < (h+1) * a ^ k := by
  let P := Real.log a
  let L := Real.log h
  let R := Real.log ((h : ℝ)+1)
  have ha' : (1 : ℝ) < a := by exact_mod_cast ha
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hp : 0 < P := Real.log_pos ha'
  have hLR : L < R := Real.log_lt_log hh' (by linarith)
  have hR : R ≤ L + P := by
    unfold R L P
    rw [← Real.log_mul hh'.ne' (by positivity)]
    apply Real.log_le_log (by positivity)
    have hz : 1 ≤ (h : ℝ) := by exact_mod_cast hh
    have ha2 : 2 ≤ (a : ℝ) := by exact_mod_cast ha
    nlinarith
  let t := 2 * Real.pi / P
  let b := t * ((L+R)/2)
  have ht : 0 < t := div_pos (by positivity) hp
  have htP : t * P = 2 * Real.pi := div_mul_cancel₀ _ hp.ne'
  obtain ⟨δ,hd,hgap⟩ := avoidArc L R P t b hLR hR ht htP rfl
  obtain ⟨n,prime,large,close⟩ := primeHits b t ht.ne' hd (max B h)
  have hn : (h : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (le_max_right B h) large)
  have hn0 : (0 : ℝ) < n := hh'.trans hn
  have hx : L < Real.log n := Real.log_lt_log hh' hn
  let k := ⌊(Real.log n - L) / P⌋₊
  let u := Real.log n - k * P
  have lo : L ≤ u := by
    have le : (k : ℝ) ≤ (Real.log n - L) / P :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.le) hp.le)
    unfold u
    linarith [(le_div_iff₀ hp).mp le]
  have hi : u ≤ L+P := by
    have lt : (Real.log n - L) / P < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    unfold u
    linarith [(div_lt_iff₀ hp).mp lt]
  have inside : u < R := by
    by_contra! bad
    have e := hgap u bad hi
    unfold u at e
    rw [phasePeriod b t P _ htP] at e
    exact close.not_ge e
  refine ⟨n,prime,lt_of_le_of_lt (le_max_left B h) large,k,?_,?_⟩
  · have le : (h : ℝ) * a ^ k ≤ n := by
      apply (Real.log_le_log_iff (by positivity) hn0).mp
      rw [Real.log_mul hh'.ne' (by positivity), Real.log_pow]
      unfold u L P at lo
      linarith
    exact_mod_cast le
  · have lt : (n : ℝ) < ((h : ℝ)+1) * a ^ k := by
      apply (Real.log_lt_log_iff hn0 (by positivity)).mp
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      unfold u R P at inside
      linarith
    exact_mod_cast lt

end

section

open OMA.S_oeis_a262350

lemma binaryPrefix (h B : ℕ) : ∃ p : ℕ, p.Prime ∧ B < p ∧ BeginsWith h p := by
  rcases h.eq_zero_or_pos with rfl|hh
  · obtain ⟨p,hp,lt,_⟩ := prefixPrimes 2 1 B (by decide) (by decide)
    exact ⟨p,hp,lt,p,by simp,by simpa using p.lt_two_pow_self⟩
  · exact prefixPrimes 2 h B (by decide) hh

/-- Well-founded construction using only the smaller indices.
Adapted from the desk proof by @Bazzuri-oss, with an unconditional supply of primes. -/
theorem sequenceExists : ∃ a, IsA262350 a := by
  let step (n : ℕ) (f : ∀ i, i < n → ℕ) :=
    if hn : 2 ≤ n then
      sInf {p : ℕ | p.Prime ∧
        (∀ i, 1 ≤ i → ∀ hi : i < n, f i hi ≠ p) ∧
        BeginsWith (tail (f (n-1) (by omega))) p}
    else 2
  let a : ℕ → ℕ := wellFounded_lt.fix (C := fun _ : ℕ => ℕ) step
  have eq (n : ℕ) : a n = step n (fun i _ => a i) := WellFounded.fix_eq _ step n
  refine ⟨a, ?_, ?_⟩
  · rw [eq 1]
    simp [step]
  intro n hn
  let S := {p : ℕ | p.Prime ∧ (∀ i, 1 ≤ i → i < n → a i ≠ p) ∧ BeginsWith (tail (a (n-1))) p}
  have val : a n = sInf S := by
    rw [eq n]
    simp only [step,dif_pos hn,S]
  change IsLeast S (a n)
  rw [val]
  apply isLeast_csInf
  obtain ⟨p,hp,gt,hb⟩ := binaryPrefix (tail (a (n-1))) ((Finset.range n).sup a)
  refine ⟨p,hp,?_,hb⟩
  intro i _ hi
  exact ((Finset.le_sup (f := a) (Finset.mem_range.mpr hi)).trans_lt gt).ne

lemma termPrime {a : ℕ → ℕ} (ha : IsA262350 a) {i : ℕ} (hi : 1 ≤ i) :
    (a i).Prime := by
  rcases hi.eq_or_lt with h|h
  · rw [← h, ha.1]
    exact Nat.prime_two
  exact (ha.2 i h).1.1

lemma agree {a b : ℕ → ℕ} (ha : IsA262350 a) (hb : IsA262350 b) (n : ℕ) (hn : 1 ≤ n) :
    a n = b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases hn.eq_or_lt with h|h
    · rw [← h, ha.1, hb.1]
    have eq := ih (n-1) (by omega) (by omega)
    have aa := ha.2 n h
    have bb := hb.2 n h
    apply le_antisymm
    · apply aa.2
      refine ⟨bb.1.1,?_,by rw [eq]; exact bb.1.2.2⟩
      intro i hi lt
      rw [ih i lt hi]
      exact bb.1.2.1 i hi lt
    · apply bb.2
      refine ⟨aa.1.1,?_,by rw [← eq]; exact aa.1.2.2⟩
      intro i hi lt
      rw [← ih i lt hi]
      exact aa.1.2.1 i hi lt

end

section

open OMA.S_oeis_a262350

lemma smallPrimes (p : ℕ) (hp : p.Prime) (small : p < 17) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
  have h : ∀ q ∈ Finset.range 17, Nat.Prime q →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by decide
  exact h p (Finset.mem_range.mpr small) hp

lemma badEleven : ¬ BeginsWith 3 11 := by
  rintro ⟨t,lo,hi⟩
  by_cases h : 2 ≤ t
  · have le : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have : t = 0 ∨ t = 1 := by omega
  rcases this with rfl|rfl <;> norm_num at *

lemma firstSix {a : ℕ → ℕ} (ha : IsA262350 a) :
    a 1 = 2 ∧ a 2 = 3 ∧ a 3 = 5 ∧ a 4 = 7 ∧ a 5 = 13 ∧ a 6 = 11 := by
  have h1 := ha.1
  have h2 : a 2 = 3 := by
    have h := ha.2 2 (by decide)
    have le : a 2 ≤ 3 := by
      apply h.2
      refine ⟨by decide, ?_, ?_⟩
      · intro j hj lt
        have sub : j = 1 := by omega
        rcases sub with rfl
        omega
      · rw [show 2 - 1 = 1 by decide,h1]
        exact ⟨2,by decide,by decide⟩
    have cls := smallPrimes _ h.1.1 (by omega)
    have t1 := h.1.2.1 1 (by decide) (by decide)
    omega
  have h3 : a 3 = 5 := by
    have h := ha.2 3 (by decide)
    have le : a 3 ≤ 5 := by
      apply h.2
      refine ⟨by decide, ?_, ?_⟩
      · intro j hj lt
        have sub : j = 1 ∨ j = 2 := by omega
        rcases sub with rfl|rfl <;> omega
      · rw [show 3 - 1 = 2 by decide,h2]
        exact ⟨2,by decide,by decide⟩
    have cls := smallPrimes _ h.1.1 (by omega)
    have t1 := h.1.2.1 1 (by decide) (by decide)
    have t2 := h.1.2.1 2 (by decide) (by decide)
    omega
  have h4 : a 4 = 7 := by
    have h := ha.2 4 (by decide)
    have le : a 4 ≤ 7 := by
      apply h.2
      refine ⟨by decide, ?_, ?_⟩
      · intro j hj lt
        have sub : j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases sub with rfl|rfl|rfl <;> omega
      · rw [show 4 - 1 = 3 by decide,h3]
        exact ⟨2,by decide,by decide⟩
    have cls := smallPrimes _ h.1.1 (by omega)
    have t1 := h.1.2.1 1 (by decide) (by decide)
    have t2 := h.1.2.1 2 (by decide) (by decide)
    have t3 := h.1.2.1 3 (by decide) (by decide)
    omega
  have h5 : a 5 = 13 := by
    have h := ha.2 5 (by decide)
    have le : a 5 ≤ 13 := by
      apply h.2
      refine ⟨by decide, ?_, ?_⟩
      · intro j hj lt
        have sub : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
        rcases sub with rfl|rfl|rfl|rfl <;> omega
      · rw [show 5 - 1 = 4 by decide,h4]
        exact ⟨2,by decide,by decide⟩
    have cls := smallPrimes _ h.1.1 (by omega)
    have t1 := h.1.2.1 1 (by decide) (by decide)
    have t2 := h.1.2.1 2 (by decide) (by decide)
    have t3 := h.1.2.1 3 (by decide) (by decide)
    have t4 := h.1.2.1 4 (by decide) (by decide)
    have f : a 5 ≠ 11 := by
      intro eq
      have u := h.1.2.2
      rw [show 5 - 1 = 4 by decide,h4,eq,show tail 7 = 3 by decide] at u
      exact badEleven u
    omega
  have h6 : a 6 = 11 := by
    have h := ha.2 6 (by decide)
    have le : a 6 ≤ 11 := by
      apply h.2
      refine ⟨by decide, ?_, ?_⟩
      · intro j hj lt
        have sub : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
        rcases sub with rfl|rfl|rfl|rfl|rfl <;> omega
      · rw [show 6 - 1 = 5 by decide,h5]
        exact ⟨1,by decide,by decide⟩
    have cls := smallPrimes _ h.1.1 (by omega)
    have t1 := h.1.2.1 1 (by decide) (by decide)
    have t2 := h.1.2.1 2 (by decide) (by decide)
    have t3 := h.1.2.1 3 (by decide) (by decide)
    have t4 := h.1.2.1 4 (by decide) (by decide)
    have t5 := h.1.2.1 5 (by decide) (by decide)
    omega
  exact ⟨h1,h2,h3,h4,h5,h6⟩

end

section

open OMA.S_oeis_a262350

lemma seventeenPrefix (p : ℕ) (hp : p.Prime) (ne : p ≠ 2) :
    BeginsWith (tail p) 17 ↔ tail p = 1 ∨ tail p = 17 := by
  have odd : tail p % 2 = 1 := by
    have log : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by simpa using hp.two_le)
    rw [tail, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega : Nat.log 2 p ≠ 0))]
    exact hp.eq_two_or_odd.resolve_left ne
  constructor
  · rintro ⟨t,lo,hi⟩
    have pos : 1 ≤ tail p := by omega
    have small : t < 5 := by
      by_contra! big
      have h : 32 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) big
      have l := Nat.mul_le_mul_right (2^t) pos
      omega
    have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases ht with rfl|rfl|rfl|rfl|rfl <;> norm_num at lo hi <;> omega
  · rintro (h|h)
    · rw [h]; exact ⟨4,by decide,by decide⟩
    · rw [h]; exact ⟨0,by decide,by decide⟩

/-- An exact return criterion for the first missing candidate. -/
lemma missSeventeen {a : ℕ → ℕ} (ha : IsA262350 a) :
    (∀ i, 1 ≤ i → a i ≠ 17) ↔ (∀ i, 6 ≤ i → tail (a i) ≠ 1 ∧ tail (a i) ≠ 17) := by
  obtain ⟨e1,e2,e3,e4,e5,e6⟩ := firstSix ha
  have tr (i : ℕ) (hi : 6 ≤ i) := seventeenPrefix (a i)
    (termPrime ha (by omega : 1 ≤ i)) (Ne.symm (e1 ▸ (ha.2 i (by omega)).1.2.1 1 (by decide) (by omega)))
  constructor
  · intro miss i hi
    have h := ha.2 (i+1) (by omega)
    have no : ¬ BeginsWith (tail (a i)) 17 := by
      intro pre
      have le : a (i+1) ≤ 17 := h.2 ⟨by decide,fun j hj _ => miss j hj,pre⟩
      have cls := smallPrimes _ h.1.1 (lt_of_le_of_ne le (miss _ (by omega)))
      have t1 := h.1.2.1 1 (by decide) (by omega)
      have t2 := h.1.2.1 2 (by decide) (by omega)
      have t3 := h.1.2.1 3 (by decide) (by omega)
      have t4 := h.1.2.1 4 (by decide) (by omega)
      have t5 := h.1.2.1 5 (by decide) (by omega)
      have t6 := h.1.2.1 6 (by decide) (by omega)
      omega
    exact not_or.mp (mt (tr i hi).mpr no)
  · intro avoid i hi eq
    have big : 6 < i := by
      by_contra! le
      have cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have pre := (ha.2 i (by omega)).1.2.2
    rw [eq] at pre
    exact not_or.mpr (avoid _ (by omega : 6 ≤ i-1)) ((tr _ (by omega)).mp pre)

lemma missingLift {a : ℕ → ℕ} (ha : IsA262350 a) {p : ℕ} (hp : p.Prime)
    (miss : ∀ i, 1 ≤ i → a i ≠ p) {q : ℕ} (lift : tail q = p) :
    ∀ n, 1 ≤ n → a n ≠ q := by
  intro n hn he
  have h := ha.2 (n+1) (by omega)
  have pre : BeginsWith (tail (a (n+1-1))) p := by
    rw [Nat.add_sub_cancel, he, lift]
    exact ⟨0, by simp, by simp⟩
  have up : a (n+1) ≤ p := h.2 ⟨hp, fun j hj _ => miss j hj,pre⟩
  obtain ⟨k,lo,_⟩ := h.1.2.2
  rw [Nat.add_sub_cancel, he, lift] at lo
  have low : p ≤ a (n+1) :=
    (Nat.le_mul_of_pos_right p (by positivity : 0 < 2^k)).trans lo
  exact miss _ (by omega) (le_antisymm up low)

/-- The finite-set condition is exactly infinitude of the tree rooted at
17 in which each child is prime with its parent as binary tail. -/
lemma infiniteTree :
    (∀ S : Set ℕ, S.Finite → 17 ∈ S → (∀ p ∈ S, Nat.Prime p) →
      ∃ q : ℕ, q.Prime ∧ tail q ∈ S ∧ q ∉ S) ↔
    Set.Infinite {q : ℕ | Relation.ReflTransGen (fun p q : ℕ => q.Prime ∧ tail q = p) 17 q} := by
  let R := (fun p q : ℕ => q.Prime ∧ tail q = p)
  constructor
  · intro extend fin
    have prime (q : ℕ) (h : Relation.ReflTransGen R 17 q) : q.Prime := by
      cases h with
      | refl => decide
      | tail _ e => exact e.1
    obtain ⟨q,hq,mem,nmem⟩ := extend _ fin Relation.ReflTransGen.refl prime
    exact nmem (Relation.ReflTransGen.tail mem (show R (tail q) q from ⟨hq,rfl⟩))
  · intro inf S fin seed _
    by_contra! closed
    apply inf
    apply fin.subset
    intro q hq
    change Relation.ReflTransGen R 17 q at hq
    induction hq with
    | refl => exact seed
    | @tail p q _ e ih =>
      exact closed q e.1 (by rw [e.2]; exact ih)

end

open OMA.S_oeis_a262350

/-- Dynamical question. After the first six primes have occurred, does
the process ever ask for a prefix matching 17? -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA262350 a → ∀ i, 6 ≤ i → tail (a i) ≠ 1 ∧ tail (a i) ≠ 17

/-- Arithmetic question independent of the greedy orbit. Does every
finite set of primes containing 17 admit a new prime child? -/
def H2 : Prop :=
  ∀ S : Set ℕ, S.Finite → 17 ∈ S → (∀ p ∈ S, Nat.Prime p) →
      ∃ q : ℕ, q.Prime ∧ tail q ∈ S ∧ q ∉ S

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262350.main := by
  intro avoid extend
  refine ⟨sequenceExists, ?_⟩
  intro a ha finite
  have miss : ∀ i, 1 ≤ i → a i ≠ 17 := (missSeventeen ha).mpr (avoid a ha)
  obtain ⟨q,hq,⟨hp,h⟩,outside⟩ := extend _ finite ⟨by decide,miss⟩ (fun _ e => e.1)
  exact outside ⟨hq,missingLift ha hp h rfl⟩

end OMA.R_oeis_a262350_R2
