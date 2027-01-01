import OMAStatements.S_arxiv_2502_17274_c2

/-! # Proof of `arxiv-2502.17274-c2` -/

open scoped BigOperators Topology Real
open Filter MeasureTheory Metric Complex

namespace OMA.P_arxiv_2502_17274_c2

open OMA.S_arxiv_2502_17274_c2

/-! ### Section 1: Real evaluation, `part2`, `part5`, `part6`, elementary trig/exp bounds -/

private noncomputable def negUnitValR (n : ℕ) (x : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ) * x ^ (n - j)) +
  (∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ) * x ^ (n - 1 - j)) -
  (-1 : ℝ) ^ n / (n.factorial : ℝ) * x ^ n

private lemma eval_scaledPower (k : ℕ) (a ζ : ℂ) :
    (scaledPower k a).eval ζ = a ^ k / (k.factorial : ℂ) * ζ ^ k := by
  simp [scaledPower, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

private lemma eval_negativeUnitPolynomial (n : ℕ) (ζ : ℂ) :
    (negativeUnitPolynomial n).eval ζ =
      (∑ j ∈ Finset.range (n + 1), ((j : ℂ) + 1) ^ (n - j) / ((n - j).factorial : ℂ) * ζ ^ (n - j)) +
      (∑ j ∈ Finset.range n, ((j : ℂ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℂ) * ζ ^ (n - 1 - j)) -
      (-1 : ℂ) ^ n / (n.factorial : ℂ) * ζ ^ n := by
  simp [negativeUnitPolynomial, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_finsetSum, eval_scaledPower]

private lemma eval_negativeUnitPolynomial_ofReal (n : ℕ) (x : ℝ) :
    (negativeUnitPolynomial n).eval (x : ℂ) = (negUnitValR n x : ℂ) := by
  rw [eval_negativeUnitPolynomial, negUnitValR]
  push_cast
  rfl

private lemma eval_im_ofReal (n : ℕ) (x : ℝ) :
    ((negativeUnitPolynomial n).eval (x : ℂ)).im = 0 := by
  rw [eval_negativeUnitPolynomial_ofReal, Complex.ofReal_im]

private lemma negUnitValR_zero {n : ℕ} (hn : 1 ≤ n) : negUnitValR n 0 = 2 := by
  unfold negUnitValR
  have h1 : ∑ j ∈ Finset.range (n + 1),
      ((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ) * (0 : ℝ) ^ (n - j) = 1 := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro j hj hne
      have hpos : n - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
      simp [zero_pow hpos]
    · simp
  have h2 : ∑ j ∈ Finset.range n,
      ((j : ℝ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ) * (0 : ℝ) ^ (n - 1 - j) = 1 := by
    rw [Finset.sum_eq_single (n - 1)]
    · simp
    · intro j hj hne
      have hpos : n - 1 - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
      simp [zero_pow hpos]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have h3 : (-1 : ℝ) ^ n / (n.factorial : ℝ) * (0 : ℝ) ^ n = 0 := by
    rw [zero_pow (by omega), mul_zero]
  rw [h1, h2, h3]; ring

private lemma continuous_negUnitValR (n : ℕ) : Continuous (negUnitValR n) := by
  unfold negUnitValR
  fun_prop

private lemma part5 (ζ : ℝ) (hζ : ζ < 0) :
    ∃ t : ℂ, ‖t‖ ≤ 1 ∧ 1 < ‖t * Complex.exp ((ζ : ℂ) * t)‖ := by
  refine ⟨-1, by simp, ?_⟩
  simp only [mul_neg, mul_one, neg_mul, one_mul, norm_neg, Complex.norm_exp,
    Complex.neg_re, Complex.ofReal_re]
  exact Real.one_lt_exp_iff.mpr (by linarith)

private lemma part6 (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧
      ∀ n : ℕ, 1 ≤ n → n < N → ∀ x : ℝ, -r < x → x ≤ 0 →
        ¬ (negativeUnitPolynomial n).IsRoot (x : ℂ) := by
  have hsingle : ∀ n : ℕ, 1 ≤ n → ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, -r < x → x ≤ 0 →
      0 < negUnitValR n x := by
    intro n hn
    have hc : ContinuousAt (negUnitValR n) 0 := (continuous_negUnitValR n).continuousAt
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hc 1 (by norm_num)
    refine ⟨r, hr, fun x hx1 hx2 => ?_⟩
    have hdist : dist x 0 < r := by rw [Real.dist_eq, sub_zero, abs_of_nonpos hx2]; linarith
    have hval : |negUnitValR n x - negUnitValR n 0| < 1 := by
      simpa [Real.dist_eq] using hball hdist
    linarith [(abs_lt.mp hval).1, negUnitValR_zero hn]
  have hfin : ∀ s : Finset ℕ, (∀ n ∈ s, 1 ≤ n) →
      ∃ r : ℝ, 0 < r ∧ ∀ n ∈ s, ∀ x : ℝ, -r < x → x ≤ 0 → 0 < negUnitValR n x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨1, by norm_num, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert a s _ ih =>
      intro hs
      obtain ⟨r₁, hr₁, h₁⟩ := hsingle a (hs a (Finset.mem_insert_self a s))
      obtain ⟨r₂, hr₂, h₂⟩ := ih (fun n hn => hs n (Finset.mem_insert_of_mem hn))
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun n hn x hx1 hx2 => ?_⟩
      rcases Finset.mem_insert.mp hn with rfl | hn'
      · exact h₁ x (by linarith [min_le_left r₁ r₂]) hx2
      · exact h₂ n hn' x (by linarith [min_le_right r₁ r₂]) hx2
  obtain ⟨r, hr, hpos⟩ := hfin (Finset.Ico 1 N) (fun n hn => (Finset.mem_Ico.mp hn).1)
  refine ⟨r, hr, fun n hn1 hn2 x hx1 hx2 hroot => ?_⟩
  rw [Polynomial.IsRoot, eval_negativeUnitPolynomial_ofReal, Complex.ofReal_eq_zero] at hroot
  linarith [hpos n (Finset.mem_Ico.mpr ⟨hn1, hn2⟩) x hx1 hx2]

private lemma exp_one_bounds : (2.71828 : ℝ) < Real.exp 1 ∧ Real.exp 1 < (2.71829 : ℝ) :=
  ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩

private lemma exp_neg_one_lt : Real.exp (-1) < (0.37 : ℝ) := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
  linarith [exp_one_bounds.1]

private lemma exp_neg_one_gt : (0.367 : ℝ) < Real.exp (-1) := by
  rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
  linarith [exp_one_bounds.2]

private lemma exp_half_lt : Real.exp 0.5 < (1.7 : ℝ) := by
  have := Real.exp_bound (by norm_num : |(0.5 : ℝ)| ≤ 1) (n := 4) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at this
  linarith [(abs_le.mp this).2]

private lemma exp_mul_ge_e_mul (u : ℝ) : Real.exp 1 * u ≤ Real.exp u := by
  have h := Real.add_one_le_exp (u - 1)
  have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le
  rw [← Real.exp_add, show (1 : ℝ) + (u - 1) = u by ring] at hmul
  linarith

private lemma exp_mul_gt_of_gt_inv_e {r : ℝ} (hr : Real.exp (-1) < r) (s : ℝ) (hs : 0 ≤ s) :
    s < Real.exp (r * s) := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp
  · have h1 := exp_mul_ge_e_mul (r * s)
    have h2 : 1 < Real.exp 1 * r := by
      have := mul_lt_mul_of_pos_left hr (Real.exp_pos 1)
      rwa [← Real.exp_add, show (1 : ℝ) + (-1) = 0 by ring, Real.exp_zero] at this
    nlinarith

private lemma exp_sub_self_pos_of_ne_e {x : ℝ} (hx : x ≠ Real.exp 1) :
    0 < Real.exp (x / Real.exp 1) - x := by
  have hne : x / Real.exp 1 - 1 ≠ 0 := by
    intro heq
    exact hx ((div_eq_one_iff_eq (Real.exp_pos 1).ne').mp (by linarith))
  have h := Real.add_one_lt_exp hne
  have hmul := mul_lt_mul_of_pos_left h (Real.exp_pos 1)
  rw [← Real.exp_add, show (1 : ℝ) + (x / Real.exp 1 - 1) = x / Real.exp 1 by ring] at hmul
  have heq : Real.exp 1 * (x / Real.exp 1) = x := mul_div_cancel₀ x (Real.exp_pos 1).ne'
  linarith

private lemma cos_ge_one_sub_half_sq {u : ℝ} (hu : 0 ≤ u) :
    1 - u ^ 2 / 2 ≤ Real.cos u := by
  let g : ℝ → ℝ := fun x => Real.cos x - (1 - x ^ 2 / 2)
  have hd : ∀ x : ℝ, HasDerivAt g (x - Real.sin x) x := fun x => by
    have h1 := Real.hasDerivAt_cos x
    have h2 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2) (-x) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hd x).deriv]; linarith [Real.sin_le (interior_subset hx)])
  have := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [g, Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero, sub_self] at this
  linarith

private lemma sin_ge_sub_cube {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 6 ≤ Real.sin u := by
  let g : ℝ → ℝ := fun x => Real.sin x - (x - x ^ 3 / 6)
  have hd : ∀ x : ℝ, HasDerivAt g (Real.cos x - (1 - x ^ 2 / 2)) x := fun x => by
    have h1 := Real.hasDerivAt_sin x
    have h2 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6) (1 - x ^ 2 / 2) x :=
      ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv (by ring)
    exact h1.sub h2
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hd x).deriv]; linarith [cos_ge_one_sub_half_sq (interior_subset hx)])
  have := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [g, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_self] at this
  linarith

private lemma cos_le_one_sub_half_sq_add_fourth {u : ℝ} (hu : 0 ≤ u) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  let g : ℝ → ℝ := fun x => (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x
  have hd : ∀ x : ℝ, HasDerivAt g (Real.sin x - (x - x ^ 3 / 6)) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2 + x ^ 4 / 24) (-x + x ^ 3 / 6) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).congr_deriv (by ring)
    exact (h1.sub (Real.hasDerivAt_cos x)).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hd x).deriv]; linarith [sin_ge_sub_cube (interior_subset hx)])
  have := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [g, Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero, add_zero, sub_self] at this
  linarith

private lemma negUnitValR_small_n {n : ℕ} (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
    {r : ℝ} (_hr0 : 0 ≤ r) (hr1 : r ≤ 0.37) : 0 < negUnitValR n (-r) := by
  have hc : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · simp [negUnitValR, Finset.sum_range_succ]; nlinarith
  · simp [negUnitValR, Finset.sum_range_succ]; norm_num; nlinarith
  · simp [negUnitValR, Finset.sum_range_succ]; norm_num; nlinarith [sq_nonneg r]
  · simp [negUnitValR, Finset.sum_range_succ]; norm_num; nlinarith [sq_nonneg r, sq_nonneg (r - 0.37)]

/-! ### Section 2: Exact generating function (`part1`) -/

private noncomputable def genFun (ζ t : ℂ) : ℂ :=
  (1 + t) / (Complex.exp (-ζ * t) - t) - Complex.exp (-ζ * t)

private lemma hasSum_real_exp_div (x : ℝ) :
    HasSum (fun m : ℕ => x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma hasSum_complex_exp_div (z : ℂ) :
    HasSum (fun m : ℕ => z ^ m / (m.factorial : ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

private lemma hasSum_S1 (ζ t : ℂ) (h : ‖t‖ * Real.exp ‖ζ * t‖ < 1) :
    HasSum (fun n : ℕ =>
      (∑ j ∈ Finset.range (n + 1),
        ((j : ℂ) + 1) ^ (n - j) / ((n - j).factorial : ℂ) * ζ ^ (n - j)) * t ^ n)
      ((Complex.exp (-ζ * t) - t)⁻¹) := by
  let a : ℕ → ℕ → ℂ := fun j m =>
    t ^ j * ((((j : ℂ) + 1) * (ζ * t)) ^ m / (m.factorial : ℂ))
  have ha_norm : ∀ j m : ℕ,
      ‖a j m‖ = ‖t‖ ^ j * ((((j : ℝ) + 1) * ‖ζ * t‖) ^ m / (m.factorial : ℝ)) := by
    intro j m
    simp only [a, norm_mul, norm_pow, norm_div, Complex.norm_natCast]
    have hjn : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
      rw [show ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_of_nonneg (by positivity)]
    rw [hjn]
  have hnorm_sum : Summable (fun p : ℕ × ℕ => ‖a p.1 p.2‖) := by
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨?_, ?_⟩
    · intro j
      rw [show (fun m : ℕ => ‖a j m‖) =
          fun m => ‖t‖ ^ j * ((((j : ℝ) + 1) * ‖ζ * t‖) ^ m / (m.factorial : ℝ)) from
        funext (ha_norm j)]
      exact (hasSum_real_exp_div (((j : ℝ) + 1) * ‖ζ * t‖)).summable.mul_left _
    · have hval : (fun j : ℕ => ∑' m : ℕ, ‖a j m‖) =
          fun j => Real.exp ‖ζ * t‖ * (‖t‖ * Real.exp ‖ζ * t‖) ^ j := by
        ext j
        rw [show (fun m : ℕ => ‖a j m‖) =
            fun m => ‖t‖ ^ j * ((((j : ℝ) + 1) * ‖ζ * t‖) ^ m / (m.factorial : ℝ)) from
          funext (ha_norm j), tsum_mul_left,
          (hasSum_real_exp_div (((j : ℝ) + 1) * ‖ζ * t‖)).tsum_eq,
          show ((j : ℝ) + 1) * ‖ζ * t‖ = (j : ℝ) * ‖ζ * t‖ + ‖ζ * t‖ by ring,
          Real.exp_add, Real.exp_nat_mul, mul_pow]
        ring
      rw [hval]
      exact (summable_geometric_of_lt_one (by positivity) h).mul_left _
  have hsum_prod : Summable (fun p : ℕ × ℕ => a p.1 p.2) := hnorm_sum.of_norm
  have hrow : ∀ j : ℕ, HasSum (fun m : ℕ => a j m)
      (t ^ j * Complex.exp (((j : ℂ) + 1) * (ζ * t))) := fun j =>
    (hasSum_complex_exp_div (((j : ℂ) + 1) * (ζ * t))).mul_left (t ^ j)
  have hgeom : ‖t * Complex.exp (ζ * t)‖ < 1 := by
    calc ‖t * Complex.exp (ζ * t)‖ = ‖t‖ * Real.exp (ζ * t).re := by
          rw [norm_mul, Complex.norm_exp]
      _ ≤ ‖t‖ * Real.exp ‖ζ * t‖ :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Complex.re_le_norm _)) (norm_nonneg _)
      _ < 1 := h
  have houter : HasSum (fun j : ℕ => t ^ j * Complex.exp (((j : ℂ) + 1) * (ζ * t)))
      ((Complex.exp (-ζ * t) - t)⁻¹) := by
    have heq : (fun j : ℕ => t ^ j * Complex.exp (((j : ℂ) + 1) * (ζ * t))) =
        fun j : ℕ => Complex.exp (ζ * t) * (t * Complex.exp (ζ * t)) ^ j := by
      ext j
      rw [show ((j : ℂ) + 1) * (ζ * t) = (ζ * t) + (j : ℂ) * (ζ * t) by ring,
        Complex.exp_add, Complex.exp_nat_mul, mul_pow]
      ring
    rw [heq]
    have hg := (hasSum_geometric_of_norm_lt_one hgeom).mul_left (Complex.exp (ζ * t))
    have hval : Complex.exp (ζ * t) * (1 - t * Complex.exp (ζ * t))⁻¹ =
        (Complex.exp (-ζ * t) - t)⁻¹ := by
      have hne : Complex.exp (ζ * t) ≠ 0 := Complex.exp_ne_zero _
      have hinv : Complex.exp (-ζ * t) = (Complex.exp (ζ * t))⁻¹ := by
        rw [show -ζ * t = -(ζ * t) by ring, Complex.exp_neg]
      rw [hinv]
      have hd : (Complex.exp (ζ * t))⁻¹ - t = (1 - t * Complex.exp (ζ * t)) / Complex.exp (ζ * t) := by
        field_simp [hne]
      rw [hd, inv_div, div_eq_mul_inv]
    rwa [hval] at hg
  have hprod_sum : HasSum (fun p : ℕ × ℕ => a p.1 p.2) ((Complex.exp (-ζ * t) - t)⁻¹) := by
    have h1 := hsum_prod.hasSum
    have h2 : ∑' p : ℕ × ℕ, a p.1 p.2 = ∑' j : ℕ, ∑' m : ℕ, a j m := hsum_prod.tsum_prod
    have h3 : (fun j : ℕ => ∑' m : ℕ, a j m) =
        fun j : ℕ => t ^ j * Complex.exp (((j : ℂ) + 1) * (ζ * t)) :=
      funext fun j => (hrow j).tsum_eq
    rw [h2, h3, houter.tsum_eq] at h1
    exact h1
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨n, j⟩ => (j.val, n - j.val)
      invFun := fun p => ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
      left_inv := fun ⟨n, ⟨v, hv⟩⟩ => by
        have h' : v + (n - v) = n := by omega
        exact Sigma.ext h' ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl)
      right_inv := fun ⟨j, m⟩ => by dsimp; ext <;> omega }
  have hsig : HasSum (fun s : Σ n : ℕ, Fin (n + 1) => a (e s).1 (e s).2)
      ((Complex.exp (-ζ * t) - t)⁻¹) :=
    e.hasSum_iff.mpr hprod_sum
  have hgrp : HasSum (fun n : ℕ => ∑ j : Fin (n + 1), a j.val (n - j.val))
      ((Complex.exp (-ζ * t) - t)⁻¹) :=
    hsig.sigma (fun _ => hasSum_fintype _)
  refine hgrp.congr_fun fun n => ?_
  rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [a]
  rw [mul_pow, mul_pow]
  have hp : t ^ j.val * t ^ (n - j.val) = t ^ n := by
    rw [← pow_add, show j.val + (n - j.val) = n by omega]
  rw [← hp]; ring

private lemma hasSum_shift_zero {f : ℕ → ℂ} {s : ℂ} (h0 : f 0 = 0)
    (hs : HasSum (fun k : ℕ => f (k + 1)) s) : HasSum f s := by
  have hs' : HasSum (fun k : ℕ => f (k + 1)) (s - ∑ i ∈ Finset.range 1, f i) := by
    simpa [Finset.sum_range_one, h0] using hs
  exact (hasSum_nat_add_iff' 1).mp hs'

private lemma part1 (ζ t : ℂ) (h : ‖t‖ * Real.exp ‖ζ * t‖ < 1) :
    HasSum (fun n : ℕ => (negativeUnitPolynomial n).eval ζ * t ^ n) (genFun ζ t) := by
  let c : ℕ → ℂ := fun n =>
    ∑ j ∈ Finset.range (n + 1),
      ((j : ℂ) + 1) ^ (n - j) / ((n - j).factorial : ℂ) * ζ ^ (n - j)
  have h1 : HasSum (fun n : ℕ => c n * t ^ n) ((Complex.exp (-ζ * t) - t)⁻¹) :=
    hasSum_S1 ζ t h
  have h2 : HasSum (fun n : ℕ => (∑ j ∈ Finset.range n,
      ((j : ℂ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℂ) * ζ ^ (n - 1 - j)) * t ^ n)
      (t * (Complex.exp (-ζ * t) - t)⁻¹) := by
    let f : ℕ → ℂ := fun n => if n = 0 then 0 else c (n - 1) * t ^ n
    have hshift : HasSum f (t * (Complex.exp (-ζ * t) - t)⁻¹) :=
      hasSum_shift_zero (f := f) rfl <| (h1.mul_left t).congr_fun fun k => by
        change c k * t ^ (k + 1) = t * (c k * t ^ k)
        rw [pow_succ]; ring
    refine hshift.congr_fun fun n => ?_
    cases n with
    | zero => simp [f]
    | succ k => simp [f, c]
  have h3 : HasSum (fun n : ℕ => (-1 : ℂ) ^ n / (n.factorial : ℂ) * ζ ^ n * t ^ n)
      (Complex.exp (-ζ * t)) :=
    (hasSum_complex_exp_div (-ζ * t)).congr_fun fun n => by
      rw [show -ζ * t = (-1 : ℂ) * ζ * t by ring, mul_pow, mul_pow]; ring
  have htot := (h1.add h2).sub h3
  have hval : (Complex.exp (-ζ * t) - t)⁻¹ + t * (Complex.exp (-ζ * t) - t)⁻¹ -
      Complex.exp (-ζ * t) = genFun ζ t := by
    unfold genFun; ring
  rw [hval] at htot
  refine htot.congr_fun fun n => ?_
  rw [eval_negativeUnitPolynomial]
  dsimp only [c]
  ring

/-! ### Section 3: Power-series extraction and `dslope` helpers -/

private lemma hasFPowerSeriesOnBall_ofScalars {a : ℕ → ℂ} {s : ℝ} (hs : 0 < s)
    (hsum : ∀ r' : ℝ, 0 ≤ r' → r' < s → Summable (fun n : ℕ => ‖a n‖ * r' ^ n)) :
    HasFPowerSeriesOnBall (fun t : ℂ => ∑' n : ℕ, a n * t ^ n)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 (ENNReal.ofReal s) := by
  have hrad : ENNReal.ofReal s ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine le_of_forall_lt fun ρ hρ => ?_
    have hd_lt : ∃ d : NNReal, ρ = d ∧ (d : ℝ) < s := by
      cases ρ with
      | top => simp at hρ
      | coe d =>
        exact ⟨d, rfl, (ENNReal.ofReal_lt_ofReal_iff hs).mp (by
          simpa [ENNReal.ofReal_coe_nnreal] using hρ)⟩
    obtain ⟨d, rfl, hdl⟩ := hd_lt
    let r' : ℝ := ((d : ℝ) + s) / 2
    have hr'_nn : 0 ≤ r' := by positivity
    let r_nn : NNReal := ⟨r', hr'_nn⟩
    have hr'_lt : r' < s := by dsimp [r']; linarith
    have hd_lt_r' : (d : ℝ) < r' := by dsimp [r']; linarith
    have hle : (r_nn : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius :=
      (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_summable (r := r_nn) <|
        (hsum r' hr'_nn hr'_lt).congr fun n => by
          rw [FormalMultilinearSeries.ofScalars_norm]
          rfl
    have hlt : (d : ENNReal) < (r_nn : ENNReal) :=
      ENNReal.coe_lt_coe.mpr (show (d : ℝ) < (r_nn : ℝ) from hd_lt_r')
    exact lt_of_lt_of_le hlt hle
  refine ⟨hrad, ENNReal.ofReal_pos.mpr hs, fun {y} hy => ?_⟩
  simp only [zero_add]
  have hy_lt : ‖y‖ < s := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hy
    exact (ENNReal.ofReal_lt_ofReal_iff hs).mp hy
  have hsy : Summable (fun n : ℕ => a n * y ^ n) :=
    Summable.of_norm (by simpa [norm_mul, norm_pow] using hsum ‖y‖ (norm_nonneg y) hy_lt)
  refine hsy.hasSum.congr_fun fun n => ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

private lemma norm_series_coeff_le {F : ℂ → ℂ} {b : ℕ → ℂ} {R δ M : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (_hδR : δ ≤ R)
    (hF_diff : DifferentiableOn ℂ F (Metric.closedBall 0 R))
    (hM : ∀ t ∈ Metric.sphere (0 : ℂ) R, ‖F t‖ ≤ M)
    (hb_sum : ∀ r' : ℝ, 0 ≤ r' → r' < δ → Summable (fun n : ℕ => ‖b n‖ * r' ^ n))
    (hb_eq : ∀ t : ℂ, ‖t‖ < δ → HasSum (fun n : ℕ => b n * t ^ n) (F t)) :
    ∀ n : ℕ, ‖b n‖ ≤ M / R ^ n := by
  let Rnn : NNReal := ⟨R, hR.le⟩
  have hF_diff_nn : DifferentiableOn ℂ F (Metric.closedBall 0 (Rnn : ℝ)) := hF_diff
  have hF_ps : HasFPowerSeriesOnBall F (cauchyPowerSeries F 0 (Rnn : ℝ)) 0 (Rnn : ENNReal) :=
    hF_diff_nn.hasFPowerSeriesOnBall (show (0 : NNReal) < Rnn from hR)
  have hb_ps : HasFPowerSeriesOnBall (fun t : ℂ => ∑' n : ℕ, b n * t ^ n)
      (FormalMultilinearSeries.ofScalars ℂ b) 0 (ENNReal.ofReal δ) :=
    hasFPowerSeriesOnBall_ofScalars hδ hb_sum
  have hb_ps' : HasFPowerSeriesOnBall F (FormalMultilinearSeries.ofScalars ℂ b) 0 (ENNReal.ofReal δ) := by
    refine ⟨hb_ps.r_le, hb_ps.r_pos, fun {y} hy => ?_⟩
    have hyn : ‖y‖ < δ := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hy
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp hy
    have hsum_y := hb_ps.hasSum hy
    simp only [zero_add] at hsum_y ⊢
    exact (hb_eq y hyn).tsum_eq ▸ hsum_y
  have huniq : FormalMultilinearSeries.ofScalars ℂ b = cauchyPowerSeries F 0 R :=
    hb_ps'.hasFPowerSeriesAt.eq_formalMultilinearSeries hF_ps.hasFPowerSeriesAt
  intro n
  have h1 : ‖b n‖ = ‖cauchyPowerSeries F 0 R n (fun _ => 1)‖ := by
    have := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => ‖p n (fun _ => 1)‖) huniq
    simpa [FormalMultilinearSeries.ofScalars_apply_eq] using this
  rw [h1]
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM (R : ℂ) (by simp [hR.le]))
  calc ‖cauchyPowerSeries F 0 R n (fun _ => 1)‖
      ≤ ‖cauchyPowerSeries F 0 R n‖ * ∏ _i : Fin n, ‖(1 : ℂ)‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖cauchyPowerSeries F 0 R n‖ := by simp
    _ ≤ ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖F (circleMap 0 R θ)‖) * |R|⁻¹ ^ n :=
        norm_cauchyPowerSeries_le F 0 R n
    _ ≤ ((2 * Real.pi)⁻¹ * ∫ _θ in (0 : ℝ)..2 * Real.pi, M) * |R|⁻¹ ^ n := by
        gcongr
        refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) ?_ ?_ fun θ _ => ?_
        · exact (hF_diff.continuousOn.comp (continuous_circleMap 0 R).continuousOn fun θ _ => by
            rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_pos hR]).norm.intervalIntegrable
        · exact intervalIntegrable_const
        · exact hM _ (circleMap_mem_sphere 0 hR.le θ)
    _ = M / R ^ n := by
        rw [intervalIntegral.integral_const, smul_eq_mul, abs_of_pos hR, sub_zero, inv_pow]
        field_simp [Real.pi_pos.ne', hR.ne']

private lemma hasSum_neg_inv_sub {c₀ t₀ : ℝ} (ht₀ : 0 < t₀) {t : ℂ} (ht : ‖t‖ < t₀) :
    HasSum (fun n : ℕ => ((-c₀ / t₀ ^ (n + 1) : ℝ) : ℂ) * t ^ n)
      ((c₀ : ℂ) / (t - (t₀ : ℂ))) := by
  have hq : ‖t / (t₀ : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_of_nonneg ht₀.le]
    exact (div_lt_one ht₀).mpr ht
  have hg := (hasSum_geometric_of_norm_lt_one hq).mul_left (-(c₀ : ℂ) / (t₀ : ℂ))
  have hval : (-(c₀ : ℂ) / (t₀ : ℂ)) * (1 - t / (t₀ : ℂ))⁻¹ = (c₀ : ℂ) / (t - (t₀ : ℂ)) := by
    have hne : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀.ne'
    have hsub : t - (t₀ : ℂ) ≠ 0 := by
      intro heq
      have := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp heq)
      rw [Complex.norm_of_nonneg ht₀.le] at this
      linarith
    have hsub' : (t₀ : ℂ) - t ≠ 0 := fun h => hsub (by rw [← neg_sub, h, neg_zero])
    field_simp [hne, hsub, hsub']
    ring
  rw [hval] at hg
  refine hg.congr_fun fun n => ?_
  push_cast; rw [div_pow, pow_succ]
  field_simp [Complex.ofReal_ne_zero.mpr ht₀.ne']

private lemma hasSum_inv_sub_sq {c₂ e : ℝ} (he : 0 < e) {t : ℂ} (ht : ‖t‖ < e) :
    HasSum (fun n : ℕ => ((c₂ * ((n : ℝ) + 1) / e ^ (n + 2) : ℝ) : ℂ) * t ^ n)
      ((c₂ : ℂ) / (t - (e : ℂ)) ^ 2) := by
  set q : ℂ := t / (e : ℂ)
  have hq : ‖q‖ < 1 := by
    rw [norm_div, Complex.norm_of_nonneg he.le]; exact (div_lt_one he).mpr ht
  have hgn : Summable (fun n : ℕ => ‖q ^ n‖) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hq).congr fun n => (norm_pow q n).symm
  have h1 : HasSum (fun n : ℕ => q ^ n) (1 - q)⁻¹ := hasSum_geometric_of_norm_lt_one hq
  have hprod_eq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hgn hgn
  have hh : HasSum (fun n : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, q ^ p.1 * q ^ p.2)
      ((1 - q) ^ 2)⁻¹ := by
    have hanti_eq : ∀ n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, q ^ p.1 * q ^ p.2 =
        ((n : ℂ) + 1) * q ^ n := fun n => by
      have : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n, q ^ p.1 * q ^ p.2 = q ^ n := fun p hp => by
        rw [← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
      push_cast; ring
    have hsn : Summable (fun n : ℕ => ‖((n : ℂ) + 1) * q ^ n‖) := by
      have hdom : Summable (fun n : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ‖q ^ p.1‖ * ‖q ^ p.2‖) := by
        have hpos : Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖q‖ ^ n) := by
          have hqR : ‖‖q‖‖ < 1 := by simpa using hq
          have h1s : Summable (fun n : ℕ => (n : ℝ) * ‖q‖ ^ n) := by
            simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hqR
          have h0 : Summable (fun n : ℕ => ‖q‖ ^ n) := summable_geometric_of_lt_one (norm_nonneg q) hq
          exact (h1s.add h0).congr fun n => by ring
        refine hpos.congr fun n => ?_
        have : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n, ‖q ^ p.1‖ * ‖q ^ p.2‖ = ‖q‖ ^ n := fun p hp => by
          rw [norm_pow, norm_pow, ← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
        rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        push_cast; ring
      exact hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        rw [← hanti_eq n]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => by rw [norm_mul])
    have hs : Summable (fun n : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, q ^ p.1 * q ^ p.2) :=
      Summable.of_norm (hsn.congr fun n => by rw [hanti_eq n])
    have hval : ∑' n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, q ^ p.1 * q ^ p.2 =
        ((1 - q) ^ 2)⁻¹ := by
      rw [← hprod_eq, h1.tsum_eq, sq, mul_inv]
    exact hval ▸ hs.hasSum
  have hg : HasSum (fun n : ℕ => ((n : ℂ) + 1) * q ^ n) ((1 - q) ^ 2)⁻¹ := by
    refine hh.congr_fun fun n => ?_
    have : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n, q ^ p.1 * q ^ p.2 = q ^ n := fun p hp => by
      rw [← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    push_cast; ring
  have hmul := hg.mul_left ((c₂ : ℂ) / (e : ℂ) ^ 2)
  have hval : ((c₂ : ℂ) / (e : ℂ) ^ 2) * ((1 - q) ^ 2)⁻¹ = (c₂ : ℂ) / (t - (e : ℂ)) ^ 2 := by
    have hne : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
    have hsub : t - (e : ℂ) ≠ 0 := by
      intro heq
      have := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp heq)
      rw [Complex.norm_of_nonneg he.le] at this; linarith
    have hsub' : (e : ℂ) - t ≠ 0 := fun h => hsub (by rw [← neg_sub, h, neg_zero])
    dsimp [q]
    field_simp [hne, hsub, hsub']
    ring
  rw [hval] at hmul
  refine hmul.congr_fun fun n => ?_
  dsimp [q]; push_cast; rw [div_pow, pow_add (e : ℂ) n 2]
  field_simp [Complex.ofReal_ne_zero.mpr he.ne']

private lemma differentiable_dslope_univ {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) :
    Differentiable ℂ (dslope f c) := by
  have := (differentiableOn_dslope (s := Set.univ) (c := c) Filter.univ_mem).mpr
    (by simpa using hf.differentiableOn)
  simpa [differentiableOn_univ] using this

private lemma eq_sub_mul_dslope {f : ℂ → ℂ} {c : ℂ} (hc : f c = 0) (t : ℂ) :
    f t = (t - c) * dslope f c t := by
  by_cases h : t = c
  · simp [h, hc]
  · rw [dslope_of_ne f h, slope_def_field, hc, sub_zero, mul_div_cancel₀ _ (sub_ne_zero.mpr h)]

private lemma dslope_self_eq_deriv {f : ℂ → ℂ} (c : ℂ) : dslope f c c = deriv f c :=
  dslope_same f c

private lemma hasSum_real_of_dom {r : ℝ} (hr0 : 0 < r) {t : ℂ} (ht : ‖t‖ * Real.exp (r * ‖t‖) < 1) :
    HasSum (fun n : ℕ => (negUnitValR n (-r) : ℂ) * t ^ n) (genFun ((-r : ℝ) : ℂ) t) := by
  have h1 : ‖((-r : ℝ) : ℂ) * t‖ = r * ‖t‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonpos (by linarith), neg_neg]
  exact (part1 ((-r : ℝ) : ℂ) t (by rwa [h1])).congr_fun fun n => by
    rw [eval_negativeUnitPolynomial_ofReal]

private lemma summable_norm_negUnit_small {r r' : ℝ} (hr0 : 0 < r) (hr' : 0 ≤ r')
    (hdom : r' * Real.exp (r * r') < 1) :
    Summable (fun n : ℕ => ‖(negUnitValR n (-r) : ℂ)‖ * r' ^ n) := by
  have hpos : ∀ n : ℕ, |negUnitValR n (-r)| ≤
      (∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ) * r ^ (n - j)) +
      (∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ) * r ^ (n - 1 - j)) +
      r ^ n / (n.factorial : ℝ) := fun n => by
    unfold negUnitValR
    calc _ ≤ |∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ) * (-r) ^ (n - j)| +
             |∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ) * (-r) ^ (n - 1 - j)| +
             |(-1 : ℝ) ^ n / (n.factorial : ℝ) * (-r) ^ n| := by
               linarith [abs_sub ((∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ) * (-r) ^ (n - j)) +
                 (∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ) * (-r) ^ (n - 1 - j)))
                 ((-1 : ℝ) ^ n / (n.factorial : ℝ) * (-r) ^ n),
                 abs_add_le (∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ) * (-r) ^ (n - j))
                 (∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ) * (-r) ^ (n - 1 - j))]
      _ ≤ _ := by
        gcongr
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_pow, abs_neg, abs_of_pos hr0, abs_of_nonneg (by positivity)]
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_pow, abs_neg, abs_of_pos hr0, abs_of_nonneg (by positivity)]
        · rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_pow, abs_neg,
            abs_of_pos hr0, abs_of_nonneg (Nat.cast_nonneg _), one_div, inv_mul_eq_div]
  have hS1 : Summable (fun n : ℕ =>
      (∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ) * r ^ (n - j)) * r' ^ n) := by
    have hC := (hasSum_S1 (r : ℂ) (r' : ℂ) (by
      rw [Complex.norm_of_nonneg hr', norm_mul, Complex.norm_of_nonneg hr0.le, Complex.norm_of_nonneg hr']
      exact hdom)).summable
    exact (Complex.reCLM.summable hC).congr fun n => by
      have : ((∑ j ∈ Finset.range (n + 1),
          ((j : ℂ) + 1) ^ (n - j) / ((n - j).factorial : ℂ) * (r : ℂ) ^ (n - j)) * (r' : ℂ) ^ n) =
          (((∑ j ∈ Finset.range (n + 1),
          ((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ) * r ^ (n - j)) * r' ^ n : ℝ) : ℂ) := by
        push_cast; rfl
      change (((∑ j ∈ Finset.range (n + 1),
          ((j : ℂ) + 1) ^ (n - j) / ((n - j).factorial : ℂ) * (r : ℂ) ^ (n - j)) * (r' : ℂ) ^ n)).re = _
      rw [this, Complex.ofReal_re]
  have hS2 : Summable (fun n : ℕ =>
      (∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ) * r ^ (n - 1 - j)) * r' ^ n) :=
    (summable_nat_add_iff (f := fun n : ℕ =>
      (∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ) * r ^ (n - 1 - j)) * r' ^ n) 1).mp <|
      (hS1.mul_left r').congr fun k => by
        show r' * ((∑ j ∈ Finset.range (k + 1),
            ((j : ℝ) + 1) ^ (k - j) / ((k - j).factorial : ℝ) * r ^ (k - j)) * r' ^ k) =
          (∑ j ∈ Finset.range (k + 1),
            ((j : ℝ) + 1) ^ (k + 1 - 1 - j) / ((k + 1 - 1 - j).factorial : ℝ) * r ^ (k + 1 - 1 - j)) * r' ^ (k + 1)
        simp only [Nat.add_sub_cancel]; rw [pow_succ r' k]; ring
  have hS3 : Summable (fun n : ℕ => r ^ n / (n.factorial : ℝ) * r' ^ n) :=
    (hasSum_real_exp_div (r * r')).summable.congr fun n => by rw [mul_pow]; ring
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) ((hS1.add hS2).add hS3)
  rw [Complex.norm_real, Real.norm_eq_abs]
  have := mul_le_mul_of_nonneg_right (hpos n) (pow_nonneg hr' n)
  linarith

/-! ### Section 4: Non-real root exclusion & negative half of `part3` -/

private lemma no_nonreal_root_strip {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ Real.exp (-1))
    {t : ℂ} (hroot : Complex.exp ((r : ℂ) * t) = t) (hstrip : |t.im| < Real.pi / r) :
    t.im = 0 := by
  have hstrict : ∀ u : ℝ, 0 < u → u < Real.pi →
      Real.exp (-1) < (u / Real.sin u) * Real.exp (-u * Real.cos u / Real.sin u) := by
    let h : ℝ → ℝ := fun u => Real.log u - Real.log (Real.sin u) + 1 - u * Real.cos u / Real.sin u
    have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) Real.pi,
        HasDerivAt h (((u * Real.cos u - Real.sin u) ^ 2 + u ^ 2 * Real.sin u ^ 2) /
          (u * Real.sin u ^ 2)) u := by
      intro u ⟨hu0, hupi⟩
      have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 hupi
      have hd1 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu0.ne'
      have hd2 : HasDerivAt (fun v => Real.log (Real.sin v)) (Real.cos u / Real.sin u) u := by
        have := (Real.hasDerivAt_log hsin.ne').comp u (Real.hasDerivAt_sin u)
        simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using this
      have hd3 : HasDerivAt (fun v => v * Real.cos v / Real.sin v)
          (((1 * Real.cos u + u * (-Real.sin u)) * Real.sin u -
            (u * Real.cos u) * Real.cos u) / Real.sin u ^ 2) u :=
        ((hasDerivAt_id u).mul (Real.hasDerivAt_cos u)).div (Real.hasDerivAt_sin u) hsin.ne'
      have htot := ((hd1.sub hd2).add (hasDerivAt_const u (1 : ℝ))).sub hd3
      exact htot.congr_deriv (by
        have hsc := Real.sin_sq_add_cos_sq u
        have hu_ne : u ≠ 0 := hu0.ne'
        have hs_ne : Real.sin u ≠ 0 := hsin.ne'
        field_simp [hu_ne, hs_ne]
        nlinarith only [hsc])
    have hmono : StrictMonoOn h (Set.Ioo (0 : ℝ) Real.pi) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo 0 Real.pi) ?_ ?_
      · intro u hu; exact (hderiv u hu).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Ioo] at hu
        rw [(hderiv u hu).deriv]
        have hu0 : 0 < u := hu.1
        have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
        have hnum : 0 < (u * Real.cos u - Real.sin u) ^ 2 + u ^ 2 * Real.sin u ^ 2 :=
          add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_pos hu0) (sq_pos_of_pos hsin))
        exact div_pos hnum (mul_pos hu0 (sq_pos_of_pos hsin))
    have htend : Tendsto h (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => Real.sin u / u) (𝓝[>] 0) (𝓝 1) := by
        have hd : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
        simpa [smul_eq_mul, inv_mul_eq_div] using hd.tendsto_slope_zero_right
      have hlog : Tendsto (fun u : ℝ => -Real.log (Real.sin u / u)) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1
        simpa using this.neg
      have hcot : Tendsto (fun u : ℝ => u * Real.cos u / Real.sin u) (𝓝[>] 0) (𝓝 1) := by
        have hcos : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) :=
          (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp)
        have hdiv := hcos.div h1 (by norm_num)
        refine (hdiv.congr' ?_).trans (by norm_num)
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu_ne : u ≠ 0 := ne_of_gt hu
        change Real.cos u / (Real.sin u / u) = u * Real.cos u / Real.sin u
        field_simp [hu_ne]
      have hev : h =ᶠ[𝓝[>] 0] (fun u => -Real.log (Real.sin u / u) + 1 - u * Real.cos u / Real.sin u) := by
        filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with u ⟨hu0, hupi⟩
        have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 hupi
        simp only [h]
        rw [Real.log_div hsin.ne' hu0.ne']
        ring
      refine Tendsto.congr' hev.symm ?_
      simpa using (hlog.add_const (1 : ℝ)).sub hcot
    intro u hu0 hupi
    have hpos_h : 0 < h u := by
      have hmid : h (u / 2) < h u := hmono ⟨by linarith, by linarith⟩ ⟨hu0, hupi⟩ (by linarith)
      have hge_mid : 0 ≤ h (u / 2) := by
        refine le_of_tendsto htend ?_
        filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < u / 2)] with v hv
        exact (hmono ⟨hv.1, lt_trans hv.2 (by linarith)⟩ ⟨by linarith, by linarith⟩ hv.2).le
      linarith
    have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 hupi
    have hineq : -1 < Real.log (u / Real.sin u) + (-u * Real.cos u / Real.sin u) := by
      simp only [h] at hpos_h
      rw [Real.log_div hu0.ne' hsin.ne']
      rw [show -u * Real.cos u / Real.sin u = -(u * Real.cos u / Real.sin u) by ring]
      linarith
    have he := Real.exp_lt_exp.mpr hineq
    rwa [Real.exp_add, Real.exp_log (div_pos hu0 hsin)] at he
  by_contra hne
  have hcase : ∀ s : ℂ, Complex.exp ((r : ℂ) * s) = s → 0 < s.im → s.im < Real.pi / r → False := by
    intro s hs him0 himpi
    have hre : Real.exp (r * s.re) * Real.cos (r * s.im) = s.re := by
      simpa [Complex.exp_re, Complex.mul_re, Complex.mul_im] using congrArg Complex.re hs
    have him : Real.exp (r * s.re) * Real.sin (r * s.im) = s.im := by
      simpa [Complex.exp_im, Complex.mul_re, Complex.mul_im] using congrArg Complex.im hs
    set u := r * s.im
    have hu0 : 0 < u := mul_pos hr0 him0
    have hupi : u < Real.pi := by
      have := mul_lt_mul_of_pos_left himpi hr0
      rwa [mul_div_cancel₀ _ hr0.ne'] at this
    have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 hupi
    have hexp_eq : Real.exp (r * s.re) = u / (r * Real.sin u) := by
      rw [eq_div_of_mul_eq hsin.ne' him]; dsimp [u]; field_simp [hr0.ne', hsin.ne']
    have hrx : r * s.re = u * Real.cos u / Real.sin u := by
      have h1 := congrArg (r * ·) hre.symm
      rw [← mul_assoc, hexp_eq] at h1
      dsimp [u] at h1 ⊢
      field_simp [hr0.ne', hsin.ne'] at h1 ⊢
      linarith
    have hr_eq : r = (u / Real.sin u) * Real.exp (-u * Real.cos u / Real.sin u) := by
      have h1 : Real.exp (u * Real.cos u / Real.sin u) = u / (r * Real.sin u) := by
        rw [← hrx, hexp_eq]
      have h2 : Real.exp (-u * Real.cos u / Real.sin u) = (Real.exp (u * Real.cos u / Real.sin u))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [h2, h1]; field_simp [hr0.ne', hsin.ne', hu0.ne']
    linarith [hstrict u hu0 hupi]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · apply hcase (starRingEnd ℂ t)
    · have := congrArg (starRingEnd ℂ) hroot
      simpa [← Complex.exp_conj] using this
    · simp [hneg]
    · simp only [Complex.conj_im]; linarith [(abs_lt.mp hstrip).1]
  · exact hcase t hroot hpos (abs_lt.mp hstrip).2

private lemma exists_complex_root_gt {r : ℝ} (hr : Real.exp (-1) < r) :
    ∃ t : ℂ, Complex.exp ((r : ℂ) * t) = t ∧ 0 < t.im := by
  let φ : ℝ → ℝ := fun u => (u / Real.sin u) * Real.exp (-u * Real.cos u / Real.sin u)
  have hcont : ContinuousOn φ (Set.Ioo (0 : ℝ) Real.pi) := by
    intro u ⟨hu0, hupi⟩
    have hsin : Real.sin u ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hu0 hupi).ne'
    refine (ContinuousAt.mul ?_ ?_).continuousWithinAt
    · exact continuousAt_id.div Real.continuous_sin.continuousAt hsin
    · exact Real.continuous_exp.continuousAt.comp
        ((continuousAt_id.neg.mul Real.continuous_cos.continuousAt).div
          Real.continuous_sin.continuousAt hsin)
  have htend0 : Tendsto φ (𝓝[>] 0) (𝓝 (Real.exp (-1))) := by
    have h1 : Tendsto (fun u : ℝ => Real.sin u / u) (𝓝[>] 0) (𝓝 1) := by
      have hd : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
      simpa [smul_eq_mul, inv_mul_eq_div] using hd.tendsto_slope_zero_right
    have hinv : Tendsto (fun u : ℝ => u / Real.sin u) (𝓝[>] 0) (𝓝 1) := by
      simpa [inv_div] using h1.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    have hcot : Tendsto (fun u : ℝ => -u * Real.cos u / Real.sin u) (𝓝[>] 0) (𝓝 (-1)) := by
      have hcos : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) :=
        (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp)
      have hdiv := hcos.neg.div h1 (by norm_num)
      refine (hdiv.congr' ?_).trans (by norm_num)
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu_ne : u ≠ 0 := ne_of_gt hu
      change -Real.cos u / (Real.sin u / u) = -u * Real.cos u / Real.sin u
      field_simp [hu_ne]
    simpa [φ] using hinv.mul (Real.continuous_exp.continuousAt.tendsto.comp hcot)
  have htendpi : Tendsto φ (𝓝[<] Real.pi) atTop := by
    have hsin0 : Tendsto Real.sin (𝓝[<] Real.pi) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa [Real.sin_pi] using (Real.continuous_sin.tendsto Real.pi).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with u hu
        exact Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
    have hcos_neg : ∀ᶠ u in 𝓝[<] Real.pi, Real.cos u ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsLT (show Real.pi / 2 < Real.pi by linarith [Real.pi_pos])] with u hu
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hu.1.le (by linarith [hu.2, Real.pi_pos])
    have hinv_sin : Tendsto (fun u : ℝ => (Real.sin u)⁻¹) (𝓝[<] Real.pi) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsin0
    have hge : ∀ᶠ u in 𝓝[<] Real.pi, (Real.pi / 2) * (Real.sin u)⁻¹ ≤ φ u := by
      filter_upwards [Ioo_mem_nhdsLT (show Real.pi / 2 < Real.pi by linarith [Real.pi_pos]),
        hcos_neg] with u hu hcos
      have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1, Real.pi_pos]) hu.2
      have hexp1 : 1 ≤ Real.exp (-u * Real.cos u / Real.sin u) := by
        rw [Real.one_le_exp_iff]
        exact div_nonneg (by nlinarith [hu.1, Real.pi_pos]) hsin.le
      calc (Real.pi / 2) * (Real.sin u)⁻¹
          ≤ u * (Real.sin u)⁻¹ := mul_le_mul_of_nonneg_right hu.1.le (inv_pos.mpr hsin).le
        _ = (u / Real.sin u) * 1 := by ring
        _ ≤ (u / Real.sin u) * Real.exp (-u * Real.cos u / Real.sin u) :=
            mul_le_mul_of_nonneg_left hexp1 (div_pos (by linarith [hu.1, Real.pi_pos]) hsin).le
    exact tendsto_atTop_mono' _ hge (hinv_sin.const_mul_atTop (by linarith [Real.pi_pos]))
  obtain ⟨a, ha_lt, ha_mem⟩ := ((htend0.eventually (gt_mem_nhds hr)).and (Ioo_mem_nhdsGT Real.pi_pos)).exists
  obtain ⟨b, hb_gt, hb_mem⟩ := ((htendpi.eventually_gt_atTop r).and (Ioo_mem_nhdsLT ha_mem.2)).exists
  have hsub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) Real.pi := fun u hu =>
    ⟨lt_of_lt_of_le ha_mem.1 hu.1, lt_of_le_of_lt hu.2 hb_mem.2⟩
  obtain ⟨u, hu_mem, hφu⟩ := intermediate_value_Icc hb_mem.1.le (hcont.mono hsub) ⟨ha_lt.le, hb_gt.le⟩
  have hu0 : 0 < u := (hsub hu_mem).1
  have hupi : u < Real.pi := (hsub hu_mem).2
  have hsin : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 hupi
  have hr0 : 0 < r := lt_trans (Real.exp_pos _) hr
  let t : ℂ := ((u * Real.cos u / (r * Real.sin u) : ℝ) : ℂ) + ((u / r : ℝ) : ℂ) * Complex.I
  refine ⟨t, ?_, ?_⟩
  · have hrt : (r : ℂ) * t = ((u * Real.cos u / Real.sin u : ℝ) : ℂ) + (u : ℂ) * Complex.I := by
      simp only [t, mul_add]; congr 1
      · push_cast; field_simp [hr0.ne', hsin.ne']
      · rw [← mul_assoc]; congr 1; push_cast; field_simp [hr0.ne']
    rw [hrt, Complex.exp_add, Complex.exp_ofReal_mul_I]
    have hexp_val : Real.exp (u * Real.cos u / Real.sin u) = u / (r * Real.sin u) := by
      have h1 : (u / Real.sin u) * Real.exp (-u * Real.cos u / Real.sin u) = r := hφu
      have h2 : Real.exp (-u * Real.cos u / Real.sin u) = (Real.exp (u * Real.cos u / Real.sin u))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [h2] at h1
      field_simp [hr0.ne', hsin.ne', (Real.exp_pos _).ne'] at h1 ⊢
      linarith
    rw [← Complex.ofReal_exp, hexp_val]
    simp only [t]; push_cast
    have hsC : Complex.sin (u : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.mpr hsin.ne'
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    field_simp [hsC, hrC]
  · simp only [t, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
    exact div_pos hu0 hr0

private def pTerm (a : ℕ → ℝ) (x₀ : ℝ) (w : ℂ) (n k : ℕ) : ℂ :=
  if k ≤ n then (a n : ℂ) * (n.choose k : ℂ) * (x₀ : ℂ) ^ (n - k) * w ^ k else 0

private lemma pringsheim_norm_sum_row {a : ℕ → ℝ} {x₀ : ℝ} {w : ℂ}
    (hnn : ∀ n : ℕ, 0 ≤ a n) (hx₀_pos : 0 < x₀) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ‖pTerm a x₀ w n k‖ = a n * (x₀ + ‖w‖) ^ n := by
  rw [add_comm x₀ ‖w‖, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
  simp only [pTerm, hkn, ↓reduceIte, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_of_nonneg (hnn n), Complex.norm_of_nonneg hx₀_pos.le]
  ring

private lemma pringsheim_norm_b {a : ℕ → ℝ} {x₀ smid : ℝ} {w : ℂ}
    (hnn : ∀ n : ℕ, 0 ≤ a n) (hx₀_pos : 0 < x₀) (hw_smid : x₀ + ‖w‖ < smid)
    (hsmid_sum : Summable (fun n : ℕ => a n * smid ^ n)) :
    Summable (Function.uncurry fun n k => ‖pTerm a x₀ w n k‖) := by
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨?_, ?_⟩
  · intro n
    refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk => ?_
    have hnot : ¬(k ≤ n) := by have := Finset.mem_range.not.mp hk; omega
    simp only [pTerm, hnot, ↓reduceIte, norm_zero]
  · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun n => ?_) hsmid_sum
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk => by
      have hnot : ¬(k ≤ n) := by have := Finset.mem_range.not.mp hk; omega
      simp only [pTerm, hnot, ↓reduceIte, norm_zero]]
    rw [pringsheim_norm_sum_row hnn hx₀_pos n]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw_smid.le n) (hnn n)

private lemma pringsheim_row_eq (a : ℕ → ℝ) (x₀ : ℝ) (w : ℂ) (n : ℕ) :
    (∑' k : ℕ, pTerm a x₀ w n k) = (a n : ℂ) * ((x₀ : ℂ) + w) ^ n := by
  rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk => by
    have hnot : ¬(k ≤ n) := by have := Finset.mem_range.not.mp hk; omega
    simp only [pTerm, hnot, ↓reduceIte]]
  rw [add_comm (x₀ : ℂ) w, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
  simp only [pTerm, hkn, ↓reduceIte]; ring

private lemma pringsheim_col_eq (a : ℕ → ℝ) (x₀ : ℝ) (w : ℂ) (k : ℕ) :
    (∑' n : ℕ, pTerm a x₀ w n k) =
      ((∑' n : ℕ, a n * (n.choose k : ℝ) * x₀ ^ (n - k) : ℝ) : ℂ) * w ^ k := by
  rw [Complex.ofReal_tsum, ← tsum_mul_right]
  refine tsum_congr fun n => ?_
  by_cases hkn : k ≤ n
  · simp only [pTerm, hkn, ↓reduceIte]; push_cast; rfl
  · have hz : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    dsimp only [pTerm]; rw [if_neg hkn, hz]; simp

private lemma pringsheim_fubini {a : ℕ → ℝ} {x₀ smid : ℝ} {w : ℂ} {c_k : ℕ → ℝ}
    (hnn : ∀ n : ℕ, 0 ≤ a n) (hx₀_pos : 0 < x₀) (hw_smid : x₀ + ‖w‖ < smid)
    (hsmid_sum : Summable (fun n : ℕ => a n * smid ^ n))
    (hc_def : ∀ k : ℕ, c_k k = ∑' n : ℕ, a n * (n.choose k : ℝ) * x₀ ^ (n - k)) :
    HasSum (fun k : ℕ => (c_k k : ℂ) * w ^ k) (∑' n : ℕ, (a n : ℂ) * ((x₀ : ℂ) + w) ^ n) := by
  have hnorm_b := pringsheim_norm_b hnn hx₀_pos hw_smid hsmid_sum
  have hswap := Summable.tsum_comm (f := pTerm a x₀ w) (hnorm_b.of_norm)
  have hrow_le : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), ‖pTerm a x₀ w n k‖ ≤ a n * smid ^ n := fun n => by
    rw [pringsheim_norm_sum_row hnn hx₀_pos n]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw_smid.le n) (hnn n)
  have hcol_norm : ∀ k : ℕ, Summable (fun n : ℕ => ‖pTerm a x₀ w n k‖) := fun k =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      by_cases hkn : k ≤ n
      · exact le_trans (Finset.single_le_sum (fun j _ => norm_nonneg _)
          (Finset.mem_range.mpr (by omega : k < n + 1))) (hrow_le n)
      · dsimp only [pTerm]; rw [if_neg hkn, norm_zero]
        exact mul_nonneg (hnn n) (pow_nonneg (by linarith only [hx₀_pos, norm_nonneg w, hw_smid]) n)) hsmid_sum
  have hsc2 : Summable (fun k : ℕ => ∑' n : ℕ, ‖pTerm a x₀ w n k‖) :=
    summable_of_sum_range_le (c := ∑' n : ℕ, a n * smid ^ n)
      (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun N => by
      rw [← Summable.tsum_finsetSum (fun k _ => hcol_norm k)]
      refine Summable.tsum_le_tsum (fun n => ?_)
        (summable_sum fun k _ => hcol_norm k) hsmid_sum
      have hsub : ∑ k ∈ Finset.range N, ‖pTerm a x₀ w n k‖ ≤
          ∑ k ∈ Finset.range (n + 1), ‖pTerm a x₀ w n k‖ := by
        calc ∑ k ∈ Finset.range N, ‖pTerm a x₀ w n k‖
            = ∑ k ∈ (Finset.range N).filter (· ≤ n), ‖pTerm a x₀ w n k‖ := by
                symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkf => ?_
                have hnot : ¬(k ≤ n) := fun h => hkf (Finset.mem_filter.mpr ⟨hk, h⟩)
                dsimp only [pTerm]; rw [if_neg hnot, norm_zero]
          _ ≤ ∑ k ∈ Finset.range (n + 1), ‖pTerm a x₀ w n k‖ :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun k hk =>
                  Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega))
                  (fun _ _ _ => norm_nonneg _)
      exact le_trans hsub (hrow_le n)
  have hcol : ∀ k : ℕ, (∑' n : ℕ, pTerm a x₀ w n k) = (c_k k : ℂ) * w ^ k :=
    fun k => by rw [pringsheim_col_eq, hc_def k]
  have hsk : Summable (fun k : ℕ => (c_k k : ℂ) * w ^ k) :=
    Summable.of_norm_bounded hsc2 fun k => by
      rw [← hcol k]; exact norm_tsum_le_tsum_norm (hcol_norm k)
  have hh := hsk.hasSum
  have heq : (∑' k : ℕ, (c_k k : ℂ) * w ^ k) = ∑' n : ℕ, (a n : ℂ) * ((x₀ : ℂ) + w) ^ n :=
    (tsum_congr fun k => (hcol k).symm).trans (hswap.trans (tsum_congr fun n => pringsheim_row_eq a x₀ w n))
  rwa [heq] at hh

private lemma pringsheim_ck_hasSum {a c_k : ℕ → ℝ} {r R ρ x₀ x₁ smid δ : ℝ}
    (hnn : ∀ n : ℕ, 0 ≤ a n) (hρ_pos : 0 < ρ)
    (hx₀_pos : 0 < x₀) (hx₀_lt : x₀ < R) (hx₀_gt : R - ρ / 4 ≤ x₀)
    (_hx₁_gt : x₀ < x₁) (hsmid_gt : x₁ < smid)
    (hδ_left : δ ≤ x₁ - x₀) (hδ_right : δ ≤ ρ / 3)
    (hsmid_sum : Summable (fun n : ℕ => a n * smid ^ n))
    (hc_def : ∀ k : ℕ, c_k k = ∑' n : ℕ, a n * (n.choose k : ℝ) * x₀ ^ (n - k))
    (hden_ball : ∀ ⦃y : ℂ⦄, dist y (R : ℂ) < ρ → Complex.exp (-((-r : ℝ) : ℂ) * y) - y ≠ 0)
    (hfS_eq_gen : ∀ t ∈ Metric.ball (0 : ℂ) smid,
      (Complex.exp ((r : ℂ) * t) - t) * (∑' n : ℕ, (a n : ℂ) * t ^ n) =
        (1 + t) - Complex.exp ((r : ℂ) * t) * (Complex.exp ((r : ℂ) * t) - t))
    {w : ℂ} (hw : ‖w‖ < δ) :
    HasSum (fun k : ℕ => (c_k k : ℂ) * w ^ k) (genFun ((-r : ℝ) : ℂ) ((x₀ : ℂ) + w)) := by
  have hw_smid : x₀ + ‖w‖ < smid := lt_trans (by linarith only [hw, hδ_left]) hsmid_gt
  have hsum_k := pringsheim_fubini hnn hx₀_pos hw_smid hsmid_sum hc_def
  have hmem_ball : (x₀ : ℂ) + w ∈ Metric.ball (0 : ℂ) smid := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (norm_add_le _ _) (by rwa [Complex.norm_of_nonneg hx₀_pos.le])
  have heq_mul := hfS_eq_gen ((x₀ : ℂ) + w) hmem_ball
  have hmem_ρ : (x₀ : ℂ) + w ∈ Metric.ball (R : ℂ) ρ := by
    have h2 : ‖(x₀ : ℂ) - (R : ℂ)‖ ≤ ρ / 4 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonpos (by linarith only [hx₀_lt])]
      linarith only [hx₀_gt]
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖(x₀ : ℂ) + w - (R : ℂ)‖ = ‖w + ((x₀ : ℂ) - (R : ℂ))‖ := by ring_nf
      _ ≤ ‖w‖ + ‖(x₀ : ℂ) - (R : ℂ)‖ := norm_add_le _ _
      _ ≤ ρ / 3 + ρ / 4 := add_le_add (by linarith only [hw, hδ_right]) h2
      _ < ρ := by linarith only [hρ_pos]
  have hden_ne : Complex.exp ((r : ℂ) * ((x₀ : ℂ) + w)) - ((x₀ : ℂ) + w) ≠ 0 := by
    have hne := hden_ball hmem_ρ
    rwa [show -((-r : ℝ) : ℂ) * ((x₀ : ℂ) + w) = (r : ℂ) * ((x₀ : ℂ) + w) by push_cast; ring] at hne
  have hfs_eq : ∑' n : ℕ, (a n : ℂ) * ((x₀ : ℂ) + w) ^ n = genFun ((-r : ℝ) : ℂ) ((x₀ : ℂ) + w) := by
    rw [genFun, show -((-r : ℝ) : ℂ) * ((x₀ : ℂ) + w) = (r : ℂ) * ((x₀ : ℂ) + w) by push_cast; ring,
      eq_sub_iff_add_eq, eq_div_iff hden_ne]
    linear_combination heq_mul
  rwa [hfs_eq] at hsum_k

private lemma pringsheim_bin_sum {a : ℕ → ℝ} {x₀ x₁ smid : ℝ}
    (hnn : ∀ n : ℕ, 0 ≤ a n) (hx₀_pos : 0 < x₀) (hx₁_gt : x₀ < x₁) (hsmid_gt : x₁ < smid)
    (hsmid_sum : Summable (fun n : ℕ => a n * smid ^ n)) (k : ℕ) :
    Summable (fun n : ℕ => a n * (n.choose k : ℝ) * x₀ ^ (n - k)) := by
  have hdiff_pos : 0 < x₁ - x₀ := by linarith only [hx₁_gt]
  have hle : ∀ n : ℕ, a n * (n.choose k : ℝ) * x₀ ^ (n - k) * (x₁ - x₀) ^ k ≤ a n * smid ^ n := by
    intro n
    have hterm : (n.choose k : ℝ) * x₀ ^ (n - k) * (x₁ - x₀) ^ k ≤ x₁ ^ n := by
      conv_rhs => rw [show x₁ = x₀ + (x₁ - x₀) by ring, add_pow]
      by_cases hk : k ≤ n
      · have hs_le := Finset.single_le_sum
          (f := fun j => x₀ ^ j * (x₁ - x₀) ^ (n - j) * (n.choose j : ℝ))
          (fun j _ => by positivity) (Finset.mem_range.mpr (by omega : n - k < n + 1))
        have heq : x₀ ^ (n - k) * (x₁ - x₀) ^ (n - (n - k)) * (n.choose (n - k) : ℝ) =
            (n.choose k : ℝ) * x₀ ^ (n - k) * (x₁ - x₀) ^ k := by
          rw [Nat.choose_symm hk, show n - (n - k) = k by omega]; ring
        linarith only [hs_le, heq]
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp only [Nat.cast_zero, zero_mul]
        positivity
    calc a n * (n.choose k : ℝ) * x₀ ^ (n - k) * (x₁ - x₀) ^ k
        = a n * ((n.choose k : ℝ) * x₀ ^ (n - k) * (x₁ - x₀) ^ k) := by ring
      _ ≤ a n * x₁ ^ n := mul_le_mul_of_nonneg_left hterm (hnn n)
      _ ≤ a n * smid ^ n := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith only [hx₀_pos, hx₁_gt]) hsmid_gt.le n) (hnn n)
  have hs1 := Summable.of_nonneg_of_le (fun n => by have := hnn n; positivity) hle hsmid_sum
  exact (hs1.mul_right ((x₁ - x₀) ^ k)⁻¹).congr fun n =>
    mul_inv_cancel_right₀ (pow_ne_zero k hdiff_pos.ne') _

private lemma pringsheim_tonelli {a c_k : ℕ → ℝ} {x₀ h : ℝ}
    (hnn : ∀ n : ℕ, 0 ≤ a n) (hx₀_pos : 0 < x₀) (hh_pos : 0 < h)
    (hc_def : ∀ k : ℕ, c_k k = ∑' n : ℕ, a n * (n.choose k : ℝ) * x₀ ^ (n - k))
    (hbin : ∀ k : ℕ, Summable (fun n : ℕ => a n * (n.choose k : ℝ) * x₀ ^ (n - k)))
    (hsum_h : Summable (fun k : ℕ => c_k k * h ^ k)) :
    Summable (fun n : ℕ => a n * (x₀ + h) ^ n) := by
  let F : ℕ → ℕ → ENNReal := fun n k =>
    ENNReal.ofReal (a n * (n.choose k : ℝ) * x₀ ^ (n - k) * h ^ k)
  have hfin_eq : ∑' n : ℕ, ∑' k : ℕ, F n k = ∑' n : ℕ, ENNReal.ofReal (a n * (x₀ + h) ^ n) := by
    refine tsum_congr fun n => ?_
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk => by
      have hlt : n < k := by have := Finset.mem_range.not.mp hk; omega
      simp only [F, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, zero_mul, ENNReal.ofReal_zero]]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by have := hnn n; positivity)]
    congr 1
    rw [add_comm x₀ h, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hcol_eq : ∀ k : ℕ, ∑' n : ℕ, F n k = ENNReal.ofReal (c_k k * h ^ k) := fun k => by
    have hs := (hbin k).mul_right (h ^ k)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by have := hnn n; positivity) hs, tsum_mul_right, ← hc_def k]
  have hlt_top : ∑' n : ℕ, ENNReal.ofReal (a n * (x₀ + h) ^ n) ≠ ⊤ := by
    rw [← hfin_eq, ENNReal.tsum_comm, tsum_congr hcol_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by
      rw [hc_def k]; exact mul_nonneg (tsum_nonneg fun n => by have := hnn n; positivity) (pow_nonneg hh_pos.le k)) hsum_h]
    exact ENNReal.ofReal_ne_top
  exact (ENNReal.summable_toReal hlt_top).congr fun n =>
    ENNReal.toReal_ofReal (by have := hnn n; positivity)

private lemma pringsheim_cauchy_ps {f : ℂ → ℂ} {R ρ x₀ : ℝ} {ρnn : NNReal}
    (hρ_pos : 0 < ρ) (hx₀_lt : x₀ < R) (hx₀_gt : R - ρ / 4 ≤ x₀)
    (hρnn_pos : 0 < ρnn) (hρnn_eq : (ρnn : ℝ) = ρ / 2)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball (R : ℂ) ρ)) :
    HasFPowerSeriesOnBall f (cauchyPowerSeries f (x₀ : ℂ) ρnn) (x₀ : ℂ) (ρnn : ENNReal) := by
  have hsub_x₀ : Metric.closedBall (x₀ : ℂ) (ρnn : ℝ) ⊆ Metric.ball (R : ℂ) ρ := fun z hz => by
    have h1 : ‖z - (x₀ : ℂ)‖ ≤ ρ / 2 := by
      have : ‖z - (x₀ : ℂ)‖ ≤ (ρnn : ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      linarith only [this, hρnn_eq]
    have h2 : ‖(x₀ : ℂ) - (R : ℂ)‖ ≤ ρ / 4 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonpos (by linarith only [hx₀_lt])]
      linarith only [hx₀_gt]
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖z - (R : ℂ)‖ = ‖(z - (x₀ : ℂ)) + ((x₀ : ℂ) - (R : ℂ))‖ := by ring_nf
      _ ≤ ‖z - (x₀ : ℂ)‖ + ‖(x₀ : ℂ) - (R : ℂ)‖ := norm_add_le _ _
      _ ≤ ρ / 2 + ρ / 4 := add_le_add h1 h2
      _ < ρ := by linarith only [hρ_pos]
  exact (hf_diff.mono hsub_x₀).hasFPowerSeriesOnBall hρnn_pos

private lemma pringsheim_cauchy_uniq {c_k : ℕ → ℝ} {f : ℂ → ℂ} {x₀ δ : ℝ} {ρnn : NNReal}
    (hG_ps0 : HasFPowerSeriesOnBall f (cauchyPowerSeries f (x₀ : ℂ) ρnn) (x₀ : ℂ) (ρnn : ENNReal))
    (hck_ps' : HasFPowerSeriesOnBall (fun w => f ((x₀ : ℂ) + w))
      (FormalMultilinearSeries.ofScalars ℂ (fun k => (c_k k : ℂ))) 0 (ENNReal.ofReal δ)) :
    FormalMultilinearSeries.ofScalars ℂ (fun k => (c_k k : ℂ)) =
      cauchyPowerSeries f (x₀ : ℂ) ρnn := by
  have hG_shift : HasFPowerSeriesOnBall (fun w => f ((x₀ : ℂ) + w))
      (cauchyPowerSeries f (x₀ : ℂ) ρnn) 0 (ρnn : ENNReal) :=
    ⟨hG_ps0.r_le, hG_ps0.r_pos, fun {y} hy => by
      have hh := hG_ps0.hasSum hy
      simpa only [zero_add] using hh⟩
  exact hck_ps'.hasFPowerSeriesAt.eq_formalMultilinearSeries hG_shift.hasFPowerSeriesAt

private lemma pringsheim_cauchy_coeff_sum {c_k : ℕ → ℝ} {f : ℂ → ℂ} {ρ x₀ : ℝ} {ρnn : NNReal}
    (hρ_pos : 0 < ρ) (hρnn_eq : (ρnn : ℝ) = ρ / 2)
    (hG_ps0 : HasFPowerSeriesOnBall f (cauchyPowerSeries f (x₀ : ℂ) ρnn) (x₀ : ℂ) (ρnn : ENNReal))
    (huniq : FormalMultilinearSeries.ofScalars ℂ (fun k => (c_k k : ℂ)) =
      cauchyPowerSeries f (x₀ : ℂ) ρnn) :
    Summable (fun k : ℕ => c_k k * (ρ / 3) ^ k) := by
  have hmem : ((ρ / 3 : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) (ρnn : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_of_nonneg (by linarith only [hρ_pos])]
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hρ_pos, hρnn_eq] : (0 : ℝ) < ρnn)).mpr
      (by linarith only [hρ_pos, hρnn_eq])
  have hh := hG_ps0.hasSum hmem
  rw [← huniq] at hh
  have hsum_h_C : Summable (fun k : ℕ => (c_k k : ℂ) * ((ρ / 3 : ℝ) : ℂ) ^ k) :=
    hh.summable.congr fun k => by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  have hre : HasSum (fun k : ℕ => ((c_k k : ℂ) * ((ρ / 3 : ℝ) : ℂ) ^ k).re)
      (∑' k : ℕ, (c_k k : ℂ) * ((ρ / 3 : ℝ) : ℂ) ^ k).re := by
    have h := (Complex.continuous_re.tendsto _).comp hsum_h_C.hasSum
    change Tendsto _ atTop _
    exact h.congr fun s => by simp only [Function.comp_def, Complex.re_sum]
  exact hre.summable.congr fun k => by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma pringsheim_cauchy_sum {c_k : ℕ → ℝ} {r R ρ x₀ δ : ℝ}
    (hρ_pos : 0 < ρ) (hx₀_lt : x₀ < R) (hx₀_gt : R - ρ / 4 ≤ x₀) (hδ_pos : 0 < δ)
    (hck_nn : ∀ k : ℕ, 0 ≤ c_k k)
    (hden_ball : ∀ ⦃y : ℂ⦄, dist y (R : ℂ) < ρ → Complex.exp (-((-r : ℝ) : ℂ) * y) - y ≠ 0)
    (hck_eq : ∀ w : ℂ, ‖w‖ < δ →
      HasSum (fun k : ℕ => (c_k k : ℂ) * w ^ k) (genFun ((-r : ℝ) : ℂ) ((x₀ : ℂ) + w))) :
    Summable (fun k : ℕ => c_k k * (ρ / 3) ^ k) := by
  have hG_diff_ball : DifferentiableOn ℂ (genFun ((-r : ℝ) : ℂ)) (Metric.ball (R : ℂ) ρ) := fun z hz => by
    have hez : DifferentiableAt ℂ (fun t : ℂ => Complex.exp (-((-r : ℝ) : ℂ) * t)) z :=
      Complex.differentiableAt_exp.comp _ ((differentiableAt_const _).mul differentiableAt_id)
    exact (((differentiableAt_const _).add differentiableAt_id).div
      (hez.sub differentiableAt_id) (hden_ball hz) |>.sub hez).differentiableWithinAt
  have hG_ps0 := pringsheim_cauchy_ps (ρnn := ⟨ρ / 2, by linarith only [hρ_pos]⟩)
    hρ_pos hx₀_lt hx₀_gt (show (0 : NNReal) < ⟨ρ / 2, by linarith only [hρ_pos]⟩ by
      change 0 < ρ / 2; linarith only [hρ_pos]) rfl hG_diff_ball
  have hck_ps : HasFPowerSeriesOnBall (fun w => ∑' k : ℕ, (c_k k : ℂ) * w ^ k)
      (FormalMultilinearSeries.ofScalars ℂ (fun k => (c_k k : ℂ))) 0 (ENNReal.ofReal δ) :=
    hasFPowerSeriesOnBall_ofScalars hδ_pos fun r' hr' hlt => by
      have hsum_r := (hck_eq (r' : ℂ) (by rwa [Complex.norm_of_nonneg hr'])).summable
      have hre : HasSum (fun k : ℕ => ((c_k k : ℂ) * (r' : ℂ) ^ k).re)
          (∑' k : ℕ, (c_k k : ℂ) * (r' : ℂ) ^ k).re := by
        have h := (Complex.continuous_re.tendsto _).comp hsum_r.hasSum
        change Tendsto _ atTop _
        exact h.congr fun s => by simp only [Function.comp_def, Complex.re_sum]
      exact hre.summable.congr fun k => by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.norm_of_nonneg (hck_nn k)]
  have hck_ps' : HasFPowerSeriesOnBall (fun w => genFun ((-r : ℝ) : ℂ) ((x₀ : ℂ) + w))
      (FormalMultilinearSeries.ofScalars ℂ (fun k => (c_k k : ℂ))) 0 (ENNReal.ofReal δ) :=
    ⟨hck_ps.r_le, hck_ps.r_pos, fun {y} hy => by
      have hyn : ‖y‖ < δ := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hy
        exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mp hy
      have hh := hck_ps.hasSum hy
      simp only [zero_add] at hh ⊢
      exact (hck_eq y hyn).tsum_eq ▸ hh⟩
  have huniq := pringsheim_cauchy_uniq hG_ps0 hck_ps'
  exact pringsheim_cauchy_coeff_sum hρ_pos rfl hG_ps0 huniq

private lemma pringsheim_extend {a : ℕ → ℝ} {r R ρ x₀ x₁ smid : ℝ}
    (hnn : ∀ n : ℕ, 0 ≤ a n) (_hr0 : 0 < r) (hρ_pos : 0 < ρ)
    (hx₀_pos : 0 < x₀) (hx₀_lt : x₀ < R) (hx₀_gt : R - ρ / 4 ≤ x₀)
    (hx₁_gt : x₀ < x₁) (hsmid_gt : x₁ < smid)
    (hsmid_sum : Summable (fun n : ℕ => a n * smid ^ n))
    (hden_ball : ∀ ⦃y : ℂ⦄, dist y (R : ℂ) < ρ → Complex.exp (-((-r : ℝ) : ℂ) * y) - y ≠ 0)
    (hfS_eq_gen : ∀ t ∈ Metric.ball (0 : ℂ) smid,
      (Complex.exp ((r : ℂ) * t) - t) * (∑' n : ℕ, (a n : ℂ) * t ^ n) =
        (1 + t) - Complex.exp ((r : ℂ) * t) * (Complex.exp ((r : ℂ) * t) - t)) :
    Summable (fun n : ℕ => a n * (x₀ + ρ / 3) ^ n) := by
  have hsum_h_R := pringsheim_cauchy_sum
    (c_k := fun k => ∑' n : ℕ, a n * (n.choose k : ℝ) * x₀ ^ (n - k))
    (δ := min (x₁ - x₀) (ρ / 3))
    hρ_pos hx₀_lt hx₀_gt (lt_min (by linarith only [hx₁_gt]) (by linarith only [hρ_pos]))
    (fun _ => tsum_nonneg fun n => by have := hnn n; positivity) hden_ball
    (fun _ hw => pringsheim_ck_hasSum hnn hρ_pos hx₀_pos hx₀_lt hx₀_gt hx₁_gt hsmid_gt
      (min_le_left _ _) (min_le_right _ _) hsmid_sum (fun _ => rfl) hden_ball hfS_eq_gen hw)
  exact pringsheim_tonelli hnn hx₀_pos (by linarith only [hρ_pos]) (fun _ => rfl)
    (fun k => pringsheim_bin_sum hnn hx₀_pos hx₁_gt hsmid_gt hsmid_sum k) hsum_h_R

private lemma exists_neg_of_gt_inv_e {r : ℝ} (hr : Real.exp (-1) < r) :
    ∃ n : ℕ, 1 ≤ n ∧ negUnitValR n (-r) < 0 := by
  by_contra hall
  push Not at hall
  let a : ℕ → ℝ := fun n => negUnitValR n (-r)
  have hnn : ∀ n : ℕ, 0 ≤ a n := fun n => by
    cases n with
    | zero => simp [a, negUnitValR]
    | succ k => exact hall (k + 1) (Nat.succ_pos k)
  have hr0 : 0 < r := lt_trans (Real.exp_pos _) hr
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ Summable (fun n : ℕ => a n * s ^ n)}
  let s_init : ℝ := min (1 / 4) (1 / (4 * r))
  have hs_init_pos : 0 < s_init := lt_min (by norm_num) (by positivity)
  have hdom_init : ∀ t : ℂ, ‖t‖ ≤ s_init → ‖t‖ * Real.exp (r * ‖t‖) < 1 := fun t ht => by
    have hrs : r * s_init ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_left (min_le_right (1 / 4 : ℝ) (1 / (4 * r))) hr0.le
      have hcalc : r * (1 / (4 * r)) = 1 / 4 := by field_simp [hr0.ne']
      linarith only [this, hcalc]
    calc ‖t‖ * Real.exp (r * ‖t‖)
        ≤ s_init * Real.exp (r * s_init) := mul_le_mul ht
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hr0.le))
          (Real.exp_pos _).le hs_init_pos.le
      _ ≤ (1 / 4) * Real.exp 1 := mul_le_mul (min_le_left _ _)
          (Real.exp_le_exp.mpr (by linarith only [hrs])) (Real.exp_pos _).le (by norm_num)
      _ < 1 := by linarith only [exp_one_bounds.2]
  have hs_init_mem : s_init ∈ S := by
    refine ⟨hs_init_pos.le, ?_⟩
    have hC := (hasSum_real_of_dom hr0 (hdom_init (s_init : ℂ)
      (by rw [Complex.norm_of_nonneg hs_init_pos.le]))).summable
    exact (Complex.reCLM.summable hC).congr fun n => by
      simp [← Complex.ofReal_pow, ← Complex.ofReal_mul, a]
  obtain ⟨tstar, ht_root, ht_im⟩ := exists_complex_root_gt hr
  have ht_pos : 0 < ‖tstar‖ := norm_pos_iff.mpr (by intro h; simp [h] at ht_im)
  have hsum_of_mem : ∀ s ∈ S, ∀ r' : ℝ, 0 ≤ r' → r' < s →
      Summable (fun n : ℕ => ‖(a n : ℂ)‖ * r' ^ n) := fun s hs r' hr' hlt =>
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun n => by
        rw [Complex.norm_of_nonneg (hnn n)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr' hlt.le n) (hnn n)) hs.2
  have hexp_an : ∀ U : Set ℂ, AnalyticOnNhd ℂ (fun t : ℂ => Complex.exp ((r : ℂ) * t)) U := fun U =>
    ((Differentiable.differentiableOn (fun t => Complex.differentiableAt_exp.comp t
      ((differentiableAt_const _).mul differentiableAt_id))).analyticOnNhd isOpen_univ).mono (Set.subset_univ U)
  have hfS_eq_gen : ∀ s ∈ S, 0 < s → ∀ t ∈ Metric.ball (0 : ℂ) s,
      (Complex.exp ((r : ℂ) * t) - t) * (∑' n : ℕ, (a n : ℂ) * t ^ n) =
        (1 + t) - Complex.exp ((r : ℂ) * t) * (Complex.exp ((r : ℂ) * t) - t) := by
    intro s hs hs_pos
    let fS : ℂ → ℂ := fun t => ∑' n : ℕ, (a n : ℂ) * t ^ n
    have hfS_ps : HasFPowerSeriesOnBall fS (FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))) 0
        (ENNReal.ofReal s) := hasFPowerSeriesOnBall_ofScalars hs_pos (hsum_of_mem s hs)
    let U : Set ℂ := Metric.ball 0 s
    let F1 : ℂ → ℂ := fun t => (Complex.exp ((r : ℂ) * t) - t) * fS t
    let F2 : ℂ → ℂ := fun t => (1 + t) - Complex.exp ((r : ℂ) * t) * (Complex.exp ((r : ℂ) * t) - t)
    have hF1_an : AnalyticOnNhd ℂ F1 U :=
      ((hexp_an U).sub analyticOnNhd_id).mul fun t ht => hfS_ps.analyticAt_of_mem (by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
        exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr (by simpa [U, Metric.mem_ball] using ht))
    have hF2_an : AnalyticOnNhd ℂ F2 U :=
      (analyticOnNhd_const.add analyticOnNhd_id).sub ((hexp_an U).mul ((hexp_an U).sub analyticOnNhd_id))
    have hev : F1 =ᶠ[𝓝 (0 : ℂ)] F2 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hs_init_pos hs_pos)] with t ht
      have htn : ‖t‖ < min s_init s := by simpa [Metric.mem_ball] using ht
      have hdom := hdom_init t (lt_of_lt_of_le htn (min_le_left _ _)).le
      have hfs : fS t = genFun ((-r : ℝ) : ℂ) t := (hasSum_real_of_dom hr0 hdom).tsum_eq
      have hne : Complex.exp ((r : ℂ) * t) - t ≠ 0 := by
        intro heq
        have hrt : Complex.exp ((r : ℂ) * t) = t := sub_eq_zero.mp heq
        have h1 : ‖t‖ * Real.exp (-r * t.re) = 1 := by
          have hn : ‖t‖ = Real.exp (r * t.re) := by
            conv_lhs => rw [← hrt]
            simp [Complex.norm_exp, Complex.mul_re]
          rw [hn, ← Real.exp_add]; simp
        have h2 : ‖t‖ * Real.exp (-r * t.re) ≤ ‖t‖ * Real.exp (r * ‖t‖) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
          calc -r * t.re ≤ |-r * t.re| := le_abs_self _
            _ = r * |t.re| := by rw [abs_mul, abs_of_neg (by linarith only [hr0]), neg_neg]
            _ ≤ r * ‖t‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm t) hr0.le
        linarith only [hdom, h1, h2]
      dsimp only [F1, F2]
      rw [hfs, genFun, show -((-r : ℝ) : ℂ) * t = (r : ℂ) * t by push_cast; ring]
      field_simp [hne]
    exact fun t ht => hF1_an.eqOn_of_preconnected_of_eventuallyEq hF2_an
      (convex_ball (0 : ℂ) s).isPreconnected (Metric.mem_ball_self hs_pos) hev ht
  have hbdd : ∀ s ∈ S, s ≤ ‖tstar‖ := by
    intro s hs
    by_contra hgt; push Not at hgt
    have heq := hfS_eq_gen s hs (lt_trans ht_pos hgt) tstar (by simpa [Metric.mem_ball] using hgt)
    rw [ht_root, sub_self, zero_mul, mul_zero, sub_zero] at heq
    have := congrArg Complex.im heq.symm
    simp at this
    linarith only [ht_im, this]
  let R : ℝ := sSup S
  have hS_ne : S.Nonempty := ⟨s_init, hs_init_mem⟩
  have hS_bdd : BddAbove S := ⟨‖tstar‖, hbdd⟩
  have hR_pos : 0 < R := lt_of_lt_of_le hs_init_pos (le_csSup hS_bdd hs_init_mem)
  have hden_R_ne : Complex.exp (-((-r : ℝ) : ℂ) * (R : ℂ)) - (R : ℂ) ≠ 0 := by
    have : Complex.exp (-((-r : ℝ) : ℂ) * (R : ℂ)) - (R : ℂ) =
        ((Real.exp (r * R) - R : ℝ) : ℂ) := by push_cast; simp
    rw [this, Complex.ofReal_ne_zero]
    linarith only [exp_mul_gt_of_gt_inv_e hr R hR_pos.le]
  have hcont_den : Continuous (fun z : ℂ => Complex.exp (-((-r : ℝ) : ℂ) * z) - z) := by fun_prop
  obtain ⟨ρ, hρ_pos, hden_ball⟩ := Metric.eventually_nhds_iff.mp
    (hcont_den.continuousAt.eventually_ne hden_R_ne)
  let x₀ : ℝ := max (R / 2) (R - ρ / 4)
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (by linarith only [hR_pos]) (le_max_left _ _)
  have hx₀_lt : x₀ < R := max_lt (by linarith only [hR_pos]) (by linarith only [hρ_pos])
  have hx₀_gt : R - ρ / 4 ≤ x₀ := le_max_right _ _
  let x₁ : ℝ := (x₀ + R) / 2
  have hx₁_lt : x₁ < R := by dsimp [x₁]; linarith only [hx₀_lt]
  have hx₁_gt : x₀ < x₁ := by dsimp [x₁]; linarith only [hx₀_lt]
  obtain ⟨smid, hsmid_S, hsmid_gt⟩ := exists_lt_of_lt_csSup hS_ne hx₁_lt
  have hsum_new : Summable (fun n : ℕ => a n * (x₀ + ρ / 3) ^ n) :=
    pringsheim_extend hnn hr0 hρ_pos hx₀_pos hx₀_lt hx₀_gt hx₁_gt hsmid_gt hsmid_S.2 hden_ball
      (hfS_eq_gen smid hsmid_S (by linarith only [hx₀_pos, hx₁_gt, hsmid_gt]))
  have hmem_new : x₀ + ρ / 3 ∈ S := ⟨by linarith only [hx₀_pos, hρ_pos], hsum_new⟩
  linarith only [le_csSup hS_bdd hmem_new, hx₀_gt, hρ_pos]

/-! ### Section 5: Cross-product helper & case `r = 1/e` (`part4` + positivity) -/

/-- Direct angle-difference lower bound on `‖exp(u * t) - t‖` using `r * t.im` (no `Complex.arg`!). -/
private lemma exp_cross_norm_le {r R : ℝ} (hR : 0 < R) {t : ℂ} (ht : ‖t‖ = R) :
    Real.exp (r * t.re) * |t.re * Real.sin (r * |t.im|) - |t.im| * Real.cos (r * |t.im|)| / R ≤
      ‖Complex.exp ((r : ℂ) * t) - t‖ := by
  set z := Complex.exp ((r : ℂ) * t)
  have hzn : ‖z‖ = Real.exp (r * t.re) := by simp [z, Complex.norm_exp, Complex.mul_re]
  have hzre : z.re = ‖z‖ * Real.cos (r * t.im) := by
    simp [z, hzn, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  have hzim : z.im = ‖z‖ * Real.sin (r * t.im) := by
    simp [z, hzn, Complex.exp_im, Complex.mul_re, Complex.mul_im]
  have hcross : |z.im * t.re - z.re * t.im| =
      Real.exp (r * t.re) * |t.re * Real.sin (r * |t.im|) - |t.im| * Real.cos (r * |t.im|)| := by
    rw [hzre, hzim, hzn,
      show Real.exp (r * t.re) * Real.sin (r * t.im) * t.re -
        Real.exp (r * t.re) * Real.cos (r * t.im) * t.im =
        Real.exp (r * t.re) * (t.re * Real.sin (r * t.im) - t.im * Real.cos (r * t.im)) by ring,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    congr 1
    rcases le_or_gt 0 t.im with hp | hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_neg hn, show r * (-t.im) = -(r * t.im) by ring, Real.sin_neg, Real.cos_neg,
        show t.re * -Real.sin (r * t.im) - -t.im * Real.cos (r * t.im) =
          -(t.re * Real.sin (r * t.im) - t.im * Real.cos (r * t.im)) by ring, abs_neg]
  rw [← hcross, div_le_iff₀ hR]
  have h1 : (z - t).im * t.re - (z - t).re * t.im = z.im * t.re - z.re * t.im := by simp; ring
  have hcs : ((z - t).im * t.re - (z - t).re * t.im) ^ 2 ≤
      ((z - t).re ^ 2 + (z - t).im ^ 2) * (t.re ^ 2 + t.im ^ 2) := by
    nlinarith [sq_nonneg ((z - t).re * t.re + (z - t).im * t.im)]
  have hsq1 : (z - t).re ^ 2 + (z - t).im ^ 2 = ‖z - t‖ ^ 2 := by
    have := Complex.normSq_eq_norm_sq (z - t); rw [Complex.normSq_apply] at this; linarith
  have hsq2 : t.re ^ 2 + t.im ^ 2 = R ^ 2 := by
    have := Complex.normSq_eq_norm_sq t; rw [Complex.normSq_apply, ht] at this; linarith
  rw [h1, hsq1, hsq2] at hcs
  have : |z.im * t.re - z.re * t.im| ^ 2 ≤ (‖z - t‖ * R) ^ 2 := by
    rw [sq_abs, mul_pow]; exact hcs
  nlinarith [abs_nonneg (z.im * t.re - z.re * t.im), mul_nonneg (norm_nonneg (z - t)) hR.le]

private lemma sin_lb_of_mem {u a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ u) (hub : u ≤ b)
    (hb : b ≤ Real.pi) {m : ℝ}
    (hma : m ≤ a - a ^ 3 / 6) (hmb : m ≤ (Real.pi - b) - (Real.pi - b) ^ 3 / 6)
    (_ha_le : a ≤ Real.pi / 2) (_hb_ge : Real.pi / 2 ≤ b) :
    m ≤ Real.sin u := by
  by_cases h : u ≤ Real.pi / 2
  · have h1 : a ≤ u := hab
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h h1
    linarith [sin_ge_sub_cube ha]
  · push Not at h
    have hpi : Real.sin u = Real.sin (Real.pi - u) := (Real.sin_pi_sub u).symm
    rw [hpi]
    have h1 : Real.pi - b ≤ Real.pi - u := by linarith
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) h1
    linarith [sin_ge_sub_cube (by linarith : 0 ≤ Real.pi - b)]

private lemma cos_ub_of_mem {u a : ℝ} (ha : 0 ≤ a) (hau : a ≤ u) (hupi : u ≤ Real.pi)
    {m : ℝ} (hm : 1 - a ^ 2 / 2 + a ^ 4 / 24 ≤ m) :
    Real.cos u ≤ m := by
  have := Real.cos_le_cos_of_nonneg_of_le_pi ha hupi hau
  linarith [cos_le_one_sub_half_sq_add_fourth ha]

private lemma norm_exp_div_e_sub_ge {t : ℂ} (ht : ‖t‖ = 6) :
    (1.5 : ℝ) ≤ ‖Complex.exp (((Real.exp (-1) : ℝ) : ℂ) * t) - t‖ := by
  set r := Real.exp (-1)
  have hr_lo : (0.367 : ℝ) < r := exp_neg_one_gt
  have hr_hi : r < (0.37 : ℝ) := exp_neg_one_lt
  set z := Complex.exp ((r : ℂ) * t)
  have hzn : ‖z‖ = Real.exp (r * t.re) := by simp [z, Complex.norm_exp, Complex.mul_re]
  have hre_sq : t.re ^ 2 + t.im ^ 2 = 36 := by
    have := Complex.normSq_eq_norm_sq t; rw [Complex.normSq_apply, ht] at this; linarith
  have exp_lb : ∀ x : ℝ, (1 : ℝ) ≤ x → 1 + (x - 1) + (x - 1) ^ 2 / 2 ≤ Real.exp (x - 1) := fun x hx => by
    have h1 : 0 ≤ x - 1 := by linarith
    let g : ℝ → ℝ := fun y => Real.exp y - (1 + y + y ^ 2 / 2)
    have hd : ∀ y : ℝ, HasDerivAt g (Real.exp y - (1 + y)) y := fun y => by
      have h2 : HasDerivAt (fun y : ℝ => 1 + y + y ^ 2 / 2) (1 + y) y :=
        (((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)).add
          ((hasDerivAt_pow 2 y).div_const 2)).congr_deriv (by ring)
      exact (Real.hasDerivAt_exp y).sub h2
    have hm : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hd y).continuousAt.continuousWithinAt)
        (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
        (fun y _ => by rw [(hd y).deriv]; linarith [Real.add_one_le_exp y])
    have := hm (Set.mem_Ici.mpr le_rfl) h1 h1
    simp only [g, Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero, sub_self] at this
    linarith
  by_cases h1 : t.re ≤ 3
  · have hz_le : ‖z‖ ≤ (3.1 : ℝ) := by
      rw [hzn]
      calc Real.exp (r * t.re) ≤ Real.exp 1.11 := Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.exp 1 * Real.exp 0.11 := by rw [← Real.exp_add]; norm_num
        _ ≤ 2.71829 * 1.13 := by
            refine mul_le_mul exp_one_bounds.2.le ?_ (Real.exp_pos _).le (by norm_num)
            have := Real.exp_bound (by norm_num : |(0.11 : ℝ)| ≤ 1) (n := 3) (by norm_num)
            simp [Finset.sum_range_succ, Nat.factorial] at this
            linarith [(abs_le.mp this).2]
        _ ≤ 3.1 := by norm_num
    linarith [norm_sub_norm_le t z, norm_sub_rev t z]
  · push Not at h1
    by_cases h2 : 5.6 ≤ t.re
    · have hz_ge : (7.7 : ℝ) ≤ ‖z‖ := by
        rw [hzn]
        calc (7.7 : ℝ) ≤ 2.71828 * 2.71828 * 1.05 := by norm_num
          _ ≤ Real.exp 1 * Real.exp 1 * Real.exp 0.05 := mul_le_mul
              (mul_le_mul exp_one_bounds.1.le exp_one_bounds.1.le (by norm_num) (Real.exp_pos _).le)
              (by linarith [Real.add_one_le_exp (0.05 : ℝ)]) (by norm_num) (by positivity)
          _ = Real.exp 2.05 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
          _ ≤ Real.exp (r * t.re) := Real.exp_le_exp.mpr (by nlinarith)
      linarith [norm_sub_norm_le z t]
    · push Not at h2
      set s := |t.im|
      have hs_nn : 0 ≤ s := abs_nonneg _
      have hs_sq : t.re ^ 2 + s ^ 2 = 36 := by simpa [s, sq_abs] using hre_sq
      have hcr := exp_cross_norm_le (r := r) (R := 6) (by norm_num) ht
      suffices hgoal : (9.0 : ℝ) ≤
          Real.exp (r * t.re) * |t.re * Real.sin (r * s) - s * Real.cos (r * s)| by linarith
      have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
      by_cases h3 : t.re ≤ 3.8
      · have hs_lo : (4.64 : ℝ) ≤ s := by nlinarith [hs_nn]
        have hs_hi : s ≤ (5.20 : ℝ) := by nlinarith [hs_nn]
        have hrs_lo : (1.70 : ℝ) ≤ r * s := by nlinarith
        have hrs_hi : r * s ≤ (1.93 : ℝ) := by nlinarith
        have hz_lo : (3.0 : ℝ) ≤ Real.exp (r * t.re) := by
          calc (3.0 : ℝ) ≤ 2.71828 * 1.105 := by norm_num
            _ ≤ Real.exp 1 * Real.exp 0.10 := mul_le_mul exp_one_bounds.1.le
                (by linarith [exp_lb 1.10 (by norm_num)]) (by norm_num) (Real.exp_pos _).le
            _ = Real.exp 1.10 := by rw [← Real.exp_add]; norm_num
            _ ≤ Real.exp (r * t.re) := Real.exp_le_exp.mpr (by nlinarith)
        have hsin : (0.90 : ℝ) ≤ Real.sin (r * s) :=
          sin_lb_of_mem (a := 1.40) (b := 1.93) (by norm_num) (by linarith) hrs_hi
            (by linarith) (by norm_num)
            (by
              have hlo : (1.211 : ℝ) ≤ Real.pi - 1.93 := by linarith
              have hhi : Real.pi - 1.93 ≤ (1.212 : ℝ) := by linarith
              have hc : (Real.pi - 1.93) ^ 3 ≤ (1.212 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hhi 3
              linarith [show (0.90 : ℝ) ≤ 1.211 - (1.212 : ℝ) ^ 3 / 6 by norm_num])
            (by linarith) (by linarith)
        have hcos : Real.cos (r * s) ≤ (-0.12 : ℝ) := by
          have : Real.cos (r * s) = -Real.sin (r * s - Real.pi / 2) := by
            rw [Real.sin_sub_pi_div_two, neg_neg]
          rw [this]
          have h1' : (0.12 : ℝ) ≤ Real.sin (r * s - Real.pi / 2) := by
            have hs1 := Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith : -(Real.pi / 2) ≤ (0.125 : ℝ))
              (by linarith : r * s - Real.pi / 2 ≤ Real.pi / 2)
              (by linarith : (0.125 : ℝ) ≤ r * s - Real.pi / 2)
            have hs2 := sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 0.125)
            norm_num at hs2; linarith
          linarith
        have hnum : (3.2 : ℝ) ≤ t.re * Real.sin (r * s) - s * Real.cos (r * s) := by
          nlinarith only [h1, h3, hs_lo, hs_hi, hsin, hcos]
        rw [abs_of_nonneg (by linarith)]; nlinarith only [hz_lo, hnum]
      · push Not at h3
        by_cases h4 : t.re ≤ 4.5
        · have hs_lo : (3.96 : ℝ) ≤ s := by nlinarith only [hs_sq, hs_nn, h3, h4]
          have hs_hi : s ≤ (4.65 : ℝ) := by nlinarith only [hs_sq, hs_nn, h3, h4]
          have hrs_lo : (1.45 : ℝ) ≤ r * s := by nlinarith only [hr_lo, hs_lo]
          have hrs_hi : r * s ≤ (1.73 : ℝ) := by nlinarith only [hr_lo, hr_hi, hs_lo, hs_hi]
          have hz_lo : (3.98 : ℝ) ≤ Real.exp (r * t.re) := by
            calc (3.98 : ℝ) ≤ 2.71828 * 1.466 := by norm_num
              _ ≤ Real.exp 1 * Real.exp 0.39 := mul_le_mul exp_one_bounds.1.le
                  (by linarith [exp_lb 1.39 (by norm_num)]) (by norm_num) (Real.exp_pos _).le
              _ = Real.exp 1.39 := by rw [← Real.exp_add]; norm_num
              _ ≤ Real.exp (r * t.re) := Real.exp_le_exp.mpr (by nlinarith only [hr_lo, h3])
          have hsin : (0.94 : ℝ) ≤ Real.sin (r * s) :=
            sin_lb_of_mem (a := 1.45) (b := 1.73) (by norm_num) hrs_lo hrs_hi
              (by linarith) (by norm_num)
              (by
                have hlo : (1.411 : ℝ) ≤ Real.pi - 1.73 := by linarith
                have hhi : Real.pi - 1.73 ≤ (1.412 : ℝ) := by linarith
                have hc : (Real.pi - 1.73) ^ 3 ≤ (1.412 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hhi 3
                have hval : (0.94 : ℝ) ≤ 1.411 - (1.412 : ℝ) ^ 3 / 6 := by norm_num
                linarith)
              (by linarith) (by linarith)
          have hcos : Real.cos (r * s) ≤ (0.14 : ℝ) :=
            cos_ub_of_mem (a := 1.45) (by norm_num) hrs_lo (by linarith) (by norm_num)
          have hnum : (2.9 : ℝ) ≤ t.re * Real.sin (r * s) - s * Real.cos (r * s) := by
            nlinarith only [h3, h4, hs_lo, hs_hi, hsin, hcos]
          rw [abs_of_nonneg (by linarith)]; nlinarith only [hz_lo, hnum]
        · push Not at h4
          by_cases h5 : s ≤ 3.0
          · have htre_lo : (5.19 : ℝ) ≤ t.re := by nlinarith only [hs_sq, hs_nn, h4, h5]
            have hs_lo : (2.15 : ℝ) ≤ s := by nlinarith only [hs_sq, hs_nn, h2, h4]
            have hrs_lo : (0.789 : ℝ) ≤ r * s := by nlinarith only [hr_lo, hs_lo]
            have hrs_hi : r * s ≤ (1.11 : ℝ) := by nlinarith only [hr_lo, hr_hi, hs_nn, h5]
            have hz_lo : (6.2 : ℝ) ≤ Real.exp (r * t.re) := by
              calc (6.2 : ℝ) ≤ 2.71828 * 2.305 := by norm_num
                _ ≤ Real.exp 1 * Real.exp 0.90 := mul_le_mul exp_one_bounds.1.le
                    (by linarith [exp_lb 1.90 (by norm_num)]) (by norm_num) (Real.exp_pos _).le
                _ = Real.exp 1.90 := by rw [← Real.exp_add]; norm_num
                _ ≤ Real.exp (r * t.re) := Real.exp_le_exp.mpr (by nlinarith only [hr_lo, htre_lo])
            have hsin : (0.70 : ℝ) ≤ Real.sin (r * s) :=
              sin_lb_of_mem (a := 0.789) (b := 1.6) (by norm_num) hrs_lo (by linarith only [hrs_hi])
                (by linarith only [hpi_lo]) (by norm_num)
                (by
                  have hlo : (1.541 : ℝ) ≤ Real.pi - 1.6 := by linarith only [hpi_lo]
                  have hhi : Real.pi - 1.6 ≤ (1.542 : ℝ) := by linarith only [hpi_hi]
                  have hc : (Real.pi - 1.6) ^ 3 ≤ (1.542 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith only [hlo]) hhi 3
                  have hval : (0.70 : ℝ) ≤ 1.541 - (1.542 : ℝ) ^ 3 / 6 := by norm_num
                  linarith only [hlo, hc, hval])
                (by linarith only [hpi_lo]) (by linarith only [hpi_hi])
            have hcos : Real.cos (r * s) ≤ (0.71 : ℝ) :=
              cos_ub_of_mem (a := 0.789) (by norm_num) hrs_lo (by linarith only [hrs_hi, hpi_lo]) (by norm_num)
            have hnum : (1.50 : ℝ) ≤ t.re * Real.sin (r * s) - s * Real.cos (r * s) := by
              nlinarith only [htre_lo, hs_nn, h5, hsin, hcos]
            rw [abs_of_nonneg (by linarith only [hnum])]; nlinarith only [hz_lo, hnum]
          · push Not at h5
            have hs_hi : s ≤ (3.97 : ℝ) := by nlinarith only [hs_sq, hs_nn, h4, h5]
            have hrs_lo : (1.10 : ℝ) ≤ r * s := by nlinarith only [hr_lo, h5]
            have hrs_hi : r * s ≤ (1.47 : ℝ) := by nlinarith only [hr_lo, hr_hi, hs_nn, hs_hi]
            have hz_lo : (5.0 : ℝ) ≤ Real.exp (r * t.re) := by
              calc (5.0 : ℝ) ≤ 2.71828 * 1.861 := by norm_num
                _ ≤ Real.exp 1 * Real.exp 0.65 := mul_le_mul exp_one_bounds.1.le
                    (by linarith [exp_lb 1.65 (by norm_num)]) (by norm_num) (Real.exp_pos _).le
                _ = Real.exp 1.65 := by rw [← Real.exp_add]; norm_num
                _ ≤ Real.exp (r * t.re) := Real.exp_le_exp.mpr (by nlinarith only [hr_lo, h4])
            have hsin : (0.87 : ℝ) ≤ Real.sin (r * s) :=
              sin_lb_of_mem (a := 1.10) (b := 1.6) (by norm_num) hrs_lo (by linarith only [hrs_hi])
                (by linarith only [hpi_lo]) (by norm_num)
                (by
                  have hlo : (1.541 : ℝ) ≤ Real.pi - 1.6 := by linarith only [hpi_lo]
                  have hhi : Real.pi - 1.6 ≤ (1.542 : ℝ) := by linarith only [hpi_hi]
                  have hc : (Real.pi - 1.6) ^ 3 ≤ (1.542 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith only [hlo]) hhi 3
                  have hval : (0.87 : ℝ) ≤ 1.541 - (1.542 : ℝ) ^ 3 / 6 := by norm_num
                  linarith only [hlo, hc, hval])
                (by linarith only [hpi_lo]) (by linarith only [hpi_hi])
            have hcos : Real.cos (r * s) ≤ (0.46 : ℝ) :=
              cos_ub_of_mem (a := 1.10) (by norm_num) hrs_lo (by linarith only [hrs_hi, hpi_lo]) (by norm_num)
            have hnum : (2.0 : ℝ) ≤ t.re * Real.sin (r * s) - s * Real.cos (r * s) := by
              nlinarith only [h4, hs_nn, hs_hi, hsin, hcos]
            rw [abs_of_nonneg (by linarith only [hnum])]; nlinarith only [hz_lo, hnum]

private lemma part4 (n : ℕ) (_hn : 1 ≤ n) :
    |((negativeUnitPolynomial n).eval ((-(Real.exp (-1)) : ℝ) : ℂ)).re *
        Real.exp ((n : ℝ) + 1) -
      (2 * (1 + Real.exp 1) * ((n : ℝ) + 1) - (4 * Real.exp 1 - 2) / 3)| ≤
    50 * (Real.exp 1 / 6) ^ n := by
  set e := Real.exp 1
  set r := Real.exp (-1)
  have he_pos : 0 < e := Real.exp_pos 1
  have hr_eq : r = e⁻¹ := Real.exp_neg 1
  have hr_pos : 0 < r := Real.exp_pos (-1)
  have hre : r * e = 1 := by rw [hr_eq, inv_mul_cancel₀ he_pos.ne']
  set c₂ : ℝ := 2 * e * (1 + e)
  set c₁ : ℝ := (4 * e - 2) / 3
  -- Define `f t = exp(r t) - t`, divide twice by `(t - e)` via `dslope`.
  let f : ℂ → ℂ := fun t => Complex.exp ((r : ℂ) * t) - t
  have hf_diff : Differentiable ℂ f := fun t =>
    (Complex.differentiableAt_exp.comp t ((differentiableAt_const _).mul differentiableAt_id)).sub
      differentiableAt_id
  have hfe : f (e : ℂ) = 0 := by
    simp only [f]
    rw [show (r : ℂ) * (e : ℂ) = 1 by exact_mod_cast hre, ← Complex.ofReal_one, ← Complex.ofReal_exp]
    simp [e]
  have hf_deriv : ∀ t : ℂ, HasDerivAt f ((r : ℂ) * Complex.exp ((r : ℂ) * t) - 1) t := fun t => by
    have h1 : HasDerivAt (fun z : ℂ => Complex.exp ((r : ℂ) * z))
        (Complex.exp ((r : ℂ) * t) * ((r : ℂ) * 1)) t :=
      (Complex.hasDerivAt_exp _).comp t ((hasDerivAt_id t).const_mul (r : ℂ))
    exact (h1.sub (hasDerivAt_id t)).congr_deriv (by ring)
  let f1 : ℂ → ℂ := dslope f (e : ℂ)
  have hf1_diff : Differentiable ℂ f1 := differentiable_dslope_univ hf_diff (e : ℂ)
  have hf1e : f1 (e : ℂ) = 0 := by
    rw [show f1 = dslope f (e : ℂ) from rfl, dslope_self_eq_deriv, (hf_deriv (e : ℂ)).deriv,
      show (r : ℂ) * (e : ℂ) = 1 by exact_mod_cast hre, ← Complex.ofReal_one, ← Complex.ofReal_exp]
    change (r : ℂ) * (e : ℂ) - 1 = 0
    exact_mod_cast (by linarith : r * e - 1 = 0)
  let f2 : ℂ → ℂ := dslope f1 (e : ℂ)
  have hf2_diff : Differentiable ℂ f2 := differentiable_dslope_univ hf1_diff (e : ℂ)
  have hf_fac : ∀ t : ℂ, f t = (t - (e : ℂ)) ^ 2 * f2 t := fun t => by
    rw [eq_sub_mul_dslope hfe t, show dslope f (e : ℂ) t = f1 t from rfl,
      eq_sub_mul_dslope hf1e t, sq]; ring
  -- Compute `f2 e = 1 / (2e)` and `deriv f2 e = 1 / (6 e^2)` from Taylor expansion of `f`!
  have hf_taylor : ∀ t : ℂ, f t = (t - (e : ℂ)) ^ 2 *
      ((1 / (2 * (e : ℂ))) + (t - (e : ℂ)) / (6 * (e : ℂ) ^ 2) +
        (t - (e : ℂ)) ^ 2 * (∑' k : ℕ, (((r : ℂ) ^ (k + 4) * (e : ℂ)) / ((k + 4).factorial : ℂ)) *
          (t - (e : ℂ)) ^ k)) := by
    intro t
    set w := t - (e : ℂ)
    have ht_eq : (r : ℂ) * t = 1 + (r : ℂ) * w := by
      have : t = (e : ℂ) + w := by dsimp [w]; ring
      rw [this, mul_add, show (r : ℂ) * (e : ℂ) = 1 by exact_mod_cast hre]
    have h1 : f t = (e : ℂ) * (Complex.exp ((r : ℂ) * w) - 1 - (r : ℂ) * w) := by
      have hf_eq : f t = (e : ℂ) * Complex.exp ((r : ℂ) * w) - t := by
        simp only [f, ht_eq, Complex.exp_add, ← Complex.ofReal_one, ← Complex.ofReal_exp]; rfl
      have herw : (e : ℂ) * ((r : ℂ) * w) = w := by
        rw [← mul_assoc, show (e : ℂ) * (r : ℂ) = 1 by exact_mod_cast (by linarith : e * r = 1), one_mul]
      rw [hf_eq]; dsimp only [w] at herw ⊢; linear_combination herw
    rw [h1]
    have hsum := hasSum_complex_exp_div ((r : ℂ) * w)
    have hsplit := (hasSum_nat_add_iff' 4).mpr hsum
    have htail : Complex.exp ((r : ℂ) * w) -
        ∑ k ∈ Finset.range 4, ((r : ℂ) * w) ^ k / (k.factorial : ℂ) =
        ∑' k : ℕ, ((r : ℂ) * w) ^ (k + 4) / ((k + 4).factorial : ℂ) := hsplit.tsum_eq.symm
    have hsum4 : ∑ k ∈ Finset.range 4, ((r : ℂ) * w) ^ k / (k.factorial : ℂ) =
        1 + (r : ℂ) * w + ((r : ℂ) * w) ^ 2 / 2 + ((r : ℂ) * w) ^ 3 / 6 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    have he_sub : Complex.exp ((r : ℂ) * w) - 1 - (r : ℂ) * w =
        ((r : ℂ) * w) ^ 2 / 2 + ((r : ℂ) * w) ^ 3 / 6 +
          ∑' k : ℕ, ((r : ℂ) * w) ^ (k + 4) / ((k + 4).factorial : ℂ) := by
      rw [← htail, hsum4]; ring
    rw [he_sub, mul_add, mul_add, ← tsum_mul_left]
    have he_ne : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he_pos.ne'
    have hreC : (r : ℂ) = (e : ℂ)⁻¹ := by exact_mod_cast hr_eq
    have ht1 : (e : ℂ) * (((r : ℂ) * w) ^ 2 / 2) = w ^ 2 * (1 / (2 * (e : ℂ))) := by
      rw [hreC]; field_simp [he_ne]
    have ht2 : (e : ℂ) * (((r : ℂ) * w) ^ 3 / 6) = w ^ 2 * (w / (6 * (e : ℂ) ^ 2)) := by
      rw [hreC]; field_simp [he_ne]
    have ht3 : ∑' k : ℕ, (e : ℂ) * (((r : ℂ) * w) ^ (k + 4) / ((k + 4).factorial : ℂ)) =
        w ^ 2 * (w ^ 2 * ∑' k : ℕ, (((r : ℂ) ^ (k + 4) * (e : ℂ)) / ((k + 4).factorial : ℂ)) * w ^ k) := by
      rw [← mul_assoc, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [mul_pow, pow_add]; ring
    rw [ht1, ht2, ht3]; ring
  let tail : ℂ → ℂ := fun t =>
    ∑' k : ℕ, (((r : ℂ) ^ (k + 4) * (e : ℂ)) / ((k + 4).factorial : ℂ)) * (t - (e : ℂ)) ^ k
  have htail_bd : ∀ t : ℂ, ‖t - (e : ℂ)‖ ≤ 1 →
      Summable (fun k : ℕ => ‖(((r : ℂ) ^ (k + 4) * (e : ℂ)) / ((k + 4).factorial : ℂ)) * (t - (e : ℂ)) ^ k‖) ∧
      ‖tail t‖ ≤ e * r ^ 4 * Real.exp r := by
    intro t ht
    have hle : ∀ k : ℕ, ‖(((r : ℂ) ^ (k + 4) * (e : ℂ)) / ((k + 4).factorial : ℂ)) * (t - (e : ℂ)) ^ k‖ ≤
        (e * r ^ 4) * (r ^ k / (k.factorial : ℝ)) := fun k => by
      simp only [norm_mul, norm_div, norm_pow, Complex.norm_of_nonneg hr_pos.le,
        Complex.norm_of_nonneg he_pos.le, Complex.norm_natCast]
      have hfac : (k.factorial : ℝ) ≤ ((k + 4).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 4)
      have hpow_t : ‖t - (e : ℂ)‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) ht
      calc r ^ (k + 4) * e / ((k + 4).factorial : ℝ) * ‖t - (e : ℂ)‖ ^ k
          ≤ r ^ (k + 4) * e / ((k + 4).factorial : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hpow_t (by positivity)
        _ = r ^ (k + 4) * e / ((k + 4).factorial : ℝ) := mul_one _
        _ ≤ r ^ (k + 4) * e / (k.factorial : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
        _ = (e * r ^ 4) * (r ^ k / (k.factorial : ℝ)) := by rw [pow_add]; ring
    have hdom := (hasSum_real_exp_div r).summable.mul_left (e * r ^ 4)
    have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hdom
    refine ⟨hs, (norm_tsum_le_tsum_norm hs).trans ?_⟩
    calc ∑' k : ℕ, ‖(((r : ℂ) ^ (k + 4) * (e : ℂ)) / ((k + 4).factorial : ℂ)) * (t - (e : ℂ)) ^ k‖
        ≤ ∑' k : ℕ, (e * r ^ 4) * (r ^ k / (k.factorial : ℝ)) := hs.tsum_le_tsum hle hdom
      _ = e * r ^ 4 * Real.exp r := by rw [tsum_mul_left, (hasSum_real_exp_div r).tsum_eq]
  have hf2_eq_ne : ∀ t : ℂ, t ≠ (e : ℂ) →
      f2 t = 1 / (2 * (e : ℂ)) + (t - (e : ℂ)) / (6 * (e : ℂ) ^ 2) + (t - (e : ℂ)) ^ 2 * tail t := by
    intro t h
    have hsub : (t - (e : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr h)
    exact mul_left_cancel₀ hsub ((hf_fac t).symm.trans (hf_taylor t))
  have htend_tail : Tendsto (fun t : ℂ => (t - (e : ℂ)) ^ 2 * tail t) (𝓝[≠] (e : ℂ)) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (show Tendsto (fun t : ℂ => (e * r ^ 4 * Real.exp r) * ‖t - (e : ℂ)‖ ^ 2) (𝓝[≠] (e : ℂ)) (𝓝 0) by
        have hc : Continuous (fun t : ℂ => (e * r ^ 4 * Real.exp r) * ‖t - (e : ℂ)‖ ^ 2) := by fun_prop
        simpa using (hc.tendsto (e : ℂ)).mono_left nhdsWithin_le_nhds)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (e : ℂ) zero_lt_one)] with t ht
    have htn : ‖t - (e : ℂ)‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_eq_norm] using ht : ‖t - (e : ℂ)‖ < 1).le
    rw [norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (htail_bd t htn).2 (by positivity)
  have hf2e : f2 (e : ℂ) = 1 / (2 * (e : ℂ)) := by
    have h1 : Tendsto f2 (𝓝[≠] (e : ℂ)) (𝓝 (f2 (e : ℂ))) :=
      (hf2_diff (e : ℂ)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto f2 (𝓝[≠] (e : ℂ)) (𝓝 (1 / (2 * (e : ℂ)))) := by
      have hev : f2 =ᶠ[𝓝[≠] (e : ℂ)] fun t =>
          1 / (2 * (e : ℂ)) + (t - (e : ℂ)) / (6 * (e : ℂ) ^ 2) + (t - (e : ℂ)) ^ 2 * tail t := by
        filter_upwards [self_mem_nhdsWithin] with t ht using hf2_eq_ne t ht
      refine Tendsto.congr' hev.symm ?_
      have hc : Continuous (fun t : ℂ => 1 / (2 * (e : ℂ)) + (t - (e : ℂ)) / (6 * (e : ℂ) ^ 2)) := by fun_prop
      simpa using ((hc.tendsto (e : ℂ)).mono_left nhdsWithin_le_nhds).add htend_tail
    exact tendsto_nhds_unique h1 h2
  have hf2_deriv_e : HasDerivAt f2 (1 / (6 * (e : ℂ) ^ 2)) (e : ℂ) := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope_eq : slope f2 (e : ℂ) =ᶠ[𝓝[≠] (e : ℂ)]
        fun t => 1 / (6 * (e : ℂ) ^ 2) + (t - (e : ℂ)) * tail t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hne : t - (e : ℂ) ≠ 0 := sub_ne_zero.mpr ht
      rw [slope_def_field, hf2_eq_ne t ht, hf2e]
      field_simp [hne, Complex.ofReal_ne_zero.mpr he_pos.ne']
      ring
    refine Tendsto.congr' hslope_eq.symm ?_
    have htail1 : Tendsto (fun t : ℂ => (t - (e : ℂ)) * tail t) (𝓝[≠] (e : ℂ)) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (show Tendsto (fun t : ℂ => (e * r ^ 4 * Real.exp r) * ‖t - (e : ℂ)‖) (𝓝[≠] (e : ℂ)) (𝓝 0) by
          have hc : Continuous (fun t : ℂ => (e * r ^ 4 * Real.exp r) * ‖t - (e : ℂ)‖) := by fun_prop
          simpa using (hc.tendsto (e : ℂ)).mono_left nhdsWithin_le_nhds)
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (e : ℂ) zero_lt_one)] with t ht
      have htn : ‖t - (e : ℂ)‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_eq_norm] using ht : ‖t - (e : ℂ)‖ < 1).le
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (htail_bd t htn).2 (norm_nonneg _)
    simpa using tendsto_const_nhds.add htail1
  -- Form numerator `num t = (1 + t) - (c₂ + c₁ * (t - e)) * f2 t` and divide twice by `(t - e)`.
  let num : ℂ → ℂ := fun t => (1 + t) - ((c₂ : ℂ) + (c₁ : ℂ) * (t - (e : ℂ))) * f2 t
  have hnum_diff : Differentiable ℂ num := fun t =>
    ((differentiableAt_const _).add differentiableAt_id).sub
      (((differentiableAt_const _).add ((differentiableAt_const _).mul
        (differentiableAt_id.sub (differentiableAt_const _)))).mul (hf2_diff t))
  have hnume : num (e : ℂ) = 0 := by
    simp only [num, sub_self, mul_zero, add_zero, hf2e, c₂]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr he_pos.ne']; ring
  let num1 : ℂ → ℂ := dslope num (e : ℂ)
  have hnum1_diff : Differentiable ℂ num1 := differentiable_dslope_univ hnum_diff (e : ℂ)
  have hnum1e : num1 (e : ℂ) = 0 := by
    rw [show num1 = dslope num (e : ℂ) from rfl, dslope_self_eq_deriv]
    have hd : HasDerivAt num (1 - ((c₁ : ℂ) * f2 (e : ℂ) + ((c₂ : ℂ) + (c₁ : ℂ) * ((e : ℂ) - (e : ℂ))) * (1 / (6 * (e : ℂ) ^ 2)))) (e : ℂ) := by
      have h1 : HasDerivAt (fun t : ℂ => 1 + t) 1 (e : ℂ) :=
        ((hasDerivAt_const (e : ℂ) (1 : ℂ)).add (hasDerivAt_id (e : ℂ))).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℂ => (c₂ : ℂ) + (c₁ : ℂ) * (t - (e : ℂ))) (c₁ : ℂ) (e : ℂ) :=
        ((hasDerivAt_const (e : ℂ) (c₂ : ℂ)).add
          (((hasDerivAt_id (e : ℂ)).sub (hasDerivAt_const (e : ℂ) (e : ℂ))).const_mul (c₁ : ℂ))).congr_deriv (by ring)
      exact h1.sub (h2.mul hf2_deriv_e)
    rw [hd.deriv, sub_self, mul_zero, add_zero, hf2e]
    simp only [c₁, c₂]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr he_pos.ne']; ring
  let num2 : ℂ → ℂ := dslope num1 (e : ℂ)
  have hnum2_diff : Differentiable ℂ num2 := differentiable_dslope_univ hnum1_diff (e : ℂ)
  have hnum_fac : ∀ t : ℂ, num t = (t - (e : ℂ)) ^ 2 * num2 t := fun t => by
    rw [eq_sub_mul_dslope hnume t, show dslope num (e : ℂ) t = num1 t from rfl,
      eq_sub_mul_dslope hnum1e t, sq]; ring
  have hf2_ne : ∀ t ∈ Metric.closedBall (0 : ℂ) 6, f2 t ≠ 0 := fun t ht => by
    by_cases hte : t = (e : ℂ)
    · rw [hte, hf2e]; exact div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr he_pos.ne'))
    · intro h0
      have hft : f t = 0 := by rw [hf_fac t, h0, mul_zero]
      have hroot : Complex.exp ((r : ℂ) * t) = t := sub_eq_zero.mp hft
      have htn : ‖t‖ ≤ 6 := by simpa [Metric.mem_closedBall] using ht
      have hstrip : |t.im| < Real.pi / r := by
        have h1 : |t.im| ≤ 6 := le_trans (Complex.abs_im_le_norm t) htn
        have h2 : (6 : ℝ) < Real.pi / r := by
          rw [lt_div_iff₀ hr_pos]; linarith [Real.pi_gt_d4, exp_neg_one_lt]
        linarith
      have him0 : t.im = 0 := no_nonreal_root_strip hr_pos le_rfl hroot hstrip
      have hreal : Real.exp (t.re / e) = t.re := by
        have := congrArg Complex.re hroot
        have hteq : t = (t.re : ℂ) := Complex.ext rfl him0
        rw [hteq] at hroot
        rw [hr_eq] at hroot
        have : Complex.exp (((t.re / e : ℝ) : ℂ)) = (t.re : ℂ) := by
          convert hroot using 2; push_cast; ring
        exact_mod_cast this
      have hne_e : t.re ≠ e := fun he => hte (Complex.ext he him0)
      linarith [exp_sub_self_pos_of_ne_e hne_e]
  let F : ℂ → ℂ := fun t => num2 t / f2 t - Complex.exp ((r : ℂ) * t)
  have hF_diff : DifferentiableOn ℂ F (Metric.closedBall 0 6) := fun t ht =>
    (((hnum2_diff t).div (hf2_diff t) (hf2_ne t ht)).sub
      (Complex.differentiableAt_exp.comp t ((differentiableAt_const _).mul differentiableAt_id))).differentiableWithinAt
  have hF_eq : ∀ t : ℂ, t ≠ (e : ℂ) → f t ≠ 0 →
      F t = genFun ((-r : ℝ) : ℂ) t - (c₂ : ℂ) / (t - (e : ℂ)) ^ 2 - (c₁ : ℂ) / (t - (e : ℂ)) := by
    intro t hte hft
    have hsub : (t - (e : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hte)
    have hf2t : f2 t ≠ 0 := fun h0 => hft (by rw [hf_fac t, h0, mul_zero])
    dsimp [F, genFun]
    rw [show -((-r : ℝ) : ℂ) * t = (r : ℂ) * t by push_cast; ring,
      show Complex.exp ((r : ℂ) * t) - t = f t from rfl]
    have hnf : num2 t / f2 t = num t / f t := by
      rw [hnum_fac t, hf_fac t, mul_div_mul_left _ _ hsub]
    rw [hnf]; dsimp [num]
    rw [hf_fac t]
    field_simp [hsub, hf2t]
    ring
  have hM : ∀ t ∈ Metric.sphere (0 : ℂ) 6, ‖F t‖ ≤ 50 / e := by
    intro t ht
    have htn : ‖t‖ = 6 := by simpa [Metric.mem_sphere] using ht
    have hft_ge : (1.5 : ℝ) ≤ ‖f t‖ := norm_exp_div_e_sub_ge htn
    have hft_ne : f t ≠ 0 := norm_pos_iff.mp (by linarith)
    have hte_ge : (3.28 : ℝ) ≤ ‖t - (e : ℂ)‖ := by
      have := norm_sub_norm_le t (e : ℂ)
      rw [htn, Complex.norm_of_nonneg he_pos.le] at this
      linarith [exp_one_bounds.2]
    have hte_ne : t ≠ (e : ℂ) := fun h => by rw [h, sub_self, norm_zero] at hte_ge; linarith
    rw [hF_eq t hte_ne hft_ne, genFun,
      show -((-r : ℝ) : ℂ) * t = (r : ℂ) * t by push_cast; ring,
      show Complex.exp ((r : ℂ) * t) - t = f t from rfl]
    have h1 : ‖(1 + t) / f t‖ ≤ 7 / 1.5 := by
      rw [norm_div]
      refine div_le_div₀ (by norm_num) ?_ (by norm_num) hft_ge
      calc ‖1 + t‖ ≤ ‖(1 : ℂ)‖ + ‖t‖ := norm_add_le _ _
        _ = 7 := by simp [htn]; norm_num
    have h2 : ‖Complex.exp ((r : ℂ) * t)‖ ≤ 9.3 := by
      rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hre_le : t.re ≤ 6 := le_trans (Complex.re_le_norm t) htn.le
      calc Real.exp (r * t.re) ≤ Real.exp 2.22 := Real.exp_le_exp.mpr (by nlinarith [exp_neg_one_lt])
        _ = Real.exp 1 * Real.exp 1 * Real.exp 0.22 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
        _ ≤ 2.71829 * 2.71829 * 1.25 := by
            refine mul_le_mul (mul_le_mul exp_one_bounds.2.le exp_one_bounds.2.le (Real.exp_pos _).le (by norm_num))
              ?_ (Real.exp_pos _).le (by positivity)
            have := Real.exp_bound (by norm_num : |(0.22 : ℝ)| ≤ 1) (n := 4) (by norm_num)
            simp [Finset.sum_range_succ, Nat.factorial] at this
            norm_num at this ⊢
            linarith [(abs_le.mp this).2]
        _ ≤ 9.3 := by norm_num
    have h3 : ‖(c₂ : ℂ) / (t - (e : ℂ)) ^ 2‖ ≤ 2.0 := by
      rw [norm_div, norm_pow, Complex.norm_of_nonneg (by positivity : 0 ≤ c₂)]
      refine div_le_of_le_mul₀ (by positivity) (by norm_num) ?_
      have : c₂ ≤ 20.3 := by dsimp [c₂]; nlinarith [exp_one_bounds.2]
      nlinarith
    have h4 : ‖(c₁ : ℂ) / (t - (e : ℂ))‖ ≤ 1.0 := by
      rw [norm_div, Complex.norm_of_nonneg (by dsimp [c₁]; linarith [exp_one_bounds.1] : 0 ≤ c₁)]
      refine div_le_of_le_mul₀ (by linarith) (by norm_num) ?_
      dsimp [c₁]; linarith [exp_one_bounds.2]
    have htri : ‖(1 + t) / f t - Complex.exp ((r : ℂ) * t) - (c₂ : ℂ) / (t - (e : ℂ)) ^ 2 -
        (c₁ : ℂ) / (t - (e : ℂ))‖ ≤
        ‖(1 + t) / f t‖ + ‖Complex.exp ((r : ℂ) * t)‖ + ‖(c₂ : ℂ) / (t - (e : ℂ)) ^ 2‖ +
        ‖(c₁ : ℂ) / (t - (e : ℂ))‖ := by
      linarith [norm_sub_le ((1 + t) / f t - Complex.exp ((r : ℂ) * t) - (c₂ : ℂ) / (t - (e : ℂ)) ^ 2)
        ((c₁ : ℂ) / (t - (e : ℂ))),
        norm_sub_le ((1 + t) / f t - Complex.exp ((r : ℂ) * t)) ((c₂ : ℂ) / (t - (e : ℂ)) ^ 2),
        norm_sub_le ((1 + t) / f t) (Complex.exp ((r : ℂ) * t))]
    have h50 : (7 / 1.5 : ℝ) + 9.3 + 2.0 + 1.0 ≤ 50 / e := by
      rw [le_div_iff₀ he_pos]; linarith [exp_one_bounds.2]
    linarith
  let b : ℕ → ℂ := fun k =>
    ((negUnitValR k (-r) - (2 * (1 + e) * ((k : ℝ) + 1) - c₁) / e ^ (k + 1) : ℝ) : ℂ)
  have hδ_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hdom_half : ∀ r' : ℝ, 0 ≤ r' → r' < 1 / 2 → r' * Real.exp (r * r') < 1 := fun r' hr' hlt => by
    have : Real.exp (r * r') ≤ Real.exp 0.5 := Real.exp_le_exp.mpr (by nlinarith [exp_neg_one_lt])
    nlinarith [exp_half_lt]
  have hb_sum : ∀ r' : ℝ, 0 ≤ r' → r' < 1 / 2 → Summable (fun k : ℕ => ‖b k‖ * r' ^ k) := by
    intro r' hr' hlt
    have h1 := summable_norm_negUnit_small hr_pos hr' (hdom_half r' hr' hlt)
    have h2 : Summable (fun k : ℕ => (c₂ * ((k : ℝ) + 1) / e ^ (k + 2)) * r' ^ k) := by
      have hs := (hasSum_inv_sub_sq (c₂ := c₂) he_pos (t := (r' : ℂ))
        (by rw [Complex.norm_of_nonneg hr']; linarith [exp_one_bounds.1])).summable
      exact (Complex.reCLM.summable hs).congr fun k => by
        simp [← Complex.ofReal_pow]
    have h3 : Summable (fun k : ℕ => (c₁ / e ^ (k + 1)) * r' ^ k) := by
      have hs := (hasSum_neg_inv_sub (c₀ := -c₁) he_pos (t := (r' : ℂ))
        (by rw [Complex.norm_of_nonneg hr']; linarith [exp_one_bounds.1])).summable
      exact (Complex.reCLM.summable hs).congr fun k => by
        simp [← Complex.ofReal_pow]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) ((h1.add h2).add h3)
    have heq_c : (2 * (1 + e) * ((k : ℝ) + 1) - c₁) / e ^ (k + 1) =
        c₂ * ((k : ℝ) + 1) / e ^ (k + 2) - c₁ / e ^ (k + 1) := by
      dsimp [c₂]; rw [pow_succ e (k + 1)]; field_simp [he_pos.ne']
    rw [Complex.norm_real, Real.norm_eq_abs, heq_c]
    have hab : |negUnitValR k (-r) - (c₂ * ((k : ℝ) + 1) / e ^ (k + 2) - c₁ / e ^ (k + 1))| ≤
        |negUnitValR k (-r)| + c₂ * ((k : ℝ) + 1) / e ^ (k + 2) + c₁ / e ^ (k + 1) := by
      have hc1_nn : 0 ≤ c₁ := by dsimp [c₁]; linarith [exp_one_bounds.1]
      have hc2_nn : 0 ≤ c₂ := by dsimp [c₂]; positivity
      have := abs_sub (negUnitValR k (-r)) (c₂ * ((k : ℝ) + 1) / e ^ (k + 2) - c₁ / e ^ (k + 1))
      have := abs_sub (c₂ * ((k : ℝ) + 1) / e ^ (k + 2)) (c₁ / e ^ (k + 1))
      rw [abs_of_nonneg (by positivity : 0 ≤ c₂ * ((k : ℝ) + 1) / e ^ (k + 2)),
        abs_of_nonneg (by positivity : 0 ≤ c₁ / e ^ (k + 1))] at this
      linarith
    have hmul := mul_le_mul_of_nonneg_right hab (pow_nonneg hr' k)
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hb_eq : ∀ t : ℂ, ‖t‖ < 1 / 2 → HasSum (fun k : ℕ => b k * t ^ k) (F t) := by
    intro t ht
    have hte_lt : ‖t‖ < e := by linarith [exp_one_bounds.1]
    have hte_ne : t ≠ (e : ℂ) := fun h => by rw [h, Complex.norm_of_nonneg he_pos.le] at hte_lt; linarith
    have hft_ne : f t ≠ 0 := by
      intro h0
      have hroot : Complex.exp ((r : ℂ) * t) = t := sub_eq_zero.mp h0
      have h1' : ‖t‖ = Real.exp (r * t.re) := by
        conv_lhs => rw [← hroot]
        simp [Complex.norm_exp, Complex.mul_re]
      have hre_ge : (-1 / 2 : ℝ) ≤ t.re := by linarith [(abs_le.mp (le_trans (Complex.abs_re_le_norm t) ht.le)).1]
      have : (0.5 : ℝ) < Real.exp (r * t.re) := by
        have := Real.add_one_le_exp (r * t.re)
        nlinarith [exp_neg_one_lt]
      linarith
    rw [hF_eq t hte_ne hft_ne]
    have hG := hasSum_real_of_dom hr_pos (hdom_half ‖t‖ (norm_nonneg t) ht)
    have h2 := hasSum_inv_sub_sq (c₂ := c₂) he_pos hte_lt
    have h3 := hasSum_neg_inv_sub (c₀ := c₁) he_pos hte_lt
    have htot' := (hG.sub h2).sub h3
    refine htot'.congr_fun fun k => ?_
    dsimp [b, c₂]; push_cast; rw [pow_succ (e : ℂ) (k + 1)]
    field_simp [Complex.ofReal_ne_zero.mpr he_pos.ne']
    ring
  have hbd := norm_series_coeff_le (by norm_num : (0 : ℝ) < 6) hδ_pos (by norm_num) hF_diff hM hb_sum hb_eq n
  rw [Complex.norm_real, Real.norm_eq_abs] at hbd
  rw [eval_negativeUnitPolynomial_ofReal, Complex.ofReal_re,
    show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; rfl,
    show Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp (((n + 1 : ℕ) : ℝ) * 1) by simp,
    Real.exp_nat_mul, show Real.exp 1 = e from rfl]
  have hmul := mul_le_mul_of_nonneg_right hbd (by positivity : 0 ≤ e ^ (n + 1))
  have hleft : |negUnitValR n (-r) - (2 * (1 + e) * ((n : ℝ) + 1) - c₁) / e ^ (n + 1)| * e ^ (n + 1) =
      |negUnitValR n (-r) * e ^ (n + 1) - (2 * (1 + e) * ((n : ℝ) + 1) - c₁)| := by
    calc |negUnitValR n (-r) - (2 * (1 + e) * ((n : ℝ) + 1) - c₁) / e ^ (n + 1)| * e ^ (n + 1)
        = |negUnitValR n (-r) - (2 * (1 + e) * ((n : ℝ) + 1) - c₁) / e ^ (n + 1)| * |e ^ (n + 1)| := by
            rw [abs_of_pos (pow_pos he_pos (n + 1))]
      _ = |(negUnitValR n (-r) - (2 * (1 + e) * ((n : ℝ) + 1) - c₁) / e ^ (n + 1)) * e ^ (n + 1)| :=
            (abs_mul _ _).symm
      _ = |negUnitValR n (-r) * e ^ (n + 1) - (2 * (1 + e) * ((n : ℝ) + 1) - c₁)| := by
            rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ he_pos.ne')]
  have hright : 50 / e / (6 : ℝ) ^ n * e ^ (n + 1) = 50 * (e / 6) ^ n := by
    rw [pow_succ, div_pow]; field_simp [he_pos.ne']
  rw [hleft, hright] at hmul
  push_cast
  exact hmul

private lemma pos_at_inv_e (n : ℕ) (hn : 1 ≤ n) : 0 < negUnitValR n (-Real.exp (-1)) := by
  by_cases h4 : n ≤ 4
  · exact negUnitValR_small_n hn h4 (Real.exp_pos _).le exp_neg_one_lt.le
  · push Not at h4
    have hbd := part4 n hn
    rw [eval_negativeUnitPolynomial_ofReal, Complex.ofReal_re] at hbd
    set e := Real.exp 1
    have hlow := (abs_le.mp hbd).1
    have herr : (50 : ℝ) * (e / 6) ^ n ≤ 1.6 := by
      have hrat : e / 6 ≤ 1 / 2 := by linarith [exp_one_bounds.2]
      calc 50 * (e / 6) ^ n ≤ 50 * (1 / 2) ^ n := by gcongr
        _ ≤ 50 * (1 / 2) ^ 5 := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
        _ ≤ 1.6 := by norm_num
    have hmain : (30 : ℝ) < 2 * (1 + e) * ((n : ℝ) + 1) - (4 * e - 2) / 3 := by
      have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 5 ≤ n)
      nlinarith [exp_one_bounds.1, exp_one_bounds.2]
    have hpos_prod : 0 < negUnitValR n (-Real.exp (-1)) * Real.exp ((n : ℝ) + 1) := by linarith
    exact pos_of_mul_pos_left hpos_prod (Real.exp_pos _).le

/-! ### Section 6: Positivity for `0 ≤ r < 1/e` and assembly (`part3`) -/

private lemma exists_roots_lt_inv_e {r : ℝ} (hr0 : 0 < r) (hr1 : r < Real.exp (-1)) :
    ∃ t₀ t₁ : ℝ, 1 < t₀ ∧ t₀ < Real.exp 1 ∧ Real.exp 1 < t₁ ∧
      Real.exp (r * t₀) = t₀ ∧ Real.exp (r * t₁) = t₁ ∧
      (∀ x : ℝ, Real.exp (r * x) = x → x = t₀ ∨ x = t₁) := by
  let g : ℝ → ℝ := fun x => Real.exp (r * x) - x
  have hg_cont : Continuous g := by fun_prop
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (r * Real.exp (r * x) - 1) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (r * x)) (Real.exp (r * x) * (r * 1)) x :=
      (Real.hasDerivAt_exp _).comp x ((hasDerivAt_id x).const_mul r)
    exact (h1.sub (hasDerivAt_id x)).congr_deriv (by ring)
  have hge_1 : 0 < g 1 := by dsimp [g]; linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < r * 1)]
  have hge_e : g (Real.exp 1) < 0 := by
    dsimp [g]
    have : r * Real.exp 1 < 1 := by
      have := mul_lt_mul_of_pos_right hr1 (Real.exp_pos 1)
      rwa [← Real.exp_add, show (-1 : ℝ) + 1 = 0 by ring, Real.exp_zero] at this
    linarith [Real.exp_lt_exp.mpr this]
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc' (by linarith [exp_one_bounds.1] : (1 : ℝ) ≤ Real.exp 1) hg_cont.continuousOn
    ⟨hge_e.le, hge_1.le⟩
  have ht₀_gt1 : 1 < t₀ := lt_of_le_of_ne ht₀_mem.1 (by intro h; rw [← h] at ht₀_eq; linarith)
  have ht₀_lte : t₀ < Real.exp 1 := lt_of_le_of_ne ht₀_mem.2 (by intro h; rw [h] at ht₀_eq; linarith)
  have hge_big : 0 < g (4 / r ^ 2 + 1) := by
    dsimp [g]
    have harg : 0 ≤ r * (4 / r ^ 2 + 1) := by positivity
    have hlb : 1 + r * (4 / r ^ 2 + 1) + (r * (4 / r ^ 2 + 1)) ^ 2 / 2 ≤ Real.exp (r * (4 / r ^ 2 + 1)) := by
      have := Real.sum_le_exp_of_nonneg harg 3
      simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
    have : 2 < r ^ 2 * (4 / r ^ 2 + 1) := by field_simp [hr0.ne']; nlinarith
    nlinarith
  have he_lt_big : Real.exp 1 < 4 / r ^ 2 + 1 := by
    have : r < 1 := by linarith [exp_neg_one_lt]
    have : 4 < 4 / r ^ 2 := by rw [lt_div_iff₀ (sq_pos_of_pos hr0)]; nlinarith
    linarith [exp_one_bounds.2]
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc he_lt_big.le hg_cont.continuousOn
    ⟨hge_e.le, hge_big.le⟩
  have ht₁_gte : Real.exp 1 < t₁ := lt_of_le_of_ne ht₁_mem.1 (by intro h; rw [← h] at ht₁_eq; linarith)
  -- Check uniqueness via strict convexity of `g` (`g''(x) = r² e^{rx} > 0`)!
  have hg_sconv : StrictConvexOn ℝ Set.univ g := by
    refine strictConvexOn_of_deriv2_pos convex_univ hg_cont.continuousOn fun x _ => ?_
    have hd1 : deriv g = fun y => r * Real.exp (r * y) - 1 := funext fun y => (hg_deriv y).deriv
    rw [show deriv^[2] g x = deriv (deriv g) x from rfl, hd1]
    have hd2 : HasDerivAt (fun y : ℝ => r * Real.exp (r * y) - 1) (r * (r * Real.exp (r * x))) x := by
      have h1 : HasDerivAt (fun y : ℝ => Real.exp (r * y)) (Real.exp (r * x) * (r * 1)) x :=
        (Real.hasDerivAt_exp _).comp x ((hasDerivAt_id x).const_mul r)
      exact ((h1.const_mul r).sub (hasDerivAt_const x (1 : ℝ))).congr_deriv (by ring)
    rw [hd2.deriv]; positivity
  refine ⟨t₀, t₁, ht₀_gt1, ht₀_lte, ht₁_gte, sub_eq_zero.mp ht₀_eq, sub_eq_zero.mp ht₁_eq, ?_⟩
  intro x hx
  have hgx : g x = 0 := sub_eq_zero.mpr hx
  by_contra hne; push Not at hne
  have hlt1 : x ≠ t₀ := hne.1
  have hlt2 : x ≠ t₁ := hne.2
  have hmid_neg : ∀ a b c : ℝ, a < b → b < c → g a = 0 → g b = 0 → g c = 0 → False := by
    intro a b c hab hbc ha hb hc
    let α : ℝ := (c - b) / (c - a)
    let β : ℝ := (b - a) / (c - a)
    have hα : 0 < α := div_pos (by linarith) (by linarith)
    have hβ : 0 < β := div_pos (by linarith) (by linarith)
    have hsum1 : α + β = 1 := by dsimp [α, β]; field_simp [(by linarith : c - a ≠ 0)]; ring
    have hcomb : α * a + β * c = b := by dsimp [α, β]; field_simp [(by linarith : c - a ≠ 0)]; ring
    have hconv := hg_sconv.2 (Set.mem_univ a) (Set.mem_univ c) (by linarith) hα hβ hsum1
    simp only [smul_eq_mul, hcomb, ha, hb, hc, mul_zero, add_zero] at hconv
    linarith
  rcases lt_or_gt_of_ne hlt1 with h1 | h1
  · exact hmid_neg x t₀ t₁ h1 (lt_trans ht₀_lte ht₁_gte) hgx ht₀_eq ht₁_eq
  · rcases lt_or_gt_of_ne hlt2 with h2 | h2
    · exact hmid_neg t₀ x t₁ h1 h2 ht₀_eq hgx ht₁_eq
    · exact hmid_neg t₀ t₁ x (lt_trans ht₀_lte ht₁_gte) h2 ht₀_eq ht₁_eq hgx

private lemma exp_lb_sq {x : ℝ} (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have := Real.sum_le_exp_of_nonneg hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at this
  linarith

private lemma exp_ub_07 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 12 := by
  have := Real.exp_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx0]) (n := 4) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at this
  have h1 := (abs_le.mp this).2
  have hrem : |x| ^ 4 * ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * 4)) ≤ x ^ 4 / 12 := by
    rw [abs_of_nonneg hx0]; norm_num; linarith [pow_nonneg hx0 4]
  linarith

private lemma pos_le_28 {r : ℝ} (hr0 : 0 < r) (hr28 : r ≤ 0.28) (n : ℕ) (hn : 1 ≤ n) :
    0 < negUnitValR n (-r) := by
  by_cases h4 : n ≤ 4
  · exact negUnitValR_small_n hn h4 hr0.le (by linarith)
  · push Not at h4
    have hr1 : r < Real.exp (-1) := by linarith [exp_neg_one_gt]
    obtain ⟨t₀, t₁, ht₀_gt1, ht₀_lte, ht₁_gte, ht₀_eq, ht₁_eq, huniq_r⟩ :=
      exists_roots_lt_inv_e hr0 hr1
    -- Since `exp(r * 6) ≤ exp(1.68) < 5.41 < 6`, we have `t₀ < 1.55` and `t₁ > 6`!
    have hexp_168 : Real.exp (r * 6) < (5.41 : ℝ) := by
      calc Real.exp (r * 6) ≤ Real.exp 1.68 := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp 1 * Real.exp 0.68 := by rw [← Real.exp_add]; norm_num
        _ ≤ 2.71829 * 1.99 := mul_le_mul exp_one_bounds.2.le
            (by linarith [exp_ub_07 (x := 0.68) (by norm_num) (by norm_num)])
            (Real.exp_pos _).le (by norm_num)
        _ < 5.41 := by norm_num
    have hrt₀_lt : r * t₀ < 1 := by
      have : r * Real.exp 1 < 1 := by
        have := mul_lt_mul_of_pos_right hr1 (Real.exp_pos 1)
        rwa [← Real.exp_add, show (-1 : ℝ) + 1 = 0 by ring, Real.exp_zero] at this
      nlinarith
    have ht₀_lt_155 : t₀ < (1.55 : ℝ) := by
      have hexp_155 : Real.exp (0.28 * 1.55) < (1.55 : ℝ) := by
        have := exp_ub_07 (x := 0.434) (by norm_num) (by norm_num)
        norm_num at this ⊢; linarith
      have h1 : Real.exp (r * 1.55) - 1.55 < 0 := by
        have := Real.exp_le_exp.mpr (show r * 1.55 ≤ 0.28 * 1.55 by linarith); linarith
      have hg0 : Real.exp (r * t₀) - t₀ = 0 := sub_eq_zero.mpr ht₀_eq
      have hg1 : 0 < Real.exp (r * 1) - 1 := by linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < r * 1)]
      by_contra hge; push Not at hge
      obtain ⟨t', ht'_mem, ht'_eq⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 1.55)
        (by fun_prop : Continuous (fun x => Real.exp (r * x) - x)).continuousOn ⟨h1.le, hg1.le⟩
      have heq_t : t' = t₀ := by
        rcases huniq_r t' (sub_eq_zero.mp ht'_eq) with h | h
        · exact h
        · linarith [ht'_mem.2, ht₁_gte, exp_one_bounds.1]
      rw [heq_t] at ht'_mem
      have : t₀ ≠ 1.55 := fun he => by rw [he] at hg0; linarith
      exact this (le_antisymm ht'_mem.2 hge)
    have ht₁_gt6 : (6 : ℝ) < t₁ := by
      have hg_sconv : StrictConvexOn ℝ Set.univ (fun x => Real.exp (r * x) - x) :=
        strictConvexOn_of_deriv2_pos convex_univ (by fun_prop) fun x _ => by
          have hd1 : deriv (fun x : ℝ => Real.exp (r * x) - x) = fun y => r * Real.exp (r * y) - 1 :=
            funext fun y =>
              ((((Real.hasDerivAt_exp _).comp y ((hasDerivAt_id y).const_mul r)).sub (hasDerivAt_id y)).congr_deriv
                (by dsimp only [id_eq]; ring)).deriv
          rw [show deriv^[2] (fun x : ℝ => Real.exp (r * x) - x) x = deriv (deriv _) x from rfl, hd1]
          have hd2 : HasDerivAt (fun y : ℝ => r * Real.exp (r * y) - 1) (r * (r * Real.exp (r * x))) x :=
            (((((Real.hasDerivAt_exp _).comp x ((hasDerivAt_id x).const_mul r)).const_mul r).sub
              (hasDerivAt_const x (1 : ℝ)))).congr_deriv (by dsimp only [id_eq]; ring)
          rw [hd2.deriv]; positivity
      by_contra hle; push Not at hle
      have hα : 0 < (6 - t₁) / (6 - t₀) := div_pos (by linarith [lt_of_le_of_ne hle (fun h => by rw [h] at ht₁_eq; linarith)]) (by linarith)
      have hβ : 0 < (t₁ - t₀) / (6 - t₀) := div_pos (by linarith) (by linarith)
      have hsum1 : (6 - t₁) / (6 - t₀) + (t₁ - t₀) / (6 - t₀) = 1 := by field_simp [(by linarith : 6 - t₀ ≠ 0)]; ring
      have hcomb : (6 - t₁) / (6 - t₀) * t₀ + (t₁ - t₀) / (6 - t₀) * 6 = t₁ := by field_simp [(by linarith : 6 - t₀ ≠ 0)]; ring
      have hc := hg_sconv.2 (Set.mem_univ t₀) (Set.mem_univ 6) (by linarith) hα hβ hsum1
      simp only [smul_eq_mul, hcomb, sub_eq_zero.mpr ht₀_eq, sub_eq_zero.mpr ht₁_eq, mul_zero, zero_add] at hc
      have : (t₁ - t₀) / (6 - t₀) * (Real.exp (r * 6) - 6) < 0 :=
        mul_neg_of_pos_of_neg hβ (by linarith)
      linarith
    -- Single-pole removal at `t₀` on `closedBall 0 6`.
    let f : ℂ → ℂ := fun t => Complex.exp ((r : ℂ) * t) - t
    have hf_diff : Differentiable ℂ f := fun t =>
      (Complex.differentiableAt_exp.comp t ((differentiableAt_const _).mul differentiableAt_id)).sub
        differentiableAt_id
    have hft₀ : f (t₀ : ℂ) = 0 := by
      simp only [f]; rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ht₀_eq, sub_self]
    let f1 : ℂ → ℂ := dslope f (t₀ : ℂ)
    have hf1_diff : Differentiable ℂ f1 := differentiable_dslope_univ hf_diff (t₀ : ℂ)
    have hf_fac : ∀ t : ℂ, f t = (t - (t₀ : ℂ)) * f1 t := fun t => eq_sub_mul_dslope hft₀ t
    have hf1t₀ : f1 (t₀ : ℂ) = ((r * t₀ - 1 : ℝ) : ℂ) := by
      rw [show f1 = dslope f (t₀ : ℂ) from rfl, dslope_self_eq_deriv]
      have hd : HasDerivAt f ((r : ℂ) * Complex.exp ((r : ℂ) * (t₀ : ℂ)) - 1) (t₀ : ℂ) :=
        (((Complex.hasDerivAt_exp _).comp (t₀ : ℂ) ((hasDerivAt_id _).const_mul (r : ℂ))).sub
          (hasDerivAt_id _)).congr_deriv (by dsimp only [id_eq]; ring)
      rw [hd.deriv, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ht₀_eq]; push_cast; rfl
    have hf1_ne : ∀ t ∈ Metric.closedBall (0 : ℂ) 6, f1 t ≠ 0 := fun t ht => by
      by_cases hte : t = (t₀ : ℂ)
      · rw [hte, hf1t₀, Complex.ofReal_ne_zero]; linarith
      · intro h0
        have hroot : Complex.exp ((r : ℂ) * t) = t :=
          sub_eq_zero.mp (by change f t = 0; rw [hf_fac t, h0, mul_zero])
        have htn : ‖t‖ ≤ 6 := by simpa [Metric.mem_closedBall] using ht
        have hstrip : |t.im| < Real.pi / r := by
          have : |t.im| ≤ 6 := le_trans (Complex.abs_im_le_norm t) htn
          have : (6 : ℝ) < Real.pi / r := by rw [lt_div_iff₀ hr0]; linarith [Real.pi_gt_d4]
          linarith
        have him0 := no_nonreal_root_strip hr0 hr1.le hroot hstrip
        have hreal : Real.exp (r * t.re) = t.re := by
          have ht' : t = (t.re : ℂ) := Complex.ext rfl him0
          rw [ht', ← Complex.ofReal_mul, ← Complex.ofReal_exp] at hroot
          exact_mod_cast hroot
        rcases huniq_r t.re hreal with h | h
        · exact hte (Complex.ext h him0)
        · have : t.re ≤ 6 := le_trans (Complex.re_le_norm t) htn; linarith
    set c₀ : ℝ := (1 + t₀) / (r * t₀ - 1)
    let num : ℂ → ℂ := fun t => (1 + t) - (c₀ : ℂ) * f1 t
    have hnum_diff : Differentiable ℂ num := fun t =>
      ((differentiableAt_const _).add differentiableAt_id).sub ((differentiableAt_const _).mul (hf1_diff t))
    have hnumt₀ : num (t₀ : ℂ) = 0 := by
      simp only [num, hf1t₀, c₀]; push_cast
      have hne : ((r : ℂ) * (t₀ : ℂ) - 1) ≠ 0 := by
        exact_mod_cast (by linarith [hrt₀_lt] : r * t₀ - 1 ≠ 0)
      rw [div_mul_cancel₀ _ hne, sub_self]
    let num1 : ℂ → ℂ := dslope num (t₀ : ℂ)
    have hnum1_diff : Differentiable ℂ num1 := differentiable_dslope_univ hnum_diff (t₀ : ℂ)
    let F : ℂ → ℂ := fun t => num1 t / f1 t - Complex.exp ((r : ℂ) * t)
    have hF_diff : DifferentiableOn ℂ F (Metric.closedBall 0 6) := fun t ht =>
      (((hnum1_diff t).div (hf1_diff t) (hf1_ne t ht)).sub
        (Complex.differentiableAt_exp.comp t ((differentiableAt_const _).mul differentiableAt_id))).differentiableWithinAt
    have hF_eq : ∀ t : ℂ, t ≠ (t₀ : ℂ) → f t ≠ 0 →
        F t = genFun ((-r : ℝ) : ℂ) t - (c₀ : ℂ) / (t - (t₀ : ℂ)) := fun t hte hft => by
      have hsub : t - (t₀ : ℂ) ≠ 0 := sub_ne_zero.mpr hte
      have hf1t : f1 t ≠ 0 := fun h0 => hft (by rw [hf_fac t, h0, mul_zero])
      dsimp [F, genFun]
      rw [show -((-r : ℝ) : ℂ) * t = (r : ℂ) * t by push_cast; ring,
        show Complex.exp ((r : ℂ) * t) - t = f t from rfl,
        show num1 t / f1 t = num t / f t by
          rw [eq_sub_mul_dslope hnumt₀ t, hf_fac t, show dslope num (t₀ : ℂ) t = num1 t from rfl,
            mul_div_mul_left _ _ hsub]]
      dsimp [num]; rw [hf_fac t]; field_simp [hsub, hf1t]; ring
    have hM : ∀ t ∈ Metric.sphere (0 : ℂ) 6, ‖F t‖ ≤ 20 := fun t ht => by
      have htn : ‖t‖ = 6 := by simpa [Metric.mem_sphere] using ht
      have hz_le : ‖Complex.exp ((r : ℂ) * t)‖ ≤ 5.41 := by
        rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have : r * t.re ≤ r * 6 := by nlinarith [le_trans (Complex.re_le_norm t) htn.le]
        exact le_trans (Real.exp_le_exp.mpr this) hexp_168.le
      have hft_ge : (0.59 : ℝ) ≤ ‖f t‖ := by
        have := norm_sub_norm_le t (Complex.exp ((r : ℂ) * t))
        rw [htn, norm_sub_rev] at this; linarith
      have hte_ge : (4.45 : ℝ) ≤ ‖t - (t₀ : ℂ)‖ := by
        have := norm_sub_norm_le t (t₀ : ℂ)
        rw [htn, Complex.norm_of_nonneg (by linarith)] at this; linarith
      rw [hF_eq t (fun h => by rw [h, sub_self, norm_zero] at hte_ge; linarith)
        (norm_pos_iff.mp (by linarith)), genFun,
        show -((-r : ℝ) : ℂ) * t = (r : ℂ) * t by push_cast; ring,
        show Complex.exp ((r : ℂ) * t) - t = f t from rfl]
      have h1 : ‖(1 + t) / f t‖ ≤ 7 / 0.59 := by
        rw [norm_div]; refine div_le_div₀ (by norm_num) ?_ (by norm_num) hft_ge
        calc ‖1 + t‖ ≤ ‖(1 : ℂ)‖ + ‖t‖ := norm_add_le _ _
          _ = 7 := by simp [htn]; norm_num
      have h3 : ‖(c₀ : ℂ) / (t - (t₀ : ℂ))‖ ≤ 4.6 / 4.45 := by
        rw [norm_div]; refine div_le_div₀ (by norm_num) ?_ (by norm_num) hte_ge
        rw [Complex.norm_real, Real.norm_eq_abs]
        have : c₀ = -((1 + t₀) / (1 - r * t₀)) := by
          dsimp [c₀]; rw [← neg_div, div_eq_div_iff (by linarith [hrt₀_lt]) (by linarith [hrt₀_lt])]; ring
        rw [this, abs_neg, abs_of_pos (div_pos (by linarith) (by linarith [hrt₀_lt]))]
        rw [div_le_iff₀ (by linarith [hrt₀_lt])]; nlinarith [ht₀_lt_155, hr28, hr0, ht₀_gt1]
      have htri := norm_sub_le ((1 + t) / f t - Complex.exp ((r : ℂ) * t)) ((c₀ : ℂ) / (t - (t₀ : ℂ)))
      have htri2 := norm_sub_le ((1 + t) / f t) (Complex.exp ((r : ℂ) * t))
      linarith
    let b : ℕ → ℂ := fun k => ((negUnitValR k (-r) + c₀ / t₀ ^ (k + 1) : ℝ) : ℂ)
    have hdom_half : ∀ r' : ℝ, 0 ≤ r' → r' < 1 / 2 → r' * Real.exp (r * r') < 1 := fun r' hr' hlt => by
      have : Real.exp (r * r') ≤ Real.exp 0.5 := Real.exp_le_exp.mpr (by nlinarith)
      nlinarith [exp_half_lt]
    have hb_sum : ∀ r' : ℝ, 0 ≤ r' → r' < 1 / 2 → Summable (fun k : ℕ => ‖b k‖ * r' ^ k) := fun r' hr' hlt => by
      have h1 := summable_norm_negUnit_small hr0 hr' (hdom_half r' hr' hlt)
      have h2 : Summable (fun k : ℕ => (|c₀| / t₀ ^ (k + 1)) * r' ^ k) := by
        have hs := (hasSum_neg_inv_sub (c₀ := |c₀|) (by linarith [ht₀_gt1] : 0 < t₀) (t := (r' : ℂ))
          (by rw [Complex.norm_of_nonneg hr']; linarith [ht₀_gt1, hlt])).summable
        exact (Complex.reCLM.summable hs).neg.congr fun k => by
          simp [← Complex.ofReal_pow]; ring
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (h1.add h2)
      rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
      have hab : |negUnitValR k (-r) + c₀ / t₀ ^ (k + 1)| ≤ |negUnitValR k (-r)| + |c₀| / t₀ ^ (k + 1) := by
        have := abs_add_le (negUnitValR k (-r)) (c₀ / t₀ ^ (k + 1))
        rwa [abs_div, abs_of_pos (pow_pos (by linarith : 0 < t₀) (k + 1))] at this
      linarith [mul_le_mul_of_nonneg_right hab (pow_nonneg hr' k)]
    have hb_eq : ∀ t : ℂ, ‖t‖ < 1 / 2 → HasSum (fun k : ℕ => b k * t ^ k) (F t) := fun t ht => by
      have hte_lt : ‖t‖ < t₀ := by linarith
      have hte_ne : t ≠ (t₀ : ℂ) := fun h => by rw [h, Complex.norm_of_nonneg (by linarith)] at hte_lt; linarith
      have hft_ne : f t ≠ 0 := fun h0 => by
        have h1' : ‖t‖ = Real.exp (r * t.re) := by
          conv_lhs => rw [← sub_eq_zero.mp h0]; simp [Complex.norm_exp, Complex.mul_re]
        have : (0.5 : ℝ) < Real.exp (r * t.re) := by
          nlinarith [Real.add_one_le_exp (r * t.re), (abs_le.mp (le_trans (Complex.abs_re_le_norm t) ht.le)).1]
        linarith
      rw [hF_eq t hte_ne hft_ne]
      refine ((hasSum_real_of_dom hr0 (hdom_half ‖t‖ (norm_nonneg t) ht)).sub
        (hasSum_neg_inv_sub (c₀ := c₀) (by linarith) hte_lt)).congr_fun fun k => ?_
      dsimp [b]; push_cast; ring
    have hbd := norm_series_coeff_le (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) hF_diff hM hb_sum hb_eq n
    rw [Complex.norm_real, Real.norm_eq_abs] at hbd
    have hmain : (2 : ℝ) / t₀ ^ (n + 1) ≤ -c₀ / t₀ ^ (n + 1) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : -c₀ = (1 + t₀) / (1 - r * t₀) := by
        dsimp [c₀]; rw [← neg_div, div_eq_div_iff (by linarith [hrt₀_lt]) (by linarith [hrt₀_lt])]; ring
      rw [this, le_div_iff₀ (by linarith [hrt₀_lt])]; nlinarith only [ht₀_gt1, hrt₀_lt, hr0]
    have hlow := (abs_le.mp hbd).1
    have h2n : 20 / (6 : ℝ) ^ n < 2 / t₀ ^ (n + 1) := by
      have h1 : 2 / (1.55 : ℝ) ^ (n + 1) ≤ 2 / t₀ ^ (n + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos (by linarith) (n + 1))
          (pow_le_pow_left₀ (by linarith) ht₀_lt_155.le _)
      have h2 : 20 / (6 : ℝ) ^ n < 2 / (1.55 : ℝ) ^ (n + 1) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity), pow_succ']
        have hpow : (6 / 1.55 : ℝ) ^ 5 ≤ (6 / 1.55 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
        have hnum : (20 : ℝ) * 1.55 < 2 * (6 / 1.55 : ℝ) ^ 5 := by norm_num
        have h3 : (20 : ℝ) * 1.55 < 2 * (6 / 1.55 : ℝ) ^ n := by linarith
        have hmul := mul_lt_mul_of_pos_right h3 (pow_pos (by norm_num : (0 : ℝ) < 1.55) n)
        rw [mul_assoc 2, show (6 / 1.55 : ℝ) ^ n * (1.55 : ℝ) ^ n = ((6 / 1.55 : ℝ) * 1.55) ^ n from (mul_pow _ _ _).symm,
          show (6 / 1.55 : ℝ) * 1.55 = 6 by norm_num] at hmul
        linarith
      linarith
    have hneg : -(c₀ / t₀ ^ (n + 1)) = -c₀ / t₀ ^ (n + 1) := by ring
    linarith

private lemma norm_exp_r_8_ge {r : ℝ} (hr_lo : 0.28 ≤ r) (hr_hi : r ≤ Real.exp (-1))
    {t : ℂ} (ht : ‖t‖ = 8) : (1.0 : ℝ) ≤ ‖Complex.exp ((r : ℂ) * t) - t‖ := by
  have hr_up : r < (0.37 : ℝ) := lt_of_le_of_lt hr_hi exp_neg_one_lt
  set z := Complex.exp ((r : ℂ) * t)
  have hzn : ‖z‖ = Real.exp (r * t.re) := by simp [z, Complex.norm_exp, Complex.mul_re]
  have hre_sq : t.re ^ 2 + t.im ^ 2 = 64 := by
    have := Complex.normSq_eq_norm_sq t; rw [Complex.normSq_apply, ht] at this; linarith
  by_cases h1 : t.re ≤ 5.2
  · have hz_le : ‖z‖ ≤ (6.94 : ℝ) := by
      rw [hzn]
      calc Real.exp (r * t.re) ≤ Real.exp 1.924 := Real.exp_le_exp.mpr (by nlinarith only [hr_lo, hr_up, h1])
        _ = Real.exp 1 * Real.exp 0.924 := by rw [← Real.exp_add]; norm_num
        _ ≤ 2.71829 * 2.55 := mul_le_mul exp_one_bounds.2.le
            (by linarith [exp_ub_07 (x := 0.924) (by norm_num) (by norm_num)])
            (Real.exp_pos _).le (by norm_num)
        _ ≤ 6.94 := by norm_num
    linarith [norm_sub_norm_le t z, norm_sub_rev t z]
  · push Not at h1
    by_cases h2 : 7.85 ≤ t.re
    · have hz_ge : (9.0 : ℝ) ≤ ‖z‖ := by
        rw [hzn]
        have hlb_c : 1 + 0.198 + (0.198 : ℝ) ^ 2 / 2 + (0.198 : ℝ) ^ 3 / 6 ≤ Real.exp 0.198 := by
          have := Real.sum_le_exp_of_nonneg (x := (0.198 : ℝ)) (by norm_num) 4
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
        calc (9.0 : ℝ) ≤ 2.71828 * 2.71828 * 1.2188 := by norm_num
          _ ≤ Real.exp 1 * Real.exp 1 * Real.exp 0.198 := mul_le_mul
              (mul_le_mul exp_one_bounds.1.le exp_one_bounds.1.le (by norm_num) (Real.exp_pos _).le)
              (by norm_num at hlb_c; linarith) (by norm_num) (by positivity)
          _ = Real.exp 2.198 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
          _ ≤ Real.exp (r * t.re) := Real.exp_le_exp.mpr (by nlinarith only [hr_lo, h2])
      linarith [norm_sub_norm_le z t]
    · push Not at h2
      set s := |t.im|
      have hs_nn : 0 ≤ s := abs_nonneg _
      have hs_sq : t.re ^ 2 + s ^ 2 = 64 := by simpa [s, sq_abs] using hre_sq
      have hcr := exp_cross_norm_le (r := r) (R := 8) (by norm_num) ht
      suffices hgoal : (8.0 : ℝ) ≤
          Real.exp (r * t.re) * |t.re * Real.sin (r * s) - s * Real.cos (r * s)| by linarith
      have hs_lo : (1.54 : ℝ) < s := by nlinarith only [hs_sq, hs_nn, h1, h2]
      have hs_hi : s < (6.08 : ℝ) := by nlinarith only [hs_sq, hs_nn, h1, h2]
      have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
      have hz_lo : (4.2 : ℝ) ≤ Real.exp (r * t.re) := by
        calc (4.2 : ℝ) ≤ 2.71828 * 1.551 := by norm_num
          _ ≤ Real.exp 1 * Real.exp 0.45 := mul_le_mul exp_one_bounds.1.le
              (by linarith [exp_lb_sq (x := 0.45) (by norm_num)]) (by norm_num) (Real.exp_pos _).le
          _ = Real.exp 1.45 := by rw [← Real.exp_add]; norm_num
          _ ≤ Real.exp (r * t.re) := Real.exp_le_exp.mpr (by nlinarith only [hr_lo, h1])
      have hrs_lo : (0.43 : ℝ) < r * s := by nlinarith only [hr_lo, hs_lo]
      have hrs_hi : r * s < (2.25 : ℝ) := by nlinarith only [hr_lo, hr_up, hs_lo, hs_hi]
      by_cases h3 : s ≤ 3.2
      · have htre_lo : (7.33 : ℝ) ≤ t.re := by nlinarith only [hs_sq, hs_nn, h1, h3]
        have hsin_lb : r * s - (r * s) ^ 3 / 6 ≤ Real.sin (r * s) := sin_ge_sub_cube (by linarith only [hrs_lo])
        have hz_lo2 : (7.7 : ℝ) ≤ Real.exp (r * t.re) := by
          calc (7.7 : ℝ) ≤ 2.71828 * 2.71828 * 1.05 := by norm_num
            _ ≤ Real.exp 1 * Real.exp 1 * Real.exp 0.05 := mul_le_mul
                (mul_le_mul exp_one_bounds.1.le exp_one_bounds.1.le (by norm_num) (Real.exp_pos _).le)
                (by linarith [Real.add_one_le_exp (0.05 : ℝ)]) (by norm_num) (by positivity)
            _ = Real.exp 2.05 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
            _ ≤ Real.exp (r * t.re) := Real.exp_le_exp.mpr (by nlinarith only [hr_lo, htre_lo])
        have hnum : (1.1 : ℝ) ≤ t.re * Real.sin (r * s) - s * Real.cos (r * s) := by
          by_cases hu : r * s ≤ 0.8
          · have hsq : (r * s) ^ 2 ≤ 0.64 := by nlinarith only [hrs_lo, hu]
            have hsp : 0.89 * (r * s) ≤ Real.sin (r * s) := by nlinarith only [hsin_lb, hsq, hrs_lo]
            have hc1 : Real.cos (r * s) ≤ 1 := Real.cos_le_one _
            have hcoef : (0.8 : ℝ) ≤ t.re * r * 0.89 - 1 := by nlinarith only [htre_lo, hr_lo]
            have h1' : t.re * (0.89 * (r * s)) - s * 1 ≤ t.re * Real.sin (r * s) - s * Real.cos (r * s) := by
              nlinarith only [htre_lo, hs_nn, hsp, hc1]
            have h2' : t.re * (0.89 * (r * s)) - s * 1 = s * (t.re * r * 0.89 - 1) := by ring
            nlinarith only [h1', h2', hs_lo, hcoef]
          · push Not at hu
            have hu_hi : r * s ≤ 1.19 := by nlinarith only [hr_up, h3, hs_nn]
            have hsq : (r * s) ^ 2 ≤ 1.42 := by nlinarith only [hu, hu_hi]
            have hsp : 0.76 * (r * s) ≤ Real.sin (r * s) := by nlinarith only [hsin_lb, hsq, hu]
            have hc1 : Real.cos (r * s) ≤ (0.71 : ℝ) :=
              cos_ub_of_mem (a := 0.8) (by norm_num) hu.le (by linarith only [hrs_hi, hpi_lo]) (by norm_num)
            have hcoef : (0.8 : ℝ) ≤ t.re * r * 0.76 - 0.71 := by nlinarith only [htre_lo, hr_lo]
            have h1' : t.re * (0.76 * (r * s)) - s * 0.71 ≤ t.re * Real.sin (r * s) - s * Real.cos (r * s) := by
              nlinarith only [htre_lo, hs_nn, hsp, hc1]
            have h2' : t.re * (0.76 * (r * s)) - s * 0.71 = s * (t.re * r * 0.76 - 0.71) := by ring
            nlinarith only [h1', h2', hs_lo, hcoef]
        rw [abs_of_nonneg (by linarith only [hnum])]; nlinarith only [hz_lo2, hnum]
      · push Not at h3
        by_cases h4 : s ≤ 4.8
        · have htre_lo : (6.39 : ℝ) ≤ t.re := by nlinarith only [hs_sq, h1, h4, hs_nn]
          have hrs_lo2 : (0.896 : ℝ) ≤ r * s := by nlinarith only [hr_lo, h3]
          have hrs_hi2 : r * s ≤ (1.78 : ℝ) := by nlinarith only [hr_up, h4, hs_nn]
          have hz_lo2 : (5.6 : ℝ) ≤ Real.exp (r * t.re) := by
            calc (5.6 : ℝ) ≤ 2.71828 * 2.084 := by norm_num
              _ ≤ Real.exp 1 * Real.exp 0.78 := mul_le_mul exp_one_bounds.1.le
                  (by linarith [exp_lb_sq (x := 0.78) (by norm_num)]) (by norm_num) (Real.exp_pos _).le
              _ = Real.exp 1.78 := by rw [← Real.exp_add]; norm_num
              _ ≤ Real.exp (r * t.re) := Real.exp_le_exp.mpr (by nlinarith only [hr_lo, htre_lo])
          have hsin : (0.77 : ℝ) ≤ Real.sin (r * s) :=
            sin_lb_of_mem (a := 0.896) (b := 1.78) (by norm_num) hrs_lo2 hrs_hi2
              (by linarith) (by norm_num)
              (by
                have hlo : (1.361 : ℝ) ≤ Real.pi - 1.78 := by linarith
                have hhi : Real.pi - 1.78 ≤ (1.362 : ℝ) := by linarith
                have hc : (Real.pi - 1.78) ^ 3 ≤ (1.362 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hhi 3
                have hval : (0.77 : ℝ) ≤ 1.361 - (1.362 : ℝ) ^ 3 / 6 := by norm_num
                linarith)
              (by linarith) (by linarith)
          have hcos : Real.cos (r * s) ≤ (0.63 : ℝ) :=
            cos_ub_of_mem (a := 0.896) (by norm_num) hrs_lo2 (by linarith) (by norm_num)
          have hnum : (1.85 : ℝ) ≤ t.re * Real.sin (r * s) - s * Real.cos (r * s) := by
            nlinarith only [htre_lo, h4, hs_nn, hsin, hcos]
          rw [abs_of_nonneg (by linarith only [hnum])]; nlinarith only [hz_lo2, hnum]
        · push Not at h4
          have hrs_lo2 : (1.344 : ℝ) ≤ r * s := by nlinarith only [hr_lo, h4]
          have hsin : (0.77 : ℝ) ≤ Real.sin (r * s) :=
            sin_lb_of_mem (a := 1.344) (b := 2.25) (by norm_num) hrs_lo2 hrs_hi.le
              (by linarith) (by norm_num)
              (by
                have hlo : (0.891 : ℝ) ≤ Real.pi - 2.25 := by linarith
                have hhi : Real.pi - 2.25 ≤ (0.892 : ℝ) := by linarith
                have hc : (Real.pi - 2.25) ^ 3 ≤ (0.892 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hhi 3
                have hval : (0.77 : ℝ) ≤ 0.891 - (0.892 : ℝ) ^ 3 / 6 := by norm_num
                linarith)
              (by linarith) (by linarith)
          have hcos : Real.cos (r * s) ≤ (0.24 : ℝ) :=
            cos_ub_of_mem (a := 1.344) (by norm_num) hrs_lo2 (by linarith) (by norm_num)
          have hnum : (2.5 : ℝ) ≤ t.re * Real.sin (r * s) - s * Real.cos (r * s) := by
            nlinarith only [h1, hs_hi, hs_nn, hsin, hcos]
          rw [abs_of_nonneg (by linarith only [hnum])]; nlinarith only [hz_lo, hnum]

private lemma pos_28_ab_bounds {r t₀ t₁ : ℝ} (hr28 : 0.28 < r) (hr1 : r < Real.exp (-1))
    (ht₀_gt1 : 1 < t₀) (ht₀_lte : t₀ < Real.exp 1) (ht₁_gte : Real.exp 1 < t₁)
    (ht₀_eq : Real.exp (r * t₀) = t₀) (ht₁_eq : Real.exp (r * t₁) = t₁) :
    let a : ℝ := 1 - r * t₀
    let b : ℝ := r * t₁ - 1
    let c₀ : ℝ := (1 + t₀) / (r * t₀ - 1)
    let c₁ : ℝ := (1 + t₁) / (r * t₁ - 1)
    0 < a ∧ a < 1 ∧ 0 < b ∧ a < 0.6 ∧ b < 0.95 ∧ t₁ < 6.97 ∧ a < b ∧ b < a / (1 - a) ∧
    c₀ = -(1 + t₀) / a ∧ c₁ = (1 + t₁) / b ∧ |c₀ + c₁| ≤ 10 ∧ |c₀ * t₁ + c₁ * t₀| ≤ 42 := by
  have hr0 : 0 < r := by linarith only [hr28]
  set a : ℝ := 1 - r * t₀
  set b : ℝ := r * t₁ - 1
  have hrt₀_eq : (1 - a) * Real.exp a = Real.exp 1 * r := by
    have h1 : Real.exp (r * t₀) = t₀ := ht₀_eq
    have := congrArg (r * ·) h1.symm
    rw [show r * t₀ = 1 - a by dsimp [a]; ring] at this
    have hexp : Real.exp (1 - a) = Real.exp 1 * (Real.exp a)⁻¹ := by rw [Real.exp_sub, div_eq_mul_inv]
    rw [hexp] at this
    have hmul := congrArg (· * Real.exp a) this
    rw [mul_assoc, mul_assoc, inv_mul_cancel₀ (Real.exp_pos a).ne', mul_one] at hmul
    linarith only [hmul]
  have hrt₁_eq : (1 + b) * Real.exp (-b) = Real.exp 1 * r := by
    have h1 : Real.exp (r * t₁) = t₁ := ht₁_eq
    have := congrArg (r * ·) h1.symm
    rw [show r * t₁ = 1 + b by dsimp [b]; ring] at this
    rw [Real.exp_add] at this
    have hmul := congrArg (· * Real.exp (-b)) this
    rw [mul_assoc, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
    linarith only [hmul]
  have ha_pos : 0 < a := by
    have : r * t₀ < 1 := by
      have : r * Real.exp 1 < 1 := by
        have := mul_lt_mul_of_pos_right hr1 (Real.exp_pos 1)
        rwa [← Real.exp_add, show (-1 : ℝ) + 1 = 0 by ring, Real.exp_zero] at this
      nlinarith only [this, hr0, ht₀_lte]
    linarith only [this]
  have ha_lt1 : a < 1 := by nlinarith only [hr0, ht₀_gt1]
  have hb_pos : 0 < b := by
    have : 1 < r * t₁ := by
      by_contra hle; push Not at hle
      have hpos_m : StrictMonoOn (fun s : ℝ => s * Real.exp (-s)) (Set.Icc 0 1) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 1) (by fun_prop) fun s hs => by
          rw [interior_Icc] at hs
          have hd : HasDerivAt (fun s : ℝ => s * Real.exp (-s)) ((1 - s) * Real.exp (-s)) s := by
            have h1' : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-s) * (-1)) s :=
              (Real.hasDerivAt_exp _).comp s (hasDerivAt_id s).neg
            exact ((hasDerivAt_id s).mul h1').congr_deriv (by dsimp only [id_eq]; ring)
          rw [hd.deriv]; exact mul_pos (by linarith only [hs.2]) (Real.exp_pos _)
      have heq_f : (r * t₁) * Real.exp (-(r * t₁)) = r := by
        rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']; rw [ht₁_eq]
      have h_eq : (r * t₁) * Real.exp (-(r * t₁)) = (r * t₀) * Real.exp (-(r * t₀)) := by
        rw [heq_f, Real.exp_neg]; field_simp [(Real.exp_pos _).ne']; rw [ht₀_eq]
      have hne : r * t₀ < r * t₁ := mul_lt_mul_of_pos_left (lt_trans ht₀_lte ht₁_gte) hr0
      have := hpos_m ⟨by nlinarith only [hr0, ht₀_gt1], by linarith only [ha_pos]⟩
        ⟨by nlinarith only [hr0, ht₁_gte, exp_one_bounds.1], hle⟩ hne
      linarith only [this, h_eq]
    linarith only [this]
  have hψ_anti : StrictAntiOn (fun s : ℝ => (1 + s) * Real.exp (-s)) (Set.Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) (by fun_prop) fun s hs => by
      rw [interior_Ici] at hs
      have hs0 : 0 < s := Set.mem_Ioi.mp hs
      have hd : HasDerivAt (fun s : ℝ => (1 + s) * Real.exp (-s)) (-s * Real.exp (-s)) s := by
        have h1' : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-s) * (-1)) s :=
          (Real.hasDerivAt_exp _).comp s (hasDerivAt_id s).neg
        exact (((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).mul h1').congr_deriv
          (by simp only [Pi.add_apply, id_eq]; ring)
      rw [hd.deriv]; exact mul_neg_of_neg_of_pos (by linarith only [hs0]) (Real.exp_pos _)
  have hϕ_anti : StrictAntiOn (fun s : ℝ => (1 - s) * Real.exp s) (Set.Icc 0 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 1) (by fun_prop) fun s hs => by
      rw [interior_Icc] at hs
      have hd : HasDerivAt (fun s : ℝ => (1 - s) * Real.exp s) (-s * Real.exp s) s :=
        (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul (Real.hasDerivAt_exp s)).congr_deriv
          (by simp only [Pi.sub_apply, id_eq]; ring)
      rw [hd.deriv]; exact mul_neg_of_neg_of_pos (by linarith only [hs.1]) (Real.exp_pos _)
  have ha_lt_06 : a < (0.6 : ℝ) := by
    by_contra hge; push Not at hge
    have hle : (1 - a) * Real.exp a ≤ (1 - 0.6) * Real.exp 0.6 := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [← heq]
      · exact (hϕ_anti ⟨by norm_num, by norm_num⟩ ⟨by linarith only [ha_pos], ha_lt1.le⟩ hlt).le
    have hub : (1 - 0.6) * Real.exp 0.6 < 0.28 * Real.exp 1 := by
      have := exp_ub_07 (x := 0.6) (by norm_num) (by norm_num)
      nlinarith only [this, exp_one_bounds.1]
    nlinarith only [hrt₀_eq, hle, hub, hr28, exp_one_bounds.1]
  have hb_lt_095 : b < (0.95 : ℝ) := by
    by_contra hge; push Not at hge
    have hle : (1 + b) * Real.exp (-b) ≤ (1 + 0.95) * Real.exp (-0.95) := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [← heq]
      · exact (hψ_anti (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr hb_pos.le) hlt).le
    have hub : (1 + 0.95) * Real.exp (-0.95) < 0.28 * Real.exp 1 := by
      rw [Real.exp_neg]
      have hsum5 : ∑ i ∈ Finset.range 6, (0.95 : ℝ) ^ i / (i.factorial : ℝ) > 2.58 := by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num
      have hlb : (2.58 : ℝ) < Real.exp 0.95 := by
        have := Real.sum_le_exp_of_nonneg (x := (0.95 : ℝ)) (by norm_num) 6
        linarith only [this, hsum5]
      have hdiv : (1 + 0.95) * (Real.exp 0.95)⁻¹ < 1.95 / 2.58 := by
        rw [show (1 + 0.95 : ℝ) * (Real.exp 0.95)⁻¹ = 1.95 / Real.exp 0.95 by ring]
        exact div_lt_div_of_pos_left (by norm_num) (by norm_num) hlb
      have hnum_cmp : (1.95 : ℝ) / 2.58 < 0.28 * 2.71828 := by norm_num
      linarith only [hdiv, hnum_cmp, exp_one_bounds.1]
    have hge_mul : 0.28 * Real.exp 1 < (1 + b) * Real.exp (-b) := by
      rw [hrt₁_eq]; nlinarith only [hr28, exp_one_bounds.1]
    linarith only [hle, hub, hge_mul]
  have ht₁_lt_697 : t₁ < (6.97 : ℝ) := by
    have : r * t₁ = 1 + b := by dsimp [b]; ring
    nlinarith only [this, hr28, hb_lt_095, ht₁_gte, exp_one_bounds.1]
  have ha_lt_b : a < b := by
    let f₁ : ℝ → ℝ := fun s => Real.log (1 - s) + s - (Real.log (1 + s) - s)
    have hd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f₁ (-2 * s ^ 2 / ((1 - s) * (1 + s))) s := fun s ⟨hs0, hs1⟩ => by
      have h1' : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-(1 - s)⁻¹) s := by
        have := (Real.hasDerivAt_log (by linarith only [hs1] : 1 - s ≠ 0)).comp s
          ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
        simpa [Function.comp_def] using this
      have h2' : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((1 + s)⁻¹) s := by
        have := (Real.hasDerivAt_log (by linarith only [hs0] : 1 + s ≠ 0)).comp s
          ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s))
        simpa [Function.comp_def] using this
      exact ((h1'.add (hasDerivAt_id s)).sub (h2'.sub (hasDerivAt_id s))).congr_deriv (by
        field_simp [(by linarith only [hs1] : 1 - s ≠ 0), (by linarith only [hs0] : 1 + s ≠ 0)]; ring)
    have hanti : StrictAntiOn f₁ (Set.Ico 0 1) :=
      strictAntiOn_of_deriv_neg (convex_Ico 0 1)
        (fun s hs => by
          refine ContinuousAt.continuousWithinAt ?_
          exact ((Real.continuousAt_log (by linarith only [hs.2] : 1 - s ≠ 0)).comp
            (continuousAt_const.sub continuousAt_id) |>.add continuousAt_id).sub
            ((Real.continuousAt_log (by linarith only [hs.1] : 1 + s ≠ 0)).comp
            (continuousAt_const.add continuousAt_id) |>.sub continuousAt_id))
        (fun s hs => by
          rw [interior_Ico] at hs
          rw [(hd s hs).deriv]
          exact div_neg_of_neg_of_pos (by nlinarith only [hs.1])
            (mul_pos (by linarith only [hs.2]) (by linarith only [hs.1])))
    have hneg : f₁ a < 0 := by
      simpa [f₁] using hanti ⟨le_rfl, zero_lt_one⟩ ⟨ha_pos.le, ha_lt1⟩ ha_pos
    have hexp := Real.exp_lt_exp.mpr (show Real.log (1 - a) + a < Real.log (1 + a) - a by
      dsimp [f₁] at hneg; linarith only [hneg])
    have hlhs : Real.exp (Real.log (1 - a) + a) = (1 - a) * Real.exp a := by
      rw [Real.exp_add, Real.exp_log (by linarith only [ha_lt1] : 0 < 1 - a)]
    have hrhs : Real.exp (Real.log (1 + a) - a) = (1 + a) * Real.exp (-a) := by
      rw [Real.exp_sub, Real.exp_log (by linarith only [ha_pos] : 0 < 1 + a), div_eq_mul_inv, ← Real.exp_neg]
    rw [hlhs, hrhs] at hexp
    have hlt_ψ : (1 + b) * Real.exp (-b) < (1 + a) * Real.exp (-a) := by linarith only [hexp, hrt₀_eq, hrt₁_eq]
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq] at hlt_ψ; exact lt_irrefl _ hlt_ψ
    · exact absurd (hψ_anti (Set.mem_Ici.mpr hb_pos.le) (Set.mem_Ici.mpr ha_pos.le) hlt) (not_lt.mpr hlt_ψ.le)
  have hb_lt_frac : b < a / (1 - a) := by
    let f₂ : ℝ → ℝ := fun s => 2 * Real.log (1 - s) + s + s / (1 - s)
    have hd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f₂ (s ^ 2 / (1 - s) ^ 2) s := fun s ⟨hs0, hs1⟩ => by
      have h1' : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-(1 - s)⁻¹) s := by
        have := (Real.hasDerivAt_log (by linarith only [hs1] : 1 - s ≠ 0)).comp s
          ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
        simpa [Function.comp_def] using this
      have h2' : HasDerivAt (fun s : ℝ => s / (1 - s)) (1 / (1 - s) ^ 2) s :=
        ((hasDerivAt_id s).div ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
          (by linarith only [hs1] : 1 - s ≠ 0)).congr_deriv (by
            simp only [Pi.sub_apply, id_eq]; field_simp [(by linarith only [hs1] : 1 - s ≠ 0)]; ring)
      exact (((h1'.const_mul 2).add (hasDerivAt_id s)).add h2').congr_deriv (by
        field_simp [(by linarith only [hs1] : 1 - s ≠ 0)]; ring)
    have hmono : StrictMonoOn f₂ (Set.Ico 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Ico 0 1)
        (fun s hs => by
          refine ContinuousAt.continuousWithinAt ?_
          exact (((continuousAt_const.mul ((Real.continuousAt_log (by linarith only [hs.2] : 1 - s ≠ 0)).comp
            (continuousAt_const.sub continuousAt_id)))).add continuousAt_id).add
            (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by linarith only [hs.2])))
        (fun s hs => by
          rw [interior_Ico] at hs
          rw [(hd s hs).deriv]
          exact div_pos (sq_pos_of_pos hs.1) (sq_pos_of_pos (by linarith only [hs.2])))
    have hpos : 0 < f₂ a := by
      simpa [f₂] using hmono ⟨le_rfl, zero_lt_one⟩ ⟨ha_pos.le, ha_lt1⟩ ha_pos
    set b₀ := a / (1 - a)
    have hb₀_pos : 0 < b₀ := div_pos ha_pos (by linarith only [ha_lt1])
    have h1b₀ : 1 + b₀ = (1 - a)⁻¹ := by dsimp [b₀]; field_simp [(by linarith only [ha_lt1] : 1 - a ≠ 0)]; ring
    have hineq : Real.log (1 + b₀) - b₀ < Real.log (1 - a) + a := by
      rw [h1b₀, Real.log_inv]; dsimp [f₂] at hpos; linarith only [hpos]
    have hexp := Real.exp_lt_exp.mpr hineq
    have hlhs : Real.exp (Real.log (1 + b₀) - b₀) = (1 + b₀) * Real.exp (-b₀) := by
      rw [Real.exp_sub, Real.exp_log (by linarith only [hb₀_pos] : 0 < 1 + b₀), div_eq_mul_inv, ← Real.exp_neg]
    have hrhs : Real.exp (Real.log (1 - a) + a) = (1 - a) * Real.exp a := by
      rw [Real.exp_add, Real.exp_log (by linarith only [ha_lt1] : 0 < 1 - a)]
    rw [hlhs, hrhs] at hexp
    have hlt_ψ : (1 + b₀) * Real.exp (-b₀) < (1 + b) * Real.exp (-b) := by linarith only [hexp, hrt₀_eq, hrt₁_eq]
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq] at hlt_ψ; exact lt_irrefl _ hlt_ψ
    · exact absurd (hψ_anti (Set.mem_Ici.mpr hb₀_pos.le) (Set.mem_Ici.mpr hb_pos.le) hlt) (not_lt.mpr hlt_ψ.le)
  have hdiff_bd : 0 < (b - a) / (a * b) ∧ (b - a) / (a * b) < 1 := by
    refine ⟨div_pos (by linarith only [ha_lt_b]) (mul_pos ha_pos hb_pos), ?_⟩
    rw [div_lt_one (mul_pos ha_pos hb_pos)]
    have h1 := (lt_div_iff₀ (by linarith only [ha_lt1] : 0 < 1 - a)).mp hb_lt_frac
    nlinarith only [h1]
  set c₀ : ℝ := (1 + t₀) / (r * t₀ - 1)
  set c₁ : ℝ := (1 + t₁) / (r * t₁ - 1)
  have hc₀_eq : c₀ = -(1 + t₀) / a := by
    dsimp [c₀]; rw [neg_div, ← div_neg, show -a = r * t₀ - 1 by dsimp [a]; ring]
  have hc₁_eq : c₁ = (1 + t₁) / b := rfl
  have hc_sum_bd : |c₀ + c₁| ≤ 10 := by
    have heq : c₀ + c₁ = ((2 - (b - a) / (a * b)) / r) - (b - a) / (a * b) := by
      rw [hc₀_eq, hc₁_eq,
        show t₀ = (1 - a) / r by dsimp [a]; field_simp [hr0.ne']; ring,
        show t₁ = (1 + b) / r by dsimp [b]; field_simp [hr0.ne']; ring]
      field_simp [ha_pos.ne', hb_pos.ne', hr0.ne']; ring
    rw [heq]
    have h1 : |((2 - (b - a) / (a * b)) / r)| ≤ 2 / 0.28 := by
      rw [abs_of_pos (div_pos (by linarith only [hdiff_bd.2]) hr0)]
      exact div_le_div₀ (by norm_num) (by linarith only [hdiff_bd.1]) (by norm_num) hr28.le
    have h2 : |(b - a) / (a * b)| ≤ 1 := by
      rw [abs_of_pos hdiff_bd.1]; linarith only [hdiff_bd.2]
    norm_num at h1
    linarith only [abs_sub ((2 - (b - a) / (a * b)) / r) ((b - a) / (a * b)), h1, h2]
  have hc_wt_bd : |c₀ * t₁ + c₁ * t₀| ≤ 42 := by
    have hba_le : b / a ≤ 2.5 := by
      rw [div_le_iff₀ ha_pos]
      have h1 : 1 / (1 - a) ≤ 2.5 := by rw [div_le_iff₀ (by linarith only [ha_lt1])]; linarith only [ha_lt_06]
      have h2 : a / (1 - a) ≤ 2.5 * a := by
        have := mul_le_mul_of_nonneg_right h1 ha_pos.le
        rwa [one_div, inv_mul_eq_div] at this
      linarith only [hb_lt_frac, h2]
    have heq : c₀ * t₁ + c₁ * t₀ =
        -((b - a) / (a * b)) / r - (b / a + a / b) / r -
          ((1 - a) * (1 + b) * ((b - a) / (a * b))) / r ^ 2 := by
      rw [hc₀_eq, hc₁_eq,
        show t₀ = (1 - a) / r by dsimp [a]; field_simp [hr0.ne']; ring,
        show t₁ = (1 + b) / r by dsimp [b]; field_simp [hr0.ne']; ring]
      field_simp [ha_pos.ne', hb_pos.ne', hr0.ne']; ring
    rw [heq]
    have hd1 : (b - a) / (a * b) ≤ 1 := hdiff_bd.2.le
    have h1 : |((b - a) / (a * b)) / r| ≤ 1 / 0.28 := by
      rw [abs_of_pos (div_pos hdiff_bd.1 hr0)]
      exact div_le_div₀ (by norm_num) hd1 (by norm_num) hr28.le
    have hab_sum : b / a + a / b ≤ 3.5 := by
      have : a / b < 1 := (div_lt_one hb_pos).mpr ha_lt_b
      linarith only [hba_le, this]
    have h2 : |(b / a + a / b) / r| ≤ 3.5 / 0.28 := by
      rw [abs_of_pos (div_pos (by positivity) hr0)]
      exact div_le_div₀ (by norm_num) hab_sum (by norm_num) hr28.le
    have h3 : |((1 - a) * (1 + b) * ((b - a) / (a * b))) / r ^ 2| ≤ 1.95 / 0.28 ^ 2 := by
      rw [abs_of_pos (div_pos (by have := hdiff_bd.1; positivity) (sq_pos_of_pos hr0))]
      refine div_le_div₀ (by norm_num) ?_ (by norm_num) (pow_le_pow_left₀ (by norm_num) hr28.le 2)
      have hp1 : (1 - a) * (1 + b) ≤ 1.95 := by nlinarith only [ha_pos, ha_lt1, hb_pos, hb_lt_095]
      nlinarith only [hp1, hdiff_bd.1, hd1]
    have htri1 := abs_sub (-((b - a) / (a * b)) / r - (b / a + a / b) / r)
      (((1 - a) * (1 + b) * ((b - a) / (a * b))) / r ^ 2)
    rw [neg_div] at htri1 ⊢
    have htri2 := abs_sub (-((b - a) / (a * b)) / r) ((b / a + a / b) / r)
    rw [neg_div, abs_neg] at htri2
    norm_num at h1 h2 h3
    linarith only [htri1, htri2, h1, h2, h3]
  exact ⟨ha_pos, ha_lt1, hb_pos, ha_lt_06, hb_lt_095, ht₁_lt_697, ha_lt_b, hb_lt_frac,
    hc₀_eq, hc₁_eq, hc_sum_bd, hc_wt_bd⟩

private lemma pos_28_A_lb {r t₀ t₁ a b c₀ c₁ : ℝ} {n : ℕ}
    (hr0 : 0 < r) (h4 : 4 < n) (ht₀_gt1 : 1 < t₀) (ht₀_lte : t₀ < Real.exp 1)
    (ht₁_gte : Real.exp 1 < t₁) (ha_def : a = 1 - r * t₀) (hb_def : b = r * t₁ - 1)
    (ha_pos : 0 < a) (ha_lt1 : a < 1) (hb_pos : 0 < b) (ha_lt_b : a < b)
    (hc₀_eq : c₀ = -(1 + t₀) / a) (hc₁_eq : c₁ = (1 + t₁) / b) :
    60 / (8 : ℝ) ^ n < 2 / (Real.exp 1) ^ (n + 1) ∧
      2 / (Real.exp 1) ^ (n + 1) < -c₀ / t₀ ^ (n + 1) - c₁ / t₁ ^ (n + 1) := by
  have ht₀_pos : 0 < t₀ := by linarith only [ht₀_gt1]
  have ht₁_pos : 0 < t₁ := by linarith only [ht₁_gte, exp_one_bounds.1]
  have h1ma_pos : 0 < 1 - a := by linarith only [ha_lt1]
  have h1pb_pos : 0 < 1 + b := by linarith only [hb_pos]
  have herr_lt : 60 / (8 : ℝ) ^ n < 2 / (Real.exp 1) ^ (n + 1) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), pow_succ']
    have hpow : (8 / Real.exp 1 : ℝ) ^ 5 ≤ (8 / Real.exp 1 : ℝ) ^ n :=
      pow_le_pow_right₀ (by rw [one_le_div (Real.exp_pos 1)]; linarith only [exp_one_bounds.2]) (by omega)
    have hnum : 60 * Real.exp 1 < 2 * (8 / Real.exp 1) ^ 5 := by
      have he1 := exp_one_bounds.2
      have h1 : (8 / 2.71829 : ℝ) ^ 5 ≤ (8 / Real.exp 1) ^ 5 := by gcongr
      have h2 : 60 * (2.71829 : ℝ) < 2 * (8 / 2.71829) ^ 5 := by norm_num
      linarith only [he1, h1, h2]
    have h3 : 60 * Real.exp 1 < 2 * (8 / Real.exp 1) ^ n := lt_of_lt_of_le hnum (by gcongr)
    have hmul := mul_lt_mul_of_pos_right h3 (pow_pos (Real.exp_pos 1) n)
    rw [mul_assoc 2, ← mul_pow, div_mul_cancel₀ _ (Real.exp_pos 1).ne'] at hmul
    linarith only [hmul]
  have hratio : ((1 - a) / (1 + b)) ^ (n + 1) * ((r + 1 + b) / (r + 1 - a)) ≤
      ((1 - a) / (1 + b)) ^ n := by
    have hstep : (r + 1 + b) / (r + 1 - a) ≤ (1 + b) / (1 - a) := by
      rw [div_le_div_iff₀ (by linarith only [hr0, ha_lt1]) h1ma_pos]
      nlinarith only [hr0, ha_pos, hb_pos]
    calc ((1 - a) / (1 + b)) ^ (n + 1) * ((r + 1 + b) / (r + 1 - a))
        ≤ ((1 - a) / (1 + b)) ^ (n + 1) * ((1 + b) / (1 - a)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = ((1 - a) / (1 + b)) ^ n := by
          rw [pow_succ]; field_simp [h1pb_pos.ne', h1ma_pos.ne']
  have hfac : ((1 + t₁) / b / t₁ ^ (n + 1)) / ((1 + t₀) / a / t₀ ^ (n + 1)) ≤ 1 - a := by
    have ht₀_eq : t₀ = (1 - a) / r := by rw [ha_def]; field_simp [hr0.ne']; ring
    have ht₁_eq : t₁ = (1 + b) / r := by rw [hb_def]; field_simp [hr0.ne']; ring
    have ht_rat : t₀ / t₁ = (1 - a) / (1 + b) := by
      rw [ht₀_eq, ht₁_eq]; field_simp [hr0.ne']
    have h1_rat : (1 + t₁) / (1 + t₀) = (r + 1 + b) / (r + 1 - a) := by
      rw [ht₀_eq, ht₁_eq]; field_simp [hr0.ne', (by linarith only [hr0, ha_lt1] : r + 1 - a ≠ 0)]; ring
    have heq_l : ((1 + t₁) / b / t₁ ^ (n + 1)) / ((1 + t₀) / a / t₀ ^ (n + 1)) =
        (a / b) * (((1 - a) / (1 + b)) ^ (n + 1) * ((r + 1 + b) / (r + 1 - a))) := by
      rw [← h1_rat, ← ht_rat, div_pow]
      field_simp [ha_pos.ne', hb_pos.ne', ht₀_pos.ne', ht₁_pos.ne']
    rw [heq_l]
    have hnn_term : 0 ≤ ((1 - a) / (1 + b)) ^ (n + 1) * ((r + 1 + b) / (r + 1 - a)) :=
      mul_nonneg (pow_nonneg (div_nonneg h1ma_pos.le h1pb_pos.le) _)
        (div_nonneg (by linarith only [hr0, hb_pos]) (by linarith only [hr0, ha_lt1]))
    calc (a / b) * (((1 - a) / (1 + b)) ^ (n + 1) * ((r + 1 + b) / (r + 1 - a)))
        ≤ 1 * ((1 - a) / (1 + b)) ^ n :=
          mul_le_mul ((div_le_one hb_pos).mpr ha_lt_b.le) hratio hnn_term zero_le_one
      _ ≤ (1 - a) ^ n := by
          rw [one_mul]; exact pow_le_pow_left₀ (div_nonneg h1ma_pos.le h1pb_pos.le) (by
            rw [div_le_iff₀ h1pb_pos]; nlinarith only [hb_pos, h1ma_pos]) n
      _ ≤ 1 - a := pow_le_of_le_one h1ma_pos.le (by linarith only [ha_pos]) (by omega)
  have hpos_m : 0 < (1 + t₀) / a / t₀ ^ (n + 1) := by positivity
  have hA_ge : (1 + t₀) / t₀ ^ (n + 1) ≤ -c₀ / t₀ ^ (n + 1) - c₁ / t₁ ^ (n + 1) := by
    have h1 : (1 + t₁) / b / t₁ ^ (n + 1) ≤ (1 - a) * ((1 + t₀) / a / t₀ ^ (n + 1)) :=
      (div_le_iff₀ hpos_m).mp hfac
    rw [hc₀_eq, hc₁_eq]
    have hsimp1 : -(-(1 + t₀) / a) / t₀ ^ (n + 1) = (1 + t₀) / a / t₀ ^ (n + 1) := by ring
    rw [hsimp1]
    have hsimp2 : (1 + t₀) / a / t₀ ^ (n + 1) - (1 - a) * ((1 + t₀) / a / t₀ ^ (n + 1)) =
        (1 + t₀) / t₀ ^ (n + 1) := by field_simp [ha_pos.ne']; ring
    linarith only [h1, hsimp2]
  have hlt_e : 2 / (Real.exp 1) ^ (n + 1) < (1 + t₀) / t₀ ^ (n + 1) :=
    lt_of_lt_of_le (div_lt_div_of_pos_right (by linarith only [ht₀_gt1]) (pow_pos (Real.exp_pos 1) (n + 1)))
      (div_le_div_of_nonneg_left (by linarith only [ht₀_gt1]) (pow_pos ht₀_pos (n + 1))
        (pow_le_pow_left₀ ht₀_pos.le ht₀_lte.le _))
  exact ⟨herr_lt, lt_of_lt_of_le hlt_e hA_ge⟩

private lemma pos_28_to_inv_e {r : ℝ} (hr28 : 0.28 < r) (hr1 : r < Real.exp (-1))
    (n : ℕ) (hn : 1 ≤ n) : 0 < negUnitValR n (-r) := by
  by_cases h4 : n ≤ 4
  · exact negUnitValR_small_n hn h4 (by linarith only [hr28]) (by linarith only [hr1, exp_neg_one_lt])
  · push Not at h4
    have hr0 : 0 < r := by linarith only [hr28]
    obtain ⟨t₀, t₁, ht₀_gt1, ht₀_lte, ht₁_gte, ht₀_eq, ht₁_eq, huniq_r⟩ :=
      exists_roots_lt_inv_e hr0 hr1
    have hr_up : r < (0.37 : ℝ) := lt_trans hr1 exp_neg_one_lt
    set a : ℝ := 1 - r * t₀
    set b : ℝ := r * t₁ - 1
    set c₀ : ℝ := (1 + t₀) / (r * t₀ - 1)
    set c₁ : ℝ := (1 + t₁) / (r * t₁ - 1)
    obtain ⟨ha_pos, ha_lt1, hb_pos, _ha_lt_06, hb_lt_095, ht₁_lt_697, ha_lt_b, hb_lt_frac,
        hc₀_eq, hc₁_eq, hc_sum_bd, hc_wt_bd⟩ :
        0 < a ∧ a < 1 ∧ 0 < b ∧ a < 0.6 ∧ b < 0.95 ∧ t₁ < 6.97 ∧ a < b ∧ b < a / (1 - a) ∧
        c₀ = -(1 + t₀) / a ∧ c₁ = (1 + t₁) / b ∧ |c₀ + c₁| ≤ 10 ∧ |c₀ * t₁ + c₁ * t₀| ≤ 42 :=
      pos_28_ab_bounds hr28 hr1 ht₀_gt1 ht₀_lte ht₁_gte ht₀_eq ht₁_eq
    -- Two-pole removal at `t₀, t₁` on `closedBall 0 8`.
    let f : ℂ → ℂ := fun t => Complex.exp ((r : ℂ) * t) - t
    have hf_diff : Differentiable ℂ f := fun t =>
      (Complex.differentiableAt_exp.comp t ((differentiableAt_const _).mul differentiableAt_id)).sub
        differentiableAt_id
    have hft₀ : f (t₀ : ℂ) = 0 := by
      simp only [f]; rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ht₀_eq, sub_self]
    have hft₁ : f (t₁ : ℂ) = 0 := by
      simp only [f]; rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ht₁_eq, sub_self]
    have ht01 : t₀ ≠ t₁ := (lt_trans ht₀_lte ht₁_gte).ne
    have ht01C : (t₀ : ℂ) ≠ (t₁ : ℂ) := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht01) |> fun h => sub_ne_zero.mp (by simpa using h)
    let f1 : ℂ → ℂ := dslope f (t₀ : ℂ)
    have hf1_diff : Differentiable ℂ f1 := differentiable_dslope_univ hf_diff (t₀ : ℂ)
    have hf1t₁ : f1 (t₁ : ℂ) = 0 := by
      rw [show f1 = dslope f (t₀ : ℂ) from rfl, dslope_of_ne f ht01C.symm, slope_def_field, hft₁, hft₀, sub_self, zero_div]
    let f2 : ℂ → ℂ := dslope f1 (t₁ : ℂ)
    have hf2_diff : Differentiable ℂ f2 := differentiable_dslope_univ hf1_diff (t₁ : ℂ)
    have hf_fac : ∀ t : ℂ, f t = (t - (t₀ : ℂ)) * (t - (t₁ : ℂ)) * f2 t := fun t => by
      rw [eq_sub_mul_dslope hft₀ t, show dslope f (t₀ : ℂ) t = f1 t from rfl,
        eq_sub_mul_dslope hf1t₁ t]; ring
    have hf_deriv : ∀ x : ℝ, deriv f (x : ℂ) = ((r * Real.exp (r * x) - 1 : ℝ) : ℂ) := fun x => by
      have hd : HasDerivAt f ((r : ℂ) * Complex.exp ((r : ℂ) * (x : ℂ)) - 1) (x : ℂ) :=
        (((Complex.hasDerivAt_exp _).comp (x : ℂ) ((hasDerivAt_id _).const_mul (r : ℂ))).sub
          (hasDerivAt_id _)).congr_deriv (by dsimp only [id_eq]; ring)
      rw [hd.deriv, ← Complex.ofReal_mul, ← Complex.ofReal_exp]; push_cast; rfl
    have hf2t₀ : f2 (t₀ : ℂ) = ((-a / (t₀ - t₁) : ℝ) : ℂ) := by
      have hd : HasDerivAt f (((t₀ : ℂ) - (t₁ : ℂ)) * f2 (t₀ : ℂ)) (t₀ : ℂ) := by
        have htmp := ((hasDerivAt_id (t₀ : ℂ)).sub (hasDerivAt_const _ (t₀ : ℂ))).mul
          (((hasDerivAt_id (t₀ : ℂ)).sub (hasDerivAt_const _ (t₁ : ℂ))).mul (hf2_diff (t₀ : ℂ)).hasDerivAt)
        have htmp' : HasDerivAt (fun t => (t - (t₀ : ℂ)) * ((t - (t₁ : ℂ)) * f2 t))
            (((t₀ : ℂ) - (t₁ : ℂ)) * f2 (t₀ : ℂ)) (t₀ : ℂ) :=
          htmp.congr_deriv (by simp only [Pi.mul_apply, Pi.sub_apply, id_eq]; ring)
        exact htmp'.congr_of_eventuallyEq (Eventually.of_forall fun t => by rw [hf_fac t]; ring)
      have h1 := hd.deriv.symm.trans (hf_deriv t₀)
      rw [ht₀_eq] at h1
      have hne : ((t₀ : ℂ) - (t₁ : ℂ)) ≠ 0 := sub_ne_zero.mpr ht01C
      have haC : ((-a : ℝ) : ℂ) = (r : ℂ) * (t₀ : ℂ) - 1 := by dsimp [a]; push_cast; ring
      push_cast at h1 ⊢; field_simp [hne]; rw [show -((a : ℂ)) = ((-a : ℝ) : ℂ) by push_cast; rfl, haC]
      linear_combination h1
    have hf2t₁ : f2 (t₁ : ℂ) = ((b / (t₁ - t₀) : ℝ) : ℂ) := by
      have hd : HasDerivAt f (((t₁ : ℂ) - (t₀ : ℂ)) * f2 (t₁ : ℂ)) (t₁ : ℂ) := by
        have htmp := (((hasDerivAt_id (t₁ : ℂ)).sub (hasDerivAt_const _ (t₀ : ℂ))).mul (hf2_diff (t₁ : ℂ)).hasDerivAt).mul
          ((hasDerivAt_id (t₁ : ℂ)).sub (hasDerivAt_const _ (t₁ : ℂ)))
        have htmp' : HasDerivAt (fun t => (t - (t₀ : ℂ)) * f2 t * (t - (t₁ : ℂ)))
            (((t₁ : ℂ) - (t₀ : ℂ)) * f2 (t₁ : ℂ)) (t₁ : ℂ) :=
          htmp.congr_deriv (by simp only [Pi.mul_apply, Pi.sub_apply, id_eq]; ring)
        exact htmp'.congr_of_eventuallyEq (Eventually.of_forall fun t => by rw [hf_fac t]; ring)
      have h1 := hd.deriv.symm.trans (hf_deriv t₁)
      rw [ht₁_eq] at h1
      have hne : ((t₁ : ℂ) - (t₀ : ℂ)) ≠ 0 := sub_ne_zero.mpr ht01C.symm
      have hbC : (b : ℂ) = (r : ℂ) * (t₁ : ℂ) - 1 := by dsimp [b]; push_cast; ring
      push_cast at h1 ⊢; field_simp [hne]; rw [hbC]
      linear_combination h1
    have hf2_ne : ∀ t ∈ Metric.closedBall (0 : ℂ) 8, f2 t ≠ 0 := fun t ht => by
      by_cases h0 : t = (t₀ : ℂ)
      · rw [h0, hf2t₀, Complex.ofReal_ne_zero]
        exact div_ne_zero (by linarith) (sub_ne_zero.mpr ht01)
      · by_cases h1 : t = (t₁ : ℂ)
        · rw [h1, hf2t₁, Complex.ofReal_ne_zero]
          exact div_ne_zero hb_pos.ne' (sub_ne_zero.mpr ht01.symm)
        · intro hz
          have hroot : Complex.exp ((r : ℂ) * t) = t :=
            sub_eq_zero.mp (by change f t = 0; rw [hf_fac t, hz, mul_zero])
          have htn : ‖t‖ ≤ 8 := by simpa [Metric.mem_closedBall] using ht
          have hstrip : |t.im| < Real.pi / r := by
            have : |t.im| ≤ 8 := le_trans (Complex.abs_im_le_norm t) htn
            have : (8 : ℝ) < Real.pi / r := by rw [lt_div_iff₀ hr0]; linarith [Real.pi_gt_d4]
            linarith
          have him0 := no_nonreal_root_strip hr0 hr1.le hroot hstrip
          have hreal : Real.exp (r * t.re) = t.re := by
            have ht' : t = (t.re : ℂ) := Complex.ext rfl him0
            rw [ht', ← Complex.ofReal_mul, ← Complex.ofReal_exp] at hroot
            exact_mod_cast hroot
          rcases huniq_r t.re hreal with h | h
          · exact h0 (Complex.ext h him0)
          · exact h1 (Complex.ext h him0)
    let num : ℂ → ℂ := fun t => (1 + t) - ((c₀ : ℂ) * (t - (t₁ : ℂ)) + (c₁ : ℂ) * (t - (t₀ : ℂ))) * f2 t
    have hnum_diff : Differentiable ℂ num := fun t =>
      ((differentiableAt_const _).add differentiableAt_id).sub
        ((((differentiableAt_const _).mul (differentiableAt_id.sub (differentiableAt_const _))).add
          ((differentiableAt_const _).mul (differentiableAt_id.sub (differentiableAt_const _)))).mul (hf2_diff t))
    have hnumt₀ : num (t₀ : ℂ) = 0 := by
      simp only [num, sub_self, mul_zero, add_zero, hf2t₀]; rw [hc₀_eq]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht01), Complex.ofReal_ne_zero.mpr ha_pos.ne']
      ring
    let num1 : ℂ → ℂ := dslope num (t₀ : ℂ)
    have hnum1_diff : Differentiable ℂ num1 := differentiable_dslope_univ hnum_diff (t₀ : ℂ)
    have hnumt₁ : num (t₁ : ℂ) = 0 := by
      simp only [num, sub_self, mul_zero, zero_add, hf2t₁]; rw [hc₁_eq]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht01.symm), Complex.ofReal_ne_zero.mpr hb_pos.ne']
      ring
    have hnum1t₁ : num1 (t₁ : ℂ) = 0 := by
      rw [show num1 = dslope num (t₀ : ℂ) from rfl, dslope_of_ne num ht01C.symm, slope_def_field,
        hnumt₁, hnumt₀, sub_self, zero_div]
    let num2 : ℂ → ℂ := dslope num1 (t₁ : ℂ)
    have hnum2_diff : Differentiable ℂ num2 := differentiable_dslope_univ hnum1_diff (t₁ : ℂ)
    have hnum_fac : ∀ t : ℂ, num t = (t - (t₀ : ℂ)) * (t - (t₁ : ℂ)) * num2 t := fun t => by
      rw [eq_sub_mul_dslope hnumt₀ t, show dslope num (t₀ : ℂ) t = num1 t from rfl,
        eq_sub_mul_dslope hnum1t₁ t]; ring
    let F : ℂ → ℂ := fun t => num2 t / f2 t - Complex.exp ((r : ℂ) * t)
    have hF_diff : DifferentiableOn ℂ F (Metric.closedBall 0 8) := fun t ht =>
      (((hnum2_diff t).div (hf2_diff t) (hf2_ne t ht)).sub
        (Complex.differentiableAt_exp.comp t ((differentiableAt_const _).mul differentiableAt_id))).differentiableWithinAt
    have hF_eq : ∀ t : ℂ, t ≠ (t₀ : ℂ) → t ≠ (t₁ : ℂ) → f t ≠ 0 →
        F t = genFun ((-r : ℝ) : ℂ) t - (c₀ : ℂ) / (t - (t₀ : ℂ)) - (c₁ : ℂ) / (t - (t₁ : ℂ)) :=
      fun t h0 h1 hft => by
        have hs0 : t - (t₀ : ℂ) ≠ 0 := sub_ne_zero.mpr h0
        have hs1 : t - (t₁ : ℂ) ≠ 0 := sub_ne_zero.mpr h1
        have hf2t : f2 t ≠ 0 := fun hz => hft (by rw [hf_fac t, hz, mul_zero])
        dsimp [F, genFun]
        rw [show -((-r : ℝ) : ℂ) * t = (r : ℂ) * t by push_cast; ring,
          show Complex.exp ((r : ℂ) * t) - t = f t from rfl,
          show num2 t / f2 t = num t / f t by
            rw [hnum_fac t, hf_fac t, mul_div_mul_left _ _ (mul_ne_zero hs0 hs1)]]
        dsimp [num]; rw [hf_fac t]; field_simp [hs0, hs1, hf2t]; ring
    have hM : ∀ t ∈ Metric.sphere (0 : ℂ) 8, ‖F t‖ ≤ 60 := fun t ht => by
      have htn : ‖t‖ = 8 := by simpa [Metric.mem_sphere] using ht
      have hft_ge : (1.0 : ℝ) ≤ ‖f t‖ := norm_exp_r_8_ge hr28.le hr1.le htn
      have h0_ge : (5.2 : ℝ) ≤ ‖t - (t₀ : ℂ)‖ := by
        have := norm_sub_norm_le t (t₀ : ℂ)
        rw [htn, Complex.norm_of_nonneg (by linarith)] at this
        linarith [exp_one_bounds.2]
      have h1_ge : (1.03 : ℝ) ≤ ‖t - (t₁ : ℂ)‖ := by
        have := norm_sub_norm_le t (t₁ : ℂ)
        rw [htn, Complex.norm_of_nonneg (by linarith [exp_one_bounds.1])] at this; linarith
      rw [hF_eq t (fun h => by rw [h, sub_self, norm_zero] at h0_ge; linarith)
        (fun h => by rw [h, sub_self, norm_zero] at h1_ge; linarith)
        (norm_pos_iff.mp (by linarith)), genFun,
        show -((-r : ℝ) : ℂ) * t = (r : ℂ) * t by push_cast; ring,
        show Complex.exp ((r : ℂ) * t) - t = f t from rfl]
      have h1 : ‖(1 + t) / f t‖ ≤ 9 := by
        rw [norm_div]; refine div_le_of_le_mul₀ (by linarith only [hft_ge]) (by norm_num) ?_
        have hsum9 : ‖1 + t‖ ≤ 9 := by
          have := norm_add_le (1 : ℂ) t
          rw [norm_one, htn] at this; linarith only [this]
        linarith only [hsum9, hft_ge]
      have h2 : ‖Complex.exp ((r : ℂ) * t)‖ ≤ 21 := by
        rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have harg : r * t.re ≤ 2.96 := by nlinarith [le_trans (Complex.re_le_norm t) htn.le]
        calc Real.exp (r * t.re) ≤ Real.exp 2.96 := Real.exp_le_exp.mpr harg
          _ ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
          _ = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
          _ ≤ 2.71829 * 2.71829 * 2.71829 := by
              have he := exp_one_bounds.2.le
              exact mul_le_mul (mul_le_mul he he (Real.exp_pos _).le (by norm_num)) he
                (Real.exp_pos _).le (by positivity)
          _ ≤ 21 := by norm_num
      have hcomb_eq : (c₀ : ℂ) / (t - (t₀ : ℂ)) + (c₁ : ℂ) / (t - (t₁ : ℂ)) =
          (((c₀ + c₁ : ℝ) : ℂ) * t - ((c₀ * t₁ + c₁ * t₀ : ℝ) : ℂ)) /
            ((t - (t₀ : ℂ)) * (t - (t₁ : ℂ))) := by
        have hs0 : t - (t₀ : ℂ) ≠ 0 := fun h => by rw [h, norm_zero] at h0_ge; linarith
        have hs1 : t - (t₁ : ℂ) ≠ 0 := fun h => by rw [h, norm_zero] at h1_ge; linarith
        push_cast; field_simp [hs0, hs1]; ring
      have h3 : ‖(c₀ : ℂ) / (t - (t₀ : ℂ)) + (c₁ : ℂ) / (t - (t₁ : ℂ))‖ ≤ 23 := by
        rw [hcomb_eq, norm_div, norm_mul]
        refine div_le_of_le_mul₀ (by positivity) (by norm_num) ?_
        have hnum_bd : ‖((c₀ + c₁ : ℝ) : ℂ) * t - ((c₀ * t₁ + c₁ * t₀ : ℝ) : ℂ)‖ ≤ 122 := by
          calc _ ≤ ‖((c₀ + c₁ : ℝ) : ℂ) * t‖ + ‖((c₀ * t₁ + c₁ * t₀ : ℝ) : ℂ)‖ := norm_sub_le _ _
            _ = |c₀ + c₁| * 8 + |c₀ * t₁ + c₁ * t₀| := by
                rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, htn]
            _ ≤ 10 * 8 + 42 := by linarith only [hc_sum_bd, hc_wt_bd]
            _ = 122 := by norm_num
        nlinarith only [hnum_bd, h0_ge, h1_ge]
      have hsub_eq : (1 + t) / f t - Complex.exp ((r : ℂ) * t) - (c₀ : ℂ) / (t - (t₀ : ℂ)) -
          (c₁ : ℂ) / (t - (t₁ : ℂ)) =
          ((1 + t) / f t - Complex.exp ((r : ℂ) * t)) -
          ((c₀ : ℂ) / (t - (t₀ : ℂ)) + (c₁ : ℂ) / (t - (t₁ : ℂ))) := by ring
      rw [hsub_eq]
      linarith [norm_sub_le ((1 + t) / f t - Complex.exp ((r : ℂ) * t))
        ((c₀ : ℂ) / (t - (t₀ : ℂ)) + (c₁ : ℂ) / (t - (t₁ : ℂ))),
        norm_sub_le ((1 + t) / f t) (Complex.exp ((r : ℂ) * t))]
    let coeff : ℕ → ℂ := fun k => ((negUnitValR k (-r) + c₀ / t₀ ^ (k + 1) + c₁ / t₁ ^ (k + 1) : ℝ) : ℂ)
    have hdom_half : ∀ r' : ℝ, 0 ≤ r' → r' < 1 / 2 → r' * Real.exp (r * r') < 1 := fun r' hr' hlt => by
      have : Real.exp (r * r') ≤ Real.exp 0.5 := Real.exp_le_exp.mpr (by nlinarith only [hr0, hr_up, hr', hlt])
      nlinarith only [this, hr', hlt, exp_half_lt]
    have hb_sum : ∀ r' : ℝ, 0 ≤ r' → r' < 1 / 2 → Summable (fun k : ℕ => ‖coeff k‖ * r' ^ k) := fun r' hr' hlt => by
      have ht₀_pos : 0 < t₀ := by linarith only [ht₀_gt1]
      have ht₁_pos : 0 < t₁ := by linarith only [ht₁_gte, exp_one_bounds.1]
      have h1 := summable_norm_negUnit_small hr0 hr' (hdom_half r' hr' hlt)
      have h2 : Summable (fun k : ℕ => (|c₀| / t₀ ^ (k + 1)) * r' ^ k) :=
        ((summable_geometric_of_lt_one (div_nonneg hr' ht₀_pos.le)
          ((div_lt_one ht₀_pos).mpr (by linarith only [ht₀_gt1, hlt]))).mul_left (|c₀| / t₀)).congr fun k => by
          rw [div_pow, pow_succ']; ring
      have h3 : Summable (fun k : ℕ => (|c₁| / t₁ ^ (k + 1)) * r' ^ k) :=
        ((summable_geometric_of_lt_one (div_nonneg hr' ht₁_pos.le)
          ((div_lt_one ht₁_pos).mpr (by linarith only [ht₁_gte, exp_one_bounds.1, hlt]))).mul_left (|c₁| / t₁)).congr fun k => by
          rw [div_pow, pow_succ']; ring
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) ((h1.add h2).add h3)
      change ‖((negUnitValR k (-r) + c₀ / t₀ ^ (k + 1) + c₁ / t₁ ^ (k + 1) : ℝ) : ℂ)‖ * r' ^ k ≤
        ‖(negUnitValR k (-r) : ℂ)‖ * r' ^ k + |c₀| / t₀ ^ (k + 1) * r' ^ k + |c₁| / t₁ ^ (k + 1) * r' ^ k
      rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
      have hab : |negUnitValR k (-r) + c₀ / t₀ ^ (k + 1) + c₁ / t₁ ^ (k + 1)| ≤
          |negUnitValR k (-r)| + |c₀| / t₀ ^ (k + 1) + |c₁| / t₁ ^ (k + 1) := by
        have ht1 := abs_add_le (negUnitValR k (-r) + c₀ / t₀ ^ (k + 1)) (c₁ / t₁ ^ (k + 1))
        have ht2 := abs_add_le (negUnitValR k (-r)) (c₀ / t₀ ^ (k + 1))
        rw [abs_div, abs_of_pos (pow_pos ht₀_pos (k + 1))] at ht2
        rw [abs_div, abs_of_pos (pow_pos ht₁_pos (k + 1))] at ht1
        linarith only [ht1, ht2]
      linarith only [mul_le_mul_of_nonneg_right hab (pow_nonneg hr' k)]
    have hb_eq : ∀ t : ℂ, ‖t‖ < 1 / 2 → HasSum (fun k : ℕ => coeff k * t ^ k) (F t) := fun t ht => by
      have ht₀_pos : 0 < t₀ := by linarith only [ht₀_gt1]
      have ht₁_pos : 0 < t₁ := by linarith only [ht₁_gte, exp_one_bounds.1]
      have ht0_lt : ‖t‖ < t₀ := by linarith only [ht, ht₀_gt1]
      have ht1_lt : ‖t‖ < t₁ := by linarith only [ht, ht₁_gte, exp_one_bounds.1]
      have hft_ne : f t ≠ 0 := fun h0 => by
        have h1' : ‖t‖ = Real.exp (r * t.re) := by
          conv_lhs => rw [← sub_eq_zero.mp h0]; simp [Complex.norm_exp, Complex.mul_re]
        have hre_lb : (-1 / 2 : ℝ) ≤ t.re := by
          linarith only [(abs_le.mp (le_trans (Complex.abs_re_le_norm t) ht.le)).1]
        have hpos_e : (0.5 : ℝ) < Real.exp (r * t.re) := by
          have := Real.add_one_le_exp (r * t.re)
          nlinarith only [this, hr0, hr_up, hre_lb]
        linarith only [ht, h1', hpos_e]
      rw [hF_eq t (fun h => by rw [h, Complex.norm_of_nonneg ht₀_pos.le] at ht0_lt; linarith only [ht0_lt])
        (fun h => by rw [h, Complex.norm_of_nonneg ht₁_pos.le] at ht1_lt; linarith only [ht1_lt]) hft_ne]
      refine (((hasSum_real_of_dom hr0 (hdom_half ‖t‖ (norm_nonneg t) ht)).sub
        (hasSum_neg_inv_sub (c₀ := c₀) ht₀_pos ht0_lt)).sub
        (hasSum_neg_inv_sub (c₀ := c₁) ht₁_pos ht1_lt)).congr_fun fun k => ?_
      dsimp [coeff]; push_cast; ring
    have hbd := norm_series_coeff_le (by norm_num : (0 : ℝ) < 8) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) hF_diff hM hb_sum hb_eq n
    rw [Complex.norm_real, Real.norm_eq_abs] at hbd
    have hlow := (abs_le.mp hbd).1
    obtain ⟨herr_lt, hA_lb⟩ := pos_28_A_lb hr0 h4 ht₀_gt1 ht₀_lte ht₁_gte rfl rfl
      ha_pos ha_lt1 hb_pos ha_lt_b hc₀_eq hc₁_eq
    rw [neg_div] at hA_lb
    linarith only [hlow, hA_lb, herr_lt]

private lemma part3 (r : ℝ) (hr : 0 ≤ r) :
    (∀ n : ℕ, 1 ≤ n → 0 < ((negativeUnitPolynomial n).eval ((-r : ℝ) : ℂ)).re) ↔
      r ≤ Real.exp (-1) := by
  constructor
  · intro hall
    by_contra hgt; push Not at hgt
    obtain ⟨n, hn1, hn_neg⟩ := exists_neg_of_gt_inv_e hgt
    have := hall n hn1
    rw [eval_negativeUnitPolynomial_ofReal, Complex.ofReal_re] at this
    linarith
  · intro hle n hn
    rw [eval_negativeUnitPolynomial_ofReal, Complex.ofReal_re]
    rcases eq_or_lt_of_le hr with rfl | hr0
    · rw [neg_zero, negUnitValR_zero hn]; norm_num
    · rcases eq_or_lt_of_le hle with rfl | hr1
      · exact pos_at_inv_e n hn
      · by_cases h28 : r ≤ 0.28
        · exact pos_le_28 hr0 h28 n hn
        · push Not at h28; exact pos_28_to_inv_e h28 hr1 n hn

end OMA.P_arxiv_2502_17274_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_17274_c2.main :=
  ⟨OMA.P_arxiv_2502_17274_c2.part1,
   OMA.P_arxiv_2502_17274_c2.eval_im_ofReal,
   OMA.P_arxiv_2502_17274_c2.part3,
   OMA.P_arxiv_2502_17274_c2.part4,
   OMA.P_arxiv_2502_17274_c2.part5,
   OMA.P_arxiv_2502_17274_c2.part6⟩
