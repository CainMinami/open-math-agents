import OMAStatements.S_mo_420506
/- References:
Douglas Somerset, Is every quasi-nilpotent element in a C*-algebra a norm-limit of nilpotent elements?, 2022, https://mathoverflow.net/questions/420506
Gian-Carlo Rota, similarity theorem, 1960. The unital C*-algebra version is stated as Theorem 5.1.4 in Zachary Cramer, Normal Limits of Nilpotents and Normal Operator Similarity Orbits, https://www.math.uwaterloo.ca/~zcramer/Documents/thesis_master.pdf
-/

-- Problem: mo-420506 (statement written in this run, statements/mo-420506.lean)
-- Credit: @julianibarz

open scoped ContinuousMap

namespace OMA.MO420506

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

-- Conjugate by the square root of the finite sum of squares of the powers of t⁻¹ • a.
private lemma positive_similarity (a : A) (ha : spectralRadius ℂ a = 0) {t : ℝ} (ht : 0 < t) :
    ∃ b r : A, 1 ≤ b ∧ r * b = 1 ∧ ‖b * a * r‖ ≤ t := by
  have H := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).comp
    (Filter.tendsto_add_atTop_nat 1)
  rw [ha] at H
  obtain ⟨k, hk⟩ := (H.eventually_lt_const (ENNReal.ofReal_pos.2 ht)).exists
  replace hk := pow_le_pow_left₀ (by positivity) ((ENNReal.ofReal_lt_ofReal_iff ht).1 hk).le (k + 1)
  rw [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) k.succ_ne_zero] at hk
  let x := t⁻¹ • a
  have hx : ‖x ^ (k + 1)‖ ≤ 1 := by
    rw [smul_pow, norm_smul, Real.norm_of_nonneg (by positivity), inv_pow]
    exact inv_mul_le_one_of_le₀ hk (by positivity)
  let F (j : ℕ) := star (x ^ j) * x ^ j
  set P := ∑ j ∈ Finset.range (k + 1), F j with hPdef
  have hF : F 0 = 1 := by simp [F]
  have hP : 1 ≤ P := hF.symm.le.trans (Finset.single_le_sum (f := F)
    (fun j _ => star_mul_self_nonneg (x ^ j)) (Finset.mem_range.2 k.succ_pos))
  have hPx : star x * P * x ≤ P := by
    have h : star x * P * x = ∑ j ∈ Finset.range (k + 1), F (j + 1) := by
      simp only [P, F, Finset.mul_sum, Finset.sum_mul, pow_succ, star_mul, mul_assoc]
    have hlast : F (k + 1) ≤ 1 :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).1
        (by rw [CStarRing.norm_star_mul_self]; exact mul_le_one₀ hx (norm_nonneg _) hx)
    have e := Finset.sum_range_succ' F (k + 1)
    rw [Finset.sum_range_succ, ← hPdef, ← h, hF] at e
    exact (add_le_add_iff_right 1).1 (e.symm.trans_le (add_le_add_right hlast P))
  obtain ⟨c, hc⟩ := (CFC.isUnit_sqrt_iff P (zero_le_one.trans hP)).2 (CStarAlgebra.isUnit_of_le 1 hP)
  have hcs : star (c : A) = c := hc ▸ (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)).star_eq
  have hcc : (c : A) * c = P := hc ▸ CFC.sqrt_mul_sqrt_self P (zero_le_one.trans hP)
  have hy : ‖c * x * ↑c⁻¹‖ ≤ 1 := by
    have h := star_left_conjugate_le_conjugate hPx ↑c⁻¹
    rw [← hcc] at h
    have h1 : star (c * x * ↑c⁻¹) * (c * x * ↑c⁻¹) ≤ 1 := by
      refine (le_of_eq ?_).trans (h.trans_eq ?_)
      · simp only [star_mul, hcs, mul_assoc]
      · rw [mul_assoc, mul_assoc, c.mul_inv, mul_one, ← hcs, ← star_mul, c.mul_inv, star_one]
    rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _),
      CStarRing.norm_star_mul_self] at h1
    nlinarith [norm_nonneg (c * x * ↑c⁻¹)]
  refine ⟨c, ↑c⁻¹, ?_, c.inv_mul, ?_⟩
  · rw [hc, ← CFC.sqrt_one (A := A)]
    exact CFC.sqrt_le_sqrt 1 P hP
  rw [← smul_inv_smul₀ ht.ne' a, mul_smul_comm, smul_mul_assoc, norm_smul, Real.norm_of_nonneg ht.le]
  exact mul_le_of_le_one_right ht.le hy

private noncomputable def ramp (i : ℕ) (x : ℝ) : ℝ := min 1 (max 0 (2 * (x / 2 ^ i) - 1))

private lemma ramp_zero (i : ℕ) {x : ℝ} (hx : x ≤ 2 ^ i / 2) : ramp i x = 0 := by
  have h : x / 2 ^ i ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  simp [ramp, max_eq_left (show 2 * (x / 2 ^ i) - 1 ≤ 0 by linarith)]

private lemma ramp_one (i : ℕ) {x : ℝ} (hx : 2 ^ i ≤ x) : ramp i x = 1 := by
  have h := (one_le_div (pow_pos (two_pos (α := ℝ)) i)).2 hx
  exact min_eq_left (le_max_of_le_right (by linarith))

private lemma ramp_succ_le (i : ℕ) {x : ℝ} (hx : 0 ≤ x) : ramp (i + 1) x ≤ ramp i x := by
  unfold ramp
  gcongr <;> norm_num

private lemma ramp_mul_band_eq_zero {i j : ℕ} (hji : j ≤ i) (x : ℝ) :
    ramp (i + 2) x * (ramp j x - ramp (j + 1) x) = 0 := by
  by_cases hx : x ≤ 2 ^ (i + 2) / 2
  · simp [ramp_zero _ hx]
  · have h : (2 : ℝ) ^ (j + 1) ≤ x := by
      rw [pow_succ _ (i + 1)] at hx
      exact (pow_le_pow_right₀ one_le_two (by omega : j + 1 ≤ i + 1)).trans (by linarith)
    rw [ramp_one _ h, ramp_one _ ((pow_le_pow_right₀ one_le_two j.le_succ).trans h), sub_self,
      mul_zero]

private lemma leftWeight_bound (i : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ‖√(ramp i x - ramp (i + 1) x) * 2 ^ i / x‖ ≤ 2 := by
  have hp := pow_pos (two_pos (α := ℝ)) i
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  by_cases h : x ≤ 2 ^ i / 2
  · rw [ramp_zero i h, ramp_zero (i + 1) (by rw [pow_succ]; linarith)]
    simp; linarith
  · have : √(ramp i x - ramp (i + 1) x) ≤ 1 := Real.sqrt_le_one.2 (by
      linarith [show ramp i x ≤ 1 from min_le_left ..,
        show 0 ≤ ramp (i + 1) x from le_min zero_le_one (le_max_left ..)])
    nlinarith

-- Bound each square by a telescoping difference to make the estimate uniform in n.
private lemma rightWeight_sum_sq (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ i ∈ Finset.range n, ((2 ^ i)⁻¹ * (x * (1 - ramp (i + 2) x))) ^ 2 ≤ 32 := by
  let E (i : ℕ) := min 16 ((x / 2 ^ i) ^ 2)
  have h (i : ℕ) : ((2 ^ i)⁻¹ * (x * (1 - ramp (i + 2) x))) ^ 2 ≤ 2 * (E i - E (i + 1)) := by
    have hq : 0 ≤ x / 2 ^ i := by positivity
    have e : x / 2 ^ (i + 1) = x / 2 ^ i / 2 := by rw [pow_succ, div_div]
    rw [inv_mul_eq_div, mul_div_right_comm]
    simp only [E, e]
    by_cases h4 : 4 ≤ x / 2 ^ i
    · rw [ramp_one (i + 2), sub_self, mul_zero]
      · linarith [min_le_min_left (16 : ℝ)
          (show (x / 2 ^ i / 2) ^ 2 ≤ (x / 2 ^ i) ^ 2 by nlinarith)]
      · rw [le_div_iff₀ (by positivity)] at h4; rw [pow_add]; linarith
    · have h0 : 0 ≤ ramp (i + 2) x := le_min zero_le_one (le_max_left ..)
      have h1 : ramp (i + 2) x ≤ 1 := min_le_left ..
      rw [min_eq_right (show (x / 2 ^ i) ^ 2 ≤ 16 by nlinarith),
        min_eq_right (show (x / 2 ^ i / 2) ^ 2 ≤ 16 by nlinarith)]
      nlinarith [pow_le_pow_left₀ (mul_nonneg hq (sub_nonneg.2 h1))
        (mul_le_of_le_one_right hq (by linarith : 1 - ramp (i + 2) x ≤ 1)) 2]
  calc
    _ ≤ ∑ i ∈ Finset.range n, 2 * (E i - E (i + 1)) := Finset.sum_le_sum fun i _ => h i
    _ = 2 * (E 0 - E n) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ 32 := by
      have : 0 ≤ E n := le_min (by norm_num) (sq_nonneg _)
      linarith [show E 0 ≤ 16 from min_le_left ..]

-- Cauchy-Schwarz in the Hilbert C*-module A^n.
private lemma approx_error_bound (n : ℕ) (l u v : ℕ → A) (s : A) {t : ℝ}
    (ht : 0 ≤ t) (hs : ‖s‖ ≤ t) (hl : ∀ i, star (l i) = l i)
    (hpart : ∑ i ∈ Finset.range n, l i * l i = 1)
    (hu : ∀ i, ‖u i‖ ≤ 2)
    (hv : ∑ i ∈ Finset.range n, star (v i) * v i ≤ algebraMap ℝ A 32) :
    ‖∑ i ∈ Finset.range n, l i * (u i * s * v i)‖ ≤ 16 * t := by
  have hterm (i : ℕ) : star (u i * s * v i) * (u i * s * v i) ≤
      ((2 * t) ^ 2) • (star (v i) * v i) := by
    have h : ‖u i * s‖ ≤ 2 * t := (norm_mul_le _ _).trans (by gcongr; exact hu i)
    calc
      _ = star (v i) * (star (u i * s) * (u i * s)) * v i := by simp only [star_mul, mul_assoc]
      _ ≤ ‖star (u i * s) * (u i * s)‖ • (star (v i) * v i) :=
        CStarAlgebra.star_left_conjugate_le_norm_smul (.star_mul_self _)
      _ ≤ _ := smul_le_smul_of_nonneg_right
        (by rw [CStarRing.norm_star_mul_self, ← pow_two]; gcongr) (star_mul_self_nonneg _)
  simp only [← Fin.sum_univ_eq_sum_range] at hpart hv ⊢
  let X : WithCStarModule A (Fin n → A) :=
    (WithCStarModule.equiv _ _).symm fun i => star (u i * s * v i)
  let Y : WithCStarModule A (Fin n → A) := (WithCStarModule.equiv _ _).symm fun i => l i
  have hX : ‖X‖ ≤ 16 * t := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [WithCStarModule.pi_norm_sq]
    refine (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _)
      (Finset.sum_nonneg fun i _ => CStarModule.inner_self_nonneg)).2 ?_
    change ∑ i : Fin n, star (u i * s * v i) * star (star (u i * s * v i)) ≤ _
    simp only [star_star]
    refine (Finset.sum_le_sum fun (i : Fin n) _ => hterm i).trans ?_
    rw [← Finset.smul_sum]
    refine (smul_le_smul_of_nonneg_left hv (sq_nonneg _)).trans ?_
    rw [Algebra.smul_def, ← map_mul]
    exact algebraMap_mono A (by nlinarith)
  have hY : ‖Y‖ ≤ 1 := by
    rw [WithCStarModule.pi_norm, Real.sqrt_le_one]
    change ‖∑ i : Fin n, l i * star (l i)‖ ≤ 1
    simp only [hl, hpart]
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg (1 : A) zero_le_one).2 le_rfl
  have h := CStarModule.norm_inner_le (A := A) _ (x := X) (y := Y)
  change ‖∑ i : Fin n, l i * star (star (u i * s * v i))‖ ≤ ‖X‖ * ‖Y‖ at h
  simp only [star_star] at h
  exact h.trans (by simpa using mul_le_mul hX hY (norm_nonneg _) (by linarith))

-- Every nonzero product of consecutive summands has strictly increasing band indices.
private lemma triangular_nilpotent (n : ℕ) (f g : ℕ → A) (a : A)
    (hfg : ∀ i j, j ≤ i → g i * f j = 0) :
    IsNilpotent (∑ i ∈ Finset.range n, f i * a * g i) := by
  set N := ∑ i ∈ Finset.range n, f i * a * g i with hN
  have h : ∀ k, ∀ j < k, N ^ k * f j = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro j hj
      rw [pow_succ, mul_assoc, hN, Finset.sum_mul, ← hN, Finset.mul_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hji : j ≤ i
      · simp [mul_assoc, hfg i j hji]
      · simp [← mul_assoc, ih i (by omega)]
  refine ⟨n + 1, ?_⟩
  rw [pow_succ]
  nth_rw 2 [hN]
  rw [Finset.mul_sum]
  exact Finset.sum_eq_zero fun i hi => by simp [← mul_assoc, h n i (Finset.mem_range.1 hi)]

-- Keep the part that maps from a higher spectral band into a lower band.
private lemma approx_of_small_similarity (a b r : A) (hb : 1 ≤ b) (hrb : r * b = 1)
    {t : ℝ} (ht : 0 ≤ t) (hs : ‖b * a * r‖ ≤ t) :
    ∃ N : A, IsNilpotent N ∧ ‖a - N‖ ≤ 16 * t := by
  have hbs : IsSelfAdjoint b := .of_nonneg (zero_le_one.trans hb)
  have h1 (y : spectrum ℝ b) : 1 ≤ (y : ℝ) := (CFC.one_le_iff (R := ℝ) b).1 hb y y.2
  have h0 (y : spectrum ℝ b) : 0 < (y : ℝ) := zero_lt_one.trans_le (h1 y)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * ‖b‖) (one_lt_two (α := ℝ))
  have h2 (y : spectrum ℝ b) : (y : ℝ) ≤ 2 ^ n / 2 := by
    linarith [(le_algebraMap_iff_spectrum_le (r := ‖b‖) hbs).1 hbs.le_algebraMap_norm_self y y.2]
  let φ := cfcHom (R := ℝ) hbs
  have hsa (f : C(spectrum ℝ b, ℝ)) : star (φ f) = φ f := (cfcHom_predicate hbs f).star_eq
  let x : C(spectrum ℝ b, ℝ) := (ContinuousMap.id ℝ).restrict _
  have hx : φ x = b := cfcHom_id hbs
  let ψ (i : ℕ) : C(spectrum ℝ b, ℝ) := ⟨fun y => ramp i y, by unfold ramp; fun_prop⟩
  let l (i : ℕ) : C(spectrum ℝ b, ℝ) := ⟨fun y => √(ψ i y - ψ (i + 1) y), by fun_prop⟩
  let u (i : ℕ) : C(spectrum ℝ b, ℝ) := ⟨fun y => l i y * 2 ^ i / y, by
    exact Continuous.div (by fun_prop) (by fun_prop) fun y => (h0 y).ne'⟩
  let v (i : ℕ) : C(spectrum ℝ b, ℝ) := (2 ^ i : ℝ)⁻¹ • (x * (1 - ψ (i + 2)))
  let F (i : ℕ) := φ (ψ i - ψ (i + 1))
  let G (i : ℕ) := φ (ψ (i + 2))
  have hl (i : ℕ) : l i * l i = ψ i - ψ (i + 1) := by
    ext y
    exact Real.mul_self_sqrt (sub_nonneg.2 (ramp_succ_le i (h0 y).le))
  have hsum : ∑ i ∈ Finset.range n, (ψ i - ψ (i + 1)) = 1 := by
    rw [Finset.sum_range_sub']
    ext y
    change ramp 0 y - ramp n y = 1
    rw [ramp_zero n (h2 y), ramp_one 0 (by simpa using h1 y), sub_zero]
  have hGF (i j : ℕ) (hji : j ≤ i) : G i * F j = 0 := by
    rw [← map_mul, ← map_zero φ]
    congr 1
    ext y
    exact ramp_mul_band_eq_zero hji y
  refine ⟨∑ i ∈ Finset.range n, F i * a * G i, triangular_nilpotent n F G a hGF, ?_⟩
  have hdiff : a - ∑ i ∈ Finset.range n, F i * a * G i =
      ∑ i ∈ Finset.range n, φ (l i) * (φ (u i) * (b * a * r) * φ (v i)) := by
    have hF : ∑ i ∈ Finset.range n, F i = 1 := by rw [← map_sum, hsum, map_one]
    calc
      _ = ∑ i ∈ Finset.range n, F i * a * (1 - G i) := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.sum_mul, hF, one_mul]
      _ = _ := Finset.sum_congr rfl fun i _ => by
        have hLU : φ (l i) * φ (u i) * b = (2 ^ i : ℝ) • F i := by
          rw [show φ (l i) * φ (u i) * b = φ (l i * u i * x) by simp only [map_mul, hx],
            show (2 ^ i : ℝ) • F i = φ ((2 ^ i : ℝ) • (l i * l i)) by rw [map_smul, hl]]
          congr 1
          ext y
          have := (h0 y).ne'
          simp [u, x]
          field_simp
        have hRV : r * φ (v i) = (2 ^ i : ℝ)⁻¹ • (1 - G i) := by
          simp only [v, G, map_smul, map_mul, map_sub, map_one, hx, mul_smul_comm, ← mul_assoc,
            hrb, one_mul]
        rw [show φ (l i) * (φ (u i) * (b * a * r) * φ (v i)) =
            φ (l i) * φ (u i) * b * a * (r * φ (v i)) by simp only [mul_assoc], hLU, hRV,
          smul_mul_assoc, smul_mul_smul_comm, mul_inv_cancel₀ (by positivity : (2 ^ i : ℝ) ≠ 0),
          one_smul]
  rw [hdiff]
  refine approx_error_bound n _ _ _ _ ht hs (fun i => hsa (l i)) ?_ (fun i => ?_) ?_
  · simp only [← map_mul, hl, ← map_sum, hsum, map_one]
  · exact (norm_cfcHom b (u i) hbs).le.trans
      ((ContinuousMap.norm_le _ two_pos.le).2 fun y => leftWeight_bound i (h1 y))
  · simp only [hsa, ← map_mul, ← map_sum]
    rw [← AlgHomClass.commutes φ]
    refine OrderHomClass.mono φ (ContinuousMap.le_def.2 fun y => ?_)
    simpa [v, x, ψ, pow_two, mul_assoc, mul_left_comm] using rightWeight_sum_sq n (h0 y).le

end OMA.MO420506

open OMA.MO420506

theorem OMA.solution : type_of% @OMA.S_mo_420506.main := by
  intro A _ a ha
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨b, r, hb, hrb, hs⟩ := positive_similarity a ha (show 0 < ε / 32 by positivity)
  obtain ⟨N, hN, hd⟩ := approx_of_small_similarity a b r hb hrb (by positivity) hs
  exact ⟨N, hN, by rw [dist_eq_norm]; linarith⟩
