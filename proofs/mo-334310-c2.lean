import OMAStatements.S_mo_334310_c2

open Finset Filter MeasureTheory OMA.S_mo_334310_c2
open scoped Pointwise Topology ComplexConjugate

private lemma cosMean (a b : ℝ) :
    Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, Real.cos (t * (a - b))) / T)
      atTop (𝓝 (if a = b then (1 : ℝ) else 0)) := by
  split_ifs with h
  · subst b
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp [hT.ne']
  have hd := sub_ne_zero.mpr h
  have hi (T : ℝ) : (∫ t in (0 : ℝ)..T, Real.cos (t * (a - b))) =
      Real.sin (T * (a - b)) / (a - b) := by
    have deriv (t : ℝ) : HasDerivAt (fun x => Real.sin (x * (a - b)) / (a - b))
        (Real.cos (t * (a - b))) t := by
      simpa [hd, mul_div_cancel_right₀] using
        (((hasDerivAt_id' t).mul_const (a - b)).sin.div_const (a - b))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => deriv x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  simp_rw [hi]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := -(1 / |a - b|)) |>.div_atTop tendsto_id)
    (tendsto_const_nhds (x := 1 / |a - b|) |>.div_atTop tendsto_id)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    apply div_le_div_of_nonneg_right _ hT
    apply neg_le.mp; apply (neg_le_abs _).trans
    rw [abs_div]
    gcongr
    exact Real.abs_sin_le_one _
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    apply div_le_div_of_nonneg_right _ hT
    apply (le_abs_self _).trans
    rw [abs_div]
    gcongr
    exact Real.abs_sin_le_one _

private lemma expansion (A : Finset ℝ) (t : ℝ) :
    ‖wave A t‖ ^ 4 =
      ∑ p ∈ ((A ×ˢ A) ×ˢ A ×ˢ A),
        Real.cos (t * (p.1.1 + p.1.2 - (p.2.1 + p.2.2))) := by
  let f := fun p : ℝ × ℝ => Complex.exp (↑(t * (p.1 + p.2)) * Complex.I)
  have hw : wave A t * wave A t = ∑ p ∈ A ×ˢ A, f p := by
    simp only [wave, sum_mul_sum, sum_product, f, mul_add, Complex.ofReal_add,
      add_mul, Complex.exp_add]
  rw [show ‖wave A t‖ ^ 4 = ((wave A t * wave A t) * conj (wave A t * wave A t)).re by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_mul]; ring]
  rw [hw, map_sum, sum_mul_sum]
  simp only [sum_product, Complex.re_sum]
  iterate 4 refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [f, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, ← sub_eq_add_neg, ← sub_mul, ← Complex.ofReal_sub,
    ← mul_sub, Complex.exp_ofReal_mul_I_re]


private lemma moment (A : Finset ℝ) :
    Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, ‖wave A t‖ ^ 4) / T)
      atTop (𝓝 (addEnergy A A : ℝ)) := by
  let S := ((A ×ˢ A) ×ˢ A ×ˢ A)
  have h := tendsto_finsetSum S (fun p _ =>
    cosMean (p.1.1 + p.1.2) (p.2.1 + p.2.2))
  rw [addEnergy_eq_card_filter]
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  apply h.congr'
  filter_upwards with T
  simp_rw [expansion]
  rw [intervalIntegral.integral_finsetSum, sum_div]
  intro p _
  exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma growth {A : Finset ℝ} (ha : A.Nonempty) {ε : ℝ}
    (hd : (#(A + A) : ℝ) ≤ (#A : ℝ) ^ (1 + ε)) (m n : ℕ) :
    (#(m • A - n • A) : ℝ) ≤ ((#A : ℝ) ^ ε) ^ (m + n) * #A := by
  have hp : (0 : ℝ) < #A := by exact_mod_cast ha.card_pos
  have h := (NNRat.cast_le (K := ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add ha A m n)
  push_cast at h
  refine h.trans ?_
  gcongr
  apply (div_le_iff₀ hp).mpr
  rwa [Real.rpow_add hp, Real.rpow_one, mul_comm] at hd

private lemma structureBound {A : Finset ℝ} (ha : A.Nonempty) {ε : ℝ}
    (hd : (#(A + A) : ℝ) ≤ (#A : ℝ) ^ (1 + ε)) :
    IsApproximateAddSubgroup (((#A : ℝ) ^ ε) ^ 5) (↑(A - A) : Set ℝ) where
  zero_mem := by
    obtain ⟨a, h⟩ := ha
    exact mem_coe.mpr (mem_sub.mpr ⟨a, h, a, h, sub_self _⟩)
  neg_eq_self := by
    rw [coe_sub, sub_eq_add_neg, neg_add_rev, neg_neg]
  two_nsmul_covByVAdd := by
    have he : 2 • (A - A) + A = 3 • A - 2 • A := by
      simp only [sub_eq_add_neg, two_nsmul, three_nsmul, neg_add_rev]
      ac_rfl
    have hb : (#(2 • (A - A) + A) : ℝ) ≤ ((#A : ℝ) ^ ε) ^ 5 * #A := by
      rw [he]
      exact growth ha hd 3 2
    obtain ⟨F, -, hF, hc⟩ := ruzsa_covering_add ha hb
    exact ⟨F, hF, by norm_cast⟩

private lemma examples (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ A : Finset ℝ, N < #A ∧ (#(A + A) : ℝ) ≤ (#A : ℝ) ^ (1 + ε) ∧
      ∀ K : ℝ, ¬ IsApproximateAddSubgroup K (A : Set ℝ) := by
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop N).and
    (((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 : ℝ)))).exists
  change 2 ≤ (n : ℝ) ^ ε at he
  let P := fun k : ℕ => (Icc 1 k).image (fun i : ℕ => (i : ℝ))
  have size (k : ℕ) : #(P k) = k := by
    unfold P; rw [card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    omega
  have hs : P n + P n ⊆ P (n + n) := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    simp only [mem_Icc] at hi hj
    exact mem_image.mpr ⟨i + j, mem_Icc.mpr (by omega), Nat.cast_add _ _⟩
  refine ⟨P n, by rwa [size], ?_, ?_⟩
  · have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [size, Real.rpow_add hp, Real.rpow_one]
    calc
      _ ≤ (#(P (n + n)) : ℝ) := by exact_mod_cast card_le_card hs
      _ = (n : ℝ) * 2 := by rw [size, Nat.cast_add, mul_two]
      _ ≤ _ := mul_le_mul_of_nonneg_left he hp.le
  · intro K hK
    obtain ⟨i, hi, hi0⟩ := mem_image.mp (mem_coe.mp hK.zero_mem)
    have : 0 < (i : ℝ) := by exact_mod_cast (mem_Icc.mp hi).1
    exact this.ne' hi0

theorem OMA.solution : type_of% @OMA.S_mo_334310_c2.main := by
  refine ⟨?_, examples⟩
  intro A ε ha hd
  refine ⟨?_, by simpa using growth ha hd 1 1, structureBound ha hd, moment A, ?_⟩
  · rintro rfl
    simp only [add_zero, Real.rpow_one, Nat.cast_le] at hd
    have := cauchy_davenport_of_isAddTorsionFree ha ha
    have := ha.card_pos
    omega
  · calc
      _ = (#A : ℝ) ^ 2 * (#A : ℝ) ^ 2 := by ring
      _ ≤ (#(A + A) : ℝ) * addEnergy A A := by
        exact_mod_cast le_card_add_mul_addEnergy A A
      _ ≤ _ := mul_le_mul_of_nonneg_right hd (by positivity)
