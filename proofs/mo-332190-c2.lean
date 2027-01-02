import OMAStatements.S_mo_332190_c2

open Polynomial OMA.S_mo_332190_c2

namespace RothCounterexample

/-- 次数增长时保持系数不变，让一次项与常数项在 1/2 处相消。 -/
noncomputable def F (n : ℕ) : ℤ[X] :=
  X ^ n + (C 4 * X + C (-2))

variable {n : ℕ}

lemma lower_degree (hn : 1 < n) : (C 4 * X + C (-2) : ℤ[X]).degree < n := by
  have h : (C 4 * X : ℤ[X]).degree = 1 := degree_C_mul_X (by norm_num)
  rw [degree_add_C (by rw [h]; exact zero_lt_one), h]
  exact_mod_cast hn

lemma monic_F (hn : 1 < n) : (F n).Monic :=
  monic_X_pow_add (lower_degree hn)

lemma degree_F (hn : 1 < n) : (F n).natDegree = n := by
  apply natDegree_eq_of_degree_eq_some
  rw [F, degree_add_eq_left_of_degree_lt, degree_X_pow]
  rw [degree_X_pow]
  exact lower_degree hn

lemma coeff_F (i : ℕ) : (F n).coeff i =
    (if i = n then 1 else 0) +
      (4 * (if 1 = i then 1 else 0) + (if i = 0 then -2 else 0)) := by
  simp only [F, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]

lemma irreducible_F (hn : 1 < n) : Irreducible (F n) := by
  have h0 : 0 < n := by omega
  have he : (F n).IsEisensteinAt (Ideal.span ({2} : Set ℤ)) := by
    constructor
    · rw [(monic_F hn).leadingCoeff, Ideal.mem_span_singleton]
      norm_num
    · intro i hi
      rw [degree_F hn] at hi
      rw [Ideal.mem_span_singleton, coeff_F, if_neg hi.ne]
      split_ifs <;> norm_num
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      norm_num [coeff_F, h0.ne]
  apply he.irreducible _ (monic_F hn).isPrimitive (by rwa [degree_F hn])
  rw [Ideal.span_singleton_prime (by norm_num)]
  exact Int.prime_two

lemma sum_F (hn : 1 < n) : (F n).sum (fun _ a => ‖a‖) = 7 := by
  have hs : (F n).support ⊆ ({0, 1, n} : Finset ℕ) := by
    intro i hi
    rw [mem_support_iff, coeff_F] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra! h
    simp [h.1, Ne.symm h.2.1, h.2.2] at hi
  rw [sum_def, Finset.sum_subset hs (by
    intro i _ hi
    rw [notMem_support_iff.mp hi, norm_zero])]
  have h0 : 0 ≠ n := by omega
  norm_num [Finset.sum_insert, coeff_F, h0, hn.ne, Ne.symm h0, hn.ne', Int.norm_eq_abs]

lemma naive_le (_hn : 1 < n) : naiveHeight (F n) ≤ 7 := by
  obtain ⟨i, hi⟩ := (F n).exists_eq_supNorm
  rw [naiveHeight, hi, coeff_F]
  split_ifs <;> norm_num [Int.norm_eq_abs]

lemma weil_le (hn : 1 < n) : weilHeight (F n) ≤ 7 := by
  have hv : Isometry (algebraMap ℤ ℂ) := Complex.isometry_intCast
  unfold weilHeight
  refine le_trans (Real.rpow_le_self_of_one_le
    ((monic_F hn).one_le_mapMahlerMeasure _ hv) ?_) ?_
  · rw [degree_F hn]
    exact div_le_self zero_le_one (by exact_mod_cast hn.le)
  · exact ((F n).mapMahlerMeasure_le_sum_norm_coeff _ hv).trans_eq (sum_F hn)

/-- 在 (0, 1/2] 上取根。由首一性，有理根只能是整数。 -/
lemma close_root (hn : 1 < n) :
    ∃ α : ℝ, aeval α (F n) = 0 ∧ Irrational α ∧ |α - 1 / 2| ≤ (1 / 2 : ℝ) ^ n := by
  have h0 : n ≠ 0 := by omega
  let g : ℝ → ℝ := fun x => x ^ n + (4 * x + -2)
  have hc : Continuous g := by unfold g; fun_prop
  have hz : g 0 < 0 := by norm_num [g, zero_pow h0]
  have hr : 0 ≤ g (1 / 2) := by
    unfold g
    have hp : 0 < (1 / 2 : ℝ) ^ n := by positivity
    linarith
  obtain ⟨α, ⟨ha, hb⟩, he⟩ := intermediate_value_Icc
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) hc.continuousOn (show 0 ∈ Set.Icc _ _ from ⟨hz.le, hr⟩)
  have ha' : 0 < α := lt_of_le_of_ne ha (by intro h; rw [← h] at he; exact hz.ne he)
  change α ^ n + (4 * α + -2) = 0 at he
  refine ⟨α, ?_, ?_, ?_⟩
  · simp only [F, map_add, map_mul, map_pow, aeval_X, aeval_C]
    simpa using he
  · rintro ⟨r, hrα⟩
    have hr0 : aeval r (F n) = 0 := by
      rw [← hrα] at he
      have hr' : r ^ n + (4 * r + -2) = 0 := by exact_mod_cast he
      simp only [F, map_add, map_mul, map_pow, aeval_X, aeval_C]
      simpa using hr'
    obtain ⟨z, hz', _⟩ := exists_integer_of_is_root_of_monic (monic_F hn) hr0
    have hza : (z : ℝ) = α := by simpa [hz'] using hrα
    have hz0 : 0 < z := by exact_mod_cast (show (0 : ℝ) < z by rwa [hza])
    have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hb)]
    linarith [pow_le_pow_left₀ ha hb n, pow_nonneg ha n]

/-- 固定既约分数 1/2。高度有界迫使所有 c(α) 有同一个正下界。 -/
lemma failure (H : ℤ[X] → ℝ) (hH : ∀ n : ℕ, 1 < n → 0 ≤ H (F n) ∧ H (F n) ≤ 7) :
    ¬ uniformBound H := by
  rintro ⟨A, k, c, hA, h⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < (2 * Real.log 2) ^ 2 := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one
    (show 0 < A / 7 ^ k / (2 * Real.log 2) ^ 2 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  let n := m + 2
  have hn : 1 < n := by unfold n; omega
  obtain ⟨α, he, hi, hclose⟩ := close_root hn
  obtain ⟨hc, hcA, hfrac⟩ := h α (F n) (monic_F hn).isPrimitive (irreducible_F hn) he hi
  obtain ⟨hl, hu⟩ := hH n hn
  have hc' : A / 7 ^ k ≤ c α := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 7 ^ k)).2
    exact hcA.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu k) hc.le)
  have hf := hfrac 1 2 (by decide) (by decide)
  norm_num at hf
  exact (lt_irrefl (A / 7 ^ k / (2 * Real.log 2) ^ 2)) (calc
    A / 7 ^ k / (2 * Real.log 2) ^ 2 ≤ c α / (2 * Real.log 2) ^ 2 :=
      div_le_div_of_nonneg_right hc' hD.le
    _ < |α - 1 / 2| := hf
    _ ≤ (1 / 2 : ℝ) ^ n := hclose
    _ ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold n; omega)
    _ < _ := hm)

end RothCounterexample

open RothCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332190_c2.main) := by
  rintro (h | h)
  · exact failure naiveHeight (fun n hn => ⟨(F n).supNorm_nonneg, naive_le hn⟩) h
  · apply failure weilHeight _ h
    intro n hn
    refine ⟨?_, weil_le hn⟩
    exact Real.rpow_nonneg ((F n).mapMahlerMeasure_nonneg _) _
