import OMAStatements.S_arxiv_2406_18855_c2
import Mathlib

namespace P2406
open OMA.S_arxiv_2406_18855_c2 Filter Topology Finset

section perm
variable {N : ℕ}

/-- elementary symmetric sum -/
noncomputable def es (s : Fin N → ℝ) (k : ℕ) : ℝ := ∑ T ∈ powersetCard k univ, ∏ i ∈ T, s i

noncomputable def G (s : Fin N → ℝ) (T : Finset (Fin N)) : ℝ := ∑ p : Equiv.Perm (Fin N), ∏ i ∈ T, s (p i)

lemma G_map (s : Fin N → ℝ) (T : Finset (Fin N)) (t : Equiv.Perm (Fin N)) : G s (T.map t.toEmbedding) = G s T := by
  unfold G
  rw [← Equiv.sum_comp (Equiv.mulRight t⁻¹)]
  refine sum_congr rfl fun p _ => ?_
  rw [prod_map]
  simp

lemma G_card (s : Fin N → ℝ) {T T' : Finset (Fin N)} (h : T.card = T'.card) : G s T = G s T' := by
  have h1 : Fintype.card T = Fintype.card T' := by simpa using h
  let f : T ≃ T' := Fintype.equivOfCardEq h1
  let t : Equiv.Perm (Fin N) := f.extendSubtype
  have h2 : T.map t.toEmbedding = T' := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
      have : t x = f ⟨x, hx⟩ := Equiv.extendSubtype_apply_of_mem f x hx
      show t x ∈ T'
      rw [this]; exact (f ⟨x, hx⟩).2
    · rw [card_map, h]
  rw [← h2, G_map]

lemma G_val (s : Fin N → ℝ) (T : Finset (Fin N)) :
    (N.choose T.card : ℝ) * G s T = N.factorial * es s T.card := by
  have h1 : ∑ T' ∈ powersetCard T.card (univ : Finset (Fin N)), G s T' = (N.choose T.card : ℝ) * G s T := by
    rw [sum_congr rfl fun T' hT' => G_card s (mem_powersetCard.1 hT').2]
    simp
  rw [← h1]
  unfold G
  rw [sum_comm]
  have h2 : ∀ p : Equiv.Perm (Fin N), ∑ T' ∈ powersetCard T.card (univ : Finset (Fin N)), ∏ i ∈ T', s (p i) =
      es s T.card := by
    intro p
    have h3 : powersetCard T.card (univ : Finset (Fin N)) =
        (powersetCard T.card (univ : Finset (Fin N))).map (mapEmbedding p.toEmbedding).toEmbedding := by
      rw [← powersetCard_map]; simp
    unfold es
    conv_rhs => rw [h3, sum_map]
    refine sum_congr rfl fun T' _ => ?_
    simp [mapEmbedding_apply, prod_map]
  rw [sum_congr rfl fun p _ => h2 p]
  simp [Fintype.card_perm]

lemma perm_avg (s : Fin N → ℝ) (q : ℝ) :
    (1 / N.factorial : ℝ) * ∑ p : Equiv.Perm (Fin N), ∏ i, (1 + q * s i * s (p i)) =
      ∑ k ∈ range (N + 1), q ^ k * es s k ^ 2 / N.choose k := by
  have hN : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  have h1 : ∑ p : Equiv.Perm (Fin N), ∏ i, (1 + q * s i * s (p i)) =
      ∑ T ∈ (univ : Finset (Fin N)).powerset, q ^ T.card * (∏ i ∈ T, s i) * G s T := by
    simp only [prod_one_add, G]
    rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [prod_mul_distrib, prod_mul_distrib, prod_const]
  rw [h1, sum_powerset, mul_sum]
  simp only [card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k hk => ?_
  have hc : (N.choose k : ℝ) ≠ 0 := by
    have := Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hk))
    exact_mod_cast this.ne'
  have h2 : ∀ T ∈ powersetCard k (univ : Finset (Fin N)), q ^ T.card * (∏ i ∈ T, s i) * G s T =
      (∏ i ∈ T, s i) * (q ^ k * (N.factorial * es s k / N.choose k)) := by
    intro T hT
    have h3 := G_val s T
    rw [(mem_powersetCard.1 hT).2] at h3 ⊢
    rw [← h3]; field_simp
  rw [sum_congr rfl h2, ← sum_mul]
  change _ * (es s k * _) = _
  field_simp
end perm

section sign
open Polynomial

lemma es_coeff {N : ℕ} (s : Fin N → ℝ) (k : ℕ) : (∏ i, (1 + C (s i) * X : ℝ[X])).coeff k = es s k := by
  rw [prod_one_add, finsetSum_coeff]
  have h : ∀ T ∈ (univ : Finset (Fin N)).powerset, (∏ i ∈ T, (C (s i) * X : ℝ[X])).coeff k =
      if T.card = k then ∏ i ∈ T, s i else 0 := by
    intro T _
    rw [prod_mul_distrib, prod_const, ← map_prod, coeff_C_mul, coeff_X_pow]
    by_cases h : T.card = k
    · simp [h]
    · simp [h, Ne.symm h]
  rw [sum_congr rfl h, ← sum_filter, es, powersetCard_eq_filter]

noncomputable def sg (m : ℕ) (i : Fin (2 * m)) : ℝ := if (i : ℕ) < m then 1 else -1

lemma prod_sg (m : ℕ) : ∏ i, (1 + C (sg m i) * X : ℝ[X]) = (1 - X ^ 2) ^ m := by
  have h1 : ∏ i : Fin (2 * m), (1 + C (sg m i) * X : ℝ[X]) =
      ∏ i ∈ range (2 * m), (1 + C (if i < m then (1 : ℝ) else -1) * X : ℝ[X]) :=
    Fin.prod_univ_eq_prod_range (fun i => (1 + C (if i < m then (1 : ℝ) else -1) * X : ℝ[X])) (2 * m)
  rw [h1, two_mul, prod_range_add]
  have h2 : ∏ i ∈ range m, (1 + C (if i < m then (1 : ℝ) else -1) * X : ℝ[X]) = (1 + X) ^ m := by
    rw [prod_congr rfl (g := fun _ => (1 + X : ℝ[X])) fun i hi => by rw [if_pos (mem_range.1 hi)]; simp]
    simp
  have h3 : ∏ i ∈ range m, (1 + C (if m + i < m then (1 : ℝ) else -1) * X : ℝ[X]) = (1 - X) ^ m := by
    rw [prod_congr rfl (g := fun _ => (1 - X : ℝ[X])) fun i hi => by rw [if_neg (by omega)]; simp [sub_eq_add_neg]]
    simp
  rw [h2, h3, ← mul_pow]; ring

lemma sq_expand (m : ℕ) : ((1 - X ^ 2) ^ m : ℝ[X]) = ∑ j ∈ range (m + 1), C ((-1) ^ j * (m.choose j : ℝ)) * X ^ (2 * j) := by
  rw [sub_eq_neg_add, add_pow]
  refine sum_congr rfl fun j _ => ?_
  rw [neg_pow, ← pow_mul]; simp; ring

lemma es_sg_even (m k : ℕ) (hk : k ≤ m) : es (sg m) (2 * k) ^ 2 = (m.choose k : ℝ) ^ 2 := by
  rw [← es_coeff, prod_sg, sq_expand, finsetSum_coeff]
  rw [sum_eq_single k]
  · rw [coeff_C_mul, coeff_X_pow]; simp [mul_pow, ← pow_mul, mul_comm k 2]
  · intro j _ hj
    rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  · intro h; exact absurd (mem_range.2 (by omega)) h

lemma es_sg_odd (m k : ℕ) : es (sg m) (2 * k + 1) = 0 := by
  rw [← es_coeff, prod_sg, sq_expand, finsetSum_coeff]
  exact sum_eq_zero fun j _ => by rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
end sign

lemma e_pt (m : ℕ) (i : Fin (2 * m)) : e (((i : ℕ) + 1 : ℝ) / (2 * m : ℕ)) = sg m i := by
  have hm : 0 < m := by have := i.isLt; omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold e sg
  have : ((i : ℕ) + 1 : ℝ) / (2 * m : ℕ) ≤ 1 / 2 ↔ (i : ℕ) < m := by
    rw [div_le_div_iff₀ (by push_cast; positivity) two_pos]
    constructor
    · intro h
      have h2 : ((i : ℕ) + 1) * 2 ≤ 1 * (2 * m) := by exact_mod_cast h
      omega
    · intro h
      have h2 : ((i : ℕ) + 1) * 2 ≤ 1 * (2 * m) := by omega
      exact_mod_cast h2
  simp only [this]

lemma formula (q : ℝ) (m : ℕ) :
    D q (2 * m) = ∑ k ∈ range (m + 1), (m.choose k : ℝ) ^ 2 / ((2 * m).choose (2 * k)) * q ^ (2 * k) := by
  have h1 : D q (2 * m) = (1 / (2 * m).factorial : ℝ) *
      ∑ p : Equiv.Perm (Fin (2 * m)), ∏ i, (1 + q * sg m i * sg m (p i)) := by
    unfold D r
    simp only [e_pt]
  rw [h1, perm_avg]
  have h2 : ∀ M : ℕ, ∀ f : ℕ → ℝ, (∀ k, f (2 * k + 1) = 0) →
      ∑ k ∈ range (2 * M + 1), f k = ∑ k ∈ range (M + 1), f (2 * k) := by
    intro M f hf
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, hf, add_zero,
        sum_range_succ _ (M + 1)]
      rfl
  rw [h2 m _ fun k => by rw [es_sg_odd]; simp]
  refine sum_congr rfl fun k hk => ?_
  rw [es_sg_even m k (by have := mem_range.1 hk; omega)]; ring

/-! the limit -/

lemma cb_ratio (k : ℕ) : Tendsto (fun m : ℕ => ((m.centralBinom : ℕ) : ℝ) / ((m + k).centralBinom : ℕ)) atTop
    (𝓝 ((1 / 4) ^ k)) := by
  have h1 : Tendsto (fun m : ℕ => ((m.centralBinom : ℕ) : ℝ) / ((m + 1).centralBinom : ℕ)) atTop (𝓝 (1 / 4)) := by
    have h2 : ∀ m : ℕ, ((m.centralBinom : ℕ) : ℝ) / ((m + 1).centralBinom : ℕ) = 1 / 4 + 1 / 8 * (1 / ((m : ℝ) + 1 / 2)) := by
      intro m
      have h3 : ((m : ℝ) + 1) * ((m + 1).centralBinom : ℕ) = 2 * (2 * m + 1) * (m.centralBinom : ℕ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ m
      have h4 : ((m.centralBinom : ℕ) : ℝ) ≠ 0 := by exact_mod_cast m.centralBinom_ne_zero
      have h5 : (((m + 1).centralBinom : ℕ) : ℝ) = 2 * (2 * m + 1) * (m.centralBinom : ℕ) / ((m : ℝ) + 1) := by
        rw [← h3]; field_simp
      rw [h5]; field_simp; ring
    simp only [h2]
    have h6 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1 / 2)) atTop (𝓝 0) := by
      simp only [one_div]
      exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have h7 := (h6.const_mul (1 / 8)).const_add (1 / 4)
    rwa [mul_zero, add_zero] at h7
  induction k with
  | zero =>
    have : ∀ m : ℕ, ((m.centralBinom : ℕ) : ℝ) / ((m + 0).centralBinom : ℕ) = 1 := fun m =>
      div_self (by exact_mod_cast m.centralBinom_ne_zero)
    simp only [this]; simp
  | succ k ih =>
    have h2 := ih.mul (h1.comp (tendsto_add_atTop_nat k))
    rw [pow_succ]
    refine h2.congr fun m => ?_
    have h4 : (((m + k).centralBinom : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (m + k).centralBinom_ne_zero
    simp only [Function.comp, ← add_assoc]; field_simp

lemma coef (m k : ℕ) (hk : k ≤ m) : (m.choose k : ℝ) ^ 2 / ((2 * m).choose (2 * k)) =
    (k.centralBinom : ℕ) * (((m - k).centralBinom : ℕ) / (m.centralBinom : ℕ)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show k + j - k = j by omega]
  simp only [Nat.centralBinom_eq_two_mul_choose]
  rw [Nat.cast_choose ℝ (show k ≤ k + j by omega), Nat.cast_choose ℝ (show 2 * k ≤ 2 * (k + j) by omega),
    Nat.cast_choose ℝ (show k ≤ 2 * k by omega), Nat.cast_choose ℝ (show j ≤ 2 * j by omega),
    Nat.cast_choose ℝ (show k + j ≤ 2 * (k + j) by omega)]
  rw [show k + j - k = j by omega, show 2 * (k + j) - 2 * k = 2 * j by omega, show 2 * k - k = k by omega,
    show 2 * j - j = j by omega, show 2 * (k + j) - (k + j) = k + j by omega]
  have f := fun n : ℕ => (show (n.factorial : ℝ) ≠ 0 by exact_mod_cast n.factorial_ne_zero)
  have f1 := f k; have f2 := f j; have f3 := f (k + j); have f4 := f (2 * k); have f5 := f (2 * j)
  have f6 := f (2 * (k + j))
  field_simp

lemma coef_le (m k : ℕ) (hk : k ≤ m) : (m.choose k : ℝ) ^ 2 / ((2 * m).choose (2 * k)) ≤ 1 := by
  have h0 : 0 < (2 * m).choose (2 * k) := Nat.choose_pos (by omega)
  rw [div_le_one (by exact_mod_cast h0)]
  have h1 : m.choose k * m.choose k ≤ (2 * m).choose (2 * k) := by
    rw [two_mul m, Nat.add_choose_eq]
    exact single_le_sum (f := fun ij : ℕ × ℕ => m.choose ij.1 * m.choose ij.2) (fun _ _ => Nat.zero_le _)
      (show (k, k) ∈ antidiagonal (2 * k) by simp [two_mul])
  rw [pow_two]; exact_mod_cast h1

lemma mc (k : ℕ) : Ring.multichoose (1 / 2 : ℝ) k = (k.centralBinom : ℕ) * (1 / 4) ^ k := by
  have h : (k.factorial : ℝ) * ((k.centralBinom : ℕ) * (1 / 4) ^ k) = (ascPochhammer ℝ k).eval (1 / 2) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ← ih, Nat.factorial_succ, pow_succ]
      have h3 : ((k : ℝ) + 1) * ((k + 1).centralBinom : ℕ) = 2 * (2 * k + 1) * (k.centralBinom : ℕ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ k
      push_cast
      linear_combination (k.factorial : ℝ) * (1 / 4) ^ k * (1 / 4) * h3
  have h2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) k
  rw [Polynomial.ascPochhammer_smeval_eq_eval, ← h, nsmul_eq_mul] at h2
  exact mul_left_cancel₀ (by exact_mod_cast k.factorial_ne_zero) h2

lemma gen {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun k : ℕ => ((k.centralBinom : ℕ) : ℝ) * (1 / 4) ^ k * x ^ k) (1 / √(1 - x)) := by
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum (y := x) (by
    simp [enorm_eq_nnnorm, ← NNReal.coe_lt_coe, abs_of_nonneg h0, h1])
  rw [zero_add, ← Real.sqrt_eq_rpow] at h
  refine h.congr_fun ?_ |> id
  intro k
  rw [← mc, Ring.multichoose_eq]
  simp [FormalMultilinearSeries.ofScalars, mul_comm]

lemma lim {q : ℝ} (h1 : -1 < q) (h2 : q < 1) : Tendsto (fun m => D q (2 * m)) atTop (𝓝 (1 / √(1 - q ^ 2))) := by
  have hq : q ^ 2 < 1 := by nlinarith
  have hs := gen (sq_nonneg q) hq
  rw [← hs.tsum_eq]
  let F : ℕ → ℕ → ℝ := fun m k =>
    if k ≤ m then (m.choose k : ℝ) ^ 2 / ((2 * m).choose (2 * k)) * q ^ (2 * k) else 0
  have hF : ∀ m, D q (2 * m) = ∑' k, F m k := by
    intro m
    rw [formula, tsum_eq_sum (s := range (m + 1))]
    · exact sum_congr rfl fun k hk => by simp only [F]; rw [if_pos (by have := mem_range.1 hk; omega)]
    · intro k hk; simp only [F]; rw [if_neg (by have := mt mem_range.2 hk; omega)]
  simp only [hF]
  apply tendsto_tsum_of_dominated_convergence (bound := fun k => (q ^ 2) ^ k)
    (summable_geometric_of_lt_one (sq_nonneg q) hq)
  · intro k
    have h3 := ((cb_ratio k).const_mul ((k.centralBinom : ℕ) : ℝ)).mul_const ((q ^ 2) ^ k)
    rw [← tendsto_add_atTop_iff_nat k]
    refine h3.congr fun m => ?_
    simp only [F]
    rw [if_pos (by omega), coef _ _ (by omega), show m + k - k = m by omega, pow_mul]
  · refine Eventually.of_forall fun m k => ?_
    simp only [F]
    split_ifs with h
    · rw [Real.norm_of_nonneg (by rw [pow_mul]; positivity), pow_mul]
      exact mul_le_of_le_one_left (by positivity) (coef_le m k h)
    · simp; positivity

/-! the kernel -/
open MeasureTheory

lemma e_meas : Measurable e := Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma e_sq (x : ℝ) : e x ^ 2 = 1 := by unfold e; split_ifs <;> norm_num

lemma e_bd (x : ℝ) : ‖e x‖ ≤ 1 := by unfold e; split_ifs <;> simp

lemma e_mul_int {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 1) :
    IntervalIntegrable (fun y => e y * u y) volume 0 1 := by
  rw [intervalIntegrable_iff] at hu ⊢
  exact hu.bdd_mul e_meas.aestronglyMeasurable (ae_of_all _ e_bd)

lemma e_int : ∫ y in (0 : ℝ)..1, e y = 0 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable e volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    have : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.uIoc a b) := by
      rw [← intervalIntegrable_iff]; exact intervalIntegrable_const
    simpa [IntegrableOn] using Integrable.bdd_mul this e_meas.aestronglyMeasurable (ae_of_all _ e_bd)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 2)) (hi (1 / 2) 1)]
  have h1 : ∫ y in (0 : ℝ)..(1 / 2), e y = ∫ y in (0 : ℝ)..(1 / 2), (1 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    refine ae_of_all _ fun y hy => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hy
    exact if_pos hy.2
  have h2 : ∫ y in (1 / 2 : ℝ)..1, e y = ∫ y in (1 / 2 : ℝ)..1, (-1 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    refine ae_of_all _ fun y hy => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hy
    exact if_neg (not_le.2 hy.1)
  rw [h1, h2]; simp; norm_num

lemma op (q : ℝ) (u : ℝ → ℝ) (x : ℝ) (hu : IntervalIntegrable u volume 0 1) :
    ∫ y in (0 : ℝ)..1, r q x y * u y = (∫ y in (0 : ℝ)..1, u y) + q * (∫ y in (0 : ℝ)..1, e y * u y) * e x := by
  have h1 : ∀ y, r q x y * u y = u y + q * e x * (e y * u y) := fun y => by unfold r; ring
  simp only [h1]
  rw [intervalIntegral.integral_add hu ((e_mul_int hu).const_mul _), intervalIntegral.integral_const_mul]
  ring

end P2406

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_18855_c2.main := by
  intro q h1 h2
  refine ⟨fun m _ => P2406.formula q m, P2406.lim h1 h2, fun x => ?_, fun u x hu => P2406.op q u x hu, P2406.e_int, ?_⟩
  · have := P2406.op q (fun _ => 1) x intervalIntegrable_const
    simpa [P2406.e_int] using this
  · simp [P2406.e_sq]
