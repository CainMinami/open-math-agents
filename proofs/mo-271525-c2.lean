import OMAStatements.S_mo_271525_c2
import Mathlib

namespace P271525
open OMA.S_mo_271525_c2 MeasureTheory ProbabilityTheory Polynomial

section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
  {X : Fin N → Ω → ℕ} {p : Fin N → ℝ}

theorem step {Y S : Ω → ℕ} (hY : Measurable Y) (hS : Measurable S) (hi : IndepFun Y S μ) {q : ℝ}
    (h1 : μ.real {ω | Y ω = 1} = q) (h0 : μ.real {ω | Y ω = 0} = 1 - q) (k : ℕ) :
    μ.real {ω | Y ω + S ω = k} =
      (1 - q) * μ.real {ω | S ω = k} + q * μ.real {ω | S ω + 1 = k} := by
  have m : ∀ (Z : Ω → ℕ), Measurable Z → ∀ s : Set ℕ, MeasurableSet (Z ⁻¹' s) :=
    fun Z hZ s => hZ (MeasurableSet.of_discrete)
  have hd01 : Disjoint (Y ⁻¹' {0}) (Y ⁻¹' {1}) := by
    rw [Set.disjoint_left]; intro ω h h'
    have a : Y ω = 0 := h
    have b : Y ω = 1 := h'
    omega
  have hfull : μ.real (Y ⁻¹' {0} ∪ Y ⁻¹' {1}) = 1 := by
    rw [measureReal_union hd01 (m Y hY _)]
    change μ.real {ω | Y ω = 0} + μ.real {ω | Y ω = 1} = 1
    rw [h1, h0]; ring
  have hae : ∀ᵐ ω ∂μ, ω ∈ Y ⁻¹' {0} ∪ Y ⁻¹' {1} := by
    have := measureReal_compl (μ := μ) ((m Y hY {0}).union (m Y hY {1}))
    rw [hfull, probReal_univ, sub_self] at this
    exact mem_ae_iff.2 ((measureReal_eq_zero_iff).1 this)
  have e : μ.real {ω | Y ω + S ω = k} =
      μ.real ((Y ⁻¹' {0} ∩ S ⁻¹' {k}) ∪ (Y ⁻¹' {1} ∩ S ⁻¹' {s | s + 1 = k})) := by
    refine measureReal_congr ?_
    filter_upwards [hae] with ω hω
    apply propext
    change Y ω + S ω = k ↔ (Y ω = 0 ∧ S ω = k) ∨ (Y ω = 1 ∧ S ω + 1 = k)
    have : Y ω = 0 ∨ Y ω = 1 := hω
    omega
  rw [e, measureReal_union (hd01.mono Set.inter_subset_left Set.inter_subset_left)
    ((m Y hY _).inter (m S hS _))]
  have f : ∀ s t : Set ℕ, μ.real (Y ⁻¹' s ∩ S ⁻¹' t) = μ.real (Y ⁻¹' s) * μ.real (S ⁻¹' t) := by
    intro s t
    rw [measureReal_def, hi.measure_inter_preimage_eq_mul s t MeasurableSet.of_discrete MeasurableSet.of_discrete,
      ENNReal.toReal_mul]
    rfl
  rw [f, f]
  change μ.real {ω | Y ω = 0} * _ + μ.real {ω | Y ω = 1} * _ = _
  rw [h1, h0]
  rfl

theorem law_coeff (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (h : ∀ i, μ.real {ω | X i ω = 1} = p i ∧ μ.real {ω | X i ω = 0} = 1 - p i) (A : Finset (Fin N)) :
    ∀ k, law μ X A k = (∏ i ∈ A, (C (1 - p i) + C (p i) * Polynomial.X)).coeff k := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [law]
    · have : ¬ 0 = k := by omega
      simp [law, this, coeff_one, hk.ne']
  | insert a A ha ih =>
    intro k
    have hind : IndepFun (X a) (fun ω => ∑ i ∈ A, X i ω) μ := by
      have := (hi.indepFun_finsetSum_of_notMem hX ha).symm
      convert this using 1
      ext ω; simp
    have hs := step (hX a) (Finset.measurable_fun_sum A fun i _ => hX i) hind (h a).1 (h a).2 k
    have e : law μ X (insert a A) k = μ.real {ω | X a ω + ∑ i ∈ A, X i ω = k} := by
      simp only [law, Finset.sum_insert ha]
    rw [e, hs, Finset.prod_insert ha, add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul]
    have i0 : μ.real {ω | ∑ i ∈ A, X i ω = k} = law μ X A k := rfl
    rw [i0, ih]
    congr 2
    rcases k with _ | k
    · simp
    · rw [coeff_X_mul, ← ih]
      simp [law]
end

theorem fourier {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M) {j k : ℕ} (hj : j < M) (hk : k < M) :
    ∑ l ∈ Finset.range M, (ζ ^ (l * k))⁻¹ * (ζ ^ l) ^ j = if j = k then (M : ℂ) else 0 := by
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  have e : ∀ l, (ζ ^ (l * k))⁻¹ * (ζ ^ l) ^ j = (ζ ^ j / ζ ^ k) ^ l := by
    intro l
    rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm l k, mul_comm l j]
    field_simp
  simp only [e]
  split_ifs with h
  · subst h
    simp [div_self (pow_ne_zero j hz)]
  · have h1 : ζ ^ j / ζ ^ k - 1 ≠ 0 := by
      rw [sub_ne_zero, Ne, div_eq_one_iff_eq (pow_ne_zero k hz)]
      exact fun h' => h (hζ.pow_inj hj hk h')
    have h2 := mul_geom_sum (ζ ^ j / ζ ^ k) M
    have h3 : (ζ ^ j / ζ ^ k) ^ M = 1 := by
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm j, mul_comm k, pow_mul, pow_mul, hζ.pow_eq_one]
      simp
    rw [h3, sub_self] at h2
    exact (mul_eq_zero.1 h2).resolve_left h1

theorem dft {N M : ℕ} (p : Fin N → ℝ) {ζ : ℂ} (hM : N < M) (hζ : IsPrimitiveRoot ζ M) {k : ℕ} (hk : k < M) :
    (((∏ i, (C (1 - p i) + C (p i) * Polynomial.X)).coeff k : ℝ) : ℂ) =
      (1 / M) * ∑ l ∈ Finset.range M, (ζ ^ (l * k))⁻¹ * ∏ i, (1 - (p i : ℂ) + p i * ζ ^ l) := by
  set Q : ℝ[X] := ∏ i, (C (1 - p i) + C (p i) * Polynomial.X) with hQ
  have hdeg : Q.natDegree < M := by
    refine lt_of_le_of_lt ((natDegree_prod_le _ _).trans (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_)) (by simpa using hM)
    change natDegree (C (1 - p i) + C (p i) * Polynomial.X) ≤ 1
    compute_degree
  have hev : ∀ z : ℂ, ∏ i, (1 - (p i : ℂ) + p i * z) = ∑ j ∈ Finset.range M, ((Q.coeff j : ℝ) : ℂ) * z ^ j := by
    intro z
    have h1 : (Q.map Complex.ofRealHom).eval z = ∏ i, (1 - (p i : ℂ) + p i * z) := by
      rw [hQ, Polynomial.map_prod, eval_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp
    rw [← h1, eval_eq_sum_range' (lt_of_le_of_lt natDegree_map_le hdeg)]
    simp
  have hM0 : (M : ℂ) ≠ 0 := by
    have : M ≠ 0 := by omega
    exact_mod_cast this
  have : ∑ l ∈ Finset.range M, (ζ ^ (l * k))⁻¹ * ∏ i, (1 - (p i : ℂ) + p i * ζ ^ l) = M * ((Q.coeff k : ℝ) : ℂ) := by
    simp only [hev, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ j ∈ Finset.range M, ∑ l ∈ Finset.range M, (ζ ^ (l * k))⁻¹ * (((Q.coeff j : ℝ) : ℂ) * (ζ ^ l) ^ j) =
        if j = k then (M : ℂ) * ((Q.coeff k : ℝ) : ℂ) else 0 := by
      intro j hj
      have h2 := fourier hζ (Finset.mem_range.1 hj) hk
      calc _ = ((Q.coeff j : ℝ) : ℂ) * ∑ l ∈ Finset.range M, (ζ ^ (l * k))⁻¹ * (ζ ^ l) ^ j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
        _ = _ := by
            rw [h2]
            split_ifs with h
            · rw [h]; ring
            · ring
    rw [Finset.sum_congr rfl this]
    simp [hk]
  rw [this]
  field_simp

theorem esymm {N : ℕ} (p : Fin N → ℝ) (hp : ∀ i, p i ≠ 1) (k : ℕ) :
    (∏ i, (C (1 - p i) + C (p i) * Polynomial.X)).coeff k =
      (∏ i, (1 - p i)) * ∑ s ∈ Finset.powersetCard k Finset.univ, ∏ i ∈ s, p i / (1 - p i) := by
  classical
  have h1 : ∀ i, C (1 - p i) + C (p i) * Polynomial.X = C (1 - p i) * (1 + C (p i / (1 - p i)) * Polynomial.X) := by
    intro i
    have : 1 - p i ≠ 0 := sub_ne_zero.2 (hp i).symm
    rw [mul_add, mul_one, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ this]
  simp only [h1]
  rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul, Finset.prod_one_add, finsetSum_coeff]
  congr 1
  rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, coeff_C_mul, coeff_X_pow]
  by_cases h : s.card = k
  · simp [h]
  · simp [h, Ne.symm h]

end P271525

theorem OMA.solution : type_of% @OMA.S_mo_271525_c2.main := by
  intro Ω _ μ _ N X p hX hi h
  have hl := P271525.law_coeff hX hi h
  refine ⟨hl, fun A B hAB k => ?_, fun M ζ hM hζ k hk => ?_, fun hp k => ?_⟩
  · rw [hl, Finset.prod_union hAB, Polynomial.coeff_mul]
    exact Finset.sum_congr rfl fun ij _ => by rw [hl, hl]
  · rw [hl]; exact P271525.dft p hM hζ hk
  · rw [hl]; exact P271525.esymm p hp k
