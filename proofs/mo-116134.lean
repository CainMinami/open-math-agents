import OMAStatements.S_mo_116134
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic

/-!
# A counterexample to MathOverflow 116134

Choose an integer k greater than 2C + 1. For small radius r, use the
coefficients of (1 - X/r)^k as the atoms of the common coefficient law.
Requiring the first k + 1 coefficients to match gives a probability lower
bound independent of the total degree. At a sufficiently short arc the
matched terms are small, and taking r small controls every possible tail.
-/

open MeasureTheory
open scoped ENNReal

namespace ArcCounterexample

private noncomputable def coefficient (k : ℕ) (r : ℝ) (j : ℕ) : ℝ :=
  (k.choose j : ℝ) * (-1) ^ j / r ^ j

private theorem coefficient_ne_zero {k j : ℕ} {r : ℝ} (hr : 0 < r) (hj : j ≤ k) :
    coefficient k r j ≠ 0 := by
  unfold coefficient
  have hp : 0 < (k.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  positivity

private theorem coefficient_norm {k j i : ℕ} {r : ℝ} (hr : 0 < r) (z : ℂ) (hz₁ : ‖z‖ = 1) (hji : j ≤ i) :
    ‖((coefficient k r j : ℝ) : ℂ) * ((r : ℂ) * z) ^ i‖ =
      (k.choose j : ℝ) * r ^ (i - j) := by
  rw [norm_mul, norm_pow, norm_mul, hz₁, mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  unfold coefficient
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ k.choose j),
    abs_of_nonneg (by positivity : 0 ≤ r ^ j)]
  have hp : r ^ i = r ^ j * r ^ (i - j) := by rw [← pow_add, Nat.add_sub_of_le hji]
  rw [hp]
  field_simp

private theorem coefficient_eval {k i : ℕ} {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ((coefficient k r i : ℝ) : ℂ) * ((r : ℂ) * z) ^ i =
      (-z) ^ i * (k.choose i : ℂ) := by
  simp only [coefficient, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_neg, Complex.ofReal_one, mul_pow]
  rw [neg_eq_neg_one_mul z, mul_pow]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

private theorem choose_bound (k j : ℕ) : (k.choose j : ℝ) ≤ (2 : ℝ) ^ k := by
  exact_mod_cast Nat.choose_le_two_pow k j

private theorem atom_weight {k : ℕ} (g : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤
      ((PMF.uniformOfFintype (Fin (k + 1))).map g).toMeasure {g j} := by
  rw [PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete (measurableSet_singleton _)]
  calc
    _ = (PMF.uniformOfFintype (Fin (k + 1))).toMeasure {j} := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      simp [PMF.uniformOfFintype_apply]
    _ ≤ _ := measure_mono (by simp [Set.singleton_subset_iff])

private theorem support_weight {k : ℕ} (g : Fin (k + 1) → ℝ) :
    ((PMF.uniformOfFintype (Fin (k + 1))).map g).toMeasure (Set.range g) = 1 := by
  rw [PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete
    ((Set.finite_range g).measurableSet)]
  simp

private theorem zero_weight {k : ℕ} (g : Fin (k + 1) → ℝ) (hg : ∀ i, g i ≠ 0) :
    ((PMF.uniformOfFintype (Fin (k + 1))).map g).toMeasure {0} = 0 := by
  rw [PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete (measurableSet_singleton _)]
  simp [hg]

private theorem leading_sum {n k : ℕ} (hkn : k ≤ n) (r : ℝ) (hr : 0 < r) (z : ℂ)
    (a : Fin (n + 1) → ℝ) (ha : ∀ i : Fin (n + 1), i.val < k + 1 →
      a i = coefficient k r i.val) :
    (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => i.val < k + 1),
      (a i : ℂ) * ((r : ℂ) * z) ^ i.val) = (1 - z) ^ k := by
  calc
    _ = ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => i.val < k + 1),
        (-z) ^ i.val * (k.choose i.val : ℂ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ha i (Finset.mem_filter.mp hi).2, coefficient_eval hr]
    _ = ∑ i : Fin (n + 1), if i.val < k + 1 then
        (-z) ^ i.val * (k.choose i.val : ℂ) else 0 := Finset.sum_filter _ _
    _ = ∑ i ∈ Finset.range (n + 1), if i < k + 1 then
        (-z) ^ i * (k.choose i : ℂ) else 0 :=
      Fin.sum_univ_eq_sum_range (fun i => if i < k + 1 then (-z) ^ i * (k.choose i : ℂ) else 0) (n + 1)
    _ = ∑ i ∈ Finset.range (k + 1), (-z) ^ i * (k.choose i : ℂ) := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    _ = (1 - z) ^ k := by
      rw [sub_eq_add_neg, add_comm (1 : ℂ), add_pow]
      simp

private theorem tail_norm {n k : ℕ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (z : ℂ) (hz : ‖z‖ = 1) (a : Fin (n + 1) → ℝ)
    (ha : ∀ i : Fin (n + 1), ¬ i.val < k + 1 →
      ∃ j : Fin (k + 1), coefficient k r j.val = a i) :
    ‖∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => ¬ i.val < k + 1),
      (a i : ℂ) * ((r : ℂ) * z) ^ i.val‖ ≤ (n + 1 : ℝ) * (2 ^ k * r) := by
  let s := (Finset.univ : Finset (Fin (n + 1))).filter (fun i => ¬ i.val < k + 1)
  change ‖∑ i ∈ s, (a i : ℂ) * ((r : ℂ) * z) ^ i.val‖ ≤ _
  calc
    _ ≤ ∑ i ∈ s, ‖(a i : ℂ) * ((r : ℂ) * z) ^ i.val‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, (2 : ℝ) ^ k * r := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨j, hj⟩ := ha i (Finset.mem_filter.mp hi).2
      have hjk := j.isLt
      have hik := (Finset.mem_filter.mp hi).2
      have hjil : j.val < i.val := by omega
      rw [← hj, coefficient_norm hr z hz hjil.le]
      refine mul_le_mul (choose_bound k j.val) ?_ (by positivity) (by positivity)
      calc
        r ^ (i.val - j.val) ≤ r ^ 1 := pow_le_pow_of_le_one hr.le hr1 (by omega)
        _ = r := pow_one _
    _ = (s.card : ℝ) * (2 ^ k * r) := by simp
    _ ≤ _ := by
      have hs : s.card ≤ n + 1 := by simpa using Finset.card_le_univ s
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

open OMA.S_mo_116134

private lemma scale {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ B * x ≤ A / 2 := by
  obtain ⟨x, hx, h⟩ := exists_between (lt_min zero_lt_one (div_pos (half_pos ha) hb))
  exact ⟨x, hx, h.trans_le (min_le_left _ _),
    (le_div_iff₀' hb).mp (h.le.trans (min_le_right _ _))⟩

private theorem disproof : ¬ (type_of% @OMA.S_mo_116134.main) := by
  rintro ⟨C, hC, bound⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * C + 1)
  let n := (k + 1) ^ (k + 1) + k + 2
  have hkn : k ≤ n := by dsimp [n]; omega
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let A := Real.rpow (n : ℝ) (-C)
  let B := C ^ k
  have hA : 0 < A := Real.rpow_pos_of_pos hnpos _
  have hB : 0 < B := pow_pos hC _
  obtain ⟨ell, hell, hell1, hell_bound⟩ := scale hA hB
  let ε := A * Real.rpow ell (C * 2)
  have hε : 0 < ε := mul_pos hA (Real.rpow_pos_of_pos hell _)
  have head_small : (C * ell) ^ k ≤ ε / 2 := by
    have hpow : ell ^ k ≤ ell ^ (C * 2) * ell := by
      rw [← Real.rpow_natCast, ← Real.rpow_add_one hell.ne']
      exact Real.rpow_le_rpow_of_exponent_ge hell hell1.le (by linarith)
    calc
      _ = B * ell ^ k := mul_pow _ _ _
      _ ≤ B * (Real.rpow ell (C * 2) * ell) := mul_le_mul_of_nonneg_left hpow hB.le
      _ = (B * ell) * Real.rpow ell (C * 2) := by ring
      _ ≤ (A / 2) * Real.rpow ell (C * 2) :=
        mul_le_mul_of_nonneg_right hell_bound (Real.rpow_nonneg hell.le _)
      _ = ε / 2 := by dsimp [ε]; ring
  obtain ⟨r, hr, hr1, tail_small⟩ := scale hε (show (0 : ℝ) < (n + 1 : ℝ) * 2 ^ k by positivity)
  rw [mul_assoc] at tail_small
  let g := fun i : Fin (k + 1) => coefficient k r i.val
  let p := (PMF.uniformOfFintype (Fin (k + 1))).map g
  let μ : ProbabilityMeasure ℝ := ⟨p.toMeasure, inferInstance⟩
  have mu_zero : (μ : Measure ℝ) ({0} : Set ℝ) = 0 :=
    zero_weight g (fun i => coefficient_ne_zero hr (Nat.lt_succ_iff.mp i.isLt))
  let s (i : Fin (n + 1)) : Set ℝ :=
    if hi : i.val < k + 1 then {g ⟨i.val, hi⟩} else Set.range g
  let E := Set.pi Set.univ s
  have E_sub : E ⊆ smallOnArc n C r ell 2 := by
    intro a ha
    have mem (i : Fin (n + 1)) : a i ∈ s i := ha i (Set.mem_univ i)
    have front (i : Fin (n + 1)) (hi : i.val < k + 1) :
        a i = coefficient k r i.val := by
      have hm := mem i
      simpa only [s, dif_pos hi, g, Set.mem_singleton_iff] using hm
    have back (i : Fin (n + 1)) (hi : ¬ i.val < k + 1) :
        ∃ j : Fin (k + 1), coefficient k r j.val = a i := by
      have hm := mem i
      simpa only [s, dif_neg hi, g, Set.mem_range] using hm
    intro θ hθ
    let z := Complex.exp ((θ : ℂ) * Complex.I)
    have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hangle : ‖(1 : ℂ) - z‖ ≤ C * ell := by
      rw [norm_sub_rev]
      have ht := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
      rw [mul_comm Complex.I, Real.norm_eq_abs] at ht
      exact ht.trans hθ.le
    have htotal : ‖∑ i : Fin (n + 1), (a i : ℂ) * ((r : ℂ) * z) ^ i.val‖ ≤ ε := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 1) =>
        i.val < k + 1), leading_sum hkn r hr z a front]
      refine (norm_add_le _ _).trans ?_
      have hhead : ‖((1 : ℂ) - z) ^ k‖ ≤ ε / 2 := by
        rw [norm_pow]
        exact (pow_le_pow_left₀ (norm_nonneg _) hangle _).trans head_small
      have htail := (tail_norm hr hr1.le z hz a back).trans tail_small
      linarith
    have hweight : 1 ≤ ∑ i : Fin (n + 1), |a i| * r ^ i.val := by
      have ha0 : a 0 = 1 := by
        rw [front 0 (by simp)]
        simp [coefficient]
      calc
        1 = |a 0| * r ^ ((0 : Fin (n + 1)).val) := by simp [ha0]
        _ ≤ _ := Finset.single_le_sum (f := fun i : Fin (n + 1) => |a i| * r ^ i.val)
          (fun i _ => by positivity) (Finset.mem_univ (0 : Fin (n + 1)))
    exact htotal.trans (le_mul_of_one_le_right hε.le hweight)
  let w := (((k + 1 : ℕ) : ℝ≥0∞)⁻¹)
  have hproduct : w ^ (k + 1) ≤
      (ProbabilityMeasure.pi (fun _ : Fin (n + 1) => μ) : Measure (Fin (n + 1) → ℝ)) E := by
    rw [ProbabilityMeasure.toMeasure_pi]
    change w ^ (k + 1) ≤ Measure.pi (fun _ : Fin (n + 1) => (μ : Measure ℝ)) (Set.pi Set.univ s)
    rw [Measure.pi_pi]
    have hfactor (i : Fin (n + 1)) : (if i.val < k + 1 then w else 1) ≤ (μ : Measure ℝ) (s i) := by
      by_cases hi : i.val < k + 1
      · simp only [s, dif_pos hi, if_pos hi]
        exact atom_weight g ⟨i.val, hi⟩
      · simp only [s, dif_neg hi, if_neg hi]
        exact (support_weight g).ge
    calc
      _ = ∏ i : Fin (n + 1), if i.val < k + 1 then w else 1 := by
        rw [Finset.prod_ite]
        simp only [Finset.prod_const, one_pow, mul_one]
        rw [Fin.card_filter_val_lt, min_eq_right (Nat.succ_le_succ hkn)]
      _ ≤ _ := Finset.prod_le_prod' fun i _ => hfactor i
  have hstrict : ENNReal.ofReal (Real.rpow (n : ℝ) (-(2 : ℝ))) < w ^ (k + 1) := by
    have hbase : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    dsimp only [w]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hbase,
      ← ENNReal.ofReal_pow (by positivity), inv_pow]
    change ENNReal.ofReal ((n : ℝ) ^ (-(2 : ℝ))) < ENNReal.ofReal (((k+1 : ℕ) : ℝ) ^ (k+1))⁻¹
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), Real.rpow_neg hnpos.le, Real.rpow_ofNat]
    apply (inv_lt_inv₀ (by positivity) (by positivity)).2
    have hh : ((k + 1 : ℕ) : ℝ) ^ (k + 1) < (n : ℝ) := by
      exact_mod_cast (show (k + 1) ^ (k + 1) < n from by dsimp [n]; omega)
    have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith [mul_nonneg hnpos.le (sub_nonneg.mpr h1)]
  exact (not_lt_of_ge (bound n 2 r ell μ hn (le_refl _) hr hell hell1 mu_zero))
    (hstrict.trans_le (hproduct.trans (measure_mono E_sub)))

end ArcCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116134.main) := by
  exact ArcCounterexample.disproof

