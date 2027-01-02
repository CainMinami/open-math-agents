import OMAStatements.S_mo_508248
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace QubitEntropy

open OMA.S_mo_508248
open scoped ComplexOrder

lemma bias_even (b : ℝ) : biasEntropy (-b) = biasEntropy b := by
  unfold biasEntropy
  rw [show (1 + -b) / 2 = 1 - (1 + b) / 2 by ring, Real.binEntropy_one_sub]

lemma bias_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    biasEntropy y ≤ biasEntropy x :=
  Real.binEntropy_strictAntiOn.antitoneOn ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ (by linarith)

lemma pair_scale (m d : ℝ) :
    pairEntropy m (m * d) = Real.negMulLog (2 * m) / 2 + m * biasEntropy d := by
  unfold pairEntropy biasEntropy
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    show m + m * d = 2 * m * ((1 + d) / 2) by ring,
    show m - m * d = 2 * m * (1 - (1 + d) / 2) by ring, Real.negMulLog_mul (2 * m),
    Real.negMulLog_mul (2 * m)]
  ring

lemma state_bound {c s z₀ x z : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hcs : c ^ 2 + s ^ 2 = 1) (hmax : IsMaxOn (candidate c s) (Set.Icc s 1) z₀)
    (hxz : x ^ 2 + z ^ 2 ≤ 1) :
    biasEntropy (c * z + s * x) - biasEntropy z ≤ candidate c s z₀ := by
  wlog hz : 0 ≤ z generalizing x z
  · simpa only [mul_neg, ← neg_add, bias_even] using
      this (x := -x) (z := -z) (by simpa using hxz) (by linarith)
  have hz₁ : z ≤ 1 := by nlinarith [sq_nonneg x]
  have hs₁ : s ≤ 1 := by nlinarith [sq_nonneg c]
  have hbabs : |c * z + s * x| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp (by
    nlinarith [sq_nonneg (c * x - s * z), congrArg (· * (x ^ 2 + z ^ 2)) hcs])
  obtain hsz | hsz := le_total z s
  · have hb := bias_antitone le_rfl (abs_nonneg _) hbabs
    have ha := bias_antitone hz hsz hs₁
    have hm := isMaxOn_iff.mp hmax s ⟨le_rfl, hs₁⟩
    rw [candidate, show 1 - s ^ 2 = c ^ 2 by linarith, Real.sqrt_sq hc, mul_comm c s, sub_self] at hm
    rcases abs_choice (c * z + s * x) with h | h <;> simp only [h, bias_even] at hb <;> linarith
  · let r := Real.sqrt (1 - z ^ 2)
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hr₂ : r ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by nlinarith)
    have hx : -r ≤ x := (abs_le_of_sq_le_sq' (by linarith) hr).1
    have hv : 0 ≤ c * z - s * r := by
      refine sub_nonneg.mpr ((sq_le_sq₀ (mul_nonneg hs hr) (mul_nonneg hc hz)).mp ?_)
      rw [mul_pow, mul_pow, hr₂, show c ^ 2 = 1 - s ^ 2 by linarith]
      linarith [pow_le_pow_left₀ hs hsz 2]
    have hb := bias_antitone hv (show c * z - s * r ≤ c * z + s * x by
      linarith [mul_le_mul_of_nonneg_left hx hs]) ((le_abs_self _).trans hbabs)
    have hm : biasEntropy (c * z - s * r) - biasEntropy z ≤ candidate c s z₀ :=
      isMaxOn_iff.mp hmax z ⟨hsz, hz₁⟩
    linarith

lemma effect_le {c s z₀ : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hcs : c ^ 2 + s ^ 2 = 1) (hmax : IsMaxOn (candidate c s) (Set.Icc s 1) z₀)
    (e : Effect) (he : Positive e) : score c s e ≤ e.mass * candidate c s z₀ := by
  obtain ⟨m, x, y, z⟩ := e
  obtain ⟨hm : 0 ≤ m, hxyz : x ^ 2 + y ^ 2 + z ^ 2 ≤ m ^ 2⟩ := he
  show pairEntropy m (c * z + s * x) - pairEntropy m z ≤ m * candidate c s z₀
  rcases hm.eq_or_lt with rfl | hm'
  · obtain rfl : x = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
    obtain rfl : z = 0 := by nlinarith [sq_nonneg y]
    simp
  · have h := state_bound hc hs hcs hmax (x := x / m) (z := z / m) (by
      rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]; nlinarith [sq_nonneg y])
    have ha := pair_scale m (z / m)
    have hb := pair_scale m ((c * z + s * x) / m)
    rw [mul_div_cancel₀ _ hm'.ne'] at ha hb
    rw [show (c * z + s * x) / m = c * (z / m) + s * (x / m) by ring] at hb
    linarith [mul_le_mul_of_nonneg_left h hm]

lemma half_score (c s x z : ℝ) :
    score c s ⟨1 / 2, x / 2, 0, z / 2⟩ = (biasEntropy (c * z + s * x) - biasEntropy z) / 2 := by
  have h (d : ℝ) : pairEntropy (1 / 2) (d / 2) = biasEntropy d / 2 := by
    rw [show d / 2 = 1 / 2 * d by ring, pair_scale]
    norm_num [div_eq_inv_mul]
  show pairEntropy (1 / 2) (c * (z / 2) + s * (x / 2)) - pairEntropy (1 / 2) (z / 2) = _
  rw [show c * (z / 2) + s * (x / 2) = (c * z + s * x) / 2 by ring, h, h, sub_div]

lemma antipodal_attains (c s z : ℝ) :
    (∑ i, score c s (antipodal z i)) = candidate c s z := by
  unfold antipodal candidate
  generalize Real.sqrt (1 - z ^ 2) = r
  rw [Fin.sum_univ_two]
  show score c s ⟨1 / 2, -r / 2, 0, z / 2⟩ + score c s ⟨1 / 2, r / 2, 0, -z / 2⟩ = _
  rw [half_score, half_score, show c * -z + s * r = -(c * z + s * -r) by ring, bias_even,
    bias_even, add_halves, mul_neg, ← sub_eq_add_neg]

lemma matrix_positive (e : Effect) : (blochMatrix e).PosSemidef ↔ Positive e := by
  have hM : (blochMatrix e).IsHermitian := .ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [blochMatrix, Complex.ext_iff]
  have ht := congrArg Complex.re hM.trace_eq_sum_eigenvalues
  have hd := congrArg Complex.re hM.det_eq_prod_eigenvalues
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, blochMatrix, Fin.sum_univ_two,
    Fin.prod_univ_two] at ht hd
  rw [hM.posSemidef_iff_eigenvalues_nonneg, Pi.le_def, Fin.forall_fin_two, Positive]
  constructor
  · rintro ⟨a, b⟩
    have := mul_nonneg a b
    simp only [Pi.zero_apply] at a b this
    constructor <;> linarith
  · rintro ⟨a, b⟩
    rcases mul_nonneg_iff.mp (show 0 ≤ hM.eigenvalues 0 * hM.eigenvalues 1 by linarith) with h | h
    · exact h
    · constructor <;> simp only [Pi.zero_apply] <;> linarith

lemma matrix_partition_iff {ι : Type} [Fintype ι] (a : ι → Effect) :
    IsMatrixPartition (fun i ↦ blochMatrix (a i)) ↔ IsPartition a := by
  simp only [IsMatrixPartition, IsPartition, matrix_positive]
  simp [← Matrix.ext_iff, Fin.forall_fin_two, Complex.ext_iff, Matrix.sum_apply, blochMatrix,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  grind

lemma proj (e : Effect) (hm : e.mass = 1 / 2) (hy : e.y = 0) (h : e.x ^ 2 + e.z ^ 2 = 1 / 4) :
    blochMatrix e * blochMatrix e = blochMatrix e ∧ (blochMatrix e).trace = 1 := by
  constructor
  · ext i j
    apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
      simp [blochMatrix, Matrix.mul_apply, hm, hy] <;> linarith
  · apply Complex.ext <;> norm_num [Matrix.trace_fin_two, blochMatrix, hm]; linarith

lemma score_eq_matrix (c s : ℝ) (e : Effect) :
    matrixScore c s (blochMatrix e) = score c s e := by
  have h (c s : ℝ) (p : Bool) : (Matrix.trace (axisProjector c s p * blochMatrix e)).re =
      e.mass + (if p then c * e.z + s * e.x else -(c * e.z + s * e.x)) := by
    cases p <;>
      norm_num [axisProjector, blochMatrix, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring
  simp [matrixScore, matrixPinchingEntropy, score, pairEntropy, h, sub_eq_add_neg]

end QubitEntropy

open OMA.S_mo_508248 QubitEntropy ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_508248.main := by
  constructor
  · intro c s hc hs hcs
    refine ⟨⟨?_, fun p ↦ ⟨(matrix_positive _).mpr ?_, proj _ rfl rfl ?_⟩⟩, ?_⟩
    · ext i j
      apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
        norm_num [axisProjector, blochMatrix] <;> ring
    · cases p <;> norm_num [Positive] <;> linarith
    · cases p <;> norm_num <;> linarith
    have hs₁ : s ≤ 1 := by nlinarith [sq_nonneg c]
    have hcon : Continuous (candidate c s) := by
      unfold candidate biasEntropy
      fun_prop
    obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hs₁) hcon.continuousOn
    have hr := Real.sq_sqrt (show 0 ≤ 1 - z ^ 2 by nlinarith [hz.1, hz.2])
    refine ⟨z, hz, hmax, fun ι _ a ha ↦ ?_, (matrix_partition_iff _).mpr ⟨fun i ↦ ?_, ?_⟩,
      fun i ↦ ?_, by simp only [score_eq_matrix, antipodal_attains]⟩
    · have h (i) : ∃ e, blochMatrix e = a i := by
        refine ⟨⟨((a i 0 0).re + (a i 1 1).re) / 2, (a i 0 1).re, -(a i 0 1).im,
          ((a i 0 0).re - (a i 1 1).re) / 2⟩, Matrix.ext fun j k ↦ ?_⟩
        have h := (ha.1 i).isHermitian.apply j k
        rw [Complex.ext_iff] at h
        apply Complex.ext <;> fin_cases j <;> fin_cases k <;> simp [blochMatrix] at h ⊢ <;> linarith
      choose b hb using h
      obtain rfl := funext hb
      rw [matrix_partition_iff] at ha
      simp only [score_eq_matrix]
      refine (Finset.sum_le_sum fun i _ ↦ effect_le hc hs hcs hmax _ (ha.1 i)).trans_eq ?_
      rw [← Finset.sum_mul, ha.2.1, one_mul]
    · fin_cases i <;> norm_num [antipodal, Positive] <;> linarith
    · norm_num [antipodal, Fin.sum_univ_two, neg_div]
    · apply proj <;> fin_cases i <;> norm_num [antipodal] <;> linarith
  · simp only [score_eq_matrix, antipodal_attains]
    unfold candidate biasEntropy
    rw [show 1 - (24 / 25 : ℝ) ^ 2 = (7 / 25) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h := Real.log_lt_log (by positivity) (show ((169 : ℝ) / 250) ^ 169 * (81 / 250) ^ 81 <
      (4 / 5) ^ 200 * (1 / 5) ^ 50 * (49 / 50) ^ 245 * (1 / 50) ^ 5 by norm_num)
    simp (disch := positivity) only [Real.log_mul, Real.log_pow, Nat.cast_ofNat] at h
    simp only [Real.binEntropy, Real.log_inv]
    norm_num at h ⊢
    linarith
